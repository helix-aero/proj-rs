#!/usr/bin/env python3
"""Writes formal/sites.tsv: where the Rust of src/ can stop on an index, a cut text or an integer overflow.

sites.py [--check]

Clippy finds the places: `indexing_slicing` leaves out the constant index of an array of known length, which the compiler checks,
and `arithmetic_side_effects` the operations that cannot overflow. Each is counted with the function that holds it. `guarded` are the
indices that a test of the length keeps in the array, `fitting` the operations that such a test keeps from overflowing
(`extract/src/bin/guards`), `counting` the others that only add 1. The functions on lanes of floats (`Vector<N>`, methods of its traits included) have no integer in
their operations: only their indices are counted. With PROJ_FORMAL_SITES=<file>, Clippy's answer is
kept in that file, or read from it.
"""

import collections
import csv
import json
import os
import pathlib
import re
import subprocess
import sys

FORMAL = pathlib.Path(__file__).resolve().parent
ROOT = FORMAL.parent
LINTS = {"clippy::indexing_slicing": "index", "clippy::string_slice": "index", "clippy::arithmetic_side_effects": "arithmetic"}
KINDS = ("index", "guarded", "arithmetic", "fitting", "counting")
FUNCTION = re.compile(r"(\s*)(?:pub(?:\([^)]*\))? )?(?:default )?(?:const )?(?:extern \"C\" )?fn (\w+)")


def places():
    lints = [word for lint in LINTS for word in ("--force-warn", lint)]
    command = ["cargo", "clippy", "--all-features", "--lib", "--bins", "--message-format=json", "--", *lints]
    kept = pathlib.Path(os.environ.get("PROJ_FORMAL_SITES", os.devnull))
    answer = kept.read_text(encoding="utf-8") if kept.is_file() else ""
    if not answer:
        environment = {**os.environ, "CARGO_INCREMENTAL": "0"}
        answer = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, text=True, check=True, env=environment).stdout
        kept.write_text(answer, encoding="utf-8")
    found = set()
    for line in answer.splitlines():
        message = json.loads(line).get("message") if line.startswith("{") else None
        if isinstance(message, dict) and message.get("code") and message["code"]["code"] in LINTS:
            for span in message["spans"]:
                if span["is_primary"]:
                    place = (span["line_start"], span["column_start"], span["line_end"], span["column_end"])
                    found.add((span["file_name"], place, LINTS[message["code"]["code"]]))
    return found


def guards():
    manifest = FORMAL / "extract/Cargo.toml"
    command = ["cargo", "run", "--quiet", "--release", "--manifest-path", str(manifest), "--bin", "guards", "--", str(ROOT)]
    lines = subprocess.run(command, stdout=subprocess.PIPE, text=True, check=True).stdout.split()
    return {(path, kind, tuple(map(int, place))) for path, kind, *place in (line.split(":") for line in lines)}


def adds_one(lines, place):
    first, _, last, end = place
    return first == last and re.search(r"\+=? 1$", lines[last - 1][: end - 1]) is not None


def on_lanes(lines, function):
    def depth(line):
        return len(line) - len(line.lstrip())

    first = function[0] - 1
    around = next((line for line in reversed(lines[:first]) if line.strip() and depth(line) < depth(lines[first])), "")
    header = "\n".join(lines[first : function[1]]).split("{")[0]
    return re.search(r"\bVector<", header + around) is not None


def only_declared(lines, start):
    """A function of a trait without a body."""
    header, whole = " ".join(lines[start : start + 40]), ""
    while header != whole:
        whole, header = header, re.sub(r"\[[^\[\]]*\]", "", header)
    return re.search(r"[{;]", header)[0] == ";"


def functions(path):
    lines = (ROOT / path).read_text(encoding="utf-8").split("\n")
    for start, line in enumerate(lines):
        if (found := FUNCTION.match(line)) and not only_declared(lines, start):
            end = next((i for i in range(start, len(lines)) if lines[i].startswith(found[1] + "}") or (i == start and line.endswith("}"))), start)
            yield start + 1, end + 1, found[2]


def owner_of(path, start):
    """The type of the `impl` block that holds the function of that line."""
    lines = (ROOT / path).read_text(encoding="utf-8").split("\n")
    indent = len(lines[start - 1]) - len(lines[start - 1].lstrip())
    around = next((line for line in reversed(lines[: start - 1]) if line.strip() and len(line) - len(line.lstrip()) < indent), "")
    found = re.match(r"\s*(?:pub )?impl(?:<.*?>)? (?:.* for )?(?:\w+::)*(\w+)", around)
    return found[1] if found else "-"


def named():
    """(file, first line, last line, item) of each function of src/ that coverage.tsv names, in the order of the file."""
    items = collections.defaultdict(list)
    with open(FORMAL / "coverage.tsv", encoding="utf-8", newline="") as file:
        for row in csv.DictReader(file, delimiter="\t", quoting=csv.QUOTE_NONE):
            if row["kind"] == "fn":
                items[row["file"], row["item"].split("::")[-1].removesuffix("_written")].append(row["item"])
    for path in sorted({path for path, _ in items}):
        found = list(functions(path))
        mine = {}
        for start, _, name in found:
            owner = f"::{owner_of(path, start)}::"
            if item := next((item for item in items[path, name] if owner in f"::{item}"), None):
                mine[start] = item
                items[path, name].remove(item)
        for start, end, name in found:
            left = items[path, name]
            yield path, start, end, mine.get(start) or (left.pop(0) if left else name)


def main():
    held = collections.defaultdict(list)
    for path, *function in named():
        held[path].append(function)
    count = collections.defaultdict(collections.Counter)
    guarded = guards()
    source = {path: (ROOT / path).read_text(encoding="utf-8").split("\n") for path in held}
    for path, place, kind in places():
        around = [f for f in held[path] if f[0] <= place[0] <= f[1]]
        if kind == "arithmetic" and around and any(on_lanes(source[path], f) for f in around):
            continue
        inner = count[path, max(around)[2] if around else "-"]
        inner[kind] += 1
        inner["guarded"] += kind == "index" and (path, "index", place) in guarded
        fits = kind == "arithmetic" and (path, "sum", place) in guarded
        inner["fitting"] += fits
        inner["counting"] += kind == "arithmetic" and not fits and adds_one(source.get(path, []), place)
    text = "\t".join(["file", "item", *KINDS]) + "\n" + "".join(
        "\t".join([path, item, *(str(c[kind]) for kind in KINDS)]) + "\n"
        for (path, item), c in sorted(count.items())
    )
    target = FORMAL / "sites.tsv"
    if "--check" in sys.argv:
        if not target.exists() or target.read_text(encoding="utf-8") != text:
            sys.exit("sites.tsv is not up to date")
        return
    target.write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
