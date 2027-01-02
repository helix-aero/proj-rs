#!/usr/bin/env python3
"""Writes formal/GAPS.md: what the Lean model leaves out, and what Kani and Verus prove of it.

gaps.py [--check] [--list]

In the model an index outside an array gives a default value, an integer has no bound and a loop has fuel. The functions that
hold an index that can leave its array or an operation that can overflow (`sites.tsv`), or a loop with fuel in the generated
model, are counted here, with those whose code Kani runs for every input of a bounded size (`kani/proofs-*.tsv`) or Verus proves
at any size (`verus/proofs-*.tsv`): neither lets an index out, nor an overflow. An index that a test of the length keeps in the
array is settled (`extract/src/bin/guards`), and so is a column that the SQL query gives (`columns.tsv`).
--list prints the functions that neither has, those with the most indices first.
"""

import collections
import csv
import pathlib
import re
import sys

FORMAL = pathlib.Path(__file__).resolve().parent
GEN = FORMAL / "lean" / "ProjModel" / "Gen"
START = re.compile(r"(?:@\[nospecialize\] )?def Gen\.(\S+)")
FUEL = re.compile(r"\bRs\.loopFuel\b")


def rows(path):
    with open(path, encoding="utf-8", newline="") as file:
        return list(csv.DictReader(file, delimiter="\t", quoting=csv.QUOTE_NONE))


def model():
    held = collections.Counter()
    for path in sorted(GEN.rglob("*.lean")):
        name = ""
        for line in path.read_text(encoding="utf-8").split("\n"):
            if found := START.match(line):
                name = re.sub(r"\.(?:once|deep)$", "", found[1]).replace("'", "").replace("«", "").replace("»", "")
            held[name] += len(FUEL.findall(line)) if "in [0:Rs.loopFuel]" in line else 0
    return held


def main():
    functions = [r for r in rows(FORMAL / "coverage.tsv") if r["file"].startswith("src/") and r["kind"] == "fn"]
    held = model()
    sites = {(r["file"], r["item"]): r for r in rows(FORMAL / "sites.tsv")}
    proved = {tool: collections.defaultdict(set) for tool in ("kani", "verus")}
    count = collections.Counter()
    for tool, items in proved.items():
        for path in sorted((FORMAL / tool).glob("proofs-*.tsv")):
            for row in rows(path):
                count[tool] += 1
                for item in row["item"].split(","):
                    if not item.split("::")[-1].isupper():
                        items[row["file"]].add(item.strip())
    columns = {(r["file"], r["item"]): int(r["index"]) for r in rows(FORMAL / "columns.tsv")}
    table, left, lost = collections.defaultdict(collections.Counter), [], {t: {(f, i) for f in p for i in p[f]} for t, p in proved.items()}
    settled = collections.Counter()
    for row in functions:
        file, item = row["file"], row["item"]
        name = item.replace("::", ".").replace("'", "")
        site = sites.get((file, item), {"index": 0, "guarded": 0, "arithmetic": 0, "fitting": 0, "counting": 0})
        loop = held.get(name) or next((n for key, n in held.items() if key.endswith("." + name)), 0)
        guarded = int(site["guarded"])
        read = min(columns.get((file, item), 0), int(site["index"]) - guarded)
        settled["sql"] += read
        settled["guarded"] += guarded
        settled["fitting"] += int(site["fitting"])
        has = {"index": int(site["index"]) - guarded - read, "arithmetic": int(site["arithmetic"]) - int(site["fitting"]), "loop": loop}
        by = set()
        for tool, items in proved.items():
            for told in items[file]:
                if item.removesuffix("_written") == told or item.removesuffix("_written").endswith("::" + told):
                    by.add(tool)
                    lost[tool].discard((file, told))
        c = table[file]
        c["fn"] += 1
        c["checked"] += bool(by)
        c["kani"] += "kani" in by
        c["verus"] += "verus" in by
        for kind in ("index", "arithmetic", "loop"):
            if has[kind]:
                c[kind] += 1
                c[kind + " sites"] += has[kind]
                c[kind + " checked"] += bool(by)
                c[kind + " sites checked"] += has[kind] if by else 0
        c["counting"] += int(site["counting"])
        c["counting checked"] += int(site["counting"]) if by else 0
        if any(has.values()) and not by:
            left.append((has["index"], has["arithmetic"], has["loop"], file, item))
    told = {(r["file"], r["item"]) for r in rows(FORMAL / "loops.tsv")}
    ends = {(file, item) for _, _, loop, file, item in left if loop}
    for why, items in (("no line in loops.tsv for", ends - told), ("checked, or without a loop: take out of loops.tsv", told - ends)):
        for file, item in sorted(items):
            print(f"{why} {item} of {file}", file=sys.stderr)
    total = collections.Counter()
    for c in table.values():
        total.update(c)
    out = [
        "# What the Lean model leaves out, and who checks it",
        "",
        "Written by `formal/gaps.py`; do not edit. The Lean proofs are about real numbers and integers without a bound, with a default",
        "value for a bad index and fuel for a loop. Kani runs the Rust itself, bit by bit, for every input of a bounded size; Verus proves it at any",
        "size. Both refuse an index out of an array and an integer overflow. The bounds of each proof are in",
        "`kani/proofs-*.tsv` and `verus/proofs-*.tsv`.",
        "",
        "| | All | Checked by Kani or Verus |",
        "|---|---|---|",
        f"| Functions of `src/` | {total['fn']} | {total['checked']} ({total['kani']} Kani, {total['verus']} Verus) |",
        f"| Indices that a test of the length, or a search in the text, keeps inside (`sites.tsv`) | {settled['guarded']} | {settled['guarded']} |",
        f"| Columns read from an SQL answer: the query gives them (`columns.tsv`) | {settled['sql']} | {settled['sql']} |",
        f"| Functions with another index that can leave its array | {total['index']} | {total['index checked']} |",
        f"| … such indices | {total['index sites']} | {total['index sites checked']} |",
        f"| Operations that a test of the length keeps from overflowing (`sites.tsv`) | {settled['fitting']} | {settled['fitting']} |",
        f"| Functions with another operation that can overflow | {total['arithmetic']} | {total['arithmetic checked']} |",
        f"| … such operations | {total['arithmetic sites']} | {total['arithmetic sites checked']} |",
        f"| … of which add 1 to a counter | {total['counting']} | {total['counting checked']} |",
        f"| Functions with a loop without a fixed count | {total['loop']} | {total['loop checked']} |",
        f"| … the others, read one by one: what ends each is in `loops.tsv` | {len(ends)} | 0 |",
        "",
        f"{count['kani']} lines of Kani harnesses, {count['verus']} lines of Verus proofs. What a `&mut` holds after a failure: `lost.tsv`.",
        "",
        "| File | Functions | Checked | With an index | Checked | With integers | Checked | With a loop | Checked |",
        "|---|---|---|---|---|---|---|---|---|",
    ]
    for file, c in sorted(table.items()):
        if c["index"] or c["arithmetic"] or c["loop"] or c["checked"]:
            out.append(
                f"| `{file}` | {c['fn']} | {c['checked']} | {c['index']} | {c['index checked']} "
                f"| {c['arithmetic']} | {c['arithmetic checked']} | {c['loop']} | {c['loop checked']} |"
            )
    text = "\n".join(out) + "\n"
    for tool, names in lost.items():
        for file, item in sorted(names):
            print(f"{tool}: no function named {item} in {file}", file=sys.stderr)
    if "--list" in sys.argv:
        for place in sorted(left, reverse=True):
            print(*place)
    target = FORMAL / "GAPS.md"
    if "--check" in sys.argv:
        if not target.exists() or target.read_text(encoding="utf-8") != text:
            sys.exit("GAPS.md is not up to date")
        return
    target.write_text(text, encoding="utf-8")


main()
