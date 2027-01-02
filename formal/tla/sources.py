#!/usr/bin/env python3
"""Says which TLA+ models were read against a Rust that has changed since.

sources.py --check            refuses a model whose Rust is no longer the one of sources.tsv
sources.py --read MODEL...    after the model was read again next to the new Rust: notes that Rust

TLC checks the protocol of a model, not that the Rust follows it: a person does, by reading both. `sources.tsv` keeps, for each
function or type a model depends on, a print of the code that was read. Comments and spaces do not count. An item is a function
(every function of that name in the file), a type (its definition and its `impl` blocks), or `*`, the whole file.
"""

import csv
import hashlib
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TABLE = HERE / "sources.tsv"
# A comment, a raw string, a string, a character (not a lifetime), or any other character.
TOKEN = re.compile(r"//[^\n]*|/\*.*?\*/|b?r(#*)\".*?\"\1|b?\"(?:\\.|[^\"\\])*\"|b?'(?:\\[^\n]+?|[^\\'\n])'|\w+|\S", re.S)


def tokens(text):
    found = (m.group() for m in TOKEN.finditer(text))
    return [t for t in found if not t.startswith(("//", "/*"))]


def block(words, start):
    """From `start` to the end of the item: the brace that closes it, or a `;` before any brace."""
    depth = 0
    for i in range(start, len(words)):
        depth += (words[i] in ("{", "(", "[")) - (words[i] in ("}", ")", "]"))
        if depth == 0 and words[i] in ("}", ";"):
            return words[start : i + 1]
    raise SystemExit(f"sources.py: an item that starts with {' '.join(words[start:start + 6])} has no end")


def item(words, name):
    if name == "*":
        return words
    found = []
    for i, word in enumerate(words):
        if word in ("fn", "struct", "enum", "trait", "static", "const", "type") and words[i + 1 : i + 2] == [name]:
            found += block(words, i)
        elif word == "impl" and words[i - 1 : i] != ["("] and "{" in words[i:]:
            head = words[i : words.index("{", i)]
            if name in head and ";" not in head and "fn" not in head:
                found += block(words, i)
    return found


def self_check():
    code = "struct A { x: u8 } impl A { fn f(&self) { g(\"}\", '}'); } } fn g<'a>(s: &'a str) { /* } */ }"
    assert item(tokens(code), "A")[-1] == "}" and "g" in item(tokens(code), "A") and "str" not in item(tokens(code), "A")
    assert item(tokens(code), "g") == item(tokens(code.replace("/* } */", "\n// other\n")), "g")
    assert item(tokens(code), "f") != item(tokens(code.replace("self", "mut self")), "f") and not item(tokens(code), "h")


def main():
    mode, models = sys.argv[1:2], sys.argv[2:]
    if mode not in (["--check"], ["--read"]) or (mode == ["--read"]) != bool(models):
        sys.exit(__doc__)
    with open(TABLE, encoding="utf-8", newline="") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    known = {p.stem for p in HERE.glob("*.cfg")}
    wrong = [f"{m}: no line in sources.tsv" for m in sorted(known - {r["model"] for r in rows})]
    wrong += [f"{m}: no such model" for m in sorted(({r["model"] for r in rows} | set(models)) - known)]
    words = {}
    for row in rows:
        path = ROOT / row["file"]
        if row["file"] not in words:
            words[row["file"]] = tokens(path.read_text(encoding="utf-8")) if path.is_file() else []
        code = item(words[row["file"]], row["item"])
        now = hashlib.sha256("\0".join(code).encode()).hexdigest()[:16] if code else "-"
        where = f"{row['model']}: {row['item']} of {row['file']}"
        if not code:
            wrong.append(f"{where} is not there any more")
        elif row["model"] in models:
            row["read"] = now
        elif row["read"] != now:
            wrong.append(f"{where} has changed")
    if models and not any("no such model" in w for w in wrong):
        with open(TABLE, "w", encoding="utf-8", newline="") as file:
            out = csv.DictWriter(file, ["model", "file", "item", "read"], delimiter="\t", lineterminator="\n")
            out.writeheader()
            out.writerows(rows)
    if wrong:
        print("\n".join(wrong), file=sys.stderr)
        sys.exit("Read each model again next to its Rust, correct it, run `formal/tla/check.sh`, then `sources.py --read MODEL`.")
    print(f"{len(rows)} items of src/, the ones the {len(known)} TLA+ models were read against")


self_check()
main()
