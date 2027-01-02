#!/usr/bin/env python3
"""Writes formal/STATUS.md from coverage.tsv and the proofs-*.tsv tables.

status.py [--check] [--audit FILE]
  --check       writes nothing, fails when STATUS.md is not up to date
  --audit FILE  writes a Lean file that prints the axioms of every listed theorem
"""

import collections
import csv
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent


def rows(path):
    with open(path, encoding="utf-8", newline="") as file:
        return list(csv.DictReader(file, delimiter="\t", quoting=csv.QUOTE_NONE))


def main():
    ledger = [r for r in rows(HERE / "coverage.tsv") if r["file"].startswith("src/")]
    functions = [r for r in ledger if r["kind"] == "fn"]
    stand_ins = [r for r in ledger if r["kind"] == "stand-in"]
    proofs = [r for p in sorted((HERE / "lean/ProjProofs").glob("proofs-*.tsv")) for r in rows(p)]
    if "--audit" in sys.argv:
        names = sorted({name.strip() for r in proofs for name in r["theorem"].split(",")})
        lines = ["import ProjBundle", *(f"#print axioms {name}" for name in names)]
        pathlib.Path(sys.argv[sys.argv.index("--audit") + 1]).write_text("\n".join(lines) + "\n")
        print(len(names))
        return 0

    proved = collections.defaultdict(set)
    told = collections.defaultdict(set)
    theorems = collections.Counter()
    for r in proofs:
        theorems[r["file"]] += 1
        for item in r["item"].split(","):
            proved[r["file"]].add(item.strip())
            if not r["says"].startswith("By definition"):
                told[r["file"]].add(item.strip())

    table = collections.defaultdict(collections.Counter)
    unmatched = collections.defaultdict(set, {k: set(v) for k, v in proved.items()})
    for r in functions:
        file, lines = r["file"], int(r["lines"])
        count = table[file]
        count["fn"] += 1
        count["lines"] += lines
        count[r["state"]] += 1
        count[r["state"] + " lines"] += lines
        hit = {i for i in proved[file] if r["item"] == i or r["item"].endswith("::" + i)}
        if hit:
            count["proved"] += 1
            count["proved lines"] += lines
            if not hit & told[file]:
                count["restated"] += 1
                count["restated lines"] += lines
            unmatched[file] -= hit

    for r in stand_ins:
        unmatched[r["file"]] -= {i for i in proved[r["file"]] if r["item"] == i or r["item"].endswith("::" + i)}

    total = collections.Counter()
    for count in table.values():
        total.update(count)
    out = [
        "# What is formalised",
        "",
        "Written by `formal/status.py`; do not edit. See `README.md` for what each column is worth.",
        "",
        "| | Functions | Lines |",
        "|---|---|---|",
        f"| In `src/` | {total['fn']} | {total['lines']} |",
        f"| Translated to Lean | {total['translated']} | {total['translated lines']} |",
        f"| Opaque: signature only | {total['opaque']} | {total['opaque lines']} |",
        f"| Not translated | {total['no']} | {total['no lines']} |",
        f"| Named by at least one theorem | {total['proved']} | {total['proved lines']} |",
        f"| … of these, only by a statement that restates the definition | {total['restated']} "
        f"| {total['restated lines']} |",
        "",
        f"{len(stand_ins)} functions have a stand-in in `extract/model/outside.rs` that the others call.",
        "",
        f"{len(proofs)} statements listed in `lean/ProjProofs/proofs-*.tsv`.",
        "",
        "| File | Functions | Translated | Opaque | Not translated | With a theorem | Statements |",
        "|---|---|---|---|---|---|---|",
    ]
    for file, c in sorted(table.items()):
        out.append(
            f"| `{file}` | {c['fn']} | {c['translated']} | {c['opaque']} | {c['no']} "
            f"| {c['proved']} | {theorems[file]} |"
        )
    text = "\n".join(out) + "\n"
    target = HERE / "STATUS.md"
    for file, items in sorted(unmatched.items()):
        for item in sorted(items):
            print(f"no function named {item} in {file}", file=sys.stderr)
    if "--check" in sys.argv:
        if not target.exists() or target.read_text() != text:
            print("STATUS.md is not up to date", file=sys.stderr)
            return 1
        return 0
    target.write_text(text)
    return 0


sys.exit(main())
