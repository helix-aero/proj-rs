#!/usr/bin/env python3
"""Lists where the Rust goes on after a call that failed and was given a `&mut`, which the Lean model gives back unchanged.

lost.py [--check]

The model gives a `&mut` argument back with the answer, and leaves it as it was when the call fails. That is wrong only where
the caller does not pass the error on and reads the argument afterwards. Those places are found in the generated model, and
`lost.tsv` says of each one what the Rust does there. --check refuses a place that has no line, and a line without a place.
Places that write to or read from the outside (a stream, a file) are counted, not listed.
"""

import collections
import csv
import pathlib
import re
import sys

FORMAL = pathlib.Path(__file__).resolve().parent
GEN = FORMAL / "lean" / "ProjModel" / "Gen"
KEPT = re.compile(r"\| (?:\.error _|none) => pure \(\)")
START = re.compile(r"(?:@\[nospecialize\] )?def (\S+)")
WORD = r"(?<![\w'.]){}(?![\w'])"


def places():
    for path in sorted(GEN.rglob("*.lean")):
        lines = path.read_text(encoding="utf-8").split("\n")
        starts = [i for i, line in enumerate(lines) if re.match(r"@\[|def |structure |inductive |end ", line)] + [len(lines)]
        name = ""
        for i, line in enumerate(lines):
            if found := START.match(line):
                name = found[1].removeprefix("Gen.")
            if not KEPT.search(line):
                continue
            opened = next(j for j in range(i, 0, -1) if re.search(r"match .* with", lines[j]))
            answer = re.escape(re.search(r"match (\S+) with", lines[opened])[1])
            made = next(j for j in range(opened, 0, -1) if re.search(rf"let (?:mut )?{answer}(?!\w)", lines[j]))
            callee = re.search(r":= \(?(\S+)", lines[made])[1].removeprefix("Gen.")
            arguments = sorted(set(re.findall(r"^\s*([\w'.«»]+) :=", "\n".join(lines[opened + 1 : i]), re.M)))
            rest = [text for text in lines[i + 1 : next(s for s in starts if s > i)] if text.strip()]
            passed = rest and re.match(rf"\s*(?:.*← .*{answer}|return .*{answer}|\(?Except\.map \(fun .*?\) {answer}\)?$)", rest[0])
            read = any(re.search(WORD.format(re.escape(a.split(".")[0])), "\n".join(rest)) for a in arguments)
            yield name.removesuffix(".once"), callee, ",".join(arguments), "passed" if passed else "read" if read else "unread"


def main():
    found = list(places())
    count = collections.Counter(kind for *_, kind in found)
    read = [(name, callee, arguments) for name, callee, arguments, kind in found if kind == "read"]
    outside = [place for place in read if place[1].startswith("outside.")]
    inside = {place for place in read if not place[1].startswith("outside.")}
    with open(FORMAL / "lost.tsv", encoding="utf-8", newline="") as file:
        told = {(row["function"], row["callee"], row["argument"]): row for row in csv.DictReader(file, delimiter="\t")}
    print(
        f"{len(found)} calls keep a `&mut` when they fail: {count['passed']} pass the error on, {count['unread']} do not read it, "
        f"{len(outside)} are on a stream or a file, {len(read) - len(outside)} are explained in lost.tsv"
    )
    for place in sorted(inside - told.keys()):
        print("no line for", "\t".join(place))
    for place in sorted(told.keys() - inside):
        print("no place for", "\t".join(place))
    if "--check" in sys.argv and inside != told.keys():
        sys.exit(1)


main()
