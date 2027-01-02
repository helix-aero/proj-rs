#!/usr/bin/env python3
"""Runs the cases through the compiled model, in parts, one process per core.

    run.py oracle proj.db cases directory [shown]

The model has no database: it writes the query it has no answer for, `answer.py` answers it, and the part runs again.
A part that asks for nothing more is finished, so only the parts that still wait run again. Every case is compared in
the last run of its part, with all its answers.
"""
import collections
import os
import pathlib
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

ANSWER = pathlib.Path(__file__).with_name("answer.py")
TALLY = re.compile(r"(operations|points|projinfo runs) (\d+), not the same (\d+)")


def parts(text, count):
    """The cases in `count` parts. A `create` keeps the points that follow it."""
    blocks = []
    for line in text.split("\n"):
        if not line:
            continue
        if blocks and not line.startswith(("create\t", "projinfo\t")):
            blocks[-1].append(line)
        else:
            blocks.append([line])
    size = max(1, -(-len(blocks) // count))
    return [blocks[i : i + size] for i in range(0, len(blocks), size)]


def finish(oracle, database, blocks, stem, shown):
    started, rounds = time.monotonic(), 0
    cases, errors, record = (stem.with_suffix(s) for s in (".tsv", ".err", ".record"))
    cases.write_text("".join(line + "\n" for block in blocks for line in block), encoding="utf-8")
    record.write_text("", encoding="utf-8")
    while True:
        rounds += 1
        with open(errors, "w", encoding="utf-8") as err:
            ran = subprocess.run(
                [oracle, cases, str(shown)],
                env={**os.environ, "PROJ_FORMAL_RECORD": str(record)},
                stdout=subprocess.PIPE,
                stderr=err,
                text=True,
                encoding="utf-8",
            )
        answered = subprocess.run(
            [sys.executable, "-W", "ignore", ANSWER, database, errors, record], stdout=subprocess.PIPE, text=True, check=True
        )
        if int(answered.stdout) == 0:
            return ran, errors.read_text(encoding="utf-8"), rounds, time.monotonic() - started


def main():
    oracle, database, cases, directory = sys.argv[1:5]
    shown = int(sys.argv[5]) if len(sys.argv) > 5 else 60
    directory = pathlib.Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    work = parts(pathlib.Path(cases).read_text(encoding="utf-8"), 256)
    totals, opaque, slow, same = collections.Counter(), collections.Counter(), [], bool(work)
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        runs = [pool.submit(finish, oracle, database, blocks, directory / f"part-{i:03}", shown) for i, blocks in enumerate(work)]
        for blocks, run in zip(work, runs):
            ran, errors, rounds, seconds = run.result()
            lines = ran.stdout.splitlines()
            tallied = [line for line in lines if TALLY.match(line)]
            # A model that stops on the way gives no tally: that is a failure, never a pass.
            same = same and ran.returncode == 0 and bool(tallied)
            if not tallied:
                print(f"{blocks[0][0][:120]}: the model stopped (exit {ran.returncode})")
            for name, count, bad in TALLY.findall("\n".join(tallied)):
                totals[name] += int(count)
                totals[f"{name} not the same"] += int(bad)
            for line in lines:
                if shown > 0 and not TALLY.match(line):
                    print(line)
                    shown -= not line.startswith("  ")
            opaque.update(line for line in errors.split("\n") if line.startswith("opaque"))
            slow.append((seconds, rounds, blocks[0][0]))
    for line, count in sorted(opaque.items()):
        print(f"{count:7} {line}")
    for seconds, rounds, first in sorted(slow, reverse=True)[:5]:
        print(f"{seconds:6.0f} s, {rounds} runs: {first[:100]!r}")
    print("; ".join(f"{name} {count}" for name, count in totals.items()))
    return 0 if same else 1


if __name__ == "__main__":
    sys.exit(main())
