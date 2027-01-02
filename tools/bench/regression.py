#!/usr/bin/env python3
"""Fail when proj-rs got slower than an older build of itself, on the machine of the run.

    regression.py OLD_ROOT NEW_ROOT [--rounds 4] [--limit 4]

Each root is a checkout with `target/release/proj-rs-bench` built. The two programs run in turn on the
same core, so that a slow minute of a shared runner hits both, and no number of another machine is used.
A case keeps its smallest time. It is slower when it takes more than `limit` percent more, plus the noise of
that case: the gap between the best of the even rounds and the best of the odd rounds, on the noisier side.
Slower cases are measured a second time on their own rounds, and only those slower both times fail the run.
Standard library only.
"""
import argparse
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path


def run(root):
    """One run of the bench of `root`: case name to ns per point."""
    command = [str(root / "target/release/proj-rs-bench")]
    if shutil.which("taskset") and os.cpu_count() > 2:
        command = ["taskset", "-c", "2", *command]
    env = os.environ | {"PROJ_DATA": str(root / "data"), "PROJ_SKIP_READ_USER_WRITABLE_DIRECTORY": "YES"}
    done = subprocess.run(command, cwd=root, env=env, check=True, capture_output=True, text=True)
    return {c["name"]: c["ns_per_point"] for c in json.loads(done.stdout)["cases"]}


def measure(old, new, rounds):
    """`rounds` runs of each side, the first side changing each round."""
    runs = {old: [], new: []}
    for n in range(rounds):
        for root in (old, new) if n % 2 == 0 else (new, old):
            runs[root].append(run(root))
    return runs[old], runs[new]


def noise(runs, name):
    even, odd = (min(r[name] for r in runs[start::2]) for start in (0, 1))
    return max(even, odd) / min(even, odd) - 1


def compare(old, new):
    """For each case of both sides: old ns, new ns, change, noise."""
    table = {}
    for name in new[0]:
        if name in old[0]:
            before, after = min(r[name] for r in old), min(r[name] for r in new)
            table[name] = (before, after, after / before - 1, max(noise(old, name), noise(new, name)))
    return table


def slower(table, limit):
    return {name for name, (_, _, change, wobble) in table.items() if change > limit + wobble}


def report(table, failed, suspects, limit):
    changes = sorted(c for _, _, c, _ in table.values())
    wobbles = sorted(w for *_, w in table.values())
    lines = [
        f"{len(table)} cases, median change {changes[len(changes) // 2]:+.1%}, "
        f"median noise {wobbles[len(wobbles) // 2]:.1%}. Limit: {limit:.0%} plus the noise of the case.",
        "",
        f"**{len(failed)} slower**" + (f", {len(suspects - failed)} not confirmed" if suspects - failed else ""),
        "",
        "| Case | Before (ns) | After (ns) | Change | Noise | |",
        "|---|---:|---:|---:|---:|---|",
    ]
    worst = sorted(table, key=lambda name: (name not in failed, -table[name][2]))
    for name in worst[: max(10, len(failed))]:
        before, after, change, wobble = table[name]
        verdict = "slower" if name in failed else "not confirmed" if name in suspects else ""
        lines.append(f"| `{name}` | {before:.2f} | {after:.2f} | {change:+.1%} | {wobble:.1%} | {verdict} |")
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("old", type=lambda p: Path(p).resolve())
    parser.add_argument("new", type=lambda p: Path(p).resolve())
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--limit", type=float, default=4, help="percent")
    args = parser.parse_args()
    if args.rounds < 2 or args.old == args.new:
        parser.error("at least 2 rounds and two different checkouts are needed")
    limit = args.limit / 100
    table = compare(*measure(args.old, args.new, args.rounds))
    if not table:
        sys.exit("regression.py: the two builds have no case in common")
    suspects = failed = slower(table, limit)
    if suspects:
        again = compare(*measure(args.old, args.new, args.rounds))
        failed = suspects & slower(again, limit)
        table |= {name: again[name] for name in suspects}
    text = report(table, failed, suspects, limit)
    print(text)
    if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(summary, "a", encoding="utf-8") as out:
            out.write(f"## Speed against the previous commit\n\n{text}\n")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
