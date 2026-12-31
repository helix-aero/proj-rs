#!/usr/bin/env python3
"""Checks that the Rust proved in formal/verus/ is the one of src/.

A block of src/ between `// verus-mirror:start NAME` and `// verus-mirror:end NAME` has a block of the same name in a
file of formal/verus/. They must be equal once the lines of the proof are taken out of the second: those that end with
`// verus`, and those between `// verus-begin` and `// verus-end`. A line `// prod: CODE` stands for CODE.
"""

import pathlib
import re
import sys

FORMAL = pathlib.Path(__file__).resolve().parent
ROOT = FORMAL.parent.parent
BLOCK = re.compile(r"// verus-mirror:start (\S+)\n(.*?)// verus-mirror:end \1\n", re.S)


def blocks(folder):
    found = {}
    for path in sorted(folder.rglob("*.rs")):
        for name, body in BLOCK.findall(path.read_text(encoding="utf-8")):
            if name in found:
                sys.exit(f"{path}: two blocks are named {name}")
            found[name] = (path.relative_to(ROOT), body)
    return found


def source(body):
    body = re.sub(r"[ \t]*// verus-begin\n.*?// verus-end\n", "", body, flags=re.S)
    lines = [re.sub(r"^\s*// prod: ", "", line) for line in body.split("\n") if not re.search(r"// verus\s*$", line)]
    return re.sub(r"\s+", "", "\n".join(lines))


proved, shipped = blocks(FORMAL), blocks(ROOT / "src")
wrong = [f"{name} is only in {(proved | shipped)[name][0]}" for name in sorted(proved.keys() ^ shipped.keys())]
wrong += [
    f"{name}: {proved[name][0]} is not the code of {shipped[name][0]}"
    for name in sorted(proved.keys() & shipped.keys())
    if source(proved[name][1]) != source(shipped[name][1])
]
print(f"{len(proved)} blocks proved with Verus, {len(wrong)} not the one of src/")
sys.exit("\n".join(wrong) or 0)
