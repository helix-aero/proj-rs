#!/usr/bin/env python3
"""Joins the files of formal/lean/ProjProofs/ into the few modules of formal/lean/ProjBundle/, for a full check.

bundle.py [--size BYTES]
bundle.py --where ProjBundle/B012.lean:345

A proof file loads the whole of Mathlib, which takes longer than checking most of them. A bundle holds files that do not
import each other, each in its own section, unchanged but for its imports: Mathlib is loaded once for all of them, and
the theorems keep their names. Lake builds ProjBundle or ProjProofs, never both: nothing in one imports the other.

--where gives the file and the line that a line of a bundle comes from.
"""

import pathlib
import re
import sys

LEAN = pathlib.Path(__file__).resolve().parent / "lean"
OUT = LEAN / "ProjBundle"
SIZE = 160_000
HEAD = "section -- "
MODIFIERS = r"^\s*(?:@\[[^\]]*\]\s*)?"
DECLARED = re.compile(
    MODIFIERS + r"(private\s+)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+(\S+)", re.M
)
SYNTAX = re.compile(r"^\s*(?:local\s+|scoped\s+)?(?:macro|syntax|elab|notation|infixl?|infixr)\b.*", re.M)
GLOBAL = re.compile(
    r"^\s*(?:@\[[^\]]*\b(?:simp|instance|ext|gcongr|norm_num)\b[^\]]*\]|attribute \[(?!local)|(?:noncomputable )?instance\b)",
    re.M,
)


def where(place):
    path, line = re.fullmatch(r"(?:.*/)?(B\d+)\.lean:(\d+).*", place).groups()
    lines = (OUT / f"{path}.lean").read_text(encoding="utf-8").split("\n")
    start = max(i for i in range(int(line)) if lines[i].startswith(HEAD))
    file = LEAN / (lines[start].removeprefix(HEAD).replace(".", "/") + ".lean")
    imports = sum(1 for text in file.read_text(encoding="utf-8").split("\n") if text.startswith("import "))
    print(f"{file.relative_to(LEAN)}:{int(line) - start - 1 + imports}")


def bundles(text, size):
    imports = {m: [i for i in re.findall(r"^import (\S+)$", t, re.M)] for m, t in text.items()}
    level, below = {}, {}

    def visit(m):
        if m in level:
            return
        inner = [i for i in imports[m] if i in text]
        for i in inner:
            visit(i)
        level[m] = 1 + max((level[i] for i in inner), default=-1)
        below[m] = {m}.union(*(below[i] for i in inner))

    for m in text:
        visit(m)
    # What a neighbour imports must not reach a file that does not: a simp lemma or an instance changes what `simp` does, and
    # Mathlib takes words such as `over` as keywords.
    marked = {m for m, t in text.items() if GLOBAL.search(t)}
    outside = {m: {i for i in imports[m] if not i.startswith("Proj")} for m in text}
    sees = {m: frozenset(below[m] & marked).union(*(outside[i] for i in below[m])) for m in text}
    # A file that others wait for is not held back by one that no other file needs.
    needed = {i for m in text for i in imports[m]}
    kind = {m: (level[m], m not in needed, sees[m]) for m in text}
    words = {m: set(re.findall(r"[\w!?']+", t)) for m, t in text.items()}
    names = {m: {name for _, name in DECLARED.findall(t)} for m, t in text.items()}
    private = {m: {name for hidden, name in DECLARED.findall(t) if hidden} for m, t in text.items()}
    tokens = {
        m: {t.strip() for line in SYNTAX.findall(source) for t in re.findall(r'"([^"]+)"', line.split("=>")[0])}
        for m, source in text.items()
    }

    def apart(a, b):
        return bool(private[a] & names[b] or private[b] & names[a] or tokens[a] & words[b] or tokens[b] & words[a])

    found = []
    for m in sorted(text, key=lambda m: (*kind[m][:2], sorted(sees[m]), m)):
        length = len(text[m])
        for b in found:
            if b["key"] == kind[m] and b["size"] + length <= size and not any(apart(m, o) for o in b["files"]):
                break
        else:
            b = {"key": kind[m], "size": 0, "files": [], "imports": set()}
            found.append(b)
        b["files"].append(m)
        b["size"] += length
        b["imports"] |= set(imports[m])
    return found


def main():
    if "--where" in sys.argv:
        where(sys.argv[sys.argv.index("--where") + 1])
        return
    size = int(sys.argv[sys.argv.index("--size") + 1]) if "--size" in sys.argv else SIZE
    files = sorted((LEAN / "ProjProofs").rglob("*.lean"))
    text = {".".join(p.relative_to(LEAN).with_suffix("").parts): p.read_text(encoding="utf-8") for p in files}
    text = {m: t for m, t in text.items() if not re.fullmatch(r"ProjProofs\.Lot\w", m)}

    found = bundles(text, size)
    home = {m: f"ProjBundle.B{i:03}" for i, b in enumerate(found) for m in b["files"]}
    wanted = {}
    for i, b in enumerate(found):
        parts = [*(f"import {n}" for n in sorted({home.get(n, n) for n in b["imports"]})), ""]
        for m in b["files"]:
            body = re.sub(r"^import \S+\n", "", text[m], flags=re.M)
            parts += [HEAD + m, body.rstrip("\n"), "end", ""]
        wanted[f"B{i:03}.lean"] = "\n".join(parts)

    (LEAN / "ProjBundle.lean").write_text("".join(f"import {name}\n" for name in dict.fromkeys(home.values())))
    OUT.mkdir(exist_ok=True)
    for old in OUT.iterdir():
        if old.name not in wanted:
            old.unlink()
    for name, content in wanted.items():
        path = OUT / name
        if not path.exists() or path.read_text(encoding="utf-8") != content:
            path.write_text(content, encoding="utf-8")
    print(f"{len(text)} files in {len(found)} bundles")


main()
