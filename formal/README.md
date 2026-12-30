# Formal checks of proj-rs

Independent checks, all run locally (`formal/check.sh`); none is part of the CI.

| Check | What it says | Where |
|---|---|---|
| Lean model | the Rust of `src/`, translated function by function to Lean 4 | `extract/`, `lean/ProjModel/` |
| Oracle | the translated code, compiled, gives the same bits and the same text as the Rust | `oracle/`, `lean/Oracle.lean` |
| Proofs | theorems about the translated definitions, over the real numbers | `lean/ProjProofs/` |
| TLA+ | the protocols of what is shared between threads, processes or calls | `tla/` |

`STATUS.md` counts, file by file, what is translated, opaque, left out and named by a theorem.

## The model

`extract/` reads the Rust with `syn` and writes `lean/ProjModel/Gen/`. Nothing in `Gen` is written by hand.
`coverage.tsv` has one line per item: `translated`, `opaque` (the type is there, the body is not, the note says
why) or `no`.

- A number is `α` with `[Num α]`: `Float` for the oracle, `ℝ` for the proofs.
- `model/outside.rs` gives what the crate asks of the outside (SQLite, files, environment) and stand-ins for a
  few functions (`#[replaces]`): locks, caches, decoders.
- `model/patches.txt` rewrites passages the translation cannot read into the same program written more simply. A
  passage the source no longer has is an error, so a patch cannot outlive its code. A stand-in or a patch is
  trusted: only the oracle checks that it says the same thing.
- A recursive function `f` is three definitions: `f.once`, its body, takes as an argument what it calls;
  `f.deep n` goes `n` calls deep and gives the default value below; `f` is `f.once (f.deep Rs.loopFuel)`. Functions
  that call each other share a structure `Cycle` of all of them. No definition is `partial`: a theorem can unfold
  every translated function.

## What a theorem is worth

- It is about real numbers. Rounding, overflow, NaN and infinities are not in it: the oracle covers them on its
  cases only.
- An index outside an array gives a default value instead of a panic.
- A loop has fuel, and so has a recursion. When it runs out the model stops, the program does not.
- `&mut` arguments are lost when a function fails.
- State behind a lock, caches included, is not kept from one call to the next: that part is in `tla/`.
- The SIMD and GPU paths are not translated: a loop over lanes is written with its scalar kernel, row by row. `tests/`
  compare the lanes with the scalar path; the oracle runs no batch function.
- An opaque function has no meaning in Lean. A theorem that goes through one says nothing about it.
- The `tiff` crate and SQLite are models, not the real code.

A function with a theorem is not proved correct as a whole: read what the statement says, in the `says` column of
`lean/ProjProofs/proofs-*.tsv`.

## Running

```bash
formal/check.sh          # everything; needs elan, java, tla2tools, python3
formal/check.sh --write  # writes the model again after a change of the Rust
```

The first run downloads Mathlib. The model takes about twenty minutes on four cores, and 5 GB of memory for its
largest file.

`check.sh` does not build `ProjProofs/` file by file. `bundle.py` joins its files, unchanged, into the modules of
`lean/ProjBundle/` (not in git): loading Mathlib once for each of the 900 files takes longer than checking them. The
theorems, their names and their axioms are the same. `lake build ProjProofs` still checks the files one by one, and
`formal/bundle.py --where FILE:LINE` says which file a line of a bundle comes from.

After a change of the Rust: `--write`, then repair the proofs that no longer hold. A proof that breaks is the
point: the statement was true of the old code.
