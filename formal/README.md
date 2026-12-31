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
- `model/outside.rs` gives what the crate asks of the outside (SQLite, files, environment, SIMD instructions,
  inflate) and stand-ins for some functions (`#[replaces]`): locks, caches, decoders. The other functions call the
  stand-in; the body written in Rust is translated beside it, under the name `<function>_written`.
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
- State behind a lock, caches included, is not kept from one call to the next: that part is in `tla/`. What the
  crate writes to a file or to a database is not kept either: the model says whether it could be written.
- Threads are not in it: a parallel loop is a loop.
- A socket, a child process, a clock, a graphics card and its driver are answers of the outside: what a peer says depends on its name and on
  all it was sent, any read, write or dispatch may fail, a clock only goes forward, and a dispatch may give back any numbers. A time limit is
  one of these failures. The shaders are texts here: what they compute is compared with the scalar path by `tests/`, not proved.
- The SIMD paths are translated on an abstract packet: a list of lanes, on which each instruction does what its
  documentation says, lane by lane. That the processor does so is not proved; `tests/` compare the lanes with the
  scalar path. The oracle runs no batch function.
- A function generic over the type of a coordinate is read for a pair of `f64`.
- An opaque function has no meaning in Lean. A theorem that goes through one says nothing about it.
- `model/notes.txt` names what a translated function leaves out: what is printed, written to a file or kept for the next call.
- The `tiff` crate and SQLite are models, not the real code.

A function with a theorem is not proved correct as a whole: read what the statement says, in the `says` column of
`lean/ProjProofs/proofs-*.tsv`. A statement that begins with `By definition` only restates the body in other words:
`STATUS.md` counts the functions that have nothing better.

Every function of `src/` is translated and named by a theorem.

## Running

```bash
formal/check.sh          # everything; needs elan, java, tla2tools, python3
formal/check.sh --write  # writes the model again after a change of the Rust
```

The first run downloads Mathlib. The model and the proofs take about thirty minutes on four cores, and 5 GB of memory for the
largest file.

`check.sh` does not build `ProjProofs/` file by file. `bundle.py` joins its files, unchanged, into the modules of
`lean/ProjBundle/` (not in git): loading Mathlib once for each of the 1,100 files takes longer than checking them. The
theorems, their names and their axioms are the same. `lake build ProjProofs` still checks the files one by one, and
`formal/bundle.py --where FILE:LINE` says which file a line of a bundle comes from.

After a change of the Rust: `--write`, then repair the proofs that no longer hold. A proof that breaks is the
point: the statement was true of the old code.
