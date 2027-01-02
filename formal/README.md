# Formal checks of proj-rs

Independent checks, run by `formal/check.sh` and by the CI (`.github/workflows/formal.yml`).

**A change of the Rust updates its proof in the same pull request.** The CI refuses it otherwise:

| You change | What turns red | What to do |
|---|---|---|
| any function of `src/` | the Lean model is not the one of the source | `formal/check.sh --write`, then repair the theorems that no longer hold |
| a function with a Kani harness | the harness, run again on the new code | repair the code, or the harness and its line in `kani/proofs-*.tsv` |
| a block between `verus-mirror` marks | `verus/mirror.py` | the same change in `verus/`, then `formal/verus.sh` |
| a function of a TLA+ model | `tla/sources.py` | read the model again, see `tla/README.md` |

A theorem is not weakened or removed to make the CI pass without saying so in the pull request: nothing but a reader sees it.

| Check | What it says | Where |
|---|---|---|
| Lean model | the Rust of `src/`, translated function by function to Lean 4 | `extract/`, `lean/ProjModel/` |
| Oracle | the translated code, compiled, gives the same bits and the same text as the Rust | `oracle/`, `lean/Oracle.lean` |
| Proofs | theorems about the translated definitions, over the real numbers | `lean/ProjProofs/` |
| Kani | the Rust itself, bit by bit: rounding, NaN, overflow, indices, loops, for every input of a bounded size | `kani/` |
| Verus | the same on integers, indices and loops, at any size, on a copy kept equal to the Rust | `verus/` |
| TLA+ | the protocols of what is shared between threads, processes or calls | `tla/` |

`STATUS.md` counts, file by file, what is translated, opaque, left out and named by a theorem. `GAPS.md` counts what the Lean
model leaves out and how much of it Kani and Verus check.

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

- It is about real numbers. Rounding, overflow, NaN and infinities are not in it: Kani covers them on the functions
  `kani/proofs-*.tsv` names, the oracle on its cases only.
- An index outside an array gives a default value instead of a panic, and an integer has no bound. `sites.tsv` counts, function by
  function, the indices and the operations that Clippy cannot settle; `GAPS.md` says what settles each: Kani or Verus on the function, a
  test of the length or a search just before (`extract/src/bin/guards`), or the columns of the SQL query (`columns.tsv`).
- A loop has fuel, and so has a recursion. When it runs out the model stops, the program does not. Kani and Verus prove that a loop
  ends; `loops.tsv` says what ends each of the others. Its lines come from reading the Rust: they are not proofs.
- `&mut` arguments are lost when a function fails. `lost.py` finds every caller that goes on after such a failure, and `lost.tsv`
  says of each one what the Rust does there; a new one stops the check.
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

## What a harness is worth

- Kani runs the compiled Rust on symbolic bits. What it says holds for every input within the `bounds` column of
  `kani/proofs-*.tsv`, and for nothing beyond. Each harness also refuses a panic, an index out of an array, an overflow and a loop
  longer than its bound.
- Kani knows little of `sin`, `cos`, `exp` and the like: a harness that crosses one takes any answer the documentation of the
  function allows.
- Verus proves a copy of the function, with its loop invariants. `verus/mirror.py` checks that the copy, without its proof lines, is
  the Rust of `src/`. It has no floating point here: the numbers of a table are left abstract. A `usize` has 64 bits.
- `guards` is a small reader of the Rust, not a prover: it knows a length from a test, a type, a search or what an iterator counts,
  forgets it at the first thing that could change it, and its tests hold the cases it must refuse.
- `columns.py` asks SQLite how many columns a query gives; the queries built in pieces are read by hand, and `columns.tsv` names them.

## Running

```bash
formal/check.sh          # everything; needs elan, java, tla2tools, python3, Kani and Verus
formal/check.sh --write  # writes the model again after a change of the Rust
formal/check.sh --stale  # one minute, no prover: is what the proofs are about still the Rust of today?
formal/check.sh --proofs # the same, then the theorems and their axioms
formal/check.sh --oracle # once they are built: does the model compute what the Rust computes?
formal/kani.sh [HARNESS]  # the harnesses alone, or one
formal/verus.sh [FILE]    # the Verus proofs alone, or one file
```

The first run downloads Mathlib. The model and the proofs take about an hour on the four cores of a GitHub runner, and 5 GB of
memory for the largest file; after that, only what a change touches. `oracle/run.py` cuts the cases of the oracle into parts, one
process per core, and runs again only the parts that still wait for an answer of the database.

`check.sh` does not build `ProjProofs/` file by file. `bundle.py` joins its files, unchanged, into the modules of
`lean/ProjBundle/` (not in git): loading Mathlib once for each of the 1,100 files takes longer than checking them. The
theorems, their names and their axioms are the same. `lake build ProjProofs` still checks the files one by one, and
`formal/bundle.py --where FILE:LINE` says which file a line of a bundle comes from.

After a change of the Rust: `--write`, then repair the proofs that no longer hold. A proof that breaks is the
point: the statement was true of the old code.
