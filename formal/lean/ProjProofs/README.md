# Proofs about the translated code

The theorems are about the definitions of `ProjModel/Gen`, which `formal/extract` writes from the Rust,
read over `ℝ` (`Reals.lean`) or, for what has no real number in it, over any `Num α`.

- One file per Rust module: `Projections/<Module>.lean` for `src/projections`, `Core/<Module>.lean` for the rest.
- Every `.lean` file here is imported by `ProjProofs.lean`, through one of the `Lot*.lean`.
- `check.sh` joins files that do not import each other into one module (`formal/bundle.py`). An instance, a `@[simp]`
  lemma or an `attribute` that is not `local` changes `simp` for the files after it: keep them out of a leaf file.
- No `sorry`, no `axiom`, no `native_decide`, no `unsafe`, no hypothesis that no input satisfies.
- `proofs-*.tsv`, tab separated: Rust file, item, theorem (full Lean name), what it says in one line.
- A theorem names the generated definition itself. A formula copied by hand proves nothing about the program.

What to state, best first:

1. round trip: where the forward answers, the inverse gives the point back, under the domain of the code.
   With the decimal literals of the source, the equality may only hold up to a bound: state the bound;
2. domain: which inputs are refused, that nothing else is, that no answer is outside its range;
3. geometry: conformal, equal area, symmetries, the value on the axis or at the standard parallels;
4. loops: an invariant, a bound on the error at exit, that an index is inside its array.
