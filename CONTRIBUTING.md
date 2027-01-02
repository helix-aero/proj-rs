# Contributing to PROJ-RS

PROJ-RS is open: issues and pull requests are welcome. Merging into the main
branch stays with the maintainer.

## Who merges

**Maxime Randazzo ([@RandazzoMaxime](https://github.com/RandazzoMaxime)) is the
only one who merges.** An approved review, a green CI or an agreement in the
issue does not merge a PR on its own. There is no automatic merge.

Nobody pushes directly to `main`. Even a one-line fix goes through a branch and
a pull request.

Two GitHub rulesets, `protect-main` and `protect-dev`, enforce these rules:

- no direct push: every change goes through a pull request;
- no force-push and no deletion of the branch;
- linear history, squash or rebase merge;
- no third-party approval required, the maintainer merges alone.

`CODEOWNERS` names `@RandazzoMaxime` on the whole repository. GitHub uses it
for review; it gives nobody else the right to merge.

## Proposing a lot

A lot is a pull request that carries one topic. The open topics are in
[ROADMAP.md](ROADMAP.md). Opening an issue "I take lot N" before coding avoids
two ports of the same module.

The branch starts from `main`. Its name says the lot: `lot-8-cart`.

## PROJ is a reference, not a model

PROJ-RS started as a port of PROJ 9.9.1. It now goes its own way:

- **The right answer comes before PROJ's.** A bug that PROJ has too is fixed here.
- **Where PROJ is right, we give its result.** A difference needs an independent proof: a published formula
  (EPSG guidance note 7-2, Snyder), a high-precision computation, a round trip, a Lean theorem. Without one, a
  difference is a bug of ours.
- **A corrected defect** has a test in `tests/proj_defects_fixed.rs` and a line in
  [docs/PROJ-9.9.1-DEFECTS.md](docs/PROJ-9.9.1-DEFECTS.md).
- **A case taken from PROJ whose value is wrong** keeps PROJ's value in its file and is named with its reason
  (`CORRECTED` in `tests/gie_run.rs`, `tests/parity/known.tsv`). It is never deleted, and its tolerance never
  widened.
- **From time to time we read what PROJ adds and fixes**, and take what concerns us
  ([docs/PROJ-UPSTREAM.md](docs/PROJ-UPSTREAM.md)).
- PROJ-RS may add what PROJ does not have.

## What a port PR contains

Porting something from PROJ is one kind of lot among others. It follows the
[rust-port](https://github.com/morganlinton/BeautifulRust/tree/main/skills/rust-port)
skill:

1. Read the PROJ source and list the observable behavior, failures and edge
   cases included.
2. Write the tests that characterize that behavior first. Expected values come
   from PROJ 9.9.1 (its sources, its tests, its CLI yaml files) or from an
   independent computation, never from the code under test.
3. Design the Rust API (`Result`, `Option`, enums). Do not transliterate error
   codes, `NULL`s or boolean parameters.
4. Keep the algorithm when it is right. A change of algorithm, or a corrected
   defect of PROJ, is justified in the PR.
5. Attach a `docs/PORTING-<module>.md`: map of functions and tests, deliberate
   deviations, quirks kept, commands run.
6. Add the lot's cases to `src/bin/bench.rs` and a line to
   `bench/history.jsonl` with `bench/record.sh`. Never rename an existing case:
   the history is indexed by name.
7. If the lot removes lines from `docs/UNPORTED-UNIT.md` or
   `docs/UNPORTED-CLI.md`, run `UPDATE_DOCS=1 cargo test --test docs_in_sync`.
   The counts in `README.md` and `ROADMAP.md` and the `docs/UNIT-TRIAGE.md`
   triage are computed from them, and the test fails if they drift.

The pull request template (`.github/pull_request_template.md`) asks for the
sections above (behavior against PROJ, cases closed and reopened, deviations,
commands run). Conduct is covered by [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md);
vulnerabilities go through [SECURITY.md](SECURITY.md), never a public issue.

## Working a lot without regressions

Several attempts failed for the same reasons. These rules come from them.

- **Measure before and after.** Run `cargo test --test cli_yaml` before any
  change. It runs our binaries against the outputs PROJ 9.9.0 wrote in
  `tests/cli_yaml/*.yaml`, offline, with no PROJ install. It rewrites
  `docs/UNPORTED-CLI.md` and fails when a case that used to pass breaks. It
  compares with the ledger file on disk, so restore it (`git checkout
  docs/UNPORTED-CLI.md`) before measuring after an experiment.
- **Compare with the real PROJ.** `tools/build-reference.sh` builds `cs2cs` and
  `projinfo` 9.9.1 from the tagged sources in about two minutes. Check the
  pair you change and a few neighbours against it, not only the yaml cases;
  when an existing test disagrees with it, or when PROJ itself is wrong, say so
  in the PR instead of changing the test silently.
- **Zero reopened case.** A lot may close cases; it never reopens one, not even
  for a larger gain elsewhere.
- **One criterion at a time.** Change one thing (a ranking criterion, a lookup,
  a branch of the factory), then measure. Changing several at once hides which
  one broke what.
- **Port the C++ function whole, then correct it.** Keep PROJ's branches, order and recursion.
  A simplified "one-level" version of a recursive function has regressed other
  cases each time it was tried. If a needed piece is missing, stop at a clean
  boundary and say so.
- **Two attempts, then a status sheet.** After two attempts that still regress,
  revert the code and commit only `docs/PORTING-<lot>.md` as a status sheet:
  what PROJ does, what the port does, the cause, the next step. That sheet is
  useful work: the next attempt starts from it.
- **Count failures exactly.** Read the totals of `cargo test --all-features`
  (passed, failed, ignored); do not trust a truncated or filtered output.
- **Compare thousands of conversions.** `cargo test --test parity` checks
  about 4000 conversions against PROJ 9.9.0 from a frozen corpus; see
  [docs/PARITY.md](docs/PARITY.md).

## Technical bar

```bash
cargo fmt --check
cargo clippy --all-targets --all-features -- -D warnings
cargo test --all-features
```

**No `unsafe`, except in `capi/`** (the C API cannot be written without it, and each block there
keeps its `// SAFETY:` comment). Elsewhere the repository has none and a new one is never
accepted: no `unsafe` block, function, impl or extern, no `#[allow(unsafe_code)]`, in code, tests,
benchmarks or tools. Removing one must lose nothing (feature, measured speed, memory). The
`unsafe` that predates the rule is listed per file in `tools/unsafe-debt.txt` and only goes down:
`cargo test --test no_unsafe` fails when a file gains one or is missing from the list, and
`UPDATE_UNSAFE_DEBT=1 cargo test --test no_unsafe` lowers the list when a PR removes some.
No boolean parameter in a public signature. No `unwrap()` outside tests. The
lints are BeautifulRust's (`clippy.toml` and `[lints]` in `Cargo.toml`).

**Code that changes takes its proof with it.** All of `src/` has proofs in `formal/`. A pull request that
changes the Rust updates them too, and the CI refuses it otherwise. `formal/check.sh --stale` says in a
minute what is out of date, and [formal/README.md](formal/README.md) what to do about it. If you cannot
repair a proof, open the pull request anyway and say so: the maintainer can help.

## Review

The maintainer looks, in this order, at: whether the result is right, the proof
of every difference with PROJ, the API, then the style. A PR that mixes two lots or widens its scope without saying so goes
back to its author.

## Releases

The maintainer pushes a tag `v<version>` (the version of the three manifests). The workflow
`.github/workflows/release.yml` builds the archives of the four platforms (the command-line tools,
and the C library), unpacks and tests them, writes `SHA256SUMS`, and creates the GitHub release with
the notes of `docs/release-notes/v<version>.md`. A pull request that touches the packaging
(`tools/dist-cli.*`, `tools/release*`, `capi/tests/dist.*`, the workflow) runs the same build and
tests and publishes nothing: the archives are artifacts of the run. Publishing the crates to
crates.io is a separate step: [docs/PUBLISHING.md](docs/PUBLISHING.md).

## License of your contribution

The repository is released under the AGPL-3.0-only, and the maintainer also offers it under a
commercial license ([COMMERCIAL-LICENSE.md](COMMERCIAL-LICENSE.md)). Every contributor signs the
[Contributor License Agreement](CLA.md) once, before their first pull request is merged: it grants
the maintainer the right to license the contribution under both, and you keep its copyright.

To sign, post this comment on your pull request, exactly:

```
I have read the CLA Document and I hereby sign the CLA
```

The `CLA` check stays red until every author of the pull request's commits has signed, and a pull
request with a red `CLA` check is not merged. Comment `recheck` to run it again. Signatures are
kept in `signatures/cla.json` on the `cla-signatures` branch.
