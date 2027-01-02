#!/usr/bin/env bash
# Checks that the Lean model is the one of the source, that the proofs hold on the usual axioms, that the model
# compiled computes what the Rust computes, then the Kani harnesses, the Verus proofs and the TLA+ models.
#   check.sh [--write | --stale | --lean]
#     --write   writes the model and STATUS.md again first
#     --stale   only that what the proofs are about is the Rust of today: one minute, no prover
#     --lean    stops before Kani, Verus and TLA+
set -euo pipefail

case "${1:-}" in '' | --write | --stale | --lean) ;; *) sed -n 4,7p "$0" >&2; exit 2 ;; esac

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(dirname "$here")
out="$root/target/formal"
mkdir -p "$out"
cd "$root"

mode=--check
[ "${1:-}" = --write ] && mode=
cargo build --release --manifest-path formal/extract/Cargo.toml
# shellcheck disable=SC2086
formal/extract/target/release/proj-formal-extract $mode "$root"
python3 formal/status.py $mode
python3 formal/lost.py --check
python3 formal/sites.py $mode
python3 formal/columns.py $mode
python3 formal/gaps.py $mode
python3 formal/verus/mirror.py
python3 formal/tla/sources.py --check
[ "${1:-}" = --stale ] && exit

echo "== proofs"
if grep -rnwE 'sorry|native_decide|unsafe|^axiom' formal/lean/ProjProofs --include='*.lean'; then
  echo "a proof is not finished" >&2
  exit 1
fi
python3 formal/bundle.py
(cd formal/lean && lake build ProjModel ProjBundle oracle) || {
  echo "formal/bundle.py --where FILE:LINE names the proof file of a line of a bundle" >&2
  exit 1
}
python3 formal/status.py --audit "$out/Audit.lean"
(cd formal/lean && lake env lean "$out/Audit.lean") >"$out/audit.txt"
if grep -oE '\[[^]]*\]' "$out/audit.txt" | tr -d '[]' | tr ',' '\n' | sed 's/^ *//' | sort -u |
  grep -vxE 'propext|Classical.choice|Quot.sound'; then
  echo "a theorem rests on another axiom" >&2
  exit 1
fi

echo "== oracle"
export PROJ_DATA=data:data/tests PROJ_NETWORK=OFF PROJ_SKIP_READ_USER_WRITABLE_DIRECTORY=YES
PROJ_FORMAL_CASES="$out/cases.tsv" PROJ_FORMAL_PROJINFO="$out/projinfo.tsv" \
  cargo test --lib --all-features formal_cases -- --ignored
cat "$out/projinfo.tsv" >>"$out/cases.tsv"
: >"$out/record.txt"
export PROJ_FORMAL_RECORD="$out/record.txt"
same=1
while :; do
  same=0
  formal/lean/.lake/build/bin/oracle "$out/cases.tsv" 60 >"$out/oracle.txt" 2>"$out/oracle.err" || same=1
  answered=$(python3 formal/oracle/answer.py data/proj.db "$out/oracle.err" "$out/record.txt")
  [ "$answered" = 0 ] && break
done
grep '^opaque' "$out/oracle.err" | sort | uniq -c || true
tail -2 "$out/oracle.txt"
[ "${1:-}" = --lean ] && exit $same

echo "== Kani"
formal/kani.sh

echo "== Verus"
formal/verus.sh

echo "== TLA+"
formal/tla/check.sh
exit $same
