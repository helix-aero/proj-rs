#!/usr/bin/env bash
# Checks the Kani harnesses of formal/kani/ on the code of src/.
#   kani.sh [HARNESS...]   without a name: every harness of formal/kani/proofs-*.tsv
# The harnesses of formal/kani/bin_*.rs are about the programs, the others about the library.
# A harness whose name ends in `_every_f64` also takes infinities: it runs without the check that no operation on numbers
# makes a NaN, and without looking for a point that reaches each assertion. Every panic of Rust stays checked, integer
# overflow included.
# A harness whose name ends in `_by_contract_every_f64` takes the loop of the function by its `kani::loop_invariant`: any
# state that the invariant allows, then one round.
set -euo pipefail

version=0.69.0
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root"
[[ "$(cargo-kani --version 2>/dev/null)" == *"$version"* ]] || {
  echo "needs: cargo install --locked kani-verifier --version $version && cargo kani setup" >&2
  exit 3
}
names=("$@")
if [[ ${#names[@]} == 0 ]]; then
  mapfile -t names < <(tail -qn +2 formal/kani/proofs-*.tsv | cut -f3 | sort -u)
fi
library=()
every_f64=()
by_contract=()
programs=()
programs_every_f64=()
for name in "${names[@]}"; do
  if grep -qE "fn .*${name##*::}\b" formal/kani/bin_*.rs; then
    if [[ "$name" == *_every_f64 ]]; then
      programs_every_f64+=(--harness "$name")
    else
      programs+=(--harness "$name")
    fi
  elif [[ "$name" == *_by_contract_every_f64 ]]; then
    by_contract+=(--harness "$name")
  elif [[ "$name" == *_every_f64 ]]; then
    every_f64+=(--harness "$name")
  else
    library+=(--harness "$name")
  fi
done
status=0
prove() {
  # pulp, never reached by a harness, holds assembly that Kani does not read. The stubs stand for functions of the C library.
  cargo kani "$@" -Z unstable-options -Z stubbing --ignore-global-asm --target-dir "${KANI_TARGET:-target/kani}" \
    --output-format terse -j "${KANI_JOBS:-4}" || status=$?
}
[[ ${#library[@]} == 0 ]] || prove --lib "${library[@]}"
[[ ${#every_f64[@]} == 0 ]] || prove --lib --no-overflow-checks --no-assertion-reach-checks "${every_f64[@]}"
[[ ${#by_contract[@]} == 0 ]] || prove --lib --no-overflow-checks --no-assertion-reach-checks -Z loop-contracts "${by_contract[@]}"
[[ ${#programs[@]} == 0 ]] || prove --bin proj-rs "${programs[@]}"
[[ ${#programs_every_f64[@]} == 0 ]] || prove --bin proj-rs --no-overflow-checks --no-assertion-reach-checks "${programs_every_f64[@]}"
exit "$status"
