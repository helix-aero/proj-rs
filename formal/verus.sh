#!/usr/bin/env bash
# Checks the Verus proofs of formal/verus/ and that the code they hold is the one of src/.
#   VERUS=<verus executable> verus.sh [FILE...]
set -euo pipefail

version=0.2026.12.27.fb52791
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root"
verus=${VERUS:-$HOME/.verus/$version/verus}
[ -x "$verus" ] || {
  echo "needs Verus $version (github.com/verus-lang/verus/releases) in $verus, or VERUS=<path>" >&2
  exit 3
}
python3 formal/verus/mirror.py
files=("$@")
[ ${#files[@]} -eq 0 ] && files=(formal/verus/*.rs)
status=0
for file in "${files[@]}"; do
  out=$("$verus" "$file" 2>&1) || true
  echo "$file: $(grep 'verification results' <<<"$out" || echo 'does not compile')"
  grep -qE 'results:: [0-9]+ verified, 0 errors' <<<"$out" || { tail -40 <<<"$out"; status=1; }
done
exit $status
