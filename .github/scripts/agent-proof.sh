#!/usr/bin/env bash
# Proof gate of an agent PR (docs/AGENTS.md): new tests exist, fail before the code, pass after.
# Usage: agent-proof.sh <base-ref> <report.md>. Exit 0 when the proof holds, 1 when it does not.
set -uo pipefail

base=$(git merge-base "$1" HEAD)
report=$2
head=$(git rev-parse HEAD)
fail=0
out() { printf '%s\n' "$*" >> "$report"; }
is_test_path() { [[ $1 == tests/* || $1 == */tests/* ]]; }

: > "$report"
out "## Preuve automatique"
out ""
out "Base \`${base:0:9}\`, tête \`${head:0:9}\`. Calculé par la CI, pas par l'agent."
out ""

code_changed=0
test_changed=0
while IFS= read -r f; do
  [[ $f == *.rs ]] || continue
  if is_test_path "$f"; then test_changed=1
  elif git diff "$base" HEAD -- "$f" | grep -qE '^\+.*#\[test\]'; then test_changed=1; code_changed=1
  elif [[ $f == src/* || $f == georust/src/* || $f == capi/src/* ]]; then code_changed=1
  fi
done < <(git diff --name-only "$base" HEAD)

if [[ $code_changed == 1 && $test_changed == 0 ]]; then
  out "- **Échec** : le code change et aucun test n'est ajouté ni modifié."
  fail=1
fi

test_commit=""
for c in $(git rev-list --reverse "$base..HEAD"); do
  files=$(git diff-tree --no-commit-id --name-only -r "$c")
  [[ -z $files ]] && continue
  only_tests=1
  while IFS= read -r f; do is_test_path "$f" || only_tests=0; done <<< "$files"
  if [[ $only_tests == 1 ]]; then test_commit=$c; break; fi
done

if [[ $code_changed == 1 && -z $test_commit ]]; then
  out "- **Échec** : aucun commit ne contient les tests seuls, avant le code."
  fail=1
fi

names=()
if [[ -n $test_commit ]]; then
  mapfile -t names < <(git diff "$test_commit^" "$test_commit" | awk '
    /^\+[ \t]*#\[test\]/ { armed = 1; next }
    /^\+[ \t]*#\[/ { next }
    armed && /^\+[ \t]*(pub[ \t]+)?(async[ \t]+)?fn [a-z0-9_]+/ {
      sub(/^\+[ \t]*(pub[ \t]+)?(async[ \t]+)?fn /, ""); sub(/[^a-z0-9_].*/, ""); print
    }
    { armed = 0 }' | sort -u)
fi

run_tests() {
  cargo test --workspace --all-features -- "${names[@]}" 2>&1 | tee "$1" >/dev/null
  return "${PIPESTATUS[0]}"
}

if [[ ${#names[@]} -gt 0 ]]; then
  out "- Commit de tests : \`${test_commit:0:9}\`, tests nouveaux : \`${names[*]}\`."
  git checkout -q "$test_commit"
  if run_tests before.log; then
    out "- **Échec** : les tests nouveaux passent déjà avant le code, ils ne voient pas le changement."
    fail=1
  elif grep -q '^error\(\[E[0-9]*\]\)\?:' before.log; then
    out "- Avant le code : la compilation échoue (l'API testée n'existe pas encore)."
  else
    out "- Avant le code : les tests nouveaux échouent, comme attendu."
    grep -E '^test result:' before.log | sed 's/^/  - `/; s/$/`/' >> "$report"
  fi
  git checkout -q "$head"
  if run_tests after.log; then
    ran=$(grep -E '^test result:' after.log | sed -E 's/.* ([0-9]+) passed.*/\1/' | awk '{ n += $1 } END { print n + 0 }')
    if [[ ${ran:-0} -lt ${#names[@]} ]]; then
      out "- **Échec** : ${ran:-0} test(s) exécuté(s) pour ${#names[@]} nom(s) nouveaux : un vert creux."
      fail=1
    else
      out "- Après le code : les tests nouveaux passent."
    fi
  else
    out "- **Échec** : les tests nouveaux échouent encore sur la tête de la PR."
    fail=1
  fi
  grep -E '^test result:' after.log | grep -v ' 0 passed; 0 failed' | sed 's/^/  - `/; s/$/`/' >> "$report"
elif [[ $code_changed == 0 ]]; then
  out "- Aucun code de production modifié : pas de test exigé."
fi

out ""
if [[ $fail == 0 ]]; then out "**Verdict : preuve tenue.**"; else out "**Verdict : preuve manquante.**"; fi
exit "$fail"
