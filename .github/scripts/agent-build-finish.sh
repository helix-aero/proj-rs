#!/usr/bin/env bash
# After the build agent: every pushed claude/issue-<n>-* branch ahead of main gets its PR, opened here if the agent
# stopped before `gh pr create`. Prints number=<new PR> to $GITHUB_OUTPUT; no PR and no stated reason -> agent:bloque.
set -euo pipefail
: "${ISSUE:?}" "${GITHUB_REPOSITORY:?}" "${GITHUB_OUTPUT:?}"
run_url="$GITHUB_SERVER_URL/$GITHUB_REPOSITORY/actions/runs/$GITHUB_RUN_ID"
before="${RUNNER_TEMP:-/tmp}/prs-before"
touch "$before"
prefix="claude/issue-$ISSUE-"
cd "$GITHUB_WORKSPACE"
git fetch -q origin main "+refs/heads/$prefix*:refs/remotes/origin/$prefix*" || true
diagnostics() {
  [ -s "${EXECUTION_FILE:-}" ] || return 0
  jq -r '[.[] | select(.type == "result")] | last // empty |
    ( (.permission_denials // []) as $d |
      if ($d | length) > 0 then
        "\n**Commandes refusées** (" + ($d | length | tostring) + ") :\n" +
        ($d[:15] | map("- `" + .tool_name + "` : `" +
          ((.tool_input.command // .tool_input.file_path // (.tool_input | tostring)) | tostring | gsub("\n"; " ") | .[0:160]) + "`") | join("\n"))
      else "" end ),
    ( (.result // "") | if length > 0 then "\n**Message final de la session :**\n\n> " + (.[0:1500] | gsub("\n"; "\n> ")) else "" end )
  ' "$EXECUTION_FILE" 2>/dev/null || true
}
errors=""
heads=$(gh pr list -R "$GITHUB_REPOSITORY" --state all --limit 300 --json headRefOid --jq '.[].headRefOid')
for ref in $(git for-each-ref --format='%(refname:strip=2)' "refs/remotes/origin/$prefix*"); do
  branch=${ref#origin/}
  [ "$(git rev-list --count "origin/main..$ref")" -gt 0 ] || continue
  if grep -qx "$(git rev-parse "$ref")" <<< "$heads"; then continue; fi
  known=$(gh pr list -R "$GITHUB_REPOSITORY" --state all --head "$branch" --json number --jq 'length')
  [ "$known" -eq 0 ] || continue
  body=$(printf "Partie de #%s.\n\nPR ouverte par le flux : l'agent a poussé \`%s\` puis s'est arrêté sans ouvrir de PR (run %s). La preuve automatique et la CI suivent ; la relecture dira ce qui manque.\n" "$ISSUE" "$branch" "$run_url")
  if ! out=$(gh pr create -R "$GITHUB_REPOSITORY" --base main --head "$branch" \
      --title "#$ISSUE ${branch#"$prefix"}" --body "$body" 2>&1); then
    errors="$errors- \`$branch\` : $out"$'\n'
  fi
done
number=$(gh pr list -R "$GITHUB_REPOSITORY" --state open --limit 300 --json number,headRefName \
  --jq ".[] | select(.headRefName | startswith(\"$prefix\")) | .number" | sort -n | while read -r n; do
    grep -qx "$n" "$before" || echo "$n"
  done | tail -n 1)
echo "number=$number" >> "$GITHUB_OUTPUT"
[ -z "$number" ] || exit 0
if [ -n "$errors" ]; then
  gh issue comment "$ISSUE" -R "$GITHUB_REPOSITORY" --body "$(printf "Le flux n'a pas pu ouvrir la PR de la branche poussée par l'agent (run %s) :\n\n%s" "$run_url" "$errors")$(diagnostics)"
  gh issue edit "$ISSUE" -R "$GITHUB_REPOSITORY" --add-label agent:bloque
elif [ "${AGENT_OUTCOME:-}" = failure ]; then
  gh issue comment "$ISSUE" -R "$GITHUB_REPOSITORY" --body "L'action de l'agent d'implémentation a échoué avant ou pendant le travail (run $run_url : l'erreur est dans le journal de l'étape de l'agent). À reprendre par le mainteneur.$(diagnostics)"
  gh issue edit "$ISSUE" -R "$GITHUB_REPOSITORY" --add-label agent:bloque
elif ! gh issue view "$ISSUE" -R "$GITHUB_REPOSITORY" --json labels --jq '.labels[].name' | grep -qx agent:bloque; then
  gh issue comment "$ISSUE" -R "$GITHUB_REPOSITORY" --body "L'agent d'implémentation s'est arrêté sans nouvelle PR ni raison écrite (run $run_url). À reprendre par le mainteneur.$(diagnostics)"
  gh issue edit "$ISSUE" -R "$GITHUB_REPOSITORY" --add-label agent:bloque
fi
