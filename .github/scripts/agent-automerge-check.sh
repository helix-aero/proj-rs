#!/usr/bin/env bash
# Low-risk gate for merging an agent PR without the maintainer, docs/AGENTS.md. Usage: <base> <head> <report.md>.
# Exit 0 when every rule holds; the report lists each rule and its result. The agent never runs this.
set -euo pipefail
base=$1 head=$2 report=$3
max_lines=${AGENTS_AUTOMERGE_MAX_LINES:-400}
fail=0
out() { printf '%s\n' "$1" >> "$report"; }
: > "$report"
out "## Fusion automatique : contrôle du risque"
out ""

touchy=$(git diff --name-only "$base...$head" | grep -E \
  '^(\.github/|capi/|CLAUDE\.md$|CONTRIBUTING\.md$|deny\.toml$|clippy\.toml$|rust-toolchain|tools/unsafe-debt\.txt$)|(^|/)(Cargo\.toml|Cargo\.lock|build\.rs)$' \
  || true)
if [ -n "$touchy" ]; then
  fail=1
  out "- Fichiers sensibles touchés : non."
  while IFS= read -r f; do out "  - \`$f\`"; done <<< "$touchy"
else
  out "- Fichiers sensibles touchés (\`.github/\`, \`capi/\`, manifestes, \`build.rs\`, règles du dépôt) : aucun."
fi

lines=$(git diff --numstat "$base...$head" -- . ':(exclude)docs/progress.svg' \
  | awk '$1 != "-" { n += $1 + $2 } END { print n + 0 }')
if [ "$lines" -gt "$max_lines" ]; then
  fail=1
  out "- Taille : $lines lignes changées, plafond $max_lines : non."
else
  out "- Taille : $lines lignes changées, plafond $max_lines."
fi

removed=$(git diff "$base...$head" -- '*.rs' | grep -cE '^-[[:space:]]*#\[(test|ignore)' || true)
if [ "$removed" -gt 0 ]; then
  fail=1
  out "- Tests retirés ou ignorés : $removed : non."
else
  out "- Tests retirés : aucun."
fi

reverts=$(git log "$base" --since="30 days ago" --format=%s | grep -c '^Revert ' || true)
if [ "$reverts" -ge 2 ]; then
  fail=1
  out "- Reverts sur \`main\` en 30 jours : $reverts, la fusion automatique se coupe à 2 : non."
else
  out "- Reverts sur \`main\` en 30 jours : $reverts (coupure à 2)."
fi

out ""
if [ "$fail" -eq 0 ]; then out "**Risque faible.**"; else out "**Risque non faible : la fusion revient au mainteneur.**"; fi
exit "$fail"
