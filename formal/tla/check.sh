#!/usr/bin/env bash
# Checks the TLA+ models of this directory with TLC.
#   check.sh [Model...]
# For each model: the protocol with every protection (must hold), the code as it is (every Fix_*
# constant FALSE: the properties no .defects line names must hold), then each line of .pannes and
# .defects (one constant FALSE: exactly the named property must be violated).
# Two TLC at a time, one worker each. Needs java and tla2tools 1.7.4 ($TLA_JAR).
set -uo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
jar=${TLA_JAR:-$HOME/.cache/helix-tla/tla2tools-1.7.4.jar}
[ -f "$jar" ] || { echo "no TLC jar at $jar (set TLA_JAR)" >&2; exit 2; }
command -v java >/dev/null || { echo "java not found" >&2; exit 2; }
work=$(mktemp -d "${TMPDIR:-/tmp}/proj-tla.XXXXXX")
trap 'rm -rf "$work"' EXIT
jobs="$work/jobs"
problems=0
problem() { echo "PROBLEM $*"; problems=$((problems + 1)); }

fields() { sed -E 's/[[:space:]]*\|[[:space:]]*/|/g' "$1" 2>/dev/null | grep -vE '^(#|$)'; }
off() { sed -E "s/^(CONSTANT $1 = )TRUE$/\1FALSE/"; }
properties() { sed -nE 's/^(INVARIANT|PROPERTY) ([A-Za-z]+)$/\2/p' "$1"; }

# add KIND MODEL EXPECTED TEXT, with the .cfg on stdin
count=0
add() {
  count=$((count + 1))
  local id dir
  id=$(printf '%03d' "$count")
  dir="$work/$id"
  mkdir "$dir"
  cp "$here/$2.tla" "$dir/"
  cat >"$dir/$2.cfg"
  printf '%s|%s|%s|%s\n' "$1" "$2" "$3" "$4" >"$dir/job"
  echo "$id" >>"$jobs"
}

models=("$@")
[ ${#models[@]} -gt 0 ] || for cfg in "$here"/*.cfg; do models+=("$(basename "$cfg" .cfg)"); done

for m in "${models[@]}"; do
  cfg="$here/$m.cfg"
  [ -f "$cfg" ] && [ -f "$here/$m.tla" ] || { problem "$m: no such model"; continue; }
  add model "$m" holds "" <"$cfg"

  broken=$(fields "$here/$m.defects" | cut -d'|' -f2 | sort -u)
  kept=$(properties "$cfg" | grep -vx TypeOK | grep -vxF "${broken:-none}")
  if [ -n "$broken" ] && [ -n "$kept" ]; then
    off 'Fix_[A-Za-z]+' <"$cfg" |
      grep -vE "^(INVARIANT|PROPERTY) ($(paste -sd'|' <<<"$broken"))$" >"$work/cfg"
    add today "$m" holds "$(paste -sd' ' <<<"$kept")" <"$work/cfg"
  fi

  for kind in pannes defects; do
    while IFS='|' read -r constant property text; do
      grep -qx "CONSTANT $constant = TRUE" "$cfg" || problem "$m.$kind: $constant is not TRUE in the cfg"
      [ "$property" = Deadlock ] || properties "$cfg" | grep -qx "$property" ||
        problem "$m.$kind: $property is not in the cfg"
      off "$constant" <"$cfg" | grep -vE "^(INVARIANT|PROPERTY) " >"$work/cfg"
      grep -E "^(INVARIANT|PROPERTY) $property$" "$cfg" >>"$work/cfg"
      add "${kind%s}" "$m" "$property" "$constant: ${text/|/: }" <"$work/cfg"
    done < <(fields "$here/$m.$kind")
  done

  named=$(cat "$here/$m.pannes" "$here/$m.defects" 2>/dev/null)
  for c in $(sed -nE 's/^CONSTANT ([A-Za-z_]+) = TRUE$/\1/p' "$cfg"); do
    grep -q "^$c |" <<<"$named" || problem "$m: nothing shows what $c protects"
  done
  for p in $(properties "$cfg" | grep -vx TypeOK); do
    grep -q "| $p |" <<<"$named" || problem "$m: nothing breaks $p"
  done
done

run_one() {
  cd "$1" || exit 1
  local model kind quick=
  kind=$(cut -d'|' -f1 job)
  case $kind in panne|defect) quick=-XX:TieredStopAtLevel=1 ;; esac
  model=$(cut -d'|' -f2 job)
  timeout 300 java -Xmx1400m -XX:+UseSerialGC $quick -cp "$2" tlc2.TLC -workers 1 \
    -metadir "$1/states" "$model" >log 2>&1
  rm -rf states
}
export -f run_one
[ -f "$jobs" ] && xargs -P 2 -I{} bash -c 'run_one "$1" "$2"' _ "$work/{}" "$jar" <"$jobs"

for id in $(cat "$jobs" 2>/dev/null); do
  dir="$work/$id"
  IFS='|' read -r kind model expected text <"$dir/job"
  states=$(sed -nE 's/^[0-9]+ states generated, ([0-9]+) distinct.*/\1/p' "$dir/log" | tail -1)
  if grep -q '^Model checking completed. No error has been found' "$dir/log"; then found=holds
  elif grep -q '^Error: Deadlock reached' "$dir/log"; then found=Deadlock
  elif grep -q '^Error: Temporal properties were violated' "$dir/log"; then
    found=$(sed -nE 's/^PROPERTY ([A-Za-z]+)$/\1/p' "$dir/$model.cfg")
  else found=$(sed -nE 's/^Error: Invariant ([A-Za-z]+) is violated.*/\1/p' "$dir/log" | head -1); fi
  case $kind in
    model) label="MODEL   $model: holds, $states distinct states" ;;
    today) label="  code   as it is, holds: $text ($states states)" ;;
    panne) label="  fault  $expected <- $text" ;;
    defect) label="  DEFECT $expected <- $text" ;;
  esac
  if [ "$found" = "$expected" ]; then
    echo "$label"
  else
    problem "$model ($kind${text:+, $text}): expected $expected, TLC says ${found:-an error}"
    grep -E '^(Error|\*\*\*|.*rror:)' "$dir/log" | head -5
  fi
done

if [ "$problems" -gt 0 ]; then echo "$problems problem(s)"; exit 1; fi
echo "$count runs, all as expected"
