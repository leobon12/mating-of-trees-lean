#!/usr/bin/env bash
# One part of the hosted build: builds MoT and MoTWeld for at most MINUTES minutes; what is compiled already stays.
#   scripts/ci/build.sh MINUTES LOG
# First the modules of the other two libraries which MoT and MoTWeld import, then MoT and MoTWeld themselves.
# Results, one per line, in the file $GITHUB_OUTPUT (or on the screen):
#   done=true        everything is built          done=false   the time ran out, the next part goes on
#   libraries=new    the other two libraries are complete, and this part compiled more than 500 of their modules
# Exit 1 if a file does not compile.
set -uo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
[ $# = 2 ] || { echo "usage: scripts/ci/build.sh MINUTES LOG" >&2; exit 2; }
end=$((SECONDS + $1 * 60)); log=$2; out=${GITHUB_OUTPUT:-/dev/stdout}
: > "$log"

built() { grep -c ' Built ' "$log"; }
result() { echo "$1" >> "$out"; }

run() { # lake build with the given targets, for the time which is left: 0 built, 1 error, 2 no time left
  local left=$((end - SECONDS)) rc
  [ "$left" -gt 0 ] || return 2
  timeout -k 2m "$left" lake build "$@" >> "$log" 2>&1
  rc=$?
  [ "$rc" = 0 ] && return 0
  [ "$SECONDS" -ge "$end" ] && return 2
  return 1
}

finish() { # what happened, on the screen
  grep -E '^(error|✖)|Build completed|^Some required' "$log" | cut -c1-400 | head -n 100
  tail -n 15 "$log" | cut -c1-300
  echo "$1: $(built) modules built in $((SECONDS / 60)) minutes"
}

stop() { # after run has returned $1, which is not 0
  if [ "$1" = 2 ]; then
    result done=false
    finish 'Out of time, the next part goes on'
    exit 0
  fi
  finish 'Failed'
  exit 1
}

# lake writes a large *.setup.json for each module and does not need it when the module is compiled
( while sleep 60; do find .lake -path '*/build/ir/*' -name '*.setup.json' -mmin +3 -delete 2>/dev/null; done ) &
cleaner=$!
trap 'kill "$cleaner" 2>/dev/null' EXIT

mapfile -t libraries < <(grep -rhoE --include='*.lean' '^(public )?import +[A-Za-z][^ ]* *$' MoT MoTWeld | awk '{print $NF}' |
  grep -vE '^(MoT|MoTWeld|Mathlib|Lean|Std|Init|Batteries|Aesop|Qq|Plausible|ProofWidgets)(\.|$)' | sort -u)
[ "${#libraries[@]}" -gt 0 ] || { echo 'found no import of the other libraries' >&2; exit 1; }
echo "The files import ${#libraries[@]} modules of the other libraries."

run "${libraries[@]}" || stop $?
echo "The other libraries are complete: $(built) modules built in this part."
[ "$(built)" -gt 500 ] && result libraries=new

run || stop $?
result done=true
finish 'Everything is built'
