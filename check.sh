#!/usr/bin/env bash
# Build and check of this project.
#   ./check.sh                      fetch, then build
#   ./check.sh fetch                the packages, and Mathlib's compiled files
#   ./check.sh build [MODULE ...]   all files of MoT and MoTWeld, or the modules named (e.g. MoT.Item11)
#   ./check.sh axioms MODULE NAME ...   on which axioms the declarations rest, after a build
#   ./check.sh open                 the `sorry`s of MoT and MoTWeld against the list OPEN.md (no build needed)
# All sources are public. `lake build` works too, after `./check.sh fetch`.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"

case "${1:-all}" in
  all) lake exe cache get; lake build ;;
  fetch) lake exe cache get ;;
  build) shift; lake build "$@" ;;
  axioms)
    [ $# -ge 3 ] || { echo "usage: ./check.sh axioms MODULE NAME ..." >&2; exit 2; }
    m=$2; shift 2
    { echo "import $m"; printf '#print axioms %s\n' "$@"; } | lake env lean --stdin ;;
  open)
    a=$({ grep -oP '^\| \d+ \|[^|]*\| `\K[^`]+(?=` \| `)' OPEN.md || true; } | wc -l)
    b=$({ grep -rwoh --include='*.lean' sorry MoT MoTWeld || true; } | wc -l)
    echo "OPEN.md: $a open statements; sorry in MoT and MoTWeld: $b"
    [ "$a" = "$b" ] ;;
  *) echo "unknown: $1 (see the head of this file)" >&2; exit 2 ;;
esac
