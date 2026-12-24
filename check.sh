#!/usr/bin/env bash
# Build and check of this project.
#   ./check.sh                      fetch, then build
#   ./check.sh fetch                the packages, the sources behind the folder `ig` of the library, Mathlib's compiled files
#   ./check.sh build [MODULE ...]   all files of MoT and MoTWeld, or the modules named (e.g. MoT.Item11)
#   ./check.sh axioms MODULE NAME ...   on which axioms the declarations rest, after a build
#   ./check.sh open                 the `sorry`s of MoT and MoTWeld against the list OPEN.md (no build needed)
# Both source repositories are private: git needs access to them. LEAN_RESEARCH can name another address or a local clone.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"

url=${LEAN_RESEARCH:-https://github.com/leobon12/lean-research.git}
rev=0ffd58f86b0b856a455afb227d0d551721456bed
src=.lake/work/lean-research-main # the link `ig` in .lake/packages/ig_blueprint points here
dirs=(
  lqg_dimension_limit/LQGDimension
  quantum_zipper/QuantumZipper
  lqg_metric/LQGMetric
  interacting_sle/InteractingSLE
  interacting_sle/vendor/brownian-motion
  interacting_sle/vendor/formal-mathfin
  supercritical_conformal_covariance/SupercriticalConformalCovariance
  small_gamma_geodesics/SmallGammaGeodesics
  gaussian_lqg_distance/GaussianLQG
)

sources() { # only the folders in `dirs`, at the commit `rev`
  if [ "$(git -C "$src" rev-parse --verify -q HEAD 2>/dev/null)" = "$rev" ] && [ -z "$(git -C "$src" status --porcelain)" ] &&
     [ -d "$src/formalizations/${dirs[-1]}" ] && [ -d "$src/.git" ]; then return; fi
  mkdir -p "$src"
  git -C "$src" init -q
  git -C "$src" sparse-checkout set "${dirs[@]/#/formalizations/}"
  git -C "$src" fetch -q --depth 1 --filter=blob:none "$url" "$rev"
  git -C "$src" -c advice.detachedHead=false checkout -q "$rev"
}

fetch() {
  sources
  [ -f lake-manifest.json ] || lake update
  lake exe cache get
}

case "${1:-all}" in
  all) fetch; lake build ;;
  fetch) fetch ;;
  build) shift; lake build "$@" ;;
  sources) sources ;;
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
