#!/usr/bin/env bash
# Packs the compiled files which are newer than the file MARKER, for the next part of the hosted build.
#   scripts/ci/pack.sh MARKER ARCHIVE.tar.zst
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
[ $# = 2 ] || { echo "usage: scripts/ci/pack.sh MARKER ARCHIVE" >&2; exit 2; }
dirs=()
for d in .lake/build .lake/packages/ig_blueprint/.lake/build .lake/packages/lean-formalizations/.lake/build; do
  if [ -d "$d" ]; then dirs+=("$d"); fi
done
[ "${#dirs[@]}" -gt 0 ] || { echo 'nothing is compiled' >&2; exit 1; }
find "${dirs[@]}" -type f -newer "$1" ! -name '*.setup.json' -print0 | tar -I 'zstd -3 -T0' --null -T - -cf "$2"
ls -lh "$2"
