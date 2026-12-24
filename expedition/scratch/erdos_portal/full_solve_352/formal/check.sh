#!/usr/bin/env bash
# Full source build and both replays. From any working directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../humanfia/erdos/erdos_352-lean4.35.0-rc3"
sha256sum --check --quiet ../../../logs/upstream.sha256
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-6}"
lake exe cache get
lake build
"$here/replay.sh"
"$here/nanoda.sh"
grep -Fx 'Checked 61371 declarations with no errors' "$here/nanoda.log"
