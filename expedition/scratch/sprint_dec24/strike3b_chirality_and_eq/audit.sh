#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -I -B verify_chirality_obstruction.py > proof.json
for flags in '-I -O -B' '-I -B -W error' '-I -OO -B' '-B' '-B -O'; do
    python3 $flags verify_chirality_obstruction.py | cmp - proof.json
done
sha256sum proof.json
