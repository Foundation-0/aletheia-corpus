#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c verification/{prereg,parity,extension}.sha256
scratch=$(mktemp -d .replay.XXXXXXXX)
trap 'rm -rf -- "$scratch"' EXIT
for probe in verify independent verify_parity extensions; do
    case "$probe" in
        verify) receipt=verification/probe.json ;;
        independent) receipt=verification/independent.json ;;
        verify_parity) receipt=verification/parity.json ;;
        extensions) receipt=verification/extensions.json ;;
    esac
    python3 -I -B "$probe.py" > "$scratch/base"
    python3 -I -O -B "$probe.py" > "$scratch/opt"
    python3 -I -B -W error "$probe.py" > "$scratch/warn"
    cmp "$scratch/base" "$scratch/opt"
    cmp "$scratch/base" "$scratch/warn"
    cmp "$scratch/base" "$receipt"
    sha256sum "$receipt"
done
