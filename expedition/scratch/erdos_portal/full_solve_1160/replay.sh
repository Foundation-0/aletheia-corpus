#!/usr/bin/env bash
set -euo pipefail
# The read-only, networkless PID namespace dies with its parent. No daemons.
root=$(cd -- "$(dirname -- "$0")" && pwd)
exec timeout -k 5 180 bwrap --unshare-all --die-with-parent --new-session \
  --ro-bind /usr /usr --symlink usr/lib /lib --symlink usr/lib /lib64 \
  --dev /dev --proc /proc --tmpfs /tmp --ro-bind "$root" /work --chdir /work \
  /usr/bin/bash -eu -o pipefail -c '
    for mode in base optimized warnings; do
      case $mode in
        base) flags=() ;;
        optimized) flags=(-O) ;;
        warnings) flags=(-W error) ;;
      esac
      for engine in a b; do
        timeout -k 5 30 python3 -I -B "${flags[@]}" "oracle_${engine}.py" > /tmp/current
        cmp /tmp/current certificate.json
        timeout -k 5 30 python3 -I -B "${flags[@]}" "odd_${engine}.py" > /tmp/bands
        cmp /tmp/bands odd-bands.json
      done
      printf "%s both match " "$mode"; sha256sum certificate.json odd-bands.json
    done
    timeout -k 5 60 python3 -I -B -W error controls.py
    echo R4_PARITY=3/3
  '
