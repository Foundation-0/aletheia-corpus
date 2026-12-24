#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
exec timeout -k 5 1150 bwrap --unshare-all --die-with-parent --new-session \
  --ro-bind /usr /usr --symlink usr/lib /lib --symlink usr/lib /lib64 --dev /dev --proc /proc \
  --tmpfs /tmp --ro-bind "$PWD" /work --chdir /work /usr/bin/bash -euc '
    run() {
      mode=$1
      flags=()
      case "$mode" in
        opt) flags=(-O);;
        warn) flags=(-W error);;
      esac
      for task in early small growth wide; do
        for engine in a b; do
          target="/tmp/$mode.$task.$engine"
          timeout -k 5 360 python3 -I -B "${flags[@]}" "${task}_$engine.py" >"$target"
          cmp "$target" "$task.txt"
          echo "PASS $mode $task $engine"
        done
      done
    }
    run base & p=$!
    run opt & q=$!
    run warn & r=$!
    wait "$p"
    wait "$q"
    wait "$r"
    sha256sum early.txt small.txt wide.txt growth.txt
    echo "R4_PARITY=3/3"
  '
