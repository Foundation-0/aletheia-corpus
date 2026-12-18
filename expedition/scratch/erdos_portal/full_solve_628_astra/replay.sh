#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
out=$(mktemp -d ./run.XXXXXXXX)
trap 'rm -rf -- "$out"' EXIT
timeout -k 5 60 python3 -I -B catalog.py
timeout -k 5 15 python3 -I -B controls.py "$out"
for mode in regular optimized checked; do
    case "$mode" in
        regular) af=(-O1); bf=(-C opt-level=1) ;;
        optimized) af=(-O3 -DNDEBUG); bf=(-C opt-level=3 -C debug-assertions=no) ;;
        checked) af=(-O2 -D_GLIBCXX_ASSERTIONS -fsanitize=undefined -fno-sanitize-recover=all)
                 bf=(-C opt-level=2 -C overflow-checks=yes -C debug-assertions=yes) ;;
    esac
    timeout -k 5 60 g++ -std=c++20 -Wall -Wextra -Werror "${af[@]}" oracle_a.cpp -o "$out/A"
    timeout -k 5 60 rustc --edition 2021 -D warnings "${bf[@]}" oracle_b.rs -o "$out/B"
    for reader in A B; do
        timeout -k 5 30 "$out/$reader" test < "$out/cases" > "$out/verdict"
        cmp "$out/expect" "$out/verdict"
        timeout -k 5 150 "$out/$reader" > "$out/$mode.$reader"
    done
    cmp "$out/$mode.A" "$out/$mode.B"
    cmp "$out/regular.A" "$out/$mode.A"
    echo "$mode controls PASS, counts match"
    cat "$out/$mode.A"
done
timeout -k 5 1200 bash critical/replay.sh
timeout -k 5 15 python3 -I -B audit.py
echo 'PASS 3/3'
