#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p run
timeout -k 5 20 python3 -I -B cases.py >run/input.json
for mode in base opt warnings; do
    case "$mode" in
      base) flags=(-I -B) ;;
      opt) flags=(-I -O -B) ;;
      warnings) flags=(-I -B -W error) ;;
    esac
    echo "Mode ${flags[*]}"
    for side in a b; do
        timeout -k 5 30 python3 "${flags[@]}" "oracle_$side.py" --selftest
        timeout -k 5 90 python3 "${flags[@]}" "oracle_$side.py" <run/input.json >"run/$side.json"
    done
    timeout -k 5 30 python3 "${flags[@]}" audit.py
    cmp run/a.json run/b.json
    if [[ "$mode" == base ]]; then cp run/a.json run/reference.json; fi
    cmp run/reference.json run/b.json
    sha256sum run/{a,b}.json
done
if find . \( -name '*.pyc' -o -name '__pycache__' \) -print -quit | grep -q .; then exit 1; fi
echo "R4_PARITY=3/3 PYCACHE=0"
