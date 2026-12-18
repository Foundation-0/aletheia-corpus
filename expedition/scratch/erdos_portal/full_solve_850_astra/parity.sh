#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
mkdir -p validation
runpart(){
    local name=$1 part=$2 first=$3 last=$4
    local tag out
    local -a mode
    for tag in base opt warnings; do
        mode=()
        case "$tag" in
            opt) mode=(-O) ;;
            warnings) mode=(-W error) ;;
        esac
        out="validation/$name$part.$tag"
        timeout -k 5 600 python -I -B "${mode[@]}" "checks/$name.py" "proof$part.txt" "$first" "$last" >"$out" 2>"$out.err"
    done
    for tag in opt warnings; do cmp "validation/$name$part.base" "validation/$name$part.$tag"; done
    cat "validation/$name$part.base"
}
if [[ $# -gt 0 ]]; then runpart "$@"; exit; fi
for name in a b; do
    runpart "$name" 1 1 500000
    runpart "$name" 2 500001 1000000
done
timeout -k 5 30 python -I -B audit.py > validation/parity.txt
cat validation/parity.txt
