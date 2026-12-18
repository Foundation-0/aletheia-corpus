#!/bin/sh
set -eu
cd "$(dirname "$0")"
for unit in scan join bound
do
    case "$unit" in
        bound) source=bound.cc ;;
        *) source="$unit.cpp" ;;
    esac
    g++ -std=c++20 -O3 "$source" -o "$unit"
done
run_checks() {
    ./scan ../teorth_c49a/gupta.txt "$@" >hits
    ./join "$@" <hits >totals
    ./bound <totals >unresolved
    test ! -s unresolved
    python3 -I -B remaining.py hits "$@" >remainder
    ./bound <remainder >unresolved
    test ! -s unresolved
}
run_checks
run_checks big.txt
