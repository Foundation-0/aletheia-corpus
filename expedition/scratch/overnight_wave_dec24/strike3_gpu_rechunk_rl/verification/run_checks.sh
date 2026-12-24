#!/usr/bin/env bash
set -eu
p=$HOME/.venvs/aletheia-gpu/bin/python3
for mode in standard optimised warnings; do
    flags=(-I -B)
    case "$mode" in
        optimised) flags+=(-O);;
        warnings) flags+=(-W error);;
    esac
    for test in verification/checks/check_*.py; do
        "$p" "${flags[@]}" "$test"
    done > "receipts/audit_$mode.log"
    cmp receipts/audit_standard.log "receipts/audit_$mode.log"
done
sha256sum receipts/audit_*.log
