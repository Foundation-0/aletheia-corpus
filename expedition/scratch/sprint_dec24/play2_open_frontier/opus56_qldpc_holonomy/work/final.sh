#!/bin/bash
# final.sh DIR LOG : build, audit, fresh kernel replay in DIR
cd "$1" || exit 1; exec >"$2" 2>&1; rc=0
SECONDS=0; lake build --wfail; r=$?; echo "BUILD rc=$r ${SECONDS}s"; [ $r = 0 ] || exit 1
SECONDS=0; lake env lean AxiomAudit.lean > "$2.audit" 2>&1; r=$?; echo "AUDIT rc=$r ${SECONDS}s"; grep "axiom audit" "$2.audit"; [ $r = 0 ] || rc=1
SECONDS=0; lake env "$HOME/.local/bin/leanchecker" --fresh QldpcHolonomy </dev/null; r=$?; echo "LEANCHECKER rc=$r ${SECONDS}s"; [ $r = 0 ] || rc=1
echo "FINAL rc=$rc"; exit $rc
