#!/bin/bash
# runs inside one Lean slot
rm -rf .lake/build
lake build --wfail; echo "BUILD_RC=$?"
lake env lean AxiomAudit.lean > axiom_audit.txt 2>&1; echo "AUDIT_RC=$?"
lake env "$HOME/.local/bin/leanchecker" --fresh LubellMulticolour </dev/null; echo "CHECK_RC=$?"
