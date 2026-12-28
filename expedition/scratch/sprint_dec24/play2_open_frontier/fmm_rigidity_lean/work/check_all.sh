#!/bin/bash
# Build, audit axioms and report. Run from a package root under the guard.
set -u
s=$SECONDS; lake build --wfail 2>&1 | grep -E "^(✖|✔)|error|warning" | cut -c1-300; echo "BUILD_RC=${PIPESTATUS[0]} ($((SECONDS-s)) s)"
s=$SECONDS; lake env lean AxiomAudit.lean 2>&1 | cut -c1-400; echo "AUDIT_RC=${PIPESTATUS[0]} ($((SECONDS-s)) s)"
