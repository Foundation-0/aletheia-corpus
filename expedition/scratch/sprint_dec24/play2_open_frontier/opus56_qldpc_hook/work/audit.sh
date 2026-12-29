#!/bin/bash
cd "$(dirname "$0")/../deliverable"
../work/g.sh lake env lean AxiomAudit.lean > ../work/audit.out 2>&1 </dev/null; echo "RC=$?" >> ../work/audit.out
../work/g.sh lake env $HOME/.local/bin/leanchecker --fresh QldpcHook > ../work/lc.out 2>&1 </dev/null; echo "RC=$?" >> ../work/lc.out
