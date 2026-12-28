set -e
cd deliverable/lean
awk '/^namespace N[0-9]/{skip=1} /^namespace N612/{skip=0} !skip {print} /^end N612/{print "end CyclicChecks";exit}' CyclicChecks.lean > ../../work/One.lean
lean ../../work/One.lean >../../work/onelog 2>&1
