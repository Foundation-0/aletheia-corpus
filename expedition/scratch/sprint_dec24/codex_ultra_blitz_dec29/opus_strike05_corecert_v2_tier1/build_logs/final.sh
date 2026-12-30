set -u
cd "$1"
echo "== lake build"; timeout 900 lake build 2>&1 | tail -15; echo "LAKE_RC=${PIPESTATUS[0]}"
for m in CoreCertKernelV2.K9 CoreCertKernelV2.K11a CoreCertKernelV2.GapRows CoreCertKernelV2; do
  echo "== leanchecker --fresh $m"; timeout 900 lake env "$HOME/.local/bin/leanchecker" --fresh "$m" 2>&1 | tail -5; echo "LEANCHECKER_RC[$m]=${PIPESTATUS[0]}"
done
cat > /tmp/s05_axioms.lean <<'EOL'
import CoreCertKernelV2
#print axioms CoreCertV2.GapRows.famG_pos
#print axioms CoreCertV2.K9.dichotomy
#print axioms CoreCertV2.K9.hookLaw
#print axioms CoreCertV2.K9.lockArithmetic
#print axioms CoreCertV2.K9.pairData
#print axioms CoreCertV2.K11a.noNormOne
#print axioms CoreCertV2.K11a.hermitianBound
#print axioms CoreCertV2.K11a.planeBound
EOL
echo "== axioms"; timeout 300 lake env lean /tmp/s05_axioms.lean 2>&1; echo "AXIOMS_RC=$?"
rm -f /tmp/s05_axioms.lean
