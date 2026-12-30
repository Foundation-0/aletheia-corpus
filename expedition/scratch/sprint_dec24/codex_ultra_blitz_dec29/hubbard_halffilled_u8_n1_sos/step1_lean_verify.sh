#!/bin/bash
# Step 1: Lean 4.37.1 kernel verification, serialized under the pool lock.
set -u
S="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/hubbard_halffilled_u8_n1_sos"
LOCK="$HOME/.cache/aletheia-pools/lean.lock"
cd "$S/lean" || exit 1

echo "### start $(date -u +%FT%TZ)"
echo "### toolchain: $(cat lean-toolchain)"

echo "=== [1] leanchecker --fresh HalfFilledHubbardU8 ==="
flock "$LOCK" lake env "$HOME/.local/bin/leanchecker" --fresh HalfFilledHubbardU8
echo "rc1=$?"

echo "=== [2] lake build Controls ==="
flock "$LOCK" lake build Controls
echo "rc_build_controls=$?"

echo "=== [2b] leanchecker --fresh Controls ==="
flock "$LOCK" lake env "$HOME/.local/bin/leanchecker" --fresh Controls
echo "rc2=$?"

echo "=== [3] axiom check ==="
cat > ScratchAxioms.lean <<'EOF'
import HalfFilledHubbardU8
#print axioms HalfFilledHubbardU8.energy_std
#print axioms HalfFilledHubbardU8.energy_ph
#print axioms HalfFilledHubbardU8.energy_std_decimal
#print axioms HalfFilledHubbardU8.energy_std_rounded
#print axioms HalfFilledHubbardU8.energy_beats_565
EOF
flock "$LOCK" lake env lean ScratchAxioms.lean
echo "rc3=$?"
rm -f ScratchAxioms.lean

echo "=== [3b] sorry/native_decide/axiom scan ==="
grep -rn "sorry\|native_decide\|^axiom \|admit" --include="*.lean" . | grep -v ".lake/" || echo "no hits"
echo "rc_scan=$?"

echo "### end $(date -u +%FT%TZ)"