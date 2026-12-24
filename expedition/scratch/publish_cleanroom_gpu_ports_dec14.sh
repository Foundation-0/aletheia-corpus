#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Post-cutoff (Dec 14, 2026 >= 08:00 UTC / 00:00 PT) one-command publisher for clean-room GPU ports.
# Pushes staged local branches to Moissanite-Labs/silikernels and Moissanite-Labs/siliquant
# and prints exact `gh pr create` commands. Does NOT auto-create PRs.
set -euo pipefail

DRY_RUN=0
FORCE_DATE=0
for arg in "$@"; do
  case "$arg" in
    --dry-run) DRY_RUN=1 ;;
    --force-before-cutoff) FORCE_DATE=1 ;;
    -h|--help)
      echo "Usage: $0 [--dry-run] [--force-before-cutoff]"
      exit 0
      ;;
    *)
      echo "ERROR: unknown argument: $arg" >&2
      exit 2
      ;;
  esac
done

CUTOFF_UTC_EPOCH=1797235200 # 2026-12-14T08:00:00Z (2026-12-14 00:00 PT)
NOW_UTC_EPOCH="$(date -u +%s)"
if [[ "$DRY_RUN" -eq 0 && "$FORCE_DATE" -eq 0 && "$NOW_UTC_EPOCH" -lt "$CUTOFF_UTC_EPOCH" ]]; then
  echo "BLOCKED: current UTC $(date -u +%Y-%m-%dT%H:%M:%SZ) is before Dec 14 08:00 UTC (00:00 PT) cutoff." >&2
  echo "Re-run after cutoff, pass --dry-run to verify locally, or pass --force-before-cutoff explicitly." >&2
  exit 1
fi

SILIKERNELS_DIR="${SILIKERNELS_PORT_DIR:-$HOME/Projects/silikernels-port}"
SILIQUANT_DIR="${SILIQUANT_PORT_DIR:-$HOME/Projects/siliquant-port}"
SILIKERNELS_BRANCH="feat/cleanroom-sm90-training-kernels"
SILIQUANT_BRANCH="feat/cleanroom-nvfp4-128k-wishart"
SILIKERNELS_EXPECTED_SHA="60a1b0d4e77a39faaa752e7db21f34acd5c4e230"
SILIQUANT_EXPECTED_SHA="6030fc638a9f87370ecba3a4587d0486fa62362d"

verify_repo() {
  local dir="$1"
  local branch="$2"
  local expected_sha="$3"
  local cur_branch cur_sha dirty
  test -d "$dir/.git" || { echo "ERROR: missing git repo $dir" >&2; exit 1; }
  cur_branch="$(git -C "$dir" rev-parse --abbrev-ref HEAD)"
  cur_sha="$(git -C "$dir" rev-parse HEAD)"
  dirty="$(git -C "$dir" status --porcelain --untracked-files=all)"
  [[ "$cur_branch" == "$branch" ]] || { echo "ERROR: $dir on branch $cur_branch, expected $branch" >&2; exit 1; }
  [[ "$cur_sha" == "$expected_sha" ]] || { echo "ERROR: $dir HEAD $cur_sha != expected $expected_sha" >&2; exit 1; }
  [[ -z "$dirty" ]] || { echo "ERROR: $dir working tree is dirty" >&2; exit 1; }
  echo "VERIFIED: $dir @ $branch ($cur_sha)"
}

verify_repo "$SILIKERNELS_DIR" "$SILIKERNELS_BRANCH" "$SILIKERNELS_EXPECTED_SHA"
verify_repo "$SILIQUANT_DIR" "$SILIQUANT_BRANCH" "$SILIQUANT_EXPECTED_SHA"

echo "=== Re-running R4 3-mode CPU verification gates ==="
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$SILIKERNELS_DIR/sm90_training/test_sm90_training_cpu.py" >/dev/null
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B "$SILIKERNELS_DIR/sm90_training/test_sm90_training_cpu.py" >/dev/null
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error "$SILIKERNELS_DIR/sm90_training/test_sm90_training_cpu.py" >/dev/null
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$SILIQUANT_DIR/nvfp4_wishart/test_wishart_exact_q_oracle.py" >/dev/null
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B "$SILIQUANT_DIR/nvfp4_wishart/test_wishart_exact_q_oracle.py" >/dev/null
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error "$SILIQUANT_DIR/nvfp4_wishart/test_wishart_exact_q_oracle.py" >/dev/null
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$SILIQUANT_DIR/nvfp4_wishart/test_nvfp4_wishart_cpu.py" >/dev/null
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B "$SILIQUANT_DIR/nvfp4_wishart/test_nvfp4_wishart_cpu.py" >/dev/null
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error "$SILIQUANT_DIR/nvfp4_wishart/test_nvfp4_wishart_cpu.py" >/dev/null

if command -v aletheia >/dev/null 2>&1; then
  aletheia audit-check "$SILIKERNELS_DIR/sm90_training" --scripts test_sm90_training_cpu.py --safety-scan --include-host-hygiene >/dev/null
  aletheia audit-check "$SILIQUANT_DIR/nvfp4_wishart" --scripts test_wishart_exact_q_oracle.py test_nvfp4_wishart_cpu.py --safety-scan --include-host-hygiene >/dev/null
  echo "ALETHEIA_AUDIT_PASS=1"
fi

if [[ "$DRY_RUN" -eq 1 ]]; then
  echo "[DRY-RUN] Would run: git -C \"$SILIKERNELS_DIR\" push -u origin \"$SILIKERNELS_BRANCH\""
  echo "[DRY-RUN] Would run: git -C \"$SILIQUANT_DIR\" push -u origin \"$SILIQUANT_BRANCH\""
else
  git -C "$SILIKERNELS_DIR" push -u origin "$SILIKERNELS_BRANCH"
  git -C "$SILIQUANT_DIR" push -u origin "$SILIQUANT_BRANCH"
fi

cat <<'EOF'

=== Next Step: Exact `gh pr create` Commands ===

gh pr create --repo Moissanite-Labs/silikernels \
  --base main \
  --head feat/cleanroom-sm90-training-kernels \
  --title "feat(sm90_training): clean-room SM90 AdamWBF16, chunked softcap CE, D=512 GQA FA, adaptive memory & 1-ULP MoE guard" \
  --body "Adds four standalone Apache-2.0 Hopper SM90 training modules under sm90_training/ with pure-stdlib R4 3-mode CPU, finite-difference, AST/signature, and exact-Q verification (test_sm90_training_cpu.py, 5/5 suites PASS, 0 bare asserts)."

gh pr create --repo Moissanite-Labs/siliquant \
  --base main \
  --head feat/cleanroom-nvfp4-128k-wishart \
  --title "feat(nvfp4_wishart): 128|K NVFP4/MXFP8 dequant dispatch, exact-Q Wishart ridge calibration & offline GRPO blueprint" \
  --body "Adds standalone Apache-2.0 modules under nvfp4_wishart/ (zero overlap with open PRs): 128|K NVFP4/MXFP8 tile dispatch (0/31,744 BF16 bit mismatches incl. K=1152), zero-float exact-Q Wishart ridge & R_drift oracle (4/4 PASS), and offline GRPO varlen/tree packing blueprint (test_nvfp4_wishart_cpu.py, 4/4 suites PASS)."
EOF
