I'll audit all eight files. Reading them from disk now.

---

All eight files read in full. Here is the audit report.

# Caelis-v1 Pre-Spend Read-Only Audit

## 1. Modal & Budget Safety — PASS

- **Profile pin / fail-closed exit 2**: `train_caelis_modal.py:103-141` (`enforce_modal_profile_guard`) rejects any `--profile` ≠ `ahraz-arifuddin`, any `MODAL_PROFILE` env mismatch, and (live mode, `check_live_cli=True` at `:886`) any `modal profile current` ≠ `ahraz-arifuddin`, all via `SystemExit(2)`. `mlabs` explicitly in `FORBIDDEN_MODAL_PROFILES` (`:52`).
- **Pre/post fail-closed slot checks + guaranteed receipt flush**: `check_modal_slot_idle` (`:158-190`) runs `modal --profile ahraz-arifuddin app list --json` and `container list --json`, failing on non-zero rc, JSON parse failure, non-list output, or any active entry (`_filter_active_modal_entries`, `:143-156`, treats every container as active). Pre-run check at `:979` inside `try:`; post-run check and `MODAL_SPEND_RECEIPT.json` write in `finally:` (`:1024-1030`).
- **Analytical worst-case budget**: `check_analytical_budget` (`:196-219`) — L4 $0.80/hr × 1500s = $0.333 ≤ $2.50 cap; even H200 worst case $1.892 ≤ $2.50. Cap itself enforced `<= MAX_HARD_BUDGET_USD = 2.50` (`:53`), matching `prereg_caelis_v1.json` `hard_budget_cap_usd: 2.5`.
- **WEIGHTS=0 guard**: `validate_export_dir_outside_expedition` (`:266-272`) resolves the path and refuses any path containing an `expedition` component; default export is `$HOME/hf-releases/caelis-v1` (`:874`); enforced unconditionally at `:890`.
- **Live gate binding**: `:1004-1011` requires both `--execute-live` and `--confirm-live-spend` (else exit 2) plus `--h4-clearance-receipt`; `verify_h4_clearance_receipt` (`:226-256`) enforces verdict `CLEAR_FOR_LIVE_SPEND`, `p0_count==0`, `p1_count==0`, non-Claude reviewers, and `prereg_json_sha256` matching the on-disk `prereg_caelis_v1.json` SHA-256.

## 2. 2026 Baseline & NVML Integrity — PASS

- **B2 allowlist**: `ALLOWED_B2_MODELS = {"google/gemma-4-E2B-it"}` (`:56`); blocklist covers qwen2.5/smollm/llama/claude/anthropic (`:57-65`); loaded with `dtype=torch.bfloat16` (`:742-747`). Prereg `frontier_b2_model_id` matches.
- **Real NVML**: `_measure_nvml_window` (`:560-605`) warms up (`fn_step()` + `torch.cuda.synchronize()`), polls power/temp/throttle at `poll_interval_s=0.02` (50 Hz, ≤ prereg max 0.10s), sustains `min_duration_s=2.5`, final `torch.cuda.synchronize()`; `summarize_nvml_samples` (`:274-318`) raises `NVML_EMPTY_SAMPLES`/`NVML_NONFINITE_POWER` rather than fabricating, embeds the verbatim uncontrollable-variables disclaimer (`:68-71`), and `pynvml.nvmlShutdown()` runs in `finally:` (`:838-839`).

## 3. Mathematical Correctness & Zero Leakage — PASS

- **`existential_2hop_triangle_lift`** (`modeling_caelis.py:397-443`): pure edge-tensor GEMM contractions (out / shared-source / shared-target 2-hop), no task tokens or labels; index structure is S_L-permutation-equivariant; output passes through `tanh(gain·x)` (odd, `tanh(-x)=-tanh(x)`); applied only to SO(d)+scale-invariant edge features in `encode_relational` (`:525-529`).
- **Exact determinant factorization** in `CayleyTriangleEdgeUpdate.forward` (`:330-337`): `p_det = (1-g_ij²)·m_plain + 2·g_ij·m_g1 − m_g2_l − m_g2_r`, which is exactly `(1-g_ij²) + 2g_ij(g_ik g_kj) − g_ik² − g_kj²` contracted against `a_ik b_kj / L` — matches the required identity term-for-term.
- **`evaluate_kill_gates`** (`train_caelis_modal.py:358-415`): K1 (E1/E2/E3/overall/E4a-null thresholds), K2 = FP32 drift ≤ 1e-5 **and** Lean receipt via `load_verified_lean_receipt` (`:326-354`, which enforces sha match, `passed`, rc=0, 0 axioms, 0 warnings, 177≥150 theorems, `packages==[]`), K3 vs B0/B1/B2 with `LIVE_EVALUATED` status and ≥10 real NVML samples per arm, K4 rotated-separation + drift ≤ 1e-5.
- **Zero leakage**: `generate_task_dataset` (`benchmarks.py:598-660`) — E1 OOD draws from the disjoint held-out pool half (`pool[half:]` vs `pool[:half]`, `:617-620`) under held-out radix/symbol gauges; labels come only from exact oracles; `test_caelis_v1.py` contains real assertions (invariance drift bounds, roundtrip equality, guard exit codes), no tautological mocks.

No P0, P1, P2, or P3 findings. Minor non-blocking observations only: `--check-profile-guard`/`--dry-run` intentionally skip the live CLI profile probe (they spend $0.00), and the Lean SHA binding in `load_verified_lean_receipt` is conditional on `lean/CaelisCayleyTriangle.lean` existing on disk — both by design and neither spend-relevant.

VERDICT: CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0)
