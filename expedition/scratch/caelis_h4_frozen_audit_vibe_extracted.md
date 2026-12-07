I'll read all eight files from disk first, then audit each item.

---

All eight files read. Let me pin exact line numbers for the key audit citations.

---

# Caelis-v1 Pre-Spend Audit Report (READ-ONLY)

All eight files were read in full from disk. Every checklist item was verified against the actual source.

## 1. Modal & Budget Safety — PASS

- **Profile pinning / fail-closed exit 2:** `REQUIRED_MODAL_PROFILE = "ahraz-arifuddin"` and `FORBIDDEN_MODAL_PROFILES = {"mlabs"}` at `train_caelis_modal.py:51-52`; `enforce_modal_profile_guard` (`:104`) rejects wrong `--profile`, wrong `MODAL_PROFILE` env, and live `modal profile current` (`:124`) with `raise SystemExit(2)` (`:111,119,132,138`). Live-CLI check is wired to `--execute-live` (`:875`).
- **Pre/post slot checks in try/finally:** `check_modal_slot_idle` (`:148`) runs `modal --profile ... app list --json` and `container list --json` (`:154`), fails on non-zero rc, unparseable JSON, non-list, or non-empty (`MODAL_SLOT_BUSY`, `:173`). Pre-run at `:931` inside `try`, post-run at `:981` inside `finally:` (`:979`), and `MODAL_SPEND_RECEIPT.json` is flushed unconditionally at `:985`.
- **Analytical worst-case budget:** `MAX_HARD_BUDGET_USD = 2.50` (`:53`), `MAX_TIMEOUT_SECONDS = 1500` (`:54`); `check_analytical_budget` (`:177`) computes `worst_case = rate * timeout/3600` (`:186`) and raises `BUDGET_EXCEEDED` (`:189`). L4 default: $0.80/hr × 1500s = $0.3333 ≤ $2.50. Passes strictly before launch (`:877`).
- **WEIGHTS=0 guard:** `validate_export_dir_outside_expedition` (`:230`) rejects any resolved path containing `expedition` (`:234`); default export is `$HOME/hf-releases/caelis-v1`.
- **Live-spend gating:** requires both `--execute-live` and `--confirm-live-spend` (`:908-913`, exit 2 otherwise) plus H4 receipt; `verify_h4_clearance_receipt` (`:201`) enforces verdict `CLEAR_FOR_LIVE_SPEND`, 0|0 blockers, non-Claude reviewers (`:219`), and `prereg_json_sha256` bound to the on-disk prereg hash (`:225`).

## 2. 2026 Baseline & NVML Integrity — PASS

- **B2 allowlist:** `ALLOWED_B2_MODELS = {"google/gemma-4-E2B-it"}` (`:60`) with blocklist covering qwen2.5/smollm/llama/claude/anthropic (`:61-69`); loaded with `dtype=torch.bfloat16` (`:625`). No legacy model references anywhere.
- **Real NVML:** `_measure_nvml_window` uses `poll_interval_s=0.02` (50 Hz) and `min_duration_s=2.5` (`:418`), warm-up step + `torch.cuda.synchronize()` before the window (`:420-421`), refuses empty samples (`NVML_EMPTY_SAMPLES`, `:251`), embeds the verbatim disclaimer (`NVML_DISCLAIMER`, `:72`), and `pynvml.nvmlShutdown()` in `finally:` (`:679-680`).

## 3. Mathematical Correctness & Zero Leakage — PASS

- **`existential_2hop_triangle_lift`** (`modeling_caelis.py:466`): purely edge-tensor bilinear contractions over k (task-agnostic), index structure `c_out[i,j] = Σ_k E[i,k]⊗E[k,j]` is S_L-equivariant, and `torch.tanh(gain·…)` (`:505-507`) is odd, preserving signed parity. SO(d)+scale invariance holds because its input edge features are exact SO(d)+scale invariants (`lift_vector_set_to_relational`).
- **Exact det G factorization** in `CayleyTriangleEdgeUpdate.forward`: `p_det = (1-g_ij²)·m_plain + 2·g_ij·m_g1 − m_g2_l − m_g2_r` (`:333-339`), algebraically identical to `(1−g_ij²) + 2g_ij(g_ik g_kj) − g_ik² − g_kj²` contracted against `a_ik b_kj`; matches `det64` at `:74`.
- **`evaluate_kill_gates`** (`train_caelis_modal.py:323`): K1 all five thresholds (`:336-343`), K2 both FP32 drift ≤ 1e-5 and Lean via `load_verified_lean_receipt` (`:292`, `:347-349`), K3 vs B0/B1/B2 + real NVML (`nvml_samples ≥ 10`, J/query contrast, `:356-364`), K4 ablation separation + drift (`:366-368`). `lean_verification_receipt.json` shows 177/177 zero-axiom theorems, rc=0, 0 warnings, `packages: []`.
- **Zero leakage:** E1 train uses `pool[:half]`, OOD uses disjoint `pool[half:]` (`benchmarks.py:481`) with held-out radices {3,7,13} (`:218`); splits built at `:529-531`; labels come only from exact oracles. `test_caelis_v1.py` contains no tautological mocks — all 10 tests assert real numerical/guard properties (e.g., `:184,191,196,202,220`).

## Findings

- P0: none
- P1: none
- P2: none
- P3: (a) live `modal profile current` is only checked when `--execute-live` is set — acceptable since no spend occurs otherwise; (b) `load_verified_lean_receipt` binds the Lean source SHA only if `lean/CaelisCayleyTriangle.lean` is present on disk — receipt fields themselves are still enforced.

VERDICT: CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0)
