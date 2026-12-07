I'll audit all eight files directly from disk. Starting with parallel reads.

---

All eight files read in full. Here is the audit.

## 1. Modal & Budget Safety — PASS

- **Profile pin / fail-closed:** `train_caelis_modal.py:44-45` pins `REQUIRED_MODAL_PROFILE = "ahraz-arifuddin"`; `enforce_modal_profile_guard` (`:97-122`) raises `SystemExit(2)` unless `--profile`, `MODAL_PROFILE`, and (under `--execute-live`) live `modal profile current` all equal exactly `ahraz-arifuddin` — anything else (incl. `mlabs`) fails closed.
- **Pre/post slot checks in try/finally:** `check_modal_slot_idle` (`:143-172`) runs `modal --profile <p> app list --json` and `container list --json`, failing on non-zero rc, unparseable/non-list JSON, or any active entry. Called pre-run at `:930` inside `try` and post-run at `:977` inside `finally`, with `MODAL_SPEND_RECEIPT.json` always flushed at `:981`.
- **Budget:** `check_analytical_budget` (`:174-196`) enforces cap ≤ $2.50, timeout ≤ 1500s, and strict worst-case `rate × s/3600 ≤ cap` before launch. L4 default: 0.80 × 1500/3600 = **$0.333** ≤ $2.50. H200 worst case $1.89 also passes; anything above cap raises.
- **WEIGHTS=0:** `validate_export_dir_outside_expedition` (`:247-253`) rejects any resolved path containing `expedition`; default export is `$HOME/hf-releases/caelis-v1` (`:889`), and weights are only written there (`:951-960`).
- **Live-spend binding:** `:918-926` requires both `--execute-live` and `--confirm-live-spend` plus `--h4-clearance-receipt`; `verify_h4_clearance_receipt` (`:199-233`) enforces verdict `CLEAR_FOR_LIVE_SPEND`, `p0=p1=0`, non-Claude reviewers, and a 64-hex `prereg_json_sha256` matched against the on-disk prereg.

## 2. Frontier Baseline & NVML — PASS

- **B2 allowlist:** `:57-65` — `ALLOWED_B2_MODELS = {"google/gemma-4-E2B-it"}` with blocklist tokens qwen2.5/smollm/llama/claude/anthropic; loaded `dtype=torch.bfloat16` at `:700-705`. No legacy models anywhere.
- **Real NVML:** `_measure_nvml_window` (`:530-575`) polls at **0.02s** (≤ prereg max 0.10s), warms up + `torch.cuda.synchronize()` before the window, requires **≥ 2.5s** sustained duration; `summarize_nvml_samples` (`:256-294`) raises `NVML_EMPTY_SAMPLES`/`NVML_NONFINITE_POWER` rather than fabricating, embeds the verbatim uncontrollable-variables disclaimer (`:68-71`), and `pynvml.nvmlShutdown()` runs in `finally` (`:806`).

## 3. Mathematical Correctness & Leakage — PASS

- **`existential_2hop_triangle_lift`** (`modeling_caelis.py:411-457`): pure function of the edge tensor (task-agnostic); outputs indexed by (i,j) with contractions summed over k → $S_L$-equivariant; applied to SO(d)+scale-invariant edge features it is invariant; `tanh(gain·x)` is odd → signed-parity preserving.
- **Exact det factorization** (`CayleyTriangleEdgeUpdate.forward`, `:330-341`): with `g_col[i,k]=g_ik`, `m_g1 = (1/L)Σ g_ik g_kj a_ik b_kj`, `p_cyc = g_ij·m_g1`, `m_g2_l = (1/L)Σ g_ik² a_ik b_kj`, `m_g2_r = (1/L)Σ a_ik g_kj² b_kj`, so `p_det = (1−g_ij²)·m_plain + 2·p_cyc − m_g2_l − m_g2_r` is exactly `(1/L)Σ det G_ijk·a_ik·b_kj` with `det G = 1 + 2g_ij g_ik g_kj − g_ij² − g_ik² − g_kj²`. Verified term-by-term.
- **Kill gates** (`evaluate_kill_gates`, `:297-358`): K1 (E1/E2/E3/overall/e4a-null), K2 = FP32 drift ≤ 1e-5 **and** `load_verified_lean_receipt` verified (sha-bound, zero-axiom, rc=0), K3 vs B0/B1/B2 OOD acc + j/query + ≥10 NVML samples (fail-closed if B2 not `LIVE_EVALUATED`), K4 ablation separation + SO(16) drift. All four enforced with `overall_live_pass = K1∧K2∧K3∧K4`.
- **Zero leakage:** `generate_task_dataset` (`benchmarks.py:478-545`) — train/val/OOD use distinct `split_offset`s and disjoint OOD pool halves/gauges (`benchmarks.py:487-491`); labels derive only from exact oracles. Tests (`test_caelis_v1.py`) assert real numerical invariants (drift ≤ 1e-5, det=1/0 cases, guard exit codes) — no tautological mocks.

Minor non-blocking notes (P3): `lean_verification_receipt.json` binds to `lean/CaelisCayleyTriangle.lean`, which is absent from the audited file set, so K2-Lean fails closed until that file ships — acceptable fail-closed behavior, not a violation. K3 checks NVML sample counts rather than re-reading `require_real_nvml` from prereg — functionally equivalent.

VERDICT: CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0)