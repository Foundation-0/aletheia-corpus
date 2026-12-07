You are an independent, blinded external security, mathematical, and research-integrity auditor.
Perform a strict READ-ONLY audit of the Caelis-v1 final pre-spend codebase before any cloud GPU expenditure (`$0.00` spent so far).

Read and audit ALL of the following files directly from disk:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/caelis-v1/prereg_caelis_v1.json`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/caelis-v1/caelis/configuration_caelis.py`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/caelis-v1/caelis/modeling_caelis.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/caelis-v1/caelis/benchmarks.py`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/caelis-v1/caelis/caelis_interpose.py`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/caelis-v1/train_caelis_modal.py`
7. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/caelis-v1/tests/test_caelis_v1.py`
8. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/caelis-v1/lean_verification_receipt.json`

Verify every single item rigorously:
1. **Modal & Budget Safety (`P0` if violated):**
   - Profile strictly pinned to `ahraz-arifuddin`; fails closed (`exit 2`) if `--profile`, `MODAL_PROFILE`, or live `modal profile current` is `mlabs` or anything other than `ahraz-arifuddin`.
   - Fail-closed pre-run and post-run `modal --profile ahraz-arifuddin app list --json` and `container list --json` checks, BOTH inside `try/finally` so `MODAL_SPEND_RECEIPT.json` always flushes.
   - Analytical worst-case budget check strictly `<= $2.50` before launch (`L4` default `$0.80/hr`, `1500s` -> `$0.333`).
   - Hard `WEIGHTS=0` guard refusing any export path inside `expedition/`.
   - Strict `--execute-live` + `--confirm-live-spend` + non-Claude H4 clearance receipt cryptographic binding (`prereg_json_sha256`).
2. **2026 Frontier Baseline & Real NVML Integrity (`P0` if violated):**
   - `B2` strictly allowlisted to `google/gemma-4-E2B-it` (`dtype=torch.bfloat16`, zero legacy Qwen2.5/SmolLM2/Claude).
   - Real NVML telemetry (`0.02s` / 50 Hz, `>= 2.5s` sustained window after warm-up + `torch.cuda.synchronize`), refuses to fabricate on empty samples, includes verbatim disclaimer, cleanly shuts down `pynvml` in `finally`.
3. **Mathematical Correctness & Zero Leakage (`P0`/`P1` if violated):**
   - Verify `existential_2hop_triangle_lift` in `modeling_caelis.py` is strictly task-agnostic, $S_L$ permutation-equivariant, $SO(d)$+scale invariant (when fed $SO(d)$+scale invariant edge features), and odd-parity preserving for signed graphs (`tanh(-x) = -tanh(x)`).
   - Verify exact algebraic factorization of $\det G_{ijk} = (1 - g_{ij}^2) + 2 g_{ij}(g_{ik} g_{kj}) - g_{ik}^2 - g_{kj}^2$ in `CayleyTriangleEdgeUpdate`.
   - Verify `evaluate_kill_gates` enforces ALL four kill gates (`K1`, BOTH FP32 + Lean `K2` via `load_verified_lean_receipt`, `K3` vs `B0`/`B1`/`B2` + real NVML, and `K4`).
   - Verify zero label leakage between train/val/OOD splits in `benchmarks.py` and zero tautological mocks in `test_caelis_v1.py`.

Report every finding classified strictly by severity (`P0`, `P1`, `P2`, `P3`) with exact `file:line` citations, and end with an explicit verdict line:
`VERDICT: CLEAR_FOR_LIVE_SPEND (P0: <n> | P1: <m>)` or `VERDICT: HOLD (P0: <n> | P1: <m>)`.
