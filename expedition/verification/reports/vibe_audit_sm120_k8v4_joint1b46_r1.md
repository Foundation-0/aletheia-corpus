All files read and cross-checked. Here is the audit.

## 1. Factual & numerical fidelity (README vs receipts)

Every headline number reconciles with `sm120_k8v4_joint1b46_summary.json`, `verify_raw.json`, `nvml_summary.json`, `sass_summary.json`, `gpu_env.txt`, and the axiom log:

- KL ratios: 43.03× (43.028), 1,511.93× (1511.928), per-cell range 12.14×–83.51× (12.137–83.505), heavy-tailed 43.96×–62.93× (43.962–62.929), FP8-rotation ablation 0.068×–0.899× (0.0679–0.8992) — all match.
- Flips: 283→56 (5.05× = 5.054, 4.86% = 0.048611), 283→12 (23.58× = 23.583, 1.04% = 0.010417); pooled Holm p = 8.3046e-291 and 2.9177e-77 — match exactly. 1,151/1,152 wins, pooled p = 0.0 (< 1e-300 claim holds).
- Underflow 58.14%→5.98% (9.72×), MSE 0.0566→0.0223 (2.53×), all 9 quality-table rows and all 9 per-cell rows match to printed precision.
- Attention table (all 9 rows: ms, S, speedups 0.952×–2.309×, overhead 0.19%–2.32%, GB/s and %SOL vs 1,597.57 GB/s) matches `attention_comparisons`. S values (23/47/94/14/7, 896 CTAs) match `choose_split_kv` arithmetic.
- Layer table (all 9 rows: ms/step, speedups 2.040×–2.409×, per-phase W, mJ/tok, J/tok ratios 0.430–0.636, tok/J) matches `layer_comparisons` and per-phase NVML power.
- NVML: 517 samples, 51.6 s, 10.0 Hz, mean 342.05 W, peak 491.62 W, limit 600.0 W, 4.9050 Wh — all match; board-rail/non-Landauer disclaimer present in both README and `nvml_summary.json`.
- Silicon: 188 SMs, 97,887 MiB, CUDA 12.8.93, driver 620.73.04, 34/34 kernels, max 95 regs, 511 F2FP / 42 / 18 / 24 HMMA, 0 spills, 3/3 sanitizers clean, 12/12 + 3/3 parity (max rel_l2 1.69e-4 / 3.85e-4) — all match.
- Gate verdicts: summary JSON has gate1 `pass:false`, gate2 `pass:false` → README `PARTIAL`/`PARTIAL`; 27/27 Lean theorems, 25 `[propext]` + 2 `[]` → `PASS`. Consistent.

## 2. Formal proof soundness

`K8V4SoftmaxTubeLaw.lean` contains exactly 27 public theorems, matching the 27 `#print axioms` entries and the 27-line audit log. No `sorry`, `admit`, `axiom`, `omega`, `native_decide`, `import Mathlib`, or `Classical.` anywhere (only kernel-checked `decide`/`rfl` on concrete `Int`/`Nat` goals, which is sound). README pillar summaries (Thms 1–6, 7–11, 12–22, 23–27) accurately describe the actual statements. Non-vacuous: the witness theorem (Thm 10) has concrete falsifiable numeric content.

## 3. CUDA kernel & telemetry integrity

- INT8 magic-bias path is bit-correct (0x6400 half bias yields 1152+b; `-1152·sum(q)` cancels exactly). Split/remainder loop coverage and the SMEM warp-merge are properly synchronized (write → `__syncthreads` → read), consistent with 0 racecheck hazards. Cold ring buffer ≥200 MiB cycles modulo R, so L2 eviction is genuine. Bandwidth figures count the real per-token bytes including scales.
- `nvml_power_logger.py` samples at 10 Hz via NVML with trapezoidal energy; disclaimer explicitly states board-rail (GDDR7/VRM/PCIe/fan/leakage) vs non-Landauer. Per-phase power attribution in `parse_telemetry.py` matches the README layer table.
- MINOR: `SHA256SUMS` shows `sanitizer_memcheck.log` and `sanitizer_initcheck.log` with identical digests (byte-identical logs — both legitimately print only `ERROR SUMMARY: 0 errors`, racecheck differs). Benign but noted.
- MINOR: kernel-internal parity thresholds (5e-4 attn / 6e-4 joint1b) are tighter than README/verifier bounds (1e-3 / 5e-3); actual maxima (1.69e-4 / 3.85e-4) pass all of them, so no misstatement.

## 4. Verifier, mutation suite & CI hygiene

- Verifier uses `require()`/`VerificationError` exclusively — zero bare `assert`s, fail-closed under `-O`, recomputes SHA-256s, spills, SASS counts, sanitizer summaries, exact binomial/Holm p-values, speedups, J/tok, and gate booleans from raw receipts. No host-path leaks, secrets, or internal identifiers.
- Mutation suite: 20 mutations, zero bare `assert`s, each must exit non-zero with the `VERIFICATION_FAILED:` banner; baseline must pass first. Sound.
- CI workflow: pinned action SHAs, `permissions: contents: read`, `persist-credentials: false`, TLS-pinned curl with SHA-256-verified Lean tarball, 3-mode byte-identical stdout checks, AST zero-bare-assert + hygiene scan, clean-tree check. No secrets.

VERDICT: PASS
