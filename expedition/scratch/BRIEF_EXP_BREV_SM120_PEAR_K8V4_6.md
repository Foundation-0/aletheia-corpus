# BRIEF: `EXP-BREV-SM120-PEAR-K8V4-JOINT1B46-6` — Blackwell `sm_120a` Strike #6 (`K8V4-FWHT` Softmax-Key Wilkinson-Tube Law × `Joint1b × 4/6` Decode)

- **Target Repo:** `Moissanite-Labs/silikernels` (strictly add-only subdirectory, e.g., `benchmarks/sm120_k8v4_joint1b46/`, zero conflicts with open PRs `#35` & `#36`).
- **Cloud Budget & Hard Guards:**
  - NVIDIA Brev `sm_120a` (RTX PRO 6000 Blackwell / B200 / `sm_120a`), **hard budget cap `<= $2.50`** (`~$7.70` remaining of `$14.18`).
  - **CRITICAL TEARDOWN GUARD:** Wrap Brev lifecycle in `try/finally` and ALWAYS delete using **`brev delete <name> < /dev/null`** (NEVER `yes | brev delete`, which hung 4 min in Strike #5!). Verify `brev ls` shows `0` running instances before finishing and report exact `duration_s` and `$` spent.
  - **STRICT `H4` (`0` Claude):** Zero Claude calls anywhere. Use blinded European `vibe` (`mistral-large-4-0`) RO audit on an `a-w` snapshot with zero model/vendor/CLI/internal-ID strings.
  - **HOST GUARD:** Keep local RAM tiny while Brev runs remotely. When running local Lean `4.36.0` verification, serialize with `flock /tmp/lean_build.lock` + `lake build -j 1` (confirm `MemAvailable >= 1500 MiB`), and run `leanchecker --fresh` (`RC=0`). Use `/var/tmp` (NEVER `/tmp`), `PYTHONDONTWRITEBYTECODE=1`.

## Scientific Hypothesis (Braid: `jlee5814/fused-attention` `k8v4` × `mit-han-lab/pear#34` × `BitDecoding-FP4` × `Joint1b × 4/6`)
Why do 4-bit Keys shatter attention quality while 4-bit Values barely budge?
- Keys sit inside the exponential routing competition $\operatorname{softmax}(Q K^\top / \sqrt{d_k})$, where quantization noise $\delta K$ directly flips the attention-logit margin $\Delta_{\mathrm{attn}} = s_{(1)} - s_{(2)} = 0$ (the exact same Wilkinson-tube discriminant boundary as MoE router flips and LM-head `TubeGuard`), while Values enter linearly after probability normalization ($O(1)$ Lipschitz, no exponential amplification).
- Pre-multiplying $Q, K$ by an orthogonal Walsh–Hadamard matrix $H_d$ (`FWHT`, fusible into Q/K projection weights with zero inner-loop overhead since $H_d^\top H_d = I_d$) flattens coordinate peak-to-RMS ratios toward $O(1/\sqrt{d})$, preventing outlier-key cliffs across `32K` attention sinks and needle-in-haystack distributions.

## 5-Arm Live Blackwell `sm_120a` Experiment + Matched Swapped Control (`K4V8`)
Use realistic GQA decode dimensions (`H_q=32, H_kv=8, D=128`, Qwen4-35B-A3B / 8B class), batch sizes `B in {1, 8, 16}`, context lengths `L in {2048, 8192, 32768}`, plus spiky attention-sink + needle-in-haystack + heavy-tailed synthetic/real-statistic distributions:
1. **Arm 0 (`BF16` Reference):** `BF16` decode attention + `cuBLASLt BF16` projections (`B=1, 8, 16`).
2. **Arm 1 (`K4V4` Symmetric 4-bit KV) & Control `K4V8` (Swapped 4-bit Key / 8-bit Value, matched bit budget to `K8V4`!):** Quantifies the Softmax-Key Wilkinson-Tube cliff (top-1 routing flip rate, attention-mass L1 error, KL divergence, downstream output MSE). Including the matched-bit swapped control `K4V8` proves causality (Keys inside $\exp$ vs Values linear, NOT merely average bpw!).
3. **Arm 2 (`K8V4` Asymmetric Bit-Decoded KV):** `8`-bit Keys (`FP8 E4M3` or `INT8` per-head) + `4`-bit packed Values (`FP4 E2M1` / `INT4` register bit-decoded, `0` spills, `0` `compute-sanitizer` errors) vs `FP8 K8V8` & `BF16`.
4. **Arm 3 (`K8V4-FWHT` — Orthogonal Hadamard-Preconditioned Asymmetric KV):** Fused `FWHT` on $Q, K$ + `K8V4` KV cache -> tests whether Hadamard flattening eliminates residual outlier-key cliffs under extreme `32K` attention-sink/needle distributions and protects against `E2M1` subnormal underflow (`BitDecoding-FP4` failure mode).
5. **Arm 4 (`End-to-End Braided Decode Layer: Joint1b × 4/6 Weight Projections + K8V4-FWHT KV Attention`):** Combines our Strike #4/#5 `Joint1b × 4/6` decode GEMV/GEMM projections (`B=1` SIMT, `B=8, 16` Tensor-Core) with our `K8V4-FWHT` attention kernel vs `100% BF16` layer (`cuBLASLt` + `BF16` attention) at `B=1, 8, 16` × `L=2048, 8192, 32768`, capturing real wall-clock latency, DRAM SOL %, and `10 Hz` NVML power/energy (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`).

## Preregistered Falsifiable Kill Gates (`Law 3` & `Law 4` — Report Honest Results Either Way!)
- **`KG-1` (Causal Softmax-Key Wilkinson Cliff & Cure):** Across spiky/sink/needle test suites, `K8V4` and `K8V4-FWHT` beat BOTH `K4V4` AND the matched-bit swapped control `K4V8` by `>= 10×` on attention KL divergence and top-1 routing flip rate (Holm-Bonferroni $p_{\mathrm{Holm}} < 10^{-10}$), and `K8V4-FWHT` strictly improves over unrotated `K8V4` on heavy-tailed outlier keys.
- **`KG-2` (Live Blackwell `sm_120a` Speed, Energy & Sanitizer Cleanliness):** `compute-sanitizer` (`memcheck`, `racecheck`, `initcheck`) `3/3` clean, `0` register spills (`ptxas -v`), `K8V4`/`K8V4-FWHT` beats `BF16` decode attention by `>= 1.6×` at `L >= 8192` (and beats `K8V8` FP8 by `>= 1.15×`), AND Arm 4 braided decode layer beats `100% BF16` by `>= 1.8×` (`B=1`) / `>= 1.4×` (`B=8`) with `<= 0.65×` NVML `J/tok`.
- **`KG-3` (Pure-`Init` Lean `4.36.0` Formal Certificates):** `>= 15` Pure-`Init` Lean `4.36.0` theorems (`0` Mathlib/`sorry`/`axiom`/`omega`/`native_decide`, axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$, `leanchecker --fresh RC=0`) proving:
  1. Exact Value-perturbation linearity bound ($\|\sum_i p_i \delta v_i\| \le \max_i \|\delta v_i\|$ for convex weights $p_i \ge 0, \sum p_i = 1$),
  2. Exact Key-margin sign-flip cliff (exact rational/integer witness where $\delta K$ flips argmax logit sign $\Delta_{\mathrm{attn}}$ while identical-norm $\delta V$ preserves linear convex combination),
  3. Exact Walsh–Hadamard orthogonality / inner-product preservation ($H_d^\top H_d = d I_d$ for $d \in \{2,4,8,16\}$ & inductive Sylvester doubling),
  4. Bit-exact `K8V4` nibble pack/unpack round-trip bijection.

## Shipping, Hygiene & Reporting
1. Open clean add-only PR to `Moissanite-Labs/silikernels` (`apros` prose per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, zero internal IDs/host paths/AI vendor names, full `SHA256SUMS` + NVML telemetry + exact honest kill-gate table).
2. Wait for GitHub Actions CI GREEN, run blinded European `vibe` (`mistral-large-4-0`) RO audit (`PASS`), fix any minors + re-verify CI GREEN, purge snapshot & `/var/tmp`.
3. Verify `brev ls` is empty (`0` instances), log spend + SHA-256 in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` & write compact `<= 30L` digest `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_BREV_SM120_PEAR_K8V4_6_DEC14.md`.
4. Return a compact `<= 12L` `[done]` message with PR URL, head SHA, CI count, Lean theorem count, exact `KG-1/2/3` verdicts, Brev `$` spend (`brev ls = 0`), and blinded EU audit verdict.
