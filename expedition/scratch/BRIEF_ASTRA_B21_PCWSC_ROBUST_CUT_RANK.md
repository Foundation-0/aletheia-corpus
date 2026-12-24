VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: Live SmolLM2-135M modular-wrap (2^q Z) + low-rank (2^-b Z) KV-cache and weight quantizer + exact-Q thm:robust-cut-rank bitwidth-x-rank Pareto frontier auditor + strict C11 kernel added in-place to Moissanite-Labs/pc-wsc PR #12 with full CI green
WHY_FRONTIER_ULTRA: Directly operationalizes OpenAI's Dec 12 Arithmetic-tensor-geometry theorem (thm:robust-cut-rank + prop:Abridge, Y = Z + G + E with modular-wrap lattice G in 2^q Z) on a live pretrained transformer (SmolLM2-135M), pitting modular-wrap outlier folding against Build 17's state-of-the-art Centered Hadamard and Centered KIVI at matched bits-per-element with exact-Q lower-bound Pareto auditing and C11 execution
ANTI_ROTE_CONFIRMATION: Zero rote Lean codification and zero re-verification of OpenAI's proofs (treat Arithmetic-tensor-geometry as verified upstream bedrock); 100% live LLM quantization engineering, C11 kernel throughput, exact-Q Pareto lower-bound auditing, and honest WIN/OBSTRUCTION telemetry on real SmolLM2-135M activations and weights

# Build 21 — `thm:robust-cut-rank` Modular-Wrap ($2^q\mathbb{Z}$) + Low-Rank Quantizer & Exact Pareto Frontier Auditor on Live `SmolLM2-135M` (`Moissanite-Labs/pc-wsc#12`)

## Hard Constraints & Context
- **Worktree (in-place PR update):** `[REDACTED_SECRET:unix_home_path]/Projects/pc-wsc-rope-dpcm` (branch already tracking open `Moissanite-Labs/pc-wsc` PR `#12` — update PR `#12` in place, do NOT open a duplicate PR!).
- **Portal (READ-ONLY — NEVER edit inside portal):** `[REDACTED_SECRET:unix_home_path]/Projects/portal-openai-math/preprints/Arithmetic-tensor-geometry-December-11-2026/` and `[REDACTED_SECRET:unix_home_path]/Projects/portal-openai-math/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/`.
- **CRITICAL PI DIRECTIVE — ZERO PROOF RE-VERIFICATION:** OpenAI's Dec 12 theorems are already verified upstream. **DO NOT spend time re-verifying or formalizing OpenAI's proofs in Lean!** Extract the verbatim inequality (`thm:robust-cut-rank`, `prop:Abridge`) and operationalize it directly on real `SmolLM2-135M` tensors!
- **Existing Baseline Already in Repo (`pc-wsc#12`):**
  - Build 17 (`1c967442`) established on real `SmolLM2-135M` (offline local HF cache via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`):
    - Static `k_bias` carries `79.89%` of pre-RoPE key energy; subtracting `k_bias` drops 2-bit joint-KV `Hadamard` KL by `-78.1%` (`0.5988 -> 0.1311`, PPL `31.18 -> 18.74`), beating stock `KIVI` (`0.1575` KL / `19.54` PPL), while `Centered KIVI` beats stock `KIVI` `6/6` (`-19.6%` 2-bit KL).
  - Reuse the repo's exact offline `SmolLM2-135M` loading/evaluation protocol (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, peak RSS `< 1.3 GiB`, `WEIGHTS=0`).
- **Hygiene & Prose:**
  - CPU-only (`CUDA_VISIBLE_DEVICES=""` ALWAYS; RTX 3080 has hardware fault — NEVER touch CUDA).
  - Keep peak RSS `< 1.3 GiB` (host `MemAvailable ~2.0 GiB`).
  - `WEIGHTS=0`, `0` secrets, `0` `/home/<user>` paths, `0` internal tracking IDs (`LPI-*`, `B21`, `B17`, `SOP-*`, `CS-*`, `Track S*`, `AUDIT-*`) in committed files or PR comments.
  - Natural, direct, honest engineering prose (British or clean concise style, no hype or stock filler).

## Concrete Deliverables (Clean New Subdirectory e.g. `robust_cut_rank/` inside `Moissanite-Labs/pc-wsc`)

### 1. Exact-$\mathbb{Q}$ `thm:robust-cut-rank` Bitwidth $\times$ Rank Pareto Auditor
- Read `thm:robust-cut-rank` and `prop:Abridge` verbatim from `[REDACTED_SECRET:unix_home_path]/Projects/portal-openai-math/preprints/Arithmetic-tensor-geometry-December-11-2026/` (and `Adelic-comparison` if `prop:Abridge` lives there; cite exact theorem numbers, filenames, and formulas in `REPORT.md`).
- Implement a 0-shared-code exact-$\mathbb{Q}$ (`fractions.Fraction` / `int`) auditor that computes the theorem's exact bitwidth $\times$ rank lower-bound frontier ($Y = Z + G + E$, $Z \in 2^{-b}\mathbb{Z}$, $G \in 2^q\mathbb{Z}$, $\|E\|_F \le \epsilon\|Y\|_F$) AND tests tightness on both:
  1. Constructive synthetic extremal matrices (verifying the lower bound is never violated and measuring tightness ratio), and
  2. Real `SmolLM2-135M` layer weight matrices (`q_proj`, `k_proj`, `v_proj`, `o_proj`, `gate_proj`, `up_proj`, `down_proj` across early/mid/late blocks) AND real centered KV-cache activation matrices (after `k_bias` subtraction), auditing how far standard RTN, Hadamard, KIVI, and our modular-wrap quantizer sit from the `thm:robust-cut-rank` information-theoretic Pareto floor!

### 2. Live Modular-Wrap ($2^q\mathbb{Z}$) + Low-Rank / Centered Residual Quantizer (C11 + PyTorch)
- The core insight of $Y = Z + G + E$ ($Z \in 2^{-b}\mathbb{Z}$, $G \in 2^q\mathbb{Z}$): instead of letting heavy-tailed outlier channels blow up the scale factor of an entire quantization group, **fold/wrap large entries onto the coarse lattice $G \in 2^q\mathbb{Z}$ (stored via ultra-sparse index/value or low-rank/bit-packed integer multiples of $2^q$)** so the wrapped remainder $Y - G$ has strictly bounded dynamic range $[-2^{q-1}, 2^{q-1}]$ and quantizes cleanly onto the fine $b$-bit grid $Z \in 2^{-b}\mathbb{Z}$!
- Design and implement **BOTH**:
  1. **Strict C11 (`-std=c11 -O3 -Wall -Wextra -Werror`, ASan/UBSan clean) Modular-Wrap Pack/Unpack & Dequantized MatVec/Attention Kernel**, benchmarked in GB/s and ns/element against standard uniform group-quant and Hadamard-quant kernels, verifying numerical max abs error `< 1e-13` (float64) / `< 1e-6` (float32) against a 0-shared-code exact-$\mathbb{Q}$ reference!
  2. **Matched-BPW Live `SmolLM2-135M` Benchmark (Crucial: Fair Effective Bits-Per-Element Accounting!):**
     - Account for EVERY SINGLE BIT of overhead (scales, zero-points, wrap-quotient indices/CSR/bitmask + wrap values, low-rank factors if used — zero hidden bits!).
     - Evaluate on real `SmolLM2-135M` (using the exact same deterministic held-out text slices as PR `#12`'s existing benchmark):
       - **(A) Live 2-bit & 3-bit KV-Cache Quantization:** Compare `Modular-Wrap` and `Centered + Hadamard + Modular-Wrap` against `Stock KIVI`, `Centered KIVI`, `Stock Hadamard`, and `Centered Hadamard` at **matched effective bits-per-element** (`KL divergence`, `PPL`, `Top-1 agreement`, and C11 pack/unpack latency).
       - **(B) Live 2-bit / 3-bit / 4-bit Weight Quantization (`SmolLM2-135M` projections):** Compare `Modular-Wrap` and `H_a`-aware `Modular-Wrap` against group-RTN and Hadamard-RTN at **matched effective bpw** (`KL`, `PPL`, Frobenius error).
     - **Brutal Honesty Mandate:** Report cleanly whether `Modular-Wrap` yields a real **WIN** at matched effective bpw on KV-cache and/or weights, OR an **OBSTRUCTION** (e.g., if wrap-metadata bit overhead eats the dynamic-range gain after centering+Hadamard already Gaussianizes activations!) — and identify the exact kurtosis / outlier-sparsity threshold $\kappa^*$ where modular-wrap crosses over into a net win!

## Verification, PR Update & Receipt Requirements
1. Pass all existing `pc-wsc#12` tests PLUS comprehensive new tests under all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s in production/oracle code, `PYTHONDONTWRITEBYTECODE=1`).
2. Pass strict C11 (`-std=c11 -O3 -Wall -Wextra -Werror`) AND full `-fsanitize=address,undefined` runs.
3. Run `aletheia audit-check --safety-scan .` (or hygiene check), verify `0` secrets, `0` `/home/<user>` paths, `0` internal IDs, `WEIGHTS=0`, peak RSS `< 1.3 GiB`.
4. Commit cleanly, push to `Moissanite-Labs/pc-wsc` PR `#12` (in-place update + concise natural-prose PR comment summarizing the new results), and wait until all GitHub Actions CI checks pass (`gh pr checks`).
5. Write a compact receipt (`<=30 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B21_PCWSC_ROBUST_CUT_RANK_DEC12.md` with PR URL, commit SHA, CI status, verbatim `thm:robust-cut-rank` formula + paper ref, exact matched-bpw `SmolLM2-135M` KV & weight tables (KL, PPL, effective bpw, C11 throughput, Pareto gap), explicit WIN/OBSTRUCTION verdict + kurtosis crossover $\kappa^*$, and 2 next follow-ups.
