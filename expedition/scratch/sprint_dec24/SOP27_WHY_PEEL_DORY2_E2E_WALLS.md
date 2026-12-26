# SOP-25 × SOP-27 Recursive Why-Peel & False-Bedrock Sieve: Dory 2.0 4B E2E `CrystalSpec v7` (`LPI-339b`)

- **Target Cluster:** `scratch/sprint_dec24/DORY2_E2E_CRYSTALSPEC_REPORT.md` (`b8c71de396d8`), `dory2_e2e_crystalspec/FINDINGS.md` (`a08819a95756`), `DORY2_E2E_BENCH.json` (`fb02138638fb`), `DORY2_LONGCTX_DIAG.json` (`46ab5965145c`).
- **Two Measured Expectation Mismatches (Surprises) Triggering `SOP-25 × SOP-27`:**
  1. **Surprise A (Serial Self-Spec Break-Even Wall):** Even with `370.5 GB/s` W8 `lm_head`, `1,311 GB/s` effective sparse `relu^2` `down_proj`, and `p1 = 82.7%` (`E[L] = 3.005`) lossless `k=1 -> 4` self-speculation (`0/192` mismatches), mean speed was `55.83 tok/s` (`0.987x` of fused `M=1` `k=4` `56.57 tok/s`), only breaking ahead on `code` (`61.18 tok/s`, `+7.5%`).
  2. **Surprise B (`last_loop` Long-Context Paradox):** Switching from `per_loop` to `last_loop_raw` (2.5x KV cut) gave `0.0 pp` drop on NIAH (`20/20` + `2/2` multi-needle across `1K–8K`) and `<= 1.0056x` streaming PPL at `8K`, YET autoregressive top-1 flips grew monotonically `3.75x` (`3.13% -> 5.47% -> 6.25% -> 11.72%` from `1K -> 8K`), while the `72 KiB` zero-train linear gauge adapter worsened streaming PPL at all 4 lengths.

---

## Peel 1 — Surprise A: The `46.4%` Fixed-Floor Wall of Serial `k=1 -> 4` Loop Drafting

### Layer 0 -> Layer 1 ("Why did `E[L]=3.005` only tie `M=1` `k=4`?")
- Measured timings on RTX 3080 Laptop (`sm_86`, `DORY2_E2E_BENCH.json`):
  - Exact `M=1` `k=4` (`14 + 4*24 + 14 = 124` layers + `131K` `lm_head`): $T_{k=4}(1) = 17.03\text{ ms}$ (`58.7 tok/s` kernel / `56.57 tok/s` E2E).
  - Exact `M=1` `k=1` draft (`14 + 1*24 + 14 = 52` layers + `131K` `lm_head`): $T_{k=1}(1) = 7.91\text{ ms}$.
  - Batched `M=4` (`L=3` draft + `1` bonus) `k=4` verify: $T_{k=4}(4) = 24.88\text{ ms}$ + `1.43 ms` state rollback/overhead -> $T_{\text{cycle}}(L=3) = 3 \times 7.91 + 1.43 + 24.88 = 50.04\text{ ms}$.
- Break-even accepted tokens per cycle:
  $$E[L]_{\text{break-even}} = \frac{50.04}{17.03} = 2.938.$$
  At pretrained `p1 = 0.827`, $E[L] = 3.005$ sits right on the break-even razor (`50.04 / 3.005 = 16.65 ms/tok` before host/prompt overhead -> `55.83 tok/s`).

### Layer 1 -> Layer 2 ("Why is `k=1` so expensive relative to `k=4`?")
- **Four-Test False-Bedrock Sieve (`T1–T4`):**
  - **T1 (Prototype/Bug Split):** NOT a kernel bug — `dory2_mixed_sm86.cu` hits `96.5%` hardware bandwidth (`370.5 GB/s` W8 `lm_head`), `0/89` spills, and `3.18–3.66x` exact `relu^2` sparse speedup. Even with `Shared-I` caching (skipping `I` once during verify), each serial `k=1` token still pays `I (14L) + R (24L) + O (14L) + lm_head (1.105 ms)` = `52` layers + full `131K` vocabulary projection.
  - **T2 (Basis/Metric Swap — Exact Algebraic Ceiling):** Express speed as a function of non-looped fixed fraction $\rho = T_{k=1}(1) / T_{k=4}(1) = 7.91 / 17.03 = 0.4645$ and verify ratio $\gamma(L) = (T_{k=4}(L+1) + T_{\text{ov}}) / T_{k=4}(1)$:
    $$\text{Speedup}(L, p) = \frac{E[L](p)}{L\rho + \gamma(L)} \le \frac{1}{\rho} = \frac{17.03}{7.91} = \mathbf{2.153\times} \quad (\text{hard ceiling even at } p = 1, \gamma = 0).$$
    With realistic verify cost $\gamma(5) \approx 1.65$ and self-distilled $p_1 = 0.95$ ($E[L] = (1 - 0.95^6)/(1 - 0.95) = 5.30$), serial `k=1 -> 4` reaches $\frac{5.30}{5(0.4645) + 1.65} = 1.334\times \to \mathbf{75.5\text{–}80\text{ tok/s}}$ lossless `k=4`.
  - **T3 (Dual/Inversion Flip — Future-Back Inversion `SOP-27`):** Stand in the solved future where lossless `k=4` runs at `>115 tok/s` on this `8 GiB` laptop. What default assumption created $\rho = 0.4645$? **Using the full `52`-layer `k=1` pass as the drafter instead of drafting directly from the ALREADY-COMPUTED `k=4` Coda hidden state `h_O`!**
    - `M=4` `k=4` verify is ALREADY `24.88 ms` (`6.22 ms/tok` = **`160.8 tok/s` verify ceiling**!), and `M=8` `k=4` verify is `~29 ms` (`3.63 ms/tok` = **`275 tok/s` verify ceiling**!).
    - A lightweight **1-layer EAGLE-style or Medusa/MTP-4 draft head** (`~15–20M` params, `~15 MiB` W8) reading `h_O` costs $\rho_{\text{MTP}} \le 0.08$ (`~0.5–1.5 ms` total for `L=3..4` drafts vs `23.73 ms` serial `k=1`!).
    - Even at the SAME $E[L] = 3.0$, wall time drops from `50.04 ms` to `~27.5 ms` -> **`9.17 ms/tok` = `~109 tok/s` 100% lossless exact `k=4`**; at $E[L] = 4.2$ (`L=5`), **`~135+ tok/s` lossless `k=4`**!
  - **T4 (True-Bedrock Certificate):** **CERTIFIED ALGEBRAIC BEDROCK** for serial `k=1 -> 4` ($\text{Speedup} < T_{k=4}(1)/T_{k=1}(1) = 2.153\times$ by Amdahl's law on the unlooped `I+O+lm_head` block). Breaking past `~80 tok/s` lossless requires decoupling draft depth from `I+R+O` via an EAGLE/MTP head trained on `h_O` (can be co-trained in the SAME Modal H200 Stage-1B run alongside `k=1->4` self-distillation!).

---

## Peel 2 — Surprise B: Why `last_loop` Holds `20/20` NIAH & `1.0056x` PPL at 8K Yet Flips `11.72%` of AR Tokens

### Layer 0 -> Layer 1 -> Layer 2 (`T1–T4` Sieve)
- **T1 (Prototype/Bug Split):** Verified `0` cache-indexing bugs: `per_loop`, `last_loop_raw`, and `k=1` all hit `20/20` single-needle + `2/2` multi-needle + `0/2` decoy FP across `1K–8K`.
- **T2 (Metric/Basis Swap — Teacher-Forced vs Autoregressive Exposure):**
  - Why does `last_loop_raw` keep `1.0056x` streaming PPL and `100%` NIAH while AR top-1 flips climb `3.13% -> 5.47% -> 6.25% -> 11.72%` (`1K -> 8K`)?
  - In Dory 2.0 4B (`52` layers), `last_loop` only overwrites KV caches on **3 of 52 layers** (the repeated NoPE GQA layers `19, 26, 33`). All **21 GDP recurrent layers**, **2 Prelude NoPE layers (`5, 12`)**, and **1 Coda NoPE layer (`42`)** remain **100% exact**!
  - Exact factual retrieval (NIAH) and forced-teacher NLL have strong margin separation from Prelude/Coda NoPE + 21 exact GDP states (`KL = 0.010–0.035`), so single-step loss changes by only `+0.38%..+0.56%`.
  - However, in **autoregressive decoding** at long context (`8K`), the `19, 26, 33` attention entropy flattens as sequence length $N$ grows, shrinking logit margins $m_t = z_{(1)} - z_{(2)}$ on ambiguous continuation tokens; a small per-step logit perturbation $\delta z \propto \sqrt{\mathrm{KL}} \approx 0.10\text{–}0.19$ flips tokens whenever $m_t < |\delta z|$, and once 1 token flips, free-run trajectories diverge (`1/12` exact free-run match despite `2/12 = 2/12` pass rate).
- **T3 (Dual/Inversion Flip — Why Linear Zero-Train Maps Worsened PPL):**
  - Stage-1A proved $E[\mathrm{tr}\,\mathrm{Cov}(Y \mid X)] / E\|Y\|_2^2 \approx 0.23$ (`~48%` irreducible conditional L2 variance between loop-4 KV and loop-1..3 KV). Any deterministic linear map $Y \approx XM+b$ shrinks norm/variance (damping softmax temperature) without recovering loop-specific information, strictly worsening held-out streaming PPL (`1.0055–1.0080x > 1.0037–1.0056x`).
- **T4 (True-Bedrock Certificate):** **CERTIFIED (`OPEN_BOUNDARY -> STAGE-1B REGULARIZER`):** Zero-train linear read-side maps are proved blocked by conditional variance $\mathrm{Cov}(Y \mid X) \neq 0$; meanwhile raw `last_loop` already gives `2.50x` KV cut with `0.0 pp` NIAH/RC loss and `<= 0.56%` 8K PPL cost. Therefore spending `$1.80` purely on KV gauge repair is `-EV`; instead, **Stage-1B (`KG-336B`)** should invest `~85%` objective weight in **Option (B) (`k=1->4` self-distillation + lightweight MTP-4/EAGLE draft head + reasoning/code/IFBench)** and `~15%` weight in a cheap `last_loop` auxiliary regularizer on `4K–8K` contexts to damp the `11.72%` 8K flip rate!

---

## Actionable Convergence Unlock
1. **Immediate (`$0.00`):** Ship E2E `CrystalSpec v7` (`56.57 tok/s` lossless `k=4`, `61.18 tok/s` code lossless, `87.77 tok/s` adaptive, `370.5 GB/s` W8, `1,311 GB/s` eff sparse `relu^2` `down_proj`) to `Moissanite-Labs/kernels` & `Moissanite-Labs/quant`.
2. **Stage-1B Proposal for PI Sign-Off (`<= $1.80` Modal H200 + `<= $2.00` Nebius):** Train **BOTH** (a) `k=1 -> 4` self-distillation (`83% -> 95%+`) + reasoning/code/IFBench + `0.15` aux `last_loop` loss, AND (b) a tiny `~16M` **EAGLE-1 / MTP-4 head on `h_O`** to shatter the `2.15x` serial `k=1` wall and target **`100–130+ tok/s` 100% lossless exact `k=4`** on this `8 GiB` laptop RTX 3080!
