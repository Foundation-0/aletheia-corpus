# Exact-$\mathbb{Q}$ Tomography of `Moissanite-Labs/siliquant` Gemma 3 12B (`ba5ec5a6`) & Partial Gemma 4 E4B (`4f1d31a8`)

- **Scope:** Strictly read-only pure-`int`/`Fraction` audit of `Moissanite-Labs/siliquant` (`origin/exp/gemma-ball-results @ 4f1d31a89501f857afa2e66434afe431dedeb99c` and `origin/main @ 6ca7a394488517bbea8e224c29090bef7a648098`), covering all **`146` raw JSONL rows** (`270M` `34` + `1B` `34` + `4B` `34` + `12B` `34` + `E4B-partial` `8` + `E4B-bridge` `2`), `PREREG.md` (`P1..P10`), `#69` (`d1799b1` / `ccf045d`), `#75` (`6ca7a39`), and `#76` (`HANDOFF.md` @ `5ebac64`).
- **Arithmetic & Verification Method:** Every ratio, percentage reduction, quadrature-SE $z$-statistic (via exact $z^2 \in \mathbb{Q}$ and integer `isqrt`), tie-exact Spearman $\rho^2 \in \mathbb{Q}$, geometric-mean log-convexity ratio $G^2/K_{4.5}^2$, and `ln_bounds_exact` artanh iso-KL enclosure (`width < 5e-25`) was computed directly from raw JSONL decimal tokens parsed with `parse_float=Fraction` (zero IEEE-754 float intermediates in exact comparisons).
- **Epistemic Taxonomy (`N0` vs. `N1`):**
  - **`N0` (Pinned Upstream Measurements & Prior Art):** Raw `146` M1 Max JSONL rows on `exp/gemma-ball-results` (runner `ca10cda`), `PREREG.md` (`#47`), `#69` runner fixes, `#75` report text (`site/results.html`, `docs/index.html`), `#76` `HANDOFF.md`, and classical lattice/information-theoretic identities ($E_8$, $H_8$, Shannon $20\log_{10} 2\,\text{dB/bit}$, Two-Part MDL, Rosen 1983 corresponding states).
  - **`N1` (Exact-$\mathbb{Q}$ Synthesis & Diagnostic Findings):** Complete 4-scale (`270M -> 1B -> 4B -> 12B`) exact-$\mathbb{Q}$ `P1..P10` and rate-distortion scaling synthesis; certification of **`P5`'s first WikiText falsification at `12B` (`53.74% < 70%`)**; full `16/16` numerical cross-check of `#75`; forensic quantification of `ca10cda`'s `86`-tensor contamination floor and `36`-matrix unread-KV crash on `E4B-partial`; proof that `12B` breaks `HBG128`'s `3/3` PPL advantage so plain `EBG128` dominates `HBG128` across KL, PPL, and Wiki Top-1 (and even beats calibrated `Q4_K_M-imat` on raw KL, provisional on `token_embd.weight`); and quantitative transfer predictions for `siliquant#77` (`A_8 -> A_16 -> A_32`) and `siliquant#72` (`Inkling-2-Mini`).
- **Mandatory Provisional Caveats:**
  1. **Stock `token_embd.weight` BF16$\to$F16 mismatch (`4B` & `12B`):** Under legacy runner `ca10cda`, all `file:*` stock arms on `4B` and `12B` report `other_tensors_that_differ = ["token_embd.weight"]`, whereas all ball arms copy `BF16` unchanged (`other_tensors_that_differ = []`). All `4B` and `12B` ball-vs-stock comparisons are **provisional** pending tensor-matched stock reruns on `#69` (`ccf045d` / `d1799b1`). All ball-vs-ball findings (`P3`, `P4`, `P5`, `P6`, `P8`, `P9a`, `HBG` vs. `EBG` vs. `ZBG`, log-convexity) are **100% stock-independent and unconfounded**.
  2. **Stock `86`-tensor contamination (`E4B-partial`):** All `3` stock arms in `gemma-4-E4B-it-partial` have `86` differing non-block tensors (including `per_layer_token_embd.weight`, `37.6%` of E4B weights) and MUST NOT be used for `P1`/`P2` claims.
  3. **Statistical & scope boundaries:** Combined quadrature SE ($\Delta / \sqrt{\mathrm{SE}_1^2 + \mathrm{SE}_2^2}$) is a marginal summary, not a paired significance test; `bpw` and iso-KL savings measure quantized block matrices only (not whole-model file size or serving throughput); `gemma-4-E4B-it-bridge` uses a `Q8_0` reference on `eval.txt` and is kept strictly separate from BF16 rows.

---

## Executive Summary of Key Discoveries

1. **First WikiText Falsification of `P5` at `12B` (Stock-Independent):** Random-token imatrix (`hZBG128:b560s16~rand`) retention of real-text imatrix KL gain decays monotonically across all four Gemma 3 scales on WikiText — **`90.79%` (`270M`) $\to$ `85.25%` (`1B`) $\to$ `78.74%` (`4B`) $\to$ `53.74%` (`12B`)** — crossing below the preregistered `70%` floor for the first time (`0.045139` vs. `0.037095`, `+21.68%` KL penalty, **`+3.6747` SE**), and also remains below `70%` on Python (`65.00%`). At `12B`, activation geometry becomes genuinely input-distribution-dependent.
2. **`12B` Validates Within-Phase Extrapolation (`Track S34` `CS-20`) & `#75` (`16/16` Exact):** `12B` `file:Q4_K_M` (`4.8076 bpw`) classifies cleanly into zero-fallback `5 Q4_K + 2 Q6_K`, staying inside the same phase as `4B` (`4.8151 bpw`). Provisional `P1` strengthens to **`-24.03%` Wiki KL (`+5.2320` SE)** and **`-17.59%` Py KL (`+1.5165` SE, `< 2` SE)** at `-0.3050 bpw`; `P2` remains strongly reversed (`-26.07%` Wiki [`+7.3458` SE], `-36.66%` Py [`+2.8394` SE]). Every single one of `#75`'s `16` published figures matches exact-$\mathbb{Q}$ replay (`10.6406%` / `8.8816%` log-linear iso-KL savings with `width < 5e-25`).
3. **Plain `EBG128` Dominates `HBG128` Across All Metrics at `12B` — and Beats Calibrated `Q4_K_M-imat` Uncalibrated (Provisional):** At identical `-25.585 dB` weight MSE (`max |EBG - HBG| = 0.000366 dB` across all `7` weight kinds), `HBG128` again hurts KL (`+4.24%` Wiki, `+6.62%` Py) and **loses its `270M/1B/4B` WikiText PPL advantage (`8.751 > 8.665`)**, so plain `EBG128:b560s16` (`4.4999 bpw`, zero imatrix) beats `HBG128` on KL, PPL, and Wiki Top-1 simultaneously — and provisionally edges out calibrated `file:Q4_K_M-imat` (`4.8076 bpw`) on **both** WikiText (`0.047357 < 0.048831`, `-3.02%`) and Python (`0.026768 < 0.028232`, `-5.19%`).
4. **Forensic Diagnosis of `Gemma 4 E4B` (`4f1d31a8`, `ca10cda`):** All `3` stock arms suffer an **`86`-tensor non-block mutation** (`token_embd.weight` BF16$\to$F16, unprotected `per_layer_token_embd.weight` quantized by `llama-quantize`, and `84` `blk.{0..41}.{inp_gate,proj}.weight` forced to `f32`), adding an estimated `~0.03–0.04` nat WikiText KL contamination floor that anomalously inverts `ZBG128 / Q4_K_M-imat` to **`0.8600`** (`0.083364 < 0.096932`, `+4.7269` SE) vs. `1.12–1.27` on clean Gemma 3 runs and compresses `Q4_K_M-imat`'s imatrix gain from `~34%–42%` to `24.26%`. Row `9` (`hZBG128:b560s16`) then crashed with `KeyError: 'blk.24.attn_k.weight.in_sum2'` on E4B's `36` unread KV-sharing matrices (`blk.24..41` `attn_k`/`attn_v`, `55,050,240` weights = `1.3953%` of block weights). Both bugs are fixed in `#69` (`d1799b1` / `ccf045d`).

---

## Q1 — `270M -> 1B -> 4B -> 12B` Scaling Trajectory, `P1..P10` & `#75` Verification

### 1.1 Exact-$\mathbb{Q}$ `PREREG.md` (`P1..P10`) Ledger Across All 4 Gemma 3 Scales

All two-sided $2$-SE verdicts are decided strictly on exact $z^2 = (\Delta \mathrm{KL})^2 / (\mathrm{SE}_1^2 + \mathrm{SE}_2^2) \ge 4$ (`+` favors arm A < arm B; `P1` and `P2` on `4B`/`12B` are **provisional** due to `token_embd.weight`).

| Prereg | Exact Comparison / Criterion | `270M` (F16, clean) | `1B` (F16, clean) | `4B` (BF16, stock prov.) | `12B` (BF16, stock prov.) |
|---|---|---|---|---|---|
| **P1** | `hZBG128:b560s16 < file:Q4_K_M-imat` ($\ge 2$ SE, Wiki) | **HOLD** Wiki `-17.03%` (`+5.87` SE); Py `+14.10%` (`-1.38` SE) | **FAIL** Wiki `+15.78%` (`-2.97` SE); Py `+17.58%` (`-1.24` SE) *(5.48 bpw fallback)* | **HOLD*** Wiki `-18.91%` (`+3.79` SE); Py `-25.40%` (`+2.31` SE) | **HOLD*** Wiki **`-24.03%` (`+5.23` SE)**; Py `-17.59%` (`+1.52` SE, `<2` SE) |
| **P2** | `ZBG128:b560s16 > file:Q4_K_M` (Wiki) | **HOLD** `+26.82%` (`-9.50` SE) | **HOLD** `+26.41%` (`-5.66` SE) | **REVERSED*** `-25.58%` (`+6.11` SE Wiki; `-35.51%`, `+3.57` SE Py) | **REVERSED*** **`-26.07%` (`+7.35` SE Wiki)**; **`-36.66%` (`+2.84` SE Py)** |
| **P3** | `hZBG128 < ZBG128` on **both** texts ($\ge 2$ SE) | **HOLD** Wiki `-60.97%` (`+31.45`); Py `-51.99%` (`+7.15`) | **HOLD** Wiki `-44.78%` (`+13.04`); Py `-39.42%` (`+3.74`) | **HOLD** Wiki `-36.37%` (`+8.39`); Py `-25.90%` (`+2.15`) | **PARTIAL** Wiki `-31.92%` (`+7.59` SE); Py `-23.00%` (**`+1.9463` SE**, `<2` SE) |
| **P4** | `hZBG128+K10 < hZBG128` both texts ($\ge 2$ SE) | **FAIL** Wiki `-2.40%` (`+0.69`); Py `-3.39%` (`+0.34`) | **FAIL** Wiki `-0.90%` (`+0.19`); Py `+0.30%` (`-0.02`) | **FAIL** Wiki `+0.03%` (`-0.004`); Py `+1.12%` (`-0.08`) | **FAIL** Wiki `-1.26%` (`+0.22`); Py `+0.73%` (`-0.06`) |
| **P5** | `hZBG128~rand` retains $\ge 70\%$ of real-imat gain (Wiki) | **HOLD** `90.79%` Wiki (`96.59%` Py) | **HOLD** `85.25%` Wiki (`99.72%` Py) | **HOLD** `78.74%` Wiki (**`8.46%` Py**) | **FAIL** **`53.74%` Wiki** (`z=+3.67` SE real vs. rand); **`65.00%` Py** |
| **P6** | `ZBG128+K10 < ZBG128` ($\ge 2$ SE or $\ge 5\%$ cut, Wiki) | **FAIL** `-1.08%` (`+0.45` SE) | **FAIL** `-1.48%` (`+0.37` SE) | **FAIL** `-2.86%` (`+0.59` SE) | **FAIL** `-4.9134%` (`+1.16` SE; Py `-4.70%`, `+0.36` SE) |
| **P7** | `E4B` `Q8_0` bridge `VE832:16` within $\pm 0.002$ of `0.0747` | N/A | N/A | N/A | **HOLD (E4B bridge):** `0.074682 ± 0.002264` (`-0.000018`) |
| **P8** | `hZBG:b624 < hZBG:b560` ($\ge 2$ SE) & rank `#1` | **HOLD** Wiki `-51.88%` (`+18.71`); Py `-44.66%` (`+5.22`), `#1` | **HOLD** Wiki `-46.46%` (`+10.96`); Py `-48.88%` (`+4.63`), `#1` | **HOLD** Wiki `-47.16%` (`+9.28`); Py `-35.99%` (`+3.02`), `#1` | **HOLD** Wiki `-46.92%` (`+10.19`); Py `-57.80%` (`+5.82`), `#1` |
| **P9** | KL rises at ~4.0 bpw & `hZBG:b496 < Q4_0` ($\ge 2$ SE) | **HOLD** Wiki `-69.91%` (`+40.88`); Py `-67.66%` (`+11.94`) | **HOLD** Wiki `-56.57%` (`+22.43`); Py `-52.59%` (`+7.27`) | **HOLD*** Wiki `-41.41%` (`+11.77`); Py `-30.46%` (`+2.65`) | **HOLD*** Wiki `-41.54%` (`+12.78`); Py `-37.25%` (`+3.05`) |
| **P10** | Spearman $\rho \ge 0.90$ & zero top-1 inversion $> 0.2$ pp | Wiki **FULL HOLD** ($\rho=0.9926$, max `0.108` pp); Py $\rho=0.9755$, `4` inv (max `0.784` pp) | Wiki $\rho=0.9828$, `1` inv (`0.206` pp); Py $\rho=0.9706$, `6` inv (max `1.289` pp) | Wiki $\rho=0.9951$, `1` inv (`0.539` pp); Py $\rho=0.9497$, `5` inv (max `0.448` pp) | Wiki $\rho=0.9822$ (`213867/221680`), `2` inv (max `0.206` pp); Py $\rho=0.9381$ (`2295/2608`), `8` inv (max `1.064` pp) |

**Three Structural Scaling Trends Revealed by `12B`:**
1. **Real-Text Calibration Becomes Indispensable at `12B` (`P5` Breakdown):** Across `270M -> 1B -> 4B -> 12B`, the total imatrix cut `P3` narrows gracefully (`60.97% -> 44.78% -> 36.37% -> 31.92%` Wiki; `51.99% -> 39.42% -> 25.90% -> 23.00%` Py), **while the share of that gain recoverable from random tokens (`P5`) drops off a cliff on WikiText (`90.79% -> 85.25% -> 78.74% -> 53.74%`)**. Small Gemma models exhibit predominantly static, weight-induced column anisotropy (which random tokens excite almost as well as real prose); by `12B`, data-dependent semantic activation subspaces account for nearly half (`46.26%`) of the imatrix benefit.
2. **Loud-Column Keeping (`+K10`) Trends Upward Only Without Imatrix (`P6` vs. `P4`):** Uncalibrated `ZBG128+K10` improves WikiText KL monotonically with scale (`-1.08% -> -1.48% -> -2.86% -> -4.9134%`, `z = +1.1638` at `12B`, just `0.087` pp short of `P6`'s `5%` threshold, and `-4.70%` on Python), whereas calibrated `hZBG128+K10` (`P4`) stays flat (`-1.26%` Wiki, `+0.73%` Py, `|z| <= 0.22`), confirming that half-strength imatrix weighting already absorbs almost all `ffn_down` loud-column sensitivity at `12B`.
3. **Exact `P10` Top-1 Ties & Inversions on `12B`:** On `12B`, `hZBG128:b560s16` and `hZBG128:b560s16+K10` tie identically on `same_top` on both WikiText (`93.245%`) and Python (`96.022%`). Exact tie-adjusted rational $\rho^2$ passes $\rho \ge 9/10$ ($100\rho^2 \ge 81$) on both texts (`213867/221680 = 0.964756` Wiki; `2295/2608 = 0.879985` Py). The only `> 0.2` pp WikiText inversions are `ZB128@R:32` (`kl=0.034055`, `top1=93.039%`) vs. `hZBG128:b560s16[+K10]` (`kl=0.037095`/`0.036626`, `top1=93.245%`, gap `0.2060` pp — an uncalibrated `5.0`-bit arm beating a calibrated `4.5`-bit arm on KL while trailing slightly on Top-1). On Python (`8` inversions `> 0.2` pp), the largest is `file:Q4_K_M` (`kl=0.047703`, `top1=93.782%`) vs. `hZBG128:b496s16` (`kl=0.051410`, `top1=94.846%`, gap `1.0640` pp).

### 1.2 Exact Rate-Distortion Log-Convexity $K(b) = C\cdot 2^{-\alpha b}$, `Track S34` MDL & Rosen `CS-20`

| Model & Family | Text | `K(b496)` (~4.0) | `K(b560)` (~4.5) | `K(b624)` (~5.0) | Exact $G^2/K_{4.5}^2$ | $G/K_{4.5} - 1$ | $\mathrm{AM}/K_{4.5} - 1$ | Exact $K_{4.0}/K_{5.0}$ | Effective $\alpha$ (`bit^-1`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `270M hZBG128` | Wiki / Py | `0.150933` / `0.182747` | `0.076017` / `0.100806` | `0.036582` / `0.055786` | `0.955499` / `1.003235` | `-2.25%` / `+0.16%` | `+23.34%` / `+18.31%` | `4.12588` / `3.27586` | `2.0446` / `1.7118` |
| `1B hZBG128` | Wiki / Py | `0.110038` / `0.113014` | `0.057824` / `0.060526` | `0.030960` / `0.030943` | `1.018890` / `0.954576` | `+0.94%` / `-2.30%` | `+21.92%` / `+18.92%` | `3.55420` / `3.65233` | `1.8294` / `1.8687` |
| `4B hZBG128` | Wiki / Py | `0.131462` / `0.073431` | `0.071645` / `0.031101` | `0.037855` / `0.019908` | `0.969509` / `1.511327` | `-1.54%` / `+22.94%` | `+18.16%` / `+50.06%` | `3.47278` / `3.68852` | `1.7960` / `1.8829` |
| **`12B hZBG128`** | **Wiki / Py** | **`0.072152` / `0.051410`** | **`0.037095` / `0.023266`** | **`0.019691` / `0.009819`** | **`1.032489` / `0.932548`** | **`+1.61%` / `-3.43%`** | **`+23.79%` / `+31.58%`** | **`3.66421` / `5.23577`** | **`1.8734` / `2.3883`** |
| `270M ZBG128` | Wiki / Py | `0.396725` / `0.399249` | `0.194755` / `0.209988` | `0.097914` / `0.100498` | `1.024135` / `0.909939` | `+1.20%` / `-4.61%` | `+26.99%` / `+18.99%` | `4.05177` / `3.97271` | `2.0184` / `1.9900` |
| `1B ZBG128` | Wiki / Py | `0.213006` / `0.191363` | `0.104723` / `0.099914` | `0.052380` / `0.048834` | `1.017357` / `0.936111` | `+0.86%` / `-3.25%` | `+26.71%` / `+20.20%` | `4.06655` / `3.91864` | `2.0237` / `1.9702` |
| `4B ZBG128` | Wiki / Py | `0.215755` / `0.095986` | `0.112601` / `0.041972` | `0.058527` / `0.024128` | `0.995939` / `1.314649` | `-0.20%` / `+14.66%` | `+21.79%` / `+43.09%` | `3.68642` / `3.97820` | `1.8821` / `1.9920` |
| **`12B ZBG128`** | **Wiki / Py** | **`0.102231` / `0.052230`** | **`0.054484` / `0.030215`** | **`0.028865` / `0.014883`** | **`0.994068` / `0.851462`** | **`-0.30%` / `-7.73%`** | **`+20.31%` / `+11.06%`** | **`3.54169` / `3.50937`** | **`1.8243` / `1.8111`** |

- **Universal Strict Convexity (`16/16` Triples):** Across all `4` Gemma 3 scales, arithmetic interpolation strictly overestimates `b560` KL by **`+11.06%` to `+50.06%`**, whereas the geometric mean $\sqrt{K_{4.0}K_{5.0}}$ matches every single `8/8` WikiText triple within **`<= 2.25%`** (`12B`: `ZBG128` **`-0.30%`**, `hZBG128` **`+1.61%`**).
- **Shannon Weight-Error Slope (`12B`):** `ZBG128` weight error improves by **`6.0407 dB/bit`** (`6.0470` low / `6.0344` high, matching $20\log_{10} 2 \approx 6.0206\,\text{dB/bit}$ across `270M/1B/4B/12B` within `0.021 dB/bit`), while `hZBG128` improves by `5.7360 dB/bit` (slightly shallower because imatrix reweighting trades isotropic MSE for Hessian-aligned KL).
- **`Track S30` Band Classifier & `Track S34` Rosen `CS-20` Check on `12B`:** Applying `Track S30`'s exact rational dB thresholds (`-33.0 / -27.8 / -25.0 / -21.5 dB`) to `12B` `file:Q4_K_M` (`4.8076 bpw`) classifies **`attn_v = -28.659 dB` & `ffn_down = -28.662 dB` as `Q6_K`** and the remaining **`5` kinds (`[-22.860, -22.694] dB`) as `Q4_K`** (identical `5 Q4_K + 2 Q6_K` zero-fallback phase as `4B`, vs. `6/7` promoted on `270M/1B`; `file:Q4_0` classifies `7/7` as `Q4_0_or_lower`). Under `Track S34`'s Rosen `CS-20` gate, `4B -> 12B` satisfies **`ALLOW_EXTRAPOLATION`** (zero discrete fallback cliff, no discriminant sign flip), explaining why `ZBG128` vs. `Q4_K_M` (`-25.58% -> -26.07%` Wiki; `-35.51% -> -36.66%` Py), `EBG128` vs. `Q4_K_M` (`-37.68% -> -35.74%` Wiki), and `hZBG128` log-linear iso-KL savings (`10.05% -> 10.64%` Wiki) transfer cleanly from `4B` to `12B`.
- **`Track S34` Two-Part MDL Extension to `12B` ($N = 10,758,389,760$ active weights):**
  - **Strict Pareto Dominance ($\forall T \ge 0$, provisional on stock `token_embd`):** On `12B`, `ZBG128` (`-3.311 Gbits`), `EBG128` (`-3.310 Gbits`), and `hZBG128` (`-3.281 Gbits` vs. `Q4_K_M-imat`) all strictly dominate their stock counterparts on model bits **and** both WikiText & Python KL — and **uncalibrated `EBG128:b560s16` strictly Pareto-dominates calibrated `file:Q4_K_M-imat` (`-3.310 Gbits`, `-0.001474` Wiki nats, `-0.001464` Py nats)**.
  - **BF16 Break-Even Corpus & Optimal Bitrate Schedule (`T/N(b*) = 1 / (alpha * KL_nats(b*))`):** On `12B` WikiText, `hZBG128:b560s16` extends the `BF16` (`16 bpw`) two-part MDL break-even from `111.22` tok/param (`356.9B` tok on `4B`) to **`214.84` tok/param (`2.311T` tokens!)** vs. `158.87` (`1.709T`) for `Q4_K_M-imat` and `168.32` (`1.811T`) for uncalibrated `EBG128` (Python: `342.54` tok/param / `3.685T` tokens for `hZBG128`). The optimal bitrate schedule $b^*(T/N)$ on `12B` WikiText shifts rightward by `~2.1×` in tokens/param over `4B`: for `ZBG128` ($\alpha = 1.824341$), `b = 4.0 -> 5.36` tok/param (`57.7B` tok), **`b = 4.5 -> 10.06` tok/param (`108.2B` tok)**, `b = 5.0 -> 18.99` tok/param (`204.3B` tok); for `hZBG128` ($\alpha = 1.873402$), `b = 4.0 -> 7.40` (`79.6B`), **`b = 4.5 -> 14.39` (`154.8B`)**, `b = 5.0 -> 27.11` (`291.6B`).

### 1.3 Exact Number-by-Number Cross-Check of `#75` (`6ca7a39`: `site/results.html` & `docs/index.html`)

Using pure-$\mathbb{Q}$ `ln_bounds_exact` (`24`-term artanh, enclosure width `< 5e-25`) and integer `isqrt`, **all `16/16` published `12B` figures in `#75` are verified 100% exact**:

| `#75` Claimed Figure | Pure-$\mathbb{Q}$ Exact Value (from `ba5ec5a6`) | Match |
|---|---|:---:|
| Block bpw delta (`4.8076 - 4.5026 = 0.3050`) | `0.305010` bpw (`4.807566 - 4.502556`) | **EXACT** |
| `hZBG128` vs. `Q4_K_M-imat` KL cut (`24.0%` Wiki / `17.6%` Py) | `24.0339%` Wiki / `17.5900%` Py | **EXACT** |
| Quadrature SE ratios (`5.23` Wiki / `1.52` Py) | `+5.2320` Wiki / `+1.5165` Py | **EXACT** |
| Log-linear iso-KL block savings (`10.64%` Wiki / `8.88%` Py) | `10.640608%` (`b_log = 4.29601157`) / `8.881636%` (`b_log = 4.38057532`) | **EXACT** |
| Linear iso-KL block savings (`9.83%` Wiki / `8.18%` Py) | `9.825325%` (`b_lin = 4.33520681`) / `8.179110%` (`b_lin = 4.41434970`) | **EXACT** |
| Uncalibrated `ZBG128` vs. `Q4_K_M` cut (`26.1%` Wiki / `36.7%` Py) | `26.0723%` Wiki / `36.6602%` Py | **EXACT** |
| Calibrated geometric midpoint (`+1.61%` Wiki / `-3.43%` Py) | `+1.6115%` Wiki / `-3.4315%` Py | **EXACT** |
| Calibrated arithmetic midpoint (`+23.79%` Wiki / `+31.58%` Py) | `+23.7943%` Wiki / `+31.5847%` Py | **EXACT** |

---

## Q2 — Forensic Contamination & Crash Diagnosis of `Gemma 4 E4B` (`4f1d31a8`, Runner `ca10cda`)

### 2.1 Complete `8`-Row Partial Table (`gemma-4-E4B-it-partial`) & `2`-Row `Q8_0` Bridge (`gemma-4-E4B-it-bridge`)

Reference (`gemma-4-E4B-it` BF16): `42` layers, `294` total / `258` active block matrices, `3,945,267,200` total / `3,890,216,960` active weights (`55,050,240` unread KV weights = `1.3953%` of block weights); `ppl_base = 46.246893 ± 2.008706` (Wiki), `5.726917 ± 0.485677` (Py).

| Dataset / Text | Variant | `bpw` (all / act) | Mean KL ± SE | PPL | Top-1 | `W-err` dB (pool / act) | `other_tensors_that_differ` |
|---|---|---:|---:|---:|---:|---:|---|
| `partial` / Wiki | `file:Q4_0` | `4.5000` / `4.5000` | `0.219588 ± 0.004190` | `53.906` | `80.873%` | `-20.910` / `-20.896` | **`86` tensors** *(confounded)* |
| `partial` / Wiki | `file:Q4_K_M` | `4.8029` / `4.7995` | `0.127978 ± 0.002604` | `52.813` | `85.431%` | `-23.063` / `-23.046` | **`86` tensors** *(confounded)* |
| `partial` / Wiki | `file:Q4_K_M-imat` | `4.8029` / `4.7995` | `0.096932 ± 0.002213` | `51.845` | `87.480%` | `-22.945` / `-22.928` | **`86` tensors** *(confounded)* |
| `partial` / Wiki | **`ZBG128:b560s16`** | **`4.4998` / `4.4998`** | **`0.083364 ± 0.001828`** | `52.019` | **`88.333%`** | **`-24.927` / `-24.927`** | **`0` tensors (clean)** |
| `partial` / Py | `file:Q4_0` | `4.5000` / `4.5000` | `0.100641 ± 0.008237` | `5.830` | `91.204%` | `-20.910` / `-20.896` | **`86` tensors** *(confounded)* |
| `partial` / Py | `file:Q4_K_M` | `4.8029` / `4.7995` | `0.055701 ± 0.003888` | `5.836` | `93.501%` | `-23.063` / `-23.046` | **`86` tensors** *(confounded)* |
| `partial` / Py | `file:Q4_K_M-imat` | `4.8029` / `4.7995` | `0.044891 ± 0.003248` | `5.975` | `94.510%` | `-22.945` / `-22.928` | **`86` tensors** *(confounded)* |
| `partial` / Py | **`ZBG128:b560s16`** | **`4.4998` / `4.4998`** | **`0.039367 ± 0.003180`** | `6.042` | `94.454%` | **`-24.927` / `-24.927`** | **`0` tensors (clean)** |
| `bridge` (`Q8_0`) | `VE832:16` | `4.5000` / `4.5000` | `0.074682 ± 0.002264` | `7.903` | `91.559%` | `-22.550` / `-22.546` | `0` tensors (`P7` **PASS**: `-0.000018`) |
| `bridge` (`Q8_0`) | `VE8Z32:16` | `4.5000` / `4.5000` | `0.077252 ± 0.002314` | `7.710` | `91.608%` | `-22.519` / `-22.515` | `0` tensors (`+3.44%` vs. `VE832:16`) |

### 2.2 Dual Root-Cause Diagnosis (`ca10cda` -> `#69` `d1799b1` / `ccf045d`)

1. **Failure Mode A — `86`-Tensor Non-Block Contamination on All `3` Stock Arms:**
   - **Code Root Cause (`ca10cda` `run.py:731-740`):** `quantize_tensor_type_flags()` emitted only four hardcoded patterns (`^token_embd\.weight$=f16`, `per_layer_model_proj=f32`, `inp_gate=f32`, `\.proj\.=f32`), **omitting `per_layer_token_embd.weight` entirely** (`37.6%` of Gemma 4 E4B total parameters!). Thus `llama-quantize` quantized `per_layer_token_embd.weight` to Q4/Q6 while downcasting `token_embd.weight` (`BF16 -> F16`) and upcasting all `84` `blk.{0..41}.{inp_gate,proj}.weight` tensors (`BF16 -> F32`), leaving `86` mutated non-block tensors on every stock arm.
   - **Block Band Verification:** Applying `Track S30`'s band classifier to `E4B-partial` confirms the block matrices of `file:Q4_K_M` (`4.8029` all / `4.7995` active bpw) are cleanly in the normal `5 Q4_K + 2 Q6_K` band (`attn_v = -29.014 dB`, `ffn_down = -28.598 dB`, other 5 kinds `[-22.953, -22.608] dB`). Thus the anomaly is strictly non-block contamination, NOT a `270M/1B`-style `Q4_K_M` fallback.
   - **Exact Contamination Signature & Floor Estimate:** Compare uncalibrated `ZBG128` vs. stock ratios on normal-band Gemma 3 (`4B`, `12B`) against contaminated `E4B-partial`:
     - **`ZBG128 / Q4_K_M-imat`:** `1.2744` (`4B` Wiki), `1.0067` (`4B` Py), `1.1158` (`12B` Wiki), `1.0702` (`12B` Py) — **always `> 1.0`** on clean models. On `E4B-partial`, it **inverts to `0.8600` Wiki (`-14.00%`, `+4.7269` SE) and `0.8769` Py (`-12.31%`, `+1.2153` SE)**!
     - **`Q4_K_M-imat / Q4_K_M` (Imatrix Compression Ratio):** `0.5840–0.6626` (`34%–42%` KL cut) across all four Gemma 3 scales on WikiText (`0.5918–0.6406` on `4B/12B` Py). On `E4B-partial`, the cut collapses to **`24.26%` Wiki (`0.7574`) and `19.41%` Py (`0.8059`)** — the exact algebraic signature of an additive non-block KL floor $\delta_{\mathrm{PLE}}$ entering both `Q4_K_M` and `Q4_K_M-imat` equally: $(K_{\mathrm{imat}} + \delta_{\mathrm{PLE}})/(K_{\mathrm{plain}} + \delta_{\mathrm{PLE}}) \to 1$. Solving $(0.09693 - \delta)/(0.12798 - \delta) \approx 0.60\text{–}0.66$ yields a **provisional contamination floor estimate of $\delta_{\mathrm{PLE}} \approx 0.03\text{–}0.05$ nats on WikiText** (`~0.01–0.02` nats on Python), directly predicting that a clean `#69` (`ccf045d`) rerun will drop `E4B` `file:Q4_K_M-imat` Wiki KL from `0.096932` into the **`~0.055–0.070` range** (below uncalibrated `ZBG128 = 0.083364`, restoring normal `ZBG / Q4_K_M-imat > 1.0` order before `hZBG128` wins `P1`!).
   - **Clean `ZBG128` Anchor for Post-`#69` Rerun:** Because `ZBG128:b560s16` has `other_tensors_that_differ == []`, its `ca10cda` scores (`0.083364 ± 0.001828` Wiki, `0.039367 ± 0.003180` Py, `-24.927 dB`) serve as an exact reproducibility check for the fresh `ccf045d` E4B run.
2. **Failure Mode B — Row `9` Crash (`KeyError: 'blk.24.attn_k.weight.in_sum2'`):**
   - **Architecture & Code Root Cause (`ca10cda` `run.py:468`):** Gemma 4 E4B shares KV caches from earlier layers into layers `24..41` (`18` layers $\times$ `{attn_k, attn_v}` = **`36` unread matrices**, `55,050,240` weights = `12.2449%` of block matrices, `1.3953%` of block weights). During `llama-imatrix`, those `36` matrices are never multiplied, so their `.in_sum2` keys are absent from the imatrix GGUF. On arm `#5` (`hZBG128:b560s16`), `_column_weights()` executed `im[name + ".in_sum2"]` unconditionally and threw `KeyError: 'blk.24.attn_k.weight.in_sum2'`.
   - **Verified `#69` Fix (`d1799b1` / `ccf045d`, already merged on `origin/main`):** (a) `quantize_tensor_type_flags()` reads every non-block tensor's exact source GGUF `tensor_type` (emitting exact `--tensor-type` preservation flags for `token_embd.weight`, `per_layer_token_embd.weight`, and collapsed `^blk\.\d+\.<suffix>$=<dtype>` groups); (b) `_column_weights()` returns `None` when `.in_sum2`/`.counts` is missing or non-positive, falling back cleanly to unweighted rounding on the `36` unread matrices and logging `imatrix_fallback_count = 36` + `imatrix_fallback_tensors`.

---

## Q3 — `Gemma 3 12B` Hadamard Turn-Gain (`HBG128` vs. `EBG128` / `ZBG128`) & `#77`/`#72` Predictions

### 3.1 Exact Lattice & Hadamard Trajectory Across `270M -> 1B -> 4B -> 12B`

*(Note on comparison disambiguation: `-6.11 SE` on `4B` in `Track S30` was `P2` [`ZBG128` vs. `Q4_K_M`, strengthening to `+7.35 SE` in favor of `ZBG128` on `12B`], whereas the pure $H_8$ Hadamard-turn comparison at fixed $E_8$ lattice is `HBG128:b560s16` vs. `EBG128:b560s16` below.)*

| Pair (both `~4.50` bpw) | Metric | `270M` | `1B` | `4B` | `12B` |
|---|---|---:|---:|---:|---:|
| **`HBG128` vs. `EBG128`** *(pure $H_8$ turn at fixed $E_8$)* | Wiki $\Delta\mathrm{KL}$ (`z(E-H)`) | `-2.36%` (`+0.93`) | `-2.65%` (`+0.67`) | **`+6.78%` (`-1.27`)** | **`+4.24%` (`-0.85`)** |
| **`HBG128` vs. `EBG128`** | Py $\Delta\mathrm{KL}$ (`z(E-H)`) | `-10.18%` (`+1.29`) | `+11.20%` (`-0.91`) | **`+3.37%` (`-0.22`)** | **`+6.62%` (`-0.52`)** |
| **`HBG128` vs. `EBG128`** | Wiki PPL (`HBG` vs. `EBG`) | `55.97 < 65.19` | `26.21 < 29.42` | `16.09 < 16.63` | **`8.751 > 8.665` (FLIP!)** |
| **`HBG128` vs. `EBG128`** | Max $|\Delta\text{dB}|$ across 7 kinds | `0.0013 dB` | `<0.001 dB` | `<0.001 dB` | **`0.000366 dB`** *(exact MSE parity)* |
| **`EBG128` vs. `ZBG128`** *(pure $E_8$ vs. $\mathbb{Z}^8$ packing)* | Wiki $\Delta\mathrm{KL}$ (`z(Z-E)`) | `-8.14%` (`+3.44`) | `-5.51%` (`+1.38`) | `-16.27%` (`+3.61`) | **`-13.08%` (`+3.07`)** (`-0.658 dB`) |
| **`EBG128` vs. `ZBG128`** | Py $\Delta\mathrm{KL}$ (`z(Z-E)`) | `-11.27%` (`+1.34`) | `-15.46%` (`+1.42`) | `-4.82%` (`+0.38`) | **`-11.41%` (`+0.95`)** |
| **`HBG128` vs. `ZBG128`** *($E_8$ + $H_8$ combined)* | Wiki $\Delta\mathrm{KL}$ (`z(Z-H)`) | `-10.31%` (`+4.44`) | `-8.02%` (`+2.13`) | `-10.59%` (`+2.17`) | **`-9.40%` (`+2.08`)** (`-0.658 dB`) |
| **`EBG128` vs. `Q4_K_M-imat`** *(uncal. $E_8$ vs. cal. stock!)* | Wiki / Py $\Delta\mathrm{KL}$ | `+95.3%` / `+110.9%` | `+98.1%` / `+64.1%` | `+6.71%` / `-4.18%` | **`-3.02%` (`+0.65`) / `-5.19%` (`+0.44`)*** |
| **`VE8Z32:16` vs. `EBG128`** *(Voronoi-32 vs. Ball-128)* | Wiki $\Delta\mathrm{KL}$ (`dB` gap) | `+120.3%` (`+3.11 dB`) | `+92.1%` (`+3.02 dB`) | `+84.3%` (`+3.03 dB`) | **`+95.1%` (`+3.01 dB`)** |

**Key Geometric Findings on `12B`:**
1. **`12B` Confirms and Uniformizes the Hadamard Turn Reversal:** On `12B`, `HBG128` and `EBG128` achieve exact isotropic weight-error parity (`-25.585 dB` pooled and mean; `max |EBG - HBG| = 22853609859 / 62500000000000 = 0.000366 dB` across all `7` kinds), confirming `Track S30`'s Isotropic Trace Invariance Theorem at `10.76B` weights. While the WikiText KL penalty of $H_8$ rotation is slightly smaller in percent than at `4B` (`+4.24%` [`-0.85` SE] vs. `+6.78%` [`-1.27` SE]), Python worsens (`+6.62%` [`-0.52` SE] vs. `+3.37%` [`-0.22` SE]), and **crucially, `12B` breaks `HBG128`'s `3/3` PPL lead**: plain `EBG128` now beats `HBG128` simultaneously on Wiki KL (`0.047357 < 0.049364`), Wiki PPL (`8.665 < 8.751`), Wiki Top-1 (`92.176% > 91.588%`), Python KL (`0.026768 < 0.028539`), and Python PPL (`4.132 < 4.175`).
2. **Uncalibrated `EBG128` Crosses Calibrated `Q4_K_M-imat` at `12B` (Provisional):** At `4.4999 bpw` with **zero calibration data**, `EBG128:b560s16` provisionally beats calibrated `file:Q4_K_M-imat` (`4.8076 bpw`) on both texts (`-3.02%` Wiki, `-5.19%` Py) and cuts uncalibrated `file:Q4_K_M` KL by **`-35.74%` Wiki (`+10.50` SE) / `-43.89%` Py (`+3.56` SE)**.
3. **Out-of-Sample `12B` `hEBG128:b560s16` Forecast (Complementing `4B` `PRED-M1-01`):** Transferring `12B`'s empirical `EBG/ZBG` ratio (`0.869191` Wiki / `0.885918` Py; `-0.6575 dB`) or theoretical $10^{-0.065} \approx 0.860994$ onto `12B` `hZBG128:b560s16` (`0.037095` Wiki / `0.023266` Py) predicts `12B` `hEBG128:b560s16` at **`0.032243` (emp.) / `0.031939` (th.) Wiki KL** and **`0.020612` / `0.020032` Python KL** — a further `~13%–14%` KL cut below `hZBG128`, pushing `12B` matched-KL block savings vs. tensor-matched `Q4_K_M-imat` into the **`~12.8%–13.0%`** band.

### 3.2 Quantitative Predictions for `siliquant#77` (`A_8 -> A_16 -> A_32`) and `siliquant#72` (`Inkling-2-Mini`)

1. **For `siliquant#77` (Extended Hamming Construction-A $A_8 \to A_{16} \to A_{32}$):**
   - **Packing Gain Floor Is Proven at Scale:** Since $A_8 \cong E_8$ (`Track S47` Sylvester–Hadamard bijection) already delivers an exact `-0.658 dB` / `-13.1%` Wiki KL cut over $\mathbb{Z}^8$ on `12B`, moving to $A_{16}$ (`2,272` kissing, `8×` zero-cube expansion) and $A_{32}$ (`19,904` kissing, `32×` zero-cube expansion) should yield incremental weight-MSE reduction beyond `-25.585 dB` (`~0.2–0.5 dB`, corresponding to `~4%–11%` further KL reduction *if* noise covariance remains aligned with the activation Hessian).
   - **Three Failure Guards Directly Implied by `12B` + `Track S47`:**
     - **(i) Do NOT apply uncalibrated full `WHT_16`/`WHT_32` pre-rotation by default:** Uncalibrated `H_8` already degraded `4B` and `12B` KL (`+4.24%`–`+6.78%`) at `0.000 dB` MSE delta; test axis-aligned $A_{16}$/$A_{32}$ (and `Block-H2`, which is native-`INT8` MXU-safe with `max = 78 <= 127` per `PR #65`) against rotated variants separately.
     - **(ii) Real activation calibration is mandatory at scale:** `12B`'s `P5` falsification (`53.74%` random-token retention) empirically reinforces `Track S47` Pillar 4's `16,384×` data-free column-proxy inversion obstruction — neither random tokens nor weight-only proxies (`1/col_rms^2`) can substitute for real activation imatrices on large models.
     - **(iii) Enforce exact syndrome decoding + `f64` boundary:** Use `Track S47`'s exact branch-and-bound fallback (avoiding naive 1–2 flip Wagner suboptimality) and keep integer lattice codewords within the certified exact-`f64` threshold **$W_{\max} \le 64$** for `128`-weight groups $\times$ `f16` activations.
2. **For `siliquant#72` (`Inkling-2-Mini` — 24 stored layers, layers `6..17` looped `3×` = `48` effective passes, `128` gated softcapped experts/layer):**
   - **Recurrent Loop Noise Amplification:** Looping layers `6..17` three times compounds correlated quantization-noise covariance across passes, making Hessian-aligned calibration (motivated by `12B` `P5 = 53.74%`) and avoiding unaligned $H_8$ noise-smearing (`12B` `HBG` vs. `EBG` reversal) **high-leverage** on the looped core (`blk.6..17`).
   - **Sparse MoE Unread-Expert Crash Hazard (Direct `E4B` Lesson):** With `128` experts per layer, `100`-chunk `llama-imatrix` calibration can leave cold experts with `counts == 0` or missing `.in_sum2` keys — triggering the exact `KeyError` seen on `E4B`'s `36` unread KV matrices unless `#69`'s `_column_weights -> None` fallback (`imatrix_fallback_tensors`) and non-block source-dtype preservation (for router gates, embeddings, and softcap parameters) are enforced from row `1`.

---

## Q4 — Data Integrity, Receipt Hygiene & Documentation Audit

### 4.1 Complete `146`-Row Integrity Audit Across All `6` JSONLs (`origin/exp/gemma-ball-results @ 4f1d31a8`)

| Dataset | Rows | Dups | `NaN`/`Inf` | `results.jsonl` SHA-256 (`HANDOFF.md` Match) | `results.out` SHA-256 (Match) | `other_tensors_that_differ` | `share_out_of_range > 0` | `kept_columns` (`+K10`) |
|---|---:|---:|---:|---|---|---|---|---|
| `gemma-3-270m-it` | `34` | `0` | `0` | `dafe50f9...` (**MATCH**) | `4c31bb3b...` (**MATCH**) | `34/34` empty (`0`) | `VE8Z32:16` (`1.6e-7`) | `180` (`18×10`) |
| `gemma-3-1b-it` | `34` | `0` | `0` | `040717b2...` (**MATCH**) | `aeea9b43...` (**MATCH**) | `34/34` empty (`0`) | `VE8Z32:16` (`1.1e-7`) | `260` (`26×10`) |
| `gemma-3-4b-it` | `34` | `0` | `0` | `5895d850...` (**MATCH**) | `6ef67975...` (**MATCH**) | `28` empty; `6` stock = `["token_embd.weight"]` | `VE8Z32:16` (`2.6e-7`) | `340` (`34×10`) |
| `gemma-3-12b-it` | `34` | `0` | `0` | `fd9f780e...` (**MATCH**) | `88c0aa68...` (**MATCH**) | `28` empty; `6` stock = `["token_embd.weight"]` | `VE8Z32:16` (`2.5e-7`) | `480` (`48×10`) |
| `gemma-4-E4B-it-partial` | `8` | `0` | `0` | `5d364c29...` (**MATCH**) | `823b4922...` (**MATCH**) | `2` empty; **`6` stock = `86` tensors** | `0` | `0` *(stopped before `+K10`)* |
| `gemma-4-E4B-it-bridge` | `2` | `0` | `0` | `98f2e3e1...` (**MATCH**) | `f86e87d6...` (**MATCH**) | `2/2` empty (`0`) | `VE8Z32:16` (`2.0e-6`) | `0` |

- **All `14/14` SHA-256 Digests Match `HANDOFF.md` Byte-for-Byte** (including both pilot JSONs: `12B` `280ed9f9...` [`4/4` zero-codeword checks `0.0`, `peak_rss_mb = 10070.2`] and `E4B` `72b003a8...` [`4/4` zero-codeword checks `0.0`, `peak_rss_mb = 5142.44`]).
- **Digest & Variant-Set Consistency:** All `4` complete Gemma 3 sweeps share the exact same `17` variants (`34` rows each) and identical `text_sha256` (`wikitext`: `173c87a5...`; `python`: `e38975e1...`; `bridge`: `df574878...`), with `2` distinct `imatrix_sha256` per Gemma 3 model (real vs. rand) and `ngl = 999` everywhere.

### 4.2 Minor Documentation & Receipt Hygiene Notes

1. **`HANDOFF.md` (`5ebac64`) Merge-Status Drift:** Because `#76` (`HANDOFF.md`) was drafted before `#65`, `#66`, `#69`, `#73`, and `#75` merged onto `origin/main @ 6ca7a394`, its Section 1 status table still marks `#65`, `#66`, `#69`, and `#75` as `Open` and references `main @ 716d92e8`. All `#69` fixes (`d1799b1`) and `#75` (`6ca7a39`) are now live on `origin/main`.
2. **Pilot JSON Local Path Hygiene:** `pilot-gemma-3-12b-it.json` and `pilot-gemma-4-E4B-it.json` on `exp/gemma-ball-results` record a local workstation path in `model_path`. Future runs should log basename or `<MODELS_DIR>/...` to match `HANDOFF.md` Section 6.6.
3. **`build_seconds` Row Repetition:** Because each quantized GGUF is built once and scored on both texts, `build_seconds` repeats on both `wikitext` and `python` rows; unique-arm `12B` build time is `13,554.5 s` (`3.77 h`) + `1,765.2 s` (`0.49 h`) scoring = `4.26 h` (matching the `4.31 h` UTC timestamp span `16:18:02 .. 20:36:48`).

---

## Dissemination Recommendation (`siliquant#58` & `siliquant#77` — Read-Only Assessment)

- **`siliquant#58` (Live Gemma Ball Diagnostic Brief) — YES, Short Stock-Independent Addendum Warranted Now (Optional; Zero Blocker):**
  - Even before the tensor-matched `ccf045d` stock reruns land on `4B`/`12B`, **three strictly stock-independent, unconfounded `12B` findings** add high-signal value to `#58` right away:
    1. **`P5` first WikiText falsification at `12B`** (`90.79% -> 85.25% -> 78.74% -> 53.74% < 70%`, `z = +3.67` SE), closing the question `#58` raised on `4B`'s decay trend;
    2. **Complete `12B` `HBG128` vs. `EBG128` flip** (`+4.24%` Wiki / `+6.62%` Py KL penalty at `0.00037 dB` MSE parity, breaking `HBG128`'s `3/3` PPL lead), directly sharpening `hEBG128` (`Priority 1b/1c`) over `hHBG128`;
    3. **Independent pure-$\mathbb{Q}$ audit of `#75` (`16/16` figures verified) + `E4B-partial` `86`-tensor contamination floor quantification** (`ZBG/Q4_K_M-imat = 0.86` inversion & `~0.03–0.05` nat Wiki floor, establishing exact pre/post-`#69` expectations).
  - Keep any provisional `12B` stock comparisons (`P1`/`P2`, uncalibrated `EBG128` vs. `Q4_K_M-imat`) explicitly tagged *provisional pending `ccf045d` tensor-matched rerun*.
- **`siliquant#77` (`A_8 -> A_16 -> A_32`) — HOLD Until First Empirical $A_{16}$ or `hEBG128` Run Lands:**
  - Rather than posting prematurely on `#77` before its first live-weight $A_{16}$ run, hold the `#77`-specific note (axis-aligned vs. unaligned `WHT` guard, `12B` `P5 = 53.74%` calibration requirement, and `Track S47` $W_{\max} \le 64$ + exact syndrome decoder) until either `Priority 1b/1c` (`hEBG128`) or `#77`'s first empirical $A_{16}$ receipt lands, so the comment can pair exact empirical deltas with concrete next-step levers.
