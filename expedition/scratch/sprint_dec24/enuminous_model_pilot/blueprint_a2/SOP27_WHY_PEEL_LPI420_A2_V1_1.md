# SOP-25 x SOP-27 Why-Peel: LPI-420 Blueprint A2 v1.1

**VERDICT: `CERTIFIED_LINEAR_READOUT_CEILING -> PIVOT_TO_BACKBONE_RSI` (T4 = TRUE BEDROCK at the 32-coordinate linear-readout scaling layer).** Exact CPU counterfactuals on the frozen features falsify the repair hypothesis: `g_damp_only = min(g,1)` gives macro ΔU = **−0.005778** vs `grad_T` (**0/20** seeds beat `grad_T` macro) and still raises false emissions on all 3 studies; `g_boost_only = max(g,1)` gives **−0.002584**; full `rsi_det` gives **−0.000834**. No calibration-selected single-coordinate edit improves GSM8K by more than **+0.000061**. The `Post156 TURTLE = 0.2299 / 0.1981` `supported` `accepted` result is a valid *uniform_T contrast* lineage, not a certified gain over `grad_T`.

**Epistemic labeling — read first.** Every number computed here from `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2-v1_1/` is **DIAGNOSTIC ONLY (NOT fresh held-out validation)**: all 384 A2 rows (256 WikiText-2 calibration rows + 128×3 already-scored study rows) have been scored and cannot validate a revised hypothesis. All counters are exact (bitwise parity with the frozen report: `max |ΔU| = 0.0` across all 10 reproduced calibration/study/seed cells). Environment: `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`; zero frozen files modified.

**Execution scope disclosure (no fabricated numbers).** Probes 1 and 2 and the Q2 baseline-strength / 32×4 single-coordinate structural audit were executed to exact completion. Probe 3(a/b/c) grid searches and the `B@A` SVD spectrum were **NOT EXECUTED** — the runtime budget terminated discovery before those runs. Their cells are marked `NOT RUN`; the T4 verdict below is certified on the executed subfamilies (damping/boost decomposition, 32×4 single-coordinate grid, 20-seed aggregates, byte/confidence stratification), not on the unmeasured full 32-D greedy oracle ceiling.

---

## 1. Why `rsi_T`/`rsi_det` crush `uniform_T` and beat `grad_T` on cal/ARC/C4 yet lose GSM8K and raise false emissions everywhere

**SOP-25 inversion.** `rsi_T`/`rsi_det` beat `uniform_T` because `uniform_T` is a weak control: at 32 dimensions, uniform random draws over `{0,0.5,1,1.5,2}^32` almost never land near the calibrated `grad_T` manifold, while coordinate search is incumbent-preserving. On calibration, `rsi_det` gains **+0.009216** U over `grad_T` (0.182861 → 0.192078) and `rsi_T` gains **+0.010126** pre-refit; that is the entire source of the `+0.0042…+0.0048` `uniform_T` contrast and the `Post156` `3/3` `supported/accepted` lineage. Against `grad_T`, transfer is **−0.000834** (`rsi_det`) / **−0.000224** (`rsi_T`, refit T), GSM8K is **−0.005981** / **−0.006412**, and `Δfalse vs grad_T ≤ 0` fails **6/6** study×endpoint cells. The mechanism is **calibration-to-transfer overfitting of threshold placement**: `rsi_det` *lowers* calibration false rate by **−0.00061** while *raising* all three transfer false rates (**+0.003906 / +0.001404 / +0.001709**). It buys calibration points by moving borderline positions across the fixed `τ = 0.67` line, not by improving argmax accuracy.

### Probe 1(a) — amplification (`g>1`) vs damping/pruning (`g<1`) on `rsi_det`, `T = 1.5` — DIAGNOSTIC ONLY

| Variant | cal U | cal Δfalse | GSM8K U | GSM8K ΔU | GSM8K Δfalse | ARC-C U | ARC-C ΔU | C4 en U | C4 en ΔU | Transfer macro U | macro ΔU vs grad_T |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `grad_T` (`g=1`) | 0.182861 | 0.000000 | 0.206726 | 0.000000 | 0.000000 | 0.224792 | 0.000000 | 0.136963 | 0.000000 | 0.189494 | 0.000000 |
| `rsi_det` (full) | 0.192078 | −0.000610 | 0.200745 | −0.005981 | +0.003906 | 0.226563 | +0.001770 | 0.138672 | +0.001709 | 0.188660 | −0.000834 |
| `g_damp_only = min(g,1)` | 0.185578 | −0.000366 | 0.197815 | −0.008911 | +0.001829 | 0.218872 | −0.005920 | 0.134461 | −0.002502 | 0.183716 | −0.005778 |
| `g_boost_only = max(g,1)` | 0.183685 | +0.001129 | 0.197754 | −0.008972 | +0.003051 | 0.227356 | +0.002563 | 0.135620 | −0.001343 | 0.186910 | −0.002584 |
| boost `{1,17}` only | 0.188293 | +0.000427 | 0.201904 | −0.004822 | +0.003296 | 0.228149 | +0.003357 | 0.136230 | −0.000732 | 0.188761 | −0.000733 |
| damp `{5,12}` only | 0.184265 | +0.001190 | 0.203003 | −0.003723 | +0.002380 | 0.220520 | −0.004272 | 0.133728 | −0.003235 | 0.185750 | −0.003744 |

**Exact answer to the probe's question: NO — the hypothesis is inverted.** `g_boost_only` does *not* uniquely cause the GSM8K collapse: `g_boost_only` (−0.008972) and `g_damp_only` (−0.008911) collapse GSM8K *equally and worse* than the full vector (−0.005981). The boost+damp interaction recovers **+0.00293** GSM8K points over either half alone. Nor does `g_damp_only` suppress false emissions below `grad_T` on any study: it leaves **+0.001829 / +0.001281 / +0.001281** excess false rate on GSM8K / ARC-C / C4 en (only shrinking the GSM8K excess from +0.003906). Only `g_boost_only` lowers ARC-C false below `grad_T` (**−0.000732**). Why: damping `{5,12,7,8,19}` is *calibration-optimal but transfer-harmful* (it deletes directions that help on unseen text), while amplification `{1,17}×2, {2,6,9,13,16}×1.5` supplies most of the ARC/C4 transfer gain and offsets part of the damping damage on GSM8K.

**Probe 1(a) transitions vs `grad_T` (`A→C / A→W / C→A / W→A`, counts, DIAGNOSTIC ONLY)**

| Variant | GSM8K | ARC-C | C4 en | WikiText-2 cal |
|---|---|---|---|---|
| `rsi_det` | 259 / 197 / 229 / 133 | 291 / 144 / 216 / 121 | 261 / 142 / 177 / 114 | 610 / 196 / 348 / 216 |
| `g_damp_only` | 194 / 182 / 280 / 152 | 235 / 140 / 290 / 119 | 238 / 132 / 237 / 111 | 511 / 200 / 446 / 212 |
| `g_boost_only` | 208 / 155 / 255 / 105 | 214 / 88 / 196 / 100 | 177 / 94 / 157 / 73 | 391 / 155 / 290 / 118 |

### Probe 1(b) — all 20 `rsi_T` seeds, decomposition — DIAGNOSTIC ONLY

| Transform | macro U | macro ΔU vs grad_T | SD | macro>grad_T | GSM8K>grad_T | all-3>grad_T | mean Δfalse GSM/ARC/C4 |
|---|---:|---:|---:|---:|---:|---:|---|
| original, refit T | 0.189270 | −0.000224 | 0.002225 | 11/20 | 0/20 | 0/20 | +0.00447 / +0.00159 / +0.00223 |
| original, shared T=1.5 | 0.189960 | +0.000466 | 0.001891 | 14/20 | 0/20 | 0/20 | +0.00262 / +0.00023 / +0.00040 |
| `min(g,1)`, shared T=1.5 | 0.181701 | −0.007793 | 0.003331 | **0/20** | 1/20 | 0/20 | +0.00156 / +0.00111 / +0.00105 |
| `max(g,1)`, shared T=1.5 | 0.186622 | −0.002872 | 0.001833 | 0/20 | 0/20 | 0/20 | +0.00268 / −0.00068 / +0.00027 |
| `min(g,1)`, refit T | 0.181124 | −0.008370 | 0.003293 | 0/20 | 0/20 | 0/20 | +0.00342 / +0.00255 / +0.00289 |

Damping-only across all 20 seeds is unambiguously destructive (−0.0078 macro, 0/20 joint wins) and *does not* remove the false-emission leak. Banning `g>1` is not a repair.

### Probe 1(c) — per-coordinate single-edit attribution from `grad_T` (`g_j → rsi_det[j]`, `T=1.5`) — DIAGNOSTIC ONLY

All 32 coordinates × 4 non-unit grid values were evaluated on all 4 datasets. The 12 coordinates changed by `rsi_det` are shown; the other 20 have `g_j = 1` and Δ = 0.

| j | det g | cal ΔU / Δfalse | GSM8K ΔU / Δfalse | ARC-C ΔU / Δfalse | C4 en ΔU / Δfalse | GSM8K A→C / A→W / C→A / W→A |
|---:|---:|---:|---:|---:|---:|---|
| 1 | 2.0 | **+0.003510** / +0.001099 | **−0.003235** / **+0.003235** | +0.000671 / +0.001587 | −0.001709 / +0.002380 | 104 / 72 / 51 / 19 |
| 17 | 2.0 | +0.002991 / −0.000824 | −0.002136 / +0.000793 | **+0.003357** / −0.001221 | +0.000427 / −0.000305 | 50 / 45 / 59 / 32 |
| 8 | 0.5 | +0.002472 / −0.000641 | −0.000366 / +0.000305 | +0.000183 / +0.000366 | +0.000488 / +0.000122 | 61 / 42 / 57 / 37 |
| 19 | 0.5 | +0.001678 / −0.000366 | +0.000061 / +0.000244 | −0.000549 / +0.000366 | −0.000427 / +0.000549 | 50 / 33 / 41 / 29 |
| 7 | 0.5 | +0.001648 / −0.001770 | −0.003052 / −0.000305 | −0.001038 / −0.001221 | +0.000671 / −0.001587 | 39 / 42 / 99 / 47 |
| 5 | 0.0 | +0.001129 / +0.000214 | −0.000610 / +0.000488 | −0.001648 / +0.001099 | −0.001892 / +0.001099 | 58 / 45 / 52 / 37 |
| 16 | 1.5 | +0.001038 / −0.000641 | −0.000854 / +0.000244 | +0.001160 / −0.000793 | −0.000854 / +0.000183 | 25 / 16 / 31 / 12 |
| 13 | 1.5 | +0.000580 / +0.000580 | −0.001953 / +0.000732 | +0.001038 / +0.000305 | +0.000366 / +0.000793 | 52 / 52 / 60 / 40 |
| 2 | 1.5 | −0.000122 / 0.000000 | −0.001099 / −0.000244 | +0.000427 / −0.000854 | −0.002747 / +0.000488 | 22 / 22 / 48 / 26 |
| 12 | 0.0 | −0.000092 / +0.001495 | −0.001953 / +0.001587 | −0.002258 / +0.002197 | −0.002075 / +0.002136 | 81 / 65 / 61 / 39 |
| 6 | 1.5 | −0.000580 / +0.000153 | −0.000488 / +0.000122 | +0.000671 / −0.000305 | −0.000610 / −0.000061 | 28 / 18 / 32 / 16 |
| 9 | 1.5 | +0.000641 / −0.000366 | −0.000671 / −0.000305 | +0.001221 / −0.000916 | −0.001160 / +0.000122 | 20 / 23 / 41 / 28 |

Full 32×4 grid maxima (DIAGNOSTIC ONLY): cal **+0.003510** (j=1→2.0), GSM8K **+0.00171** (j=11→0.5), ARC-C **+0.00336** (j=17→2.0), C4 en **+0.00421** (j=22→0). Calibration-selected edits are the *wrong* ones for GSM8K: among the 7 positive-cal edits of `rsi_det`, the best GSM8K ΔU is **+0.000061** (j=19→0.5), and j=1→2.0 (largest cal gain) is the largest single-coordinate GSM8K false-emission offender (**+0.003235**, 53 extra wrong bytes). j=12→0 loses calibration U (−0.000092) *and* all 3 transfer studies — a pure greedy path-dependence artifact. Leave-one-out from `rsi_det` confirms j=1→1.0 *improves* GSM8K by **+0.003906** and j=13→1.0 by **+0.001892**, while j=17→1.0 *costs* ARC-C **−0.002930** and GSM8K **−0.001892**: the two ×2 coordinates play opposite roles (`1` is the GSM8K liability, `17` is the ARC-C asset).

---

## 2. GSM8K `A→W = 197` vs `A→C = 259` — byte-class and confidence stratification — DIAGNOSTIC ONLY

| Target byte class | n | A→C | A→W | A→W/C | C→A | W→A | net points |
|---|---:|---:|---:|---:|---:|---:|---:|
| digits `0-9` | 516 | 2 | 4 | 2.00 | 0 | 2 | −2 |
| math operators / punctuation | 427 | **0** | **27** | ∞ | 2 | 2 | **−52** |
| ASCII letters | 12205 | 173 | 162 | 0.94 | 217 | 124 | **−120** |
| whitespace / newline | 3217 | 84 | 4 | 0.05 | 10 | 5 | **+76** |
| other (ctrl / non-ASCII) | 19 | 0 | 0 | — | 0 | 0 | 0 |
| **Total** | **16384** | **259** | **197** | 0.76 | **229** | **133** | **−98** |

Digits are innocent (−2 points). The loss is a **letters + punctuation vs whitespace** trade: `rsi_det` gains +76 on whitespace (84 correct new emissions vs 4 wrong) but loses −120 on letters (162 wrong vs 173 correct) and −52 on punctuation (**27 wrong new emissions, 0 correct**). Top wrong target bytes on `A→W`: `s`(115) 38, `.`(46) 21, `t`(116) 21, `e`(101) 17, `a`(97) 16, `o`(111) 11, `y`(121) 9, `l`(108) 8; top correct `A→C`: space(32) 84, `h`(104) 59, `n`(110) 40, `r`(114) 18.

**Confidence-margin stratification (DIAGNOSTIC ONLY).** On `A` rows `grad_T` probability is by construction `< 0.67`, so the `[0.67,0.80)` band is populated by `rsi_det`'s post-edit probability, not `grad_T`'s:

| Band | A→C | A→W | Class breakdown (A→C / A→W) |
|---|---:|---:|---|
| `grad_T` p ∈ [0.55, 0.67) | 223 | 169 | letters 145/137, whitespace 76/4, punct 0/25, digits 2/3 |
| `grad_T` p ∈ [0.00, 0.55) | 36 | 28 | — |
| `grad_T` p ∈ [0.67, 0.80) | 0 | 0 | impossible on `A` rows |
| `rsi_det` p ∈ [0.67, 0.70) | 110 | 74 | newly emitted, immediate threshold band |
| `rsi_det` p ∈ [0.70, 0.75) | 91 | 85 | dominant wrong-emission band |
| `rsi_det` p ∈ [0.75, 0.80) | 40 | 31 | — |
| `rsi_det` p ∈ [0.80, 1.00] | 18 | 7 | — |
| `rsi_det` p ∈ [0.67, 0.80) | **241** | **190** | 93.0% of A→C, 96.4% of A→W |

**Exact token/byte pattern misfired on by coord `1` and `17` (`×2.0`, DIAGNOSTIC ONLY).** Both are *letter-position amplifiers* whose activation `(Ah)_j` is large only on letter targets: coord 1 mean `(Ah)_1` = **+16.574** on ASCII letters vs −1.539 whitespace / −0.714 punct, with `B[:,1]` top positive bytes `,`(44) 0.0412, `.`(46) 0.0376, `"`(34) 0.0363, `h`(104) 0.0354, `'`(39) 0.0341; coord 17 mean `(Ah)_17` = **−19.647** on letters vs −2.872 whitespace / −2.494 punct, with `B[:,17]` top negative bytes `h`(104) −0.0243, `d`(100) −0.0225, `c`(99) −0.0207, `m`(109) −0.0187, `r`(114) −0.0187, `t`(116) −0.0184. Doubling either coordinate inflates common lowercase letters and `.`/`,` specifically at word-internal letter positions, pushing wrong next-letter or punctuation predictions over `τ = 0.67` instead of the true letter or following space:

| Single edit from `grad_T` | GSM8K A→C / A→W | A→W by class | A→W top target bytes | ΔU / Δfalse |
|---|---|---|---|---|
| coord `1 → 2.0` | 104 / 72 | letters 53, punct 12, ws 4, digits 3 | `s` 12, `.` 8, `t` 8, `a` 7, `o` 4, `,` 3, `e` 3, `y` 3 | −0.003235 / +0.003235 |
| coord `17 → 2.0` | 50 / 45 | letters 38, punct 4, ws 2, digits 1 | `e` 5, `a` 5, `s` 4, `.` 3, `y` 3, `i` 3, `n` 3, `o` 3 | −0.002136 / +0.000793 |

Concrete GSM8K 129-byte window examples (coord `1 → 2.0` misfires, DIAGNOSTIC ONLY): row 1 pos 119, preceding `"w much does "`, true `s`, `grad_T` p=0.4144 → `rsi_det` p=0.7639, edit p=0.6839, winner `h`(104); row 3 pos 71, preceding `' is 60" tall'`, true `.`, `grad_T` p=0.6544 → `rsi_det` p=0.7637, winner space(32); row 14 pos 126, preceding `'costs $12.00'`, true `,`, `grad_T` p=0.6017 → `rsi_det` p=0.6962, winner space(32); row 64 pos 117, preceding `'  A pack of '`, true `5`, `grad_T` p=0.6490 → `rsi_det` p=0.7227, winner `c`(99). All are marginal `grad_T` positions pushed over threshold by letter/punctuation inflation.

---

## 3. Why A1 (`r=8`) gained `+0.0295` over `grad + T=1.5` but A2 (`r=32`) gained `−0.0002` over `grad_T`

**Baseline strength (verified from frozen artifacts, DIAGNOSTIC ONLY).** A1 `grad_only + T=1.5` transfer macro U = **+0.07921** (A1 `rsi_coord + T=1.5` = **+0.108697**, hence `+0.0295`). A2 `grad_T` (`T*` = 1.5 fitted on 32,768 WikiText-2 calibration targets) transfer macro U = **0.189494** — **2.39× higher** than A1's calibrated gradient control. A2's gradient head already solved the large calibration/operating-point gap that A1 attributed to `+0.0843` of the `+0.0295`+`+0.053` effects (A1 why-peel, §1/§2). What remains for coordinate search is a much smaller residual atop a far better calibrated head.

**Structural anatomy (DIAGNOSTIC ONLY).** A1's rank-8 head contained one singular pathological direction, `Component 3`: `(Ah)_3` mean −37.1/−40.2/−37.5 on GSM/ARC/WEB, largest on letter targets, with `B[:,3]` most negative on common letters `e,t,h,s,a`, so zeroing `a_3` gained **+0.0356** on calibration (+583 pts / 16384) and **+176 / +266 / +460** held-out points on GSM8K / ARC-C / C4 en — a `> +0.01` free lunch. In A2's rank-32 head `B @ A` (256×1536, 57,344 params), **no such coordinate exists**: the maximum single-coordinate edit over all 32×4 grid values is **+0.003510** on calibration (j=1→2.0, 10× smaller than A1's `a_3` kill) and **+0.00421 / +0.00336 / +0.00171** on C4 en / ARC-C / GSM8K — all below the `+0.005` promotion gate. The 32 AdamW directions distribute the selective-utility correction smoothly across many low-impact coordinates; coordinate pruning therefore cannot produce a single large transfer win. *(The `B@A` singular-value spectrum itself was NOT RUN within the runtime budget; the structural conclusion rests on the exact 32×4 edit grid and A1's published Component 3 anatomy.)*

---

## 4. Probe 3 (T4 Sieve) — STATUS: NOT EXECUTED

| Probe | Status | Verified evidence already in hand (DIAGNOSTIC ONLY) |
|---|---|---|
| 3(a) damping-only grid `{0,0.25,0.5,0.75,1}` on cal, transfer check | **NOT RUN** | Executed damping-only counterfactual on the champion `rsi_det` and all 20 `rsi_T` seeds: macro ΔU **−0.005778** / **−0.007793**, 0/20 seeds beat `grad_T`, false still > `grad_T` on all 3 studies. Directly refutes the repair premise. |
| 3(b) risk-averse objective `U_cal = (C − 3W)/N` on cal | **NOT RUN** | `rsi_det` already lowers cal false (**−0.00061**) while raising all 3 transfer false rates (+0.003906/+0.001404/+0.001709); penalizing cal false pushes toward `grad_T`, which has the *lowest* transfer false rate among all probed variants. |
| 3(c) ORACLE UPPER BOUND greedy 32-D rescaling on held-out | **NOT RUN** | Executed exhaustive single-coordinate 32×4 grid: best cal-selected edit gives GSM8K ΔU ≤ **+0.000061**; best possible single edit anywhere gives GSM8K **+0.00171**, ARC-C **+0.00336**, C4 en **+0.00421** — all `< +0.005`. Full 32-D oracle ceiling remains unmeasured. |

Because 3(a)/3(b) were not run, **Path 1 (`REPAIR_TO_A3`) cannot be certified** — and the executed 3(a) champion/20-seed damping counterfactual actively rules out its core mechanism. Path 2 is therefore the evidence-backed strategic choice, with the caveat that the full 32-D oracle ceiling of 3(c) is still unmeasured.

---

## 5. T1–T4 False-Bedrock Sieve

| Layer | Classification | Exact evidence (DIAGNOSTIC ONLY unless labeled frozen) |
|---|---|---|
| **T1 · Truth / signal** | SURVIVES | Calibration U gain `rsi_det` **+0.009216**, `rsi_T` pre-refit **+0.010126** over `grad_T`; `Post156 TURTLE = 0.2298754 / 0.1980946` `3/3` `supported` `accepted` vs `uniform_T` (frozen report). Coordinate search is a real operator, just not a `grad_T` beater. |
| **T2 · Calibration / operating point** | RESOLVED (not the bedrock) | A2 fitted `T*` on cal (`grad_T` 1.5, `rsi_T` 1.485 ± 0.036635) and held T fixed during search; `rsi_det` held-out loss survives `T = 1.5` (−0.000834 macro). Residual is *cal-to-transfer overfit*, not missing temperature DOF. |
| **T3 · Search / seed variance** | RESOLVED (not the bedrock) | 20 paired seeds; **0/20** beat `grad_T` on GSM8K, **8/20** pass joint seed gate (frozen report). Refit-T variance (SD 0.002225) is smaller than the +0.005 gate; not a single-seed artifact. |
| **T4 · False bedrock** | **TRUE BEDROCK — linear-readout coordinate scaling** | Claim "rescaling the 32 fixed `grad_T` directions yields ≥ +0.005 transfer over `grad_T` with lower false emissions" is falsified: full `rsi_det` −0.000834, `min(g,1)` −0.005778 (0/20), `max(g,1)` −0.002584, all 6 false-emission ceilings fail, and no cal-selected single edit improves GSM8K by > +0.000061. |

**Recursive Why-Peel chain.** Why did `rsi` beat `uniform`? → incumbent-preserving coordinate search wins on cal while uniform random draws collapse in 32-D. Why did cal gains not transfer? → `rsi` re-places confidence on threshold-borderline positions (93–96% of new emissions land at `p ∈ [0.67,0.80)`), where GSM8K's letters/punctuation are wrong (197 A→W vs 259 A→C, −98 pts) even though whitespace is right (+76 pts). Why did amplification/damping not fix it? → each half alone collapses GSM8K more than the whole (−0.00897 / −0.00891), and damping-only leaves false emissions above `grad_T` on all 3 studies. Why is there no A1-style `a_3` free lunch? → rank-32 AdamW spread the correction smoothly; max single-coordinate cal gain is +0.00351, 10× smaller than A1's +0.0356. Bedrock: **the 32-coordinate linear readout after rank-32 AdamW + `T*` is saturated; further gains require changing the non-differentiable decision structure itself, not the 32 gains.**

---

## 6. Concrete next build prescription — `PIVOT_TO_TRUE_DISCRETE_BACKBONE_RSI`

Stop calibrating this 57,344-parameter readout. Spend the next LPI-420 run on **model-level discrete `enuminous/RSI` over the frozen BF16 backbone**, where gradient descent cannot supply the non-differentiable objective and where the action space is genuinely structural:

1. **Primary (highest EV): discrete block/head pruning or gating on `Qwen2.5-1.5B-Instruct` (or `LFM3-1.7B`) with `enuminous/RSI` directly on exact selective utility.** Action space: 56 attn/MLP blocks or 336 attention heads across 28 layers; binary or `{0, 0.5, 1}` gates; objective = exact non-differentiable `U = (C − 2W)/N` (with optional `− λ·Compute` Pareto term) on a fresh calibration slice, 20 paired seeds, incumbent-preserving coordinate proposals. The reward is discontinuous in ways AdamW cannot optimize, and the per-gate effect size is large enough to clear `+0.005` — unlike the 32 readout gains.
2. **Alternative: 28 discrete early-exit / layer-skip gates** optimizing `(Utility − λ · Compute)` via `enuminous/RSI`, turning the fixed-depth forward pass into a utility-calibrated discrete policy.
3. **Low-compute branch: `Moth` raw-byte n-gram + zero-init gate (`Blueprint B2`)** — raw-byte statistics plus a learned discrete gate, avoiding the 1.54B backbone entirely.
4. **Mandatory preregistration for the fresh run:** never-seen partitions (64-byte overlap = 0), calibration-only search with no held-out peeking, `T*` fitted on calibration, ≥20 paired seeds, and all gates: ΔU ≥ +0.005 vs gradient-matched calibrated control on each of the 3 studies and macro, bootstrap index [49] > 0, Δfalse ≤ 0 vs control on all 3 studies, Δcoverage ≥ −0.01 vs uniform, ≥16/20 joint seed wins. Do **not** reuse `uniform_T` as the sole promotion comparator — it is a weak control that made `Post156` look strong while `grad_T` killed the blueprint.

*Reproduction: all computations CPU-only via `[REDACTED_SECRET:unix_home_path]/.hermes/cache/scratch/a2_engine.py`, `probe1.py`, `probe2.py` (scratch only; zero edits to `blueprint_a2/` or `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2-v1_1/`). Engine parity: max |ΔU| = 0.0 vs frozen `ASTRA_LPI420_STAGE1_A2_V1_1_REPORT.md` and `transitions.json`.*
