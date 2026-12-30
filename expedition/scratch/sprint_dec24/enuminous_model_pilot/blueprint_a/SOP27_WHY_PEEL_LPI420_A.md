# SOP-27 WHY-PEEL: LPI-420 BLUEPRINT A

**T4 VERDICT: `FALSE_BEDROCK_SUSPECT`** — false-bedrock layer: the **operating-point / calibration layer** (fixed emit threshold 0.67 on unscaled logits, no temperature DOF), compounded by the **single-seed search layer**. The preregistered comparison confounds operator quality with confidence calibration: a 1-DOF temperature fitted on the held-out studies (diagnostic oracle, see below) reaches macro U = +0.084 to +0.109, roughly 20× the rsi-vs-uniform effect (+0.0053), while the seed-to-seed SD of that effect in 20-seed replay is 0.018–0.021, roughly 3–4× the effect itself. A residual directional advantage survives matched calibration (+0.0067 macro vs uniform at shared T = 1.5; +0.0295 vs grad_only), so the coordinate operator is not empty — but it is uncertified at this operating point and this seed count. Blueprint A2 must fix the calibration layer first (Section 6).

All results below are strictly diagnostic on the frozen CPU features in `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1/` (`gsm/arc/web.features.safetensors`, adapters `grad_only/rsi_coord/uniform_search.safetensors`). No existing artifact was modified; scripts and JSON outputs live under `why_peel_a/` (`peel_a.py`, `peel_a2.py`, `peel_a3.py`, `probe_a3.py`, `part1_baselines.json`, `part2_anatomy.json`, `part3_multiseed.json`, `probe_a3.json`). No weight files were written anywhere in the workspace.

**Reproduction gate (SOP-25).** Labels and tied byte projection were rebuilt through the frozen pilot code itself (`pilot_a_stage1.study_inputs`, `byte_ids`, `fixed_projection` — read-only reuse). Recomputed utilities for all 9 study×arm cells match `decision.json` exactly: max |ΔU| = 0.0 (< 1e-12 required). Adapter folding verified exactly: `A` identical across arms; `B_folded(arm) − B_grad·diag(a_arm)` max-abs = 0.0 for both searched arms. **No WikiText calibration features exist on disk** (release dir contains only the 3 held-out feature files; `freeze.json` stores calibration proposal utilities but not features). Therefore every `α*`/`T*` below is fitted on held-out data and labeled **ORACLE (diagnostic only)**; no calibration-fit baseline can be computed without rerunning the GPU backbone, which this peel was forbidden to do.

## 1. Complete baseline comparison (τ = 0.67 preregistered operating point unless stated)

U = (C − 2W)/12288 per study; macro is the mean over GSM8K / ARC-C / C4 en. `α*` = best scalar adapter scale `a = α·[1]⁸` on a 0.05 grid fitted per study (ORACLE). `T*` = best global temperature on `grad_only` logits (`logits/T`, argmax-invariant) per study (ORACLE). Pooled-oracle rows use one parameter fit to all 3 studies (still ORACLE).

| Arm | GSM8K U (C/W) | ARC-C U (C/W) | C4 en U (C/W) | Macro U |
|---|---:|---:|---:|---:|
| Base Qwen, `a=0` (no adapter) | −0.212484 (2207/2409) | −0.178955 (1895/2047) | −0.173014 (1722/1924) | −0.188151 |
| `grad_only` (`a=[1]⁸`) | −0.048096 (3557/2074) | −0.021322 (3340/1801) | −0.096924 (2545/1868) | −0.055447 |
| 1-DOF `α*` (per-study ORACLE; α*=0.95/0.90/0.85) | −0.047526 | −0.011068 | −0.084635 | −0.047743 |
| 1-DOF `α*=0.9` pooled ORACLE | −0.048421 | −0.011068 | −0.087891 | −0.049127 |
| 1-DOF `T*` on grad (per-study ORACLE; T*=1.70/1.55/1.65) | +0.108480 (2135/401) | +0.101156 (2125/441) | +0.046061 (1210/322) | +0.085232 |
| 1-DOF `T*=1.6` on grad, pooled ORACLE | +0.107503 | +0.100505 | +0.044922 | +0.084310 |
| 1-DOF `T*=1.8` on base `a=0`, pooled ORACLE | +0.090739 | +0.089111 | +0.052979 | +0.077610 |
| `uniform_search` | −0.006917 (3401/1743) | +0.019206 (3156/1460) | −0.035726 (2403/1421) | −0.007813 |
| **`rsi_coord`** | −0.008626 (3438/1772) | +0.028402 (3227/1439) | −0.027425 (2485/1411) | **−0.002550** |
| `rsi_coord` + `T*=1.5` pooled ORACLE | +0.129883 | +0.126139 | +0.070068 | +0.108697 |

Answers to the two sharp SOP-25 questions, directly:

1. **Did CE `grad_only` degrade utility vs the frozen base? No — the opposite.** Raw Qwen (`a=0`) is catastrophically worse on every study (macro −0.188 vs −0.055; argmax accuracy 0.21/0.18/0.17 vs 0.40/0.38/0.32). The rank-8 CE adapter is a genuine improvement over the frozen backbone. `rsi_coord` beats both `a=0` and `grad_only` at the preregistered point, but **not** by reverting toward base: the whole α curve (α = 0, 0.25, …, 2.0) is maximized near α ≈ 0.85–1.0 (U at α=0.5 is already −0.16/−0.14/−0.15), and α* explains only +0.0063 of the +0.0529 macro jump over grad_only (~12%).
2. **How much of the +0.053 macro over grad_only is directional selection vs damping?** Adapter-scale damping ≈ +0.006 (α* pooled). Reverting to base: negative (−0.133). The dominant term is **confidence/emission calibration**, which the search accessed only indirectly through `a`: temperature on the *unmodified* grad logits (pooled T=1.6, ORACLE) yields macro +0.0843 — larger than the entire searched gain (rsi macro −0.0026) by +0.087. At matched temperature the directional residual survives but shrinks in relative terms: at shared T=1.5, macro U is rsi +0.10870 vs uniform +0.10202 (**+0.0067**, essentially the nominal +0.0053) vs grad +0.07921 (+0.0295). At per-study best threshold (equivalent knob, ORACLE; best τ = 0.90–0.95): rsi macro +0.10731 vs uniform +0.10165 vs grad +0.08751. So: **genuine per-coordinate selection ≈ +0.006–0.007 macro over uniform (uncertified, Section 4); the rest of the headline +0.053 over grad_only is mostly the fixed-τ operating point being far from optimal for a −2 wrong-emission penalty** (mean max-prob: grad 0.630/0.604/0.561 → rsi 0.601/0.572/0.524; coverage 0.458/0.418/0.359 → 0.424/0.380/0.317; argmax accuracy actually *falls* under search: 0.3995→0.3742, 0.3844→0.3722, 0.3208→0.3083). Search buys abstention placement, not better prediction — though its high-confidence precision is better (best-τ U above grad despite lower argmax accuracy).

Caveat on all `T*`/`α*` rows: ORACLE-fitted on held-out studies. Their role is to size the calibration layer, not to claim a deployable arm. Mitigating fact: the temperature optimum is broad — U(T) on grad is within ~0.01 of its peak for all T ∈ [1.5, 1.8] on every study, and one pooled T=1.5–1.6 serves all three — so a calibration-fitted temperature would very likely retain most of this effect; but that must be proven on saved calibration features in A2, not assumed here.

## 2. Rank-8 coordinate anatomy (`grad_only` B, A; byte = row index of B)

Component contribution to logits is `a_k · (Ah)_k · B[:,k]`. Norms are `||B[:,k]||₂·||A[k,:]||₂` (prod). Top bytes are the largest positive/negative entries of `B[:,k]`; the realized direction also depends on the sign of `(Ah)_k` per position (for k=3, `(Ah)_3` is negative at >99.98% of positions — see below).

| k | ‖B‖ | ‖A‖ | prod | a_rsi / a_uni | top B+ bytes | top B− bytes | LOO from rsi: pts lost if a_k→0 (GSM/ARC/WEB) | LOO from grad: pts gained if a_k→0 (GSM/ARC/WEB) |
|---:|---:|---:|---:|---|---|---|---|---|
| 0 | 0.478 | 2.162 | 1.035 | 0.5 / 0.0 | t, s, d, n, r | , I, G, T, ( | 571 / 484 / 327 | −627 / −622 / −357 |
| 1 | 0.510 | 1.877 | 0.956 | 1.0 / 1.0 | c, ,, n, r, d | 0xd5, 0xdf, 0xd3, 0xd2, 0x01 | 1027 / 1003 / 843 | −512 / −393 / −433 |
| 2 | 0.449 | 1.686 | 0.758 | 2.0 / 1.5 | 0xae, 0xd3, 0x2, TAB | t, d, n, c, s | 1245 / 1169 / 941 | −250 / −153 / −116 |
| 3 | 0.465 | 1.629 | 0.757 | 0.0 / 0.0 | 0x9b, 0x8e, 0x89, TAB, 0x95 | e, t, h, s, a | 0 / 0 / 0 (already 0) | **+176 / +266 / +460** |
| 4 | 0.468 | 1.714 | 0.803 | 0.5 / 2.0 | 0x98, 0x81, 0x89, 0xa5, 0x8e | t, s, d, m, n | 245 / 133 / **−4** | −76 / −42 / +236 |
| 5 | 0.502 | 1.640 | 0.823 | 1.0 / 0.5 | 0x96, 0x9f, 0x92, 0x91, 0xb5 | c, t, r, n, d | 658 / 586 / 367 | −241 / −32 / −114 |
| 6 | 0.417 | 1.625 | 0.678 | 1.5 / 1.5 | 0xe6, 2, 0x9b, 0x0d, 1 | t, r, d, s, n | 893 / 844 / 688 | −210 / −5 / −13 |
| 7 | 0.474 | 1.696 | 0.804 | 0.0 / 0.0 | t, c, s, a, m | 0x06, TAB, 0x07, 0xd3, 0xd4 | 0 / 0 / 0 (already 0) | −168 / −7 / −102 |

Reading: in the rsi context every retained coordinate earns its place on all studies (zeroing any of k0,k1,k2,k5,k6 from rsi loses 327–1245 points; k4 is the exception on C4 en, −4). From grad, zeroing any coordinate *except k3* loses points on GSM/ARC — k3 is the unique component whose removal helps everywhere.

**Why zeroing `a_3` gave +0.0356 on calibration (step 16, +583 pts / 16384).** Component 3 is a CE-useful but selective-utility-harmful direction. Its activation `(Ah)_3` is almost always strongly negative (mean −37.1/−40.2/−37.5 on GSM/ARC/WEB; positive at ≤0.016% of positions) with magnitude largest exactly on letter targets (mean |Ah₃| = 42.3/44.2/41.7 for ASCII-letter targets vs ≈21–24 for whitespace/digits/punct). Since B[:,3] is most negative on the commonest letters (e, t, h, s, a), the realized term `a₃·(Ah)₃·B[:,3]` with a₃=1 systematically *inflates* common-letter logits by a position-varying amount — it sharpens letter emissions and pushes marginal letter positions over the 0.67 threshold, which is good for CE likelihood but bad when a wrong emission costs −2. Zeroing it from grad gains +176 (GSM), +266 (ARC), +460 (C4) held-out points; in the exact step-16 rsi-calibration context (`a=[1,1,1,1,0,1,1.5,1]`, a₃:1→0) the held-out analogues gain +129/+226/+369 points (a₃ sweep is monotone decreasing in a₃ on all 3 studies, e.g. C4: −569 at a₃=0 → −1519 at a₃=2). The calibration jump and the held-out effect are the same phenomenon, smaller on held-out text.

## 3. Why GSM8K flips (−21) while ARC-C (+113) and C4 en (+102) win

The arms differ only in `(a₀, a₂, a₄, a₅)`: rsi `(0.5, 2, 0.5, 1)` vs uniform `(0, 1.5, 2, 0.5)`. Sequential substitution along rsi→uniform (order a₀, a₂, a₄, a₅; path-dependent — reverse-path magnitudes differ, so read as context-specific marginals, not an additive decomposition):

| Step (rsi context) | GSM8K Δpts | ARC-C Δpts | C4 en Δpts |
|---|---:|---:|---:|
| a₀: 0.5→0 | −571 | −484 | −327 |
| a₂: 2→1.5 | −183 | −179 | −55 |
| a₄: 0.5→2 | **+798** | **+524** | **+193** |
| a₅: 1→0.5 | −23 | +26 | +87 |
| Net (uniform − rsi) | +21 | −113 | −102 |

Mechanism: rsi's a₀=0.5 (vs uniform 0) and a₂=2 (vs 1.5) favor rsi everywhere. Uniform's a₄=2 (vs rsi 0.5) favors uniform everywhere — most strongly on GSM8K (+798 along this path), enough to overturn a₀+a₂ there (−21 net), but not on ARC-C/C4 en, where a₀+a₂ dominate (+113/+102). Component 4's B column pushes rare/non-ASCII bytes up and common letters (t, s, d, m, n) down when its activation is positive; a₄=2 therefore re-places confidence on exactly the borderline positions that dominate GSM8K's numeric/letter mix differently from ARC-C/C4. (Reverse-path check uniform→rsi, same order: GSM −41/+3/−288/+305; ARC −80/−194/+224/+163; C4 −247/−63/+270/+142 — signs per coordinate agree, magnitudes are strongly context-dependent because every step moves hundreds of positions across the 0.67 boundary.)

Byte-class decomposition of the exact rsi−uniform points diff, by target byte (ΔC−2ΔW charged to the target's class; totals verify to −21/+113/+102):

| Target class | GSM8K (n, Δpts, ΔC, ΔW) | ARC-C (n, Δpts, ΔC, ΔW) | C4 en (n, Δpts, ΔC, ΔW) |
|---|---|---|---|
| digits 0–9 | 362, **+3**, +1, −1 | 50, 0, 0, 0 | 214, −1, −1, 0 |
| whitespace | 2390, **+112**, +64, −24 | 2034, **+99**, +87, −6 | 2017, **+96**, +84, −6 |
| math/punct ASCII | 316, −44, −24, +10 | 261, −47, −11, +18 | 340, −65, −5, +30 |
| ASCII letters | 9214, **−90**, −4, +43 | 9934, **+61**, −5, −33 | 9582, **+70**, +4, −33 |
| other (non-ASCII/ctrl) | 6, −2, 0, +1 | 9, 0, 0, 0 | 135, +2, 0, −1 |

So the flip is a **letters-vs-whitespace trade**: rsi gains ~+100 points on whitespace targets in all three studies, but on GSM8K it simultaneously loses −90 on letter targets (43 extra wrong letter emissions — the GSM8K veto) and −44 on punct, while on ARC-C/C4 en its letter positions *gain* (+61/+70, 33 fewer wrong emissions each). Digits — the intuitively suspected culprit for a math study — contribute essentially nothing (+3/0/−1). Transition anatomy confirms the channel: of the net differences, ~all points come from threshold crossings (GSM: rsi-only emits 475 positions worth −422 pts, uniform-only 409 worth +401; both-emit winner changes at ≤1 position per study, worth 0/+3/0 pts). The a-vector never changes *what* the model predicts where both emit; it only moves borderline positions across τ=0.67, and GSM8K's letter-heavy borderline mass happens to sit on the wrong side of rsi's confidence placement.

## 4. Multi-seed & scaling audit (T1)

**Calibration features are not on disk** (verified: release dir holds only `gsm/arc/web.features.safetensors`), so a true 20-seed WikiText-calibration replay is impossible without the GPU backbone — skipped honestly, per brief. Two substitutes were run instead.

**(a) True-calibration trajectory audit** (from `freeze.json` proposal utilities, 64 proposals + init per arm): coordinate proposals beat the initial U=−0.08411 at **50/64 (78%)** vs uniform random draws at **7/64 (11%)**; accepted 8 vs 3. Coordinate search burned 9/64 evals on duplicate proposals (55 unique); uniform had 64 unique. The structural advantage is real but mechanistic, not magical: a single-coordinate move from a good incumbent usually stays in good territory, while a fresh uniform draw over {0,…,2}⁸ lands in good territory only ~1 time in 9.

**(b) 20-seed oracle replay** (diagnostic only): each held-out study in turn served as pseudo-calibration (seeds 1000–1019, preregistered RNG order, 64 proposals, both operators), final `a` evaluated on all studies; `transfer_U` excludes the pseudo-calibration study. Paired rsi−uniform:

| Pseudo-cal | cal_U mean diff (SD, frac>0) | transfer_U mean diff (SD, frac>0) | accepts rsi vs uni (mean) | a₃→0 rate rsi vs uni |
|---|---|---|---:|---:|
| GSM8K | +0.00822 (0.01436, 0.70) | +0.00604 (0.01982, 0.60) | 6.15 vs 2.30 | 20/20 vs 13/20 |
| ARC-C | +0.00537 (0.01826, 0.55) | +0.00395 (0.01784, 0.55) | 5.40 vs 2.15 | 20/20 vs 13/20 |
| C4 en | +0.00497 (0.01712, 0.60) | +0.00484 (0.02121, 0.55) | 5.80 vs 2.90 | 20/20 vs 12/20 |

Coordinate search consistently finds better calibration-set optima (+0.005…+0.008 mean) and *always* kills harmful a₃ (20/20 in all three pseudo-calibrations; uniform manages it only ~60% of runs) — a genuine, replicated operator property. But the transferred held-out advantage is **noise-dominated**: means +0.004…+0.006 against SDs of 0.018–0.021 and positive fractions of only 0.55–0.60. The single preregistered seed's +0.0053 macro sits well inside this distribution; so does GSM8K's −21 flip. One seed cannot certify operator superiority at this effect size.

**Scaling to r=32/64.** Grid size 5^r explodes (5⁸=390,625; 5³²≈2.3×10²²; 5⁶⁴≈5.4×10⁴⁴), so uniform random search's hit rate (~11% above init at r=8, and falling as good volume fraction shrinks) collapses exponentially, while a coordinate neighborhood grows only linearly (4r candidate moves: 32 at r=8, 128 at r=32, 256 at r=64) and each accepted incumbent-preserving step keeps its gains. Coordinate search's structural edge should therefore *grow* with rank — provided the proposal budget scales with r (64 proposals at r=32 samples only half the one-step neighborhood once, with repeats; budget ≳ 4r–8r proposals is the minimum sensible). The binding constraint at higher rank will not be search efficiency but calibration-set size: selecting r gains on 16,384 calibration bytes invites selection overfitting (at r=8, rsi's +0.0137 calibration edge over uniform already shrank to +0.0053 macro held-out and reversed on GSM8K).

## 5. Recursive Why-Peel

- **Why 1 — Why did rsi_coord beat uniform on ARC-C/C4 but lose GSM8K by 21 pts?** Because a₄=2 (uniform) vs 0.5 (rsi) gains +798 GSM points along the swap path, overturning rsi's a₀/a₂ advantages there but not on ARC-C/C4; byte-class ledger: GSM letters −90 and punct −44 overwhelm whitespace +112, while ARC/C4 letters gain +61/+70. Digits are innocent (+3/0/−1).
- **Why 2 — Why do coordinate differences flip sign by domain?** The a-vector changes almost no argmax choices (≤1 both-emit winner change per study). It only re-places max-probability mass across the fixed τ=0.67 line (191 of 194 net points are threshold crossings). Each study's borderline mass sits differently: GSM8K's extra rsi emissions on letter targets are wrong (+43 W), ARC-C/C4's are right (−33 W each).
- **Why 3 — Why does the searched head emit differently at all?** Search maximizes selective utility at fixed τ; the CE-trained head is calibrated for NLL, not for a −2 wrong-emission penalty at τ=0.67. Any `a` that suppresses confidence on marginal positions gains points. Scalar adapter damping (α*) captures only +0.006 macro of this — base logits dominate confidence — but coordinate-wise gains can surgically deflate harmful components (a₃ zeroing: +176/+266/+460 from grad on held-out).
- **Why 4 — What does a non-searched 1-DOF calibration knob achieve?** Temperature on grad logits (argmax-invariant, ORACLE pooled T=1.6): macro +0.0843. Temperature even on the raw base (`a=0`, T=1.8): +0.0776. Best-τ thresholding of grad alone: +0.0875 macro (per-study ORACLE). Every one of these exceeds `rsi_coord` at the preregistered point (macro −0.0026) by ~0.08–0.09 — twenty times the rsi-vs-uniform effect. The preregistered operating point, not the search operator, is the binding constraint.
- **Why 5 — So is coordinate selection real?** Partially. Under matched calibration it retains +0.0067 macro vs uniform at T=1.5 (+0.0057 at best-τ) and +0.0295 vs grad — a real confidence-ranking improvement (better precision at high confidence despite lower raw argmax accuracy). Mechanistically it reliably performs surgery uniform search usually misses (kill a₃: 100% vs ~60% of seeds; 78% vs 11% of proposals above init). But across 20 seeds its transferred advantage is +0.004…+0.006 ± 0.018–0.021 — indistinguishable from seed luck in any single run.
- **Why 6 — Bedrock?** The claim "coordinate search earned +0.0053 macro over matched uniform search" rests on two uncertified layers: (i) a fixed-τ operating point whose miscalibration is worth ~20× the effect, and (ii) one seed whose noise is ~3–4× the effect. Peel those and a small directional residue remains, but no measurement in LPI-420 A certifies it. That is the definition of a false bedrock at those layers.

**T4: `FALSE_BEDROCK_SUSPECT`** — exact layer: **(i) operating-point/calibration confounding (fixed τ=0.67, no temperature/threshold DOF in the design), (ii) single-seed search selection**. Not the coordinate operator itself, which shows replicated mechanistic advantages (a₃-kill, proposal hit-rate) that merit a properly calibrated, multi-seed test.

## 6. Minimal design insight for Blueprint A2

1. **Save calibration features to disk** (WikiText [1024,1152) hidden states + labels). Their absence made every scalar baseline in this peel an oracle; A2 must fit temperature/threshold/`α` on calibration only, then freeze.
2. **Compare operators at a matched, calibration-fitted operating point.** Report rsi vs uniform at the calibration-fitted (T or τ) applied identically to both, alongside the fixed-τ point. The estimand becomes "directional selection given sane calibration," which LPI-420 A estimates at ≈+0.006 macro — worth testing properly, not worthless.
3. **Multi-seed preregistration:** ≥20 paired seeds per operator on calibration, primary endpoint = mean transfer macro-U with its seed SD (expected SD ≈0.02 at this scale; power the study for a +0.005 effect or accept a larger minimum detectable effect). Single-seed coordinate-vs-uniform verdicts should be treated as uninformative by design.
4. **Keep coordinate moves; add component pruning as an explicit candidate operator.** The one replicated, cross-domain, mechanism-understood win is zeroing a₃ (+583 calibration pts; +176/+266/+460 held-out from grad; found by coordinate search in 20/20 oracle seeds). A "leave-one-out prune, then coordinate-tune survivors" operator would isolate this effect cleanly.
5. **Budget scaling if rank grows:** proposals ≳4r–8r for coordinate search at r=32/64, and grow calibration bytes with r to control selection overfitting; uniform search should be retired as comparator beyond r=8 (hit-rate collapse), replaced by the calibration-fitted 1-DOF temperature baseline plus multi-seed uniform at r=8 only.

Honest stop condition for A2: if, at matched calibration over ≥20 seeds, coordinate-vs-uniform transfer macro-U remains within seed noise (as the oracle replay suggests it may), the correct conclusion is that enuminous/RSI coordinate selection at this scale is a reliable *component-pruning* heuristic but not a measurable utility operator — and model-level effort should move to calibration-aware head training (abstention-aware loss) rather than search over gains.

*Artifacts: `why_peel_a/peel_a.py` (reproduction + baselines), `peel_a2.py` (anatomy/LOO/swap/byte-class/threshold), `peel_a3.py` (trajectory audit + 20-seed oracle replay), `probe_a3.py` (activation signs), `summarize.py` → `summary.txt`; JSON outputs alongside. All runs CPU-only (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`); zero bare asserts (require-style checks); zero weight files written.*

