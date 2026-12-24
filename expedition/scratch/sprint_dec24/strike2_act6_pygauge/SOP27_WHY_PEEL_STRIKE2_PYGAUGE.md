# SOP-25 × SOP-27 Why-Peel | Strike 2 (Act 5 Confound Control + Act 6 PY-Gauge)
Scope: read-only audit of `strike2_act6_pygauge/` (job `6b2d24231ba84414f28eccdd`, L4, 366.163 s, $0.081369556, 60 fits, 3 seeds 17/29/43, 1,509,760 params, `WEIGHTS=0`). Numbers verbatim from `logs.json`, `STAGE1_VERDICT.json`, `gate1_confound.json`, `gate2_gauge_safe_l2.json`, `gate3_4_pygauge.json`, `strike20_reference.json`. All pairs = English / CPython BPB.

## SOP-25 Expectation-Mismatch Inversion
- **Gate 3 expected** PY-Gauge (V=2048, 19.5930% embedding) to beat cold ceilings 2.7236 / 2.4565. Those ceilings are literally Strike 20 `Static_8192` (2.723618 / 2.456540, `strike20_reference.json:3`, `../../overnight_wave_dec24/strike20_horizon_audit_gpu/audit/README.md:13-14,32,94`) built with **69.46%** embedding share. Inversion: PY-Gauge beats every *dynamic* reset arm (`reset_l2` 2.981678 / 2.598094; `reset_safe` 2.992647 / 2.459425) but loses to an 8× larger static BPE it is forbidden by the 20% cap to match. English FAIL is a **criterion/basis mismatch**, not a cache bug.
- **Gate 4 expected** py_doc ≤ 2.373 / 1.971 AND `p<0.001` on 3 seeds (`df=2`, `t_crit=31.5991`). It beat both comparators at `p~1e-11..1e-72` per document, missed ceilings by +0.041488 / +0.004461, and failed `p<0.001` only because `df=2` demands t=31.60 while observed t=7.31/5.62 (vs `doc_l2`) and 27.64/12.26 (vs `static_slide`). Strike 20 used 10 English / 5 CPython seeds (`PROTOCOL.md:9`). Inversion: power artifact + ceiling calibration, not effect absence.
- **Gate 1/2 expected** sliding advantage to be document-specific and L2 to be gauge-safe; both PASS after exact interventions.

## T1–T4 Bedrock Sieve (overall FAIL attribution)
| Tier | Share of formal FAIL | Exact evidence | SOP-27 verdict |
|---|---|---|---|
| **T1** artifact/budget/power | **55%** | `df=2` `t_crit=31.5991`; 4/4 Gate-4 `p<0.001` failures flip to pass at 5–6 seeds (wiki/MTF n=5 p=7.03e-4; cpython/MTF n=6 p=5.09e-4; wiki/slide n=4 p=6.76e-5; cpython/slide n=4 p=7.64e-4); 300×12×256 fixed budget | Real, fixable by seed count only; **cannot** close English ceilings |
| **T2** basis/representation | **30%** | `V=2048` tied `263,040` emb (`295,808` incl pos = 19.5930%, `experiment.py:74-85`) vs `Static_8192` `1,048,704` (69.46%); 1.8523 vs 4.2692 B/tok (wiki); `static-reset_l2 = -0.259904` | **Bedrock** for English cold-start +0.235881 and doc ceiling +0.041488 |
| **T3** algorithmic/accounting | **10%** | `nll` mixture (`experiment.py:107-124`), 5 float32 fields/pos (`gauge.py:96`), 6 tag vectors, `471,859,200` head FLOPs vs `9,599,031,705,600` dense (0.0442% reduction, `STAGE1_VERDICT.json:293`); Gate-1 residual generic warmup | Small real cost; net beneficial (`py_reset-reset_l2 = -0.022197 / -0.244527`) |
| **T4** irreducible rate-distortion | **5%** | Unadapted CRP table on 160 B resets: `K≈27.67/28.57` types in `n≈62.10/56.83` units, `dK/n=0.2228/0.2513`, `max_entries=23/20`, hit rate `0.952%/2.631%` | Genuine cold-start tax, repaid on CPython, not on English |

## Mystery 1 | Gate 2 Sign-Flip Operator (T3 barrier fix; SOLVED)
Exact operator: `orig L2 = learn(streams)` vs `safe L2 = learn(streams, barriers(closed))` (`data.py:327-330`); `merge(e, rules)` applies global `stream.replace(pair, chr(code))` (`codec.py:117-120`), where `e = encode(b, direct, spell, state)[0]` (`data.py:364-368`). Barrier set (`data.py:178-181`):
`B = {BASE+CLOSED .. NEW-1} ∪ {BASE+i : closed[i] ∩ P ≠ ∅}`, `P = "()[]{}:,.=\r\n"`.
`learn` (codec.py:82-106) inserts `END` between events and executes `stream ← stream.translate({i: END for i in B})` at `codec.py:90-91`, then counts only eligible adjacent pairs `x≥0 ∧ (x < NEW-BASE ∨ x ≥ FIRST-BASE)` (`codec.py:98`) and picks `argmax freq` (`codec.py:101`). Thus `safe_check` (`data.py:184-190`) guarantees no merge touches control or punctuation-bearing closed symbols; `orig` has no such barrier.
Offline replay on cached corpora (identical hashes, `data.py:156-174`): both yield 244 rules, but **242/244 (wiki)** and **244/244 (cpython)** differ; orig rules containing a structural closed symbol = **9 wiki / 76 cpython**, safe = **0 / 0**; lossless test decode 60/60 wiki, 20/20 cpython.
Sign flip (`gate2_gauge_safe_l2.json:131-176`): `NoL2 - orig L2` = `+0.103862 / -0.076613` (reset), `+0.059817 / -0.033248` (doc) → `NoL2 - safe L2` = `+0.092894 / +0.062057` (reset), `+0.059781 / +0.021656` (doc). CPython swing = **+0.138670 / +0.054905** BPB; English = `-0.010968 / -0.000036`. Root cause: orig L2 absorbed 76 structural delimiters into merged symbols, so global `replace` crossed lexical-unit boundaries and corrupted the MTF gauge; barrier translation restores unit-aligned merges.

## Mystery 2 | Gate 1 Residual Swap Gain = Generic Prior (T3/T4, not document memory)
From `logs.json` `subset` events (`swap` 1,200,482 / 289,272 B; `both` 1,143,977 / 242,047 B; `control` at `data.py:217-314`, `ctrl["empty"]=data["test"]["reset_l2"]` at `data.py:389`):
| Stratum | `L_empty-L_unrelated` | `L_unrelated-L_correct` | `L_empty-L_correct` | `L_slide-L_unrelated` |
|---|---|---|---|---|
| wiki `swap` | **+0.069093** | +0.608220 | +0.677313 | -0.367407 |
| wiki `both` | +0.067282 | +0.611864 | +0.679147 | -0.371696 |
| cpython `swap` | **+0.166058** | +0.453655 | +0.619713 | -0.144427 |
| cpython `both` | +0.153712 | +0.448382 | +0.602093 | -0.167052 |
Residual share of total empty→correct gain: **10.20% / 26.80%** (`swap`), **9.91% / 25.53%** (`both`); document-specific component = **89.80% / 73.20%**. On `no_hit` blocks (0 prior-document matches; 3,630 / 1,419 B) residual stays **+0.037954 / +0.059910** while `L_unrelated-L_correct` flips negative (`-0.037954 / -0.059910`); `near_only` wiki +0.027130. Byte-for-byte vs slot-matched donors give nearly identical residual, so it is neither byte volume nor slot count. Verdict: residual is **generic corpus/domain prior + bytes-per-token rank-warmup** of a populated L2 cache (populated ≠ document-specific); the -0.367407/-0.144427 collapse of sliding vs swapped plus +0.267226/+0.383420 distant-hit MTF gain (`gate1_confound.json`) confirm Gate 1 PASS is genuine.

## Mystery 3 | Gate 3 English-vs-CPython Asymmetry (T2 bedrock + T4 tax)
Exact PY parameters: `D=0.5, THETA=10.0, RHO=0.97` (`gauge.py:13-15`); `Memory.prior = log((n-DK)/(THETA+DK))` (`gauge.py:58-60`); `lookup → ((c-D)/(n-DK), RHO^age/Z, tag)` (`gauge.py:62-71`); `update` lazy `Z=1+ρ(Z-old)` (`gauge.py:73-78`); BPE `vocab_size=2048, initial_alphabet=512, min_frequency=2` (`gauge.py:22-35`, `experiment.py:24-25`); `mem=Memory()` per 160 B block for `py_reset`, per doc for `py_doc` (`gauge.py:101-105`, `data.py:45-46`); 5 float32 features incl. tags 0..5 (`gauge.py:96,112-127`, `experiment.py:80-82,92-100`); exact mixture `L = -logaddexp(-base-softplus(g+prior), log α - softplus(-(g+prior)))`, `α=(1-σ(a))(c-D)/(n-DK)+σ(a)ρ^age/Z` (`experiment.py:118-124`).
**Exact arithmetic decomposition of the +0.235881 English gap** (vs 2.7236): `+0.259904` (`reset_l2 2.981678 − static 2.721775` = T2 basis/cap, **110.2%**) `− 0.022197` (`py_reset 2.959481 − reset_l2` = PY copy-channel gain, **−9.4%**) `− 0.001825` (ceiling 2.7236 − static 2.721775, **−0.8%**) = `+0.235881`. CPython mirror: `+0.143410` (`reset_l2 − static`) `− 0.244527` (PY gain) `− 0.001816` (ceiling 2.4565 − static 2.454684) = `−0.102933`. PY copy utility is **11.0× larger** on CPython than English.
**T1 false-bedrock falsified:** active tokens differ (wiki `py_reset` 310,307 = 33.670% of 921,600 vs `static` 132,547 = 14.382%, `reset_l2` 374,152; cpython `py_reset` 255,001 = 27.669%), but raw bytes sampled = `train_tokens × bytes/scored_tokens` ≈ **574,776 / 579,779** for PY vs 565,865 / 535,505 static and 574,390 / 563,731 `reset_l2` — all ≈ `300×12×160 = 576,000 B`. No byte-budget starvation.
**T3/T4 CRP cold-start tax (computed from local cached corpora):** English 160 B blocks `n=62.097, K=27.668, K/n=0.4456, dK/n=0.2228, log prior odds=+0.7055, P_copy_prior=0.6694`; CPython `n=56.828, K=28.566, K/n=0.5027, dK/n=0.2513, log odds=+0.5608, P_copy_prior=0.6366`. English actually has *higher* copy prior and *lower* discount drain, so `d=0.5` is **not** mis-tuned for English. Asymmetry is realized cache utility: `point_queries` test hits `4,773/501,557=0.952%` (`max_entries=23`) wiki vs `3,534/134,342=2.631%` (`max_entries=20`) cpython (2.76×); train `0.856%` vs `2.647%`; closed-vocab unit share `77.20%` vs `82.54%`. Verdict: English FAIL = **T2 110.2% − T3 9.4% − T4/ceiling-calibration 0.8%**; no T1 fix closes it.

## Mystery 4 | Gate 4 Win Yet Ceiling/p-Value Fail (T1 power + T2 ceiling)
Per-seed BPB (mean / SD, `fit` events):
| Case | `py_doc` | `static_slide` | `doc_l2` | `doc_safe` |
|---|---|---|---|---|
| wiki | 2.417402 / 2.420814 / 2.405247; **2.414488 ± 0.008182** | 2.696496 ± 0.010331 | 2.477856 ± 0.006979 | 2.477892 ± 0.009566 |
| cpython | 1.955655 / 1.957799 / 2.012929; **1.975461 ± 0.032466** | 2.408358 ± 0.029135 | 2.078653 ± 0.011079 | 2.023749 ± 0.004872 |
`py_doc` beats `static_slide` by **+0.282009 / +0.432897** BPB and `doc_l2` by **+0.063368 / +0.103192** (`gate3_4_pygauge.json:66-87,256-277`); ceiling gaps **+0.041488 / +0.004461** (wiki 0/3 seeds under 2.373; cpython 2/3 under 1.971, seed 43 outlier 2.012929).
**Per-document paired tests** (per-doc BPB diffs, 180 wiki / 60 cpython obs = docs × 3 seeds; scipy-verified `ttest_1samp` / `wilcoxon`), sign: negative = `py_doc` better:
| Contrast | unweighted doc mean | t | p_t | Wilcoxon p | sign p |
|---|---|---|---|---|---|
| wiki `py_doc-doc_l2` | -0.073716 (byte-wt -0.063368) | -30.017 | **8.94e-72** | 3.60e-31 | 2.13e-50 |
| wiki `py_doc-static_slide` | -0.242294 (byte-wt -0.282009) | -22.803 | **7.77e-55** | 2.80e-31 | 2.36e-52 |
| cpython `py_doc-doc_l2` | -0.132325 (byte-wt -0.103192) | -20.516 | **1.54e-28** | 1.67e-11 | 1.74e-18 |
| cpython `py_doc-static_slide` | -0.345271 (byte-wt -0.432897) | -21.127 | **3.35e-29** | 1.67e-11 | 1.74e-18 |
Doc-length strata (`py_doc − doc_l2`, negative = PY win; exact local corpus lengths sum-verified to 1,287,656 / 376,707 B):
| Case / stratum | docs / bytes | `py_doc` − `doc_l2` | p_t | p_Wilcoxon |
|---|---|---|---|---|
| wiki <2KB | 0 / 0 | — | — | — |
| wiki 2–8KB | 16 / 90,591 | **-0.090771** | 3.45e-22 | 1.68e-09 |
| wiki >8KB | 44 / 1,197,065 | **-0.067514** | 5.02e-54 | 2.98e-23 |
| cpython <2KB | 2 / 3,532 | **-0.103408** | 7.95e-04 | 3.60e-02 |
| cpython 2–8KB | 4 / 14,449 | **-0.161091** | 9.08e-08 | 2.53e-03 |
| cpython >8KB | 14 / 358,726 | **-0.128237** | 8.43e-20 | 1.71e-08 |
Win holds at every length. **T1 power artifact:** `df=2` `t_crit=31.5991` vs `t_obs=7.310/5.618` (vs `doc_l2`) and `27.644/12.259` (vs `static_slide`); with n=5/6 seeds all four `p<0.001`: wiki/MTF 5→7.03e-4, cpython/MTF 6→5.09e-4, wiki/slide 4→6.76e-5, cpython/slide 4→7.64e-4.

## Actionable Verdict & `Moissanite-Labs/weft` PR Guidance
1. **Ship Strike 2 honestly as-is (2 PASS / 2 FAIL)** — no GPU re-run needed: Gate 1 MTF confound control (document-specific 89.8%/73.2%, generic residual 10.2%/26.8%), Gate 2 Gauge-Safe L2 exact delimiter-barrier fix (CPython +0.138670/+0.054905 swing), Gate 3 CPython cold-start win (-0.102933), Gate 4 `PY-Gauge` full-doc wins (+0.282009/+0.432897 vs sliding; +0.063368/+0.103192 vs `doc_l2`, per-doc `p≤1e-28` at every length), with explicit disclosure of English cold-start +0.235881, doc ceiling gaps +0.041488/+0.004461 and `df=2` power limits.
2. **No T1-only fix can close English cold-start or doc ceilings** (T2 basis/cap = 110.2% of the cold gap; Static_8192 ceiling needs 69.46% embedding vs 19.5930% cap). Raising `PY` V to 8192 would exceed the 20% cap and is a criterion change, not T1.
3. **Optional minimal Strike 2b (single variable = seed count 3→6):** add seeds `71/101/127` (`codec.py:21`), ~2× cost (~$0.16, ~12 min), reusing `experiment.py` unchanged; this clears all four `p<0.001` Gate-4 tests (T1) but leaves Gate-3 English and Gate-4 ceilings FAIL. Report it as a power-only addendum, not a fix.
