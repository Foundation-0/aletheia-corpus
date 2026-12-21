# LPI-239 | SOP-25 x SOP-27 | Tidepool v2.1 pilot recursive why-peel (T1-T4 sieve)

**Verdict: both surprises peel to engineering causes. No T4 true-bedrock certificate was found for either.** Surprise A is a certified T1 measurement structure sitting on T2 certificate economics (the adaptive arm pays 64 to 66 ms of intermediate certificate work for 63.96 ms of scans saved, inside a 133.1 ms common-mode fixed cost). Surprise B is an exact frozen telescoping chain: of the 2.317791 BPB gap to AR, 69.39% is unlearned beyond-previous-byte context (T2 context-mixing, FALSE_BEDROCK_SUSPECT, no T4 certificate), 27.56% is compact-prior representation loss (T2, frozen-exact), 3.04% is Walsh residual drag (T2, frozen-exact), and the T1 exposure/objective overlay is evidenced non-dominant. The T3/T4 share of the G2 metric is 0 percent certified. Pure read-and-diagnose pass: no training, no benchmarks, no source edits, no lock taken.

Inputs read: `REPORT_W21_LPI239_TIDEPOOL_V21_PILOT.md`, `SOP27_WHY_PEEL_LPI239_TIDEPOOL_V20_PILOT.md`, `STAGE3B_TIDEPOOL_RECEIPT_S23901_V21_PILOT.json` (arm receipts Final_95, AR_final, MDLM_final and controls), and the v2.1 C++20 source at `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/` (`model.hpp`, `experiment.hpp`, `certificate.hpp`, `codecs.hpp`, `diagnostics_v21.hpp`, `config.hpp`). All line citations below are from that source tree.

## 1. Surprise A peel: 519/519 early certs, cert2 = 10, flips = 0, yet speed = 0.999x

### Layer 0: the recorded numbers (Final_95, receipt panel4)

Easy panel (512 windows, 1 hidden site each): depth 3.173828, all 512 exited early. Hard panel (512 windows, 32 hidden sites each): depth 5.986328, only 7 exited early. Early total 519, certified early 519, certified fraction 1.0, flips 0, bound violations 0, certified scan-2 easy 10, certified accuracy 0.166426. Total scans 4,690 vs 6,144 for a fixed 6-scan pass (scan savings 0.236654, gate 0.25, FAIL). Throughput ratio 0.999114 (full median 0.404643 s vs adaptive median 0.405002 s, gate 1.10, FAIL).

### Layer 1: what the speed metric actually times

`panel4/throughput_ratio` is `full_median_sec / adaptive_median_sec` over two timed runs of the same 1,024-window replay panel (`experiment.hpp:818-849`, gate at `experiment.hpp:1159`). The fixed-scan decomposition in the same receipt gives the marginal scan cost exactly: fixed/2 = 0.223198 s, fixed/6 = 0.403369 s, so one scan-round over all 1,024 windows costs 45.04 ms, i.e. 43.99 us per window-scan (fixed/3,4,5 confirm within +/-5 percent). The common-mode fixed cost is F = 133.1 ms: model init plus two encoders, the final labels certification of all 16,896 hidden sites (`model.hpp:431-447`, run in both arms because `labels` defaults true), and per-hidden-site post-scoring `logits_at` + `softmax_256` with 4,325,376 exp calls (`experiment.hpp:828`). F is 33 percent of the full run and is paid identically by both arms.

### Layer 2: the accounting identity

Adaptive saves 6,144 - 4,690 = 1,454 window-scans = 63.96 ms of scan time. Scan-only prediction: 404.6 - 64.0 = 340.7 ms. Measured adaptive median: 405.0 ms. Residual: 64.3 to 65.6 ms of extra work paid only by the adaptive arm. By elimination this residual is the intermediate certificate latch: the only adaptive-only code path is the break-and-check block at `model.hpp:419-428` (post-scoring and final certification have identical cost in both arms).

### Layer 3: the exact C++ mechanism

After each scan k = 1..4 the v2.1 latch calls `contextual_certificate` for every hidden site, gated by `k+1 >= (hidden<=8 ? 2 : 4)` (`model.hpp:421`), breaking at the first uncertified site (`model.hpp:423-425`). Each call (`model.hpp:317-333`) costs: a 64-double copy plus the 256-byte coordinate-gather logit row (`codecs.hpp:30-38`, cheap: 4 loads per byte, not a matvec), W4 re-quantization of the 32 prior values (32 half round-trips, `model.hpp:300`) plus the 63-group bias readout (`model.hpp:305`), `max_element` over 256, then a 255-competitor loop with two `std::nextafter` outward-rounding calls per competitor (`lower`/`upper`, `certificate.hpp:3-4`; `model.hpp:328,330`): 510 nextafter calls per site-check.

### Layer 4: counted rounds vs saved scans (the panel misalignment)

- Easy panel: checks after scans 2..depth per window, one hidden site each: sum(depth-1) = 1,625 - 512 = 1,113 single-site checks. Scan savings 3,072 - 1,625 = 1,447 window-scans = 63.65 ms.
- Hard panel: the `k+1>=4` gate forces every hard window to be checked after scan 4 AND after scan 5: 1,024 certificate rounds. Only 7/512 ever pass, all at depth 5 (hard depth sum 3,065 = 505x6 + 7x5 proves all 7 early hard windows exited at depth 5 and none at depth 4). Scan savings: 7 window-scans = 0.31 ms. Each round scans hidden sites 16..47 in order until the first failure, so it costs between 1 and 32 site-checks (first-failure positions are not logged in the receipt).
- Totals: intermediate site-checks between 2,354 and 33,881; implied per-site-check cost from the 64-66 ms residual: 1.9 to 27.9 us. The operator count (510 nextafter calls plus gather plus 32 half round-trips plus readout) points to the middle of that range, about 3 to 7 us, consistent with hard rounds scanning roughly 8 to 20 sites before first failure. The exact split is not derivable from the receipt; see the instrumentation note in section 3.
- The hidden-site mass is on the hard panel: 16,384 of 16,896 hidden sites (97.0 percent) sit in windows that save almost no scans, while the easy panel (3.0 percent of hidden sites) produces 99 percent of the scan savings.

### Layer 5: why certification is sound but economically irrelevant

0 flips, 0 bound violations and 519/519 certified are correct: the certificate proves early-exit invariance, not correctness (certified accuracy 0.166426 means certified windows are stably wrong 83 percent of the time). Worse, at depth 6 the certificate is vacuous: the tail-bound loop `for(n=k+1;n<6;++n)` (`model.hpp:413`) is empty at k = 5, so tail = 0 and the test at `model.hpp:330` degenerates to gap > 2^-38, a non-tie test. `certified_sites = 16,896` decomposes as 16,160 vacuous depth-6 sites (505 windows x 32 hard sites) plus 736 meaningful early-exit sites (512 easy + 7x32 hard). So "100 percent certified" mixes meaningful and vacuous certificates, and the vacuous ones cost real time in both arms.

### Layer 6: sieve classification for Surprise A

- T1 (measurement/control-flow artifact): (a) the common-mode F = 133.1 ms caps any achievable ratio at (133.1+206.3)/(133.1+270.3) = 0.841x even with free certificates, versus the scan-only bound 0.763x; (b) the latch charges certificate work only to the adaptive arm, so the 1.10x gate compares scans-saved against certificates-paid without accounting for dilution; (c) trial spread (adaptive trials 0.396 to 0.514 s, full 0.401 to 0.413 s) is about +/-5 percent and swamps the ~1 percent effect, so 0.999x means "no measurable speedup", not a precise 0.999.
- T2 (structural certificate-cost overhead): per-site certificate cost (about 3 to 7 us by operator count) exceeds per-site scan-step cost (43.99 us / 64 sites = 0.69 us) by roughly 5 to 10x; the hard panel's 32-site conjunction plus the `k+1>=4` gate makes it pay 1,024 rounds for 7 saved scans.
- T3: none. No information-theoretic bound is involved; certification soundness is orthogonal to certification economics.
- T4: no true-bedrock certificate that certified early exit cannot be made to pay off. The overhead is engineering-fixable (pre-filter, vectorized pair loop, cheaper schedule, skipping vacuous final certificates). Tag: FALSE_BEDROCK_SUSPECT for any claim that certified early exit is inherently unable to yield speedup. The measured 0.999x itself is a certified T1/T2 accounting identity (residual equals latch work by elimination).

## 2. Surprise B peel: 4.7515 vs AR 2.4337 vs MDLM 5.4881

### Layer 0: the gap

4.751508 - 2.433718 = 2.317791 BPB (Final_95 fp32 vs AR_final fp32, same 30 s budget, same manifest, seed 23901).

### Layer 1: the MDLM win dissolves under SOP-25

MDLM_final 5.488131 is 0.006944 WORSE than the frozen unigram null 5.481188. Tidepool's real edge over unigram is 0.729679 BPB, not 0.737. The "beat MDLM" surprise is mostly MDLM's own below-unigram failure at this budget/exposure (650 updates, 289,800 text targets, 36.9 percent overhead), not Tidepool skill.

### Layer 2: exact frozen telescoping chain

All nulls are frozen-wall-weight counterfactuals on the same 128 windows x 8 suffix targets in FP64, computed in `diagnostics_v21.hpp:22-68`:

- compact_prior_only 4.680987 (Walsh residual zeroed, bias + prior only; `diagnostics_v21.hpp:40`)
- model 4.751508 = compact_prior_only + 0.070521 residual drag (`diagnostics_v21.hpp:39` vs 40)
- full_bigram_only 4.042207 (diagnostic 256x256 FP64 table, outside the locked payload; `diagnostics_v21.hpp:46-47`)
- compact_prior_only - full_bigram_only = 0.638781 compact representation loss
- full_bigram_only - AR = 1.608489 beyond-previous-byte context

Identity, exact to 6 decimals: 2.317791 = 1.608489 (69.39 percent) + 0.638781 (27.56 percent) + 0.070521 (3.04 percent). Each step changes exactly one channel, so unlike generic frozen swaps these components telescope without overlap. Cross-checks that the sphere residual is net-negative in every combination: full_bigram_residual - full_bigram_only = +0.888605; unigram_residual - unigram_only = +0.299559; model - compact_prior_only = +0.070521. Also shuffled_context 7.214253 (+2.462744 vs model) shows the prior is heavily relied on and wrong previous-byte context is actively harmful.

### Layer 3: why each component owns its fraction

(a) 0.638781 compact representation loss (T2, frozen-exact): the deployed prior is 256 previous-byte rows x 32 output groups = 8,192 scalars, W4-quantized with 16 marginal pseudocounts (`model.hpp:285-305`), versus the diagnostic full table 256x256 FP64 (524,288 B). The compact prior captures 0.800201 of the bigram's 1.438981 BPB signal versus unigram: 55.6 percent within budget.

(b) 1.608489 beyond-previous-byte context (T2 context-mixing, T3 suspicion unresolved): AR's causal attention with learned 257x64 embeddings extracts full left-context structure. Tidepool's only positively-valued context channel is the previous-byte prior; the sphere residual (the only other carrier: local mixing radius 16 over two encoders and six scans, 32-dim global pressure) is currently net-negative, so Tidepool has no positively-valued channel beyond the previous byte.

(c) 0.070521 residual drag (T2, frozen-exact): the 0.75x Walsh readout (`model.hpp:305`) adds noise relative to prior-only.

### Layer 4: the T1 overlay (masking, objective, loss weighting, step count, exposure)

Logged but not frozen-isolable: text targets 320,282 (Tidepool) vs 670,208 (AR), 2.09x fewer; the v2.1 sampled revealed-prefix substitution halved Tidepool targets versus v2.0 P4 (696,192). Updates 828 vs 754 vs 650 at equal 30 s wall; processed sites 1,261,312 vs 765,952 vs 659,456. Loss weighting: scan-2 CE 0.25, scan-4 CE 0.15 plus margin penalties, visual objective fixed weight 4, 7 text canvases vs 1 image canvas per wave. Training distribution is masked infilling (sees right context) while panel1 eval is left-context teacher-forced. Evidence T1 is NOT dominant: v2.0 P4 had target parity (696,192 vs AR 689,024) and trailed by 2.442674, essentially the same gap; train suffix BPB 4.719499 vs validation 4.751508 (generalization gap 0.032) puts the model in the underfitting regime. Exposure modulates the gap, it does not own it.

### Layer 5: T3/T4 sieve for Surprise B

- Protocol: `conditional_scores` (`experiment.hpp:586-603`) is arm-agnostic: hide the last 8 bytes, score j = 56..63, mark the true byte observed. Hidden sites initialize to pure noise at time = 1 (`model.hpp:149-172`), no true-byte leakage. AR causal attention sees exactly the same revealed bytes. Teacher-forced protocol discrepancy = 0 BPB (confirmed by the v2.0 compiled probe). The receipt string "causal greedy fill" (`experiment.hpp:660`) is a static label; greedy fill applies to panels 2/3, not panel1.
- No representational lower bound: the fixed-frame head can represent sharp deterministic predictions (v2.0 peel T4: deterministic-label CE minimum 0.000098636557 BPB at z = C_y with supporting-hyperplane optimality on the ball). Shannon conditional-entropy bounds bind AR equally.
- The only genuine T3 structure (independent suffix marginals exceed chain coding by conditional total correlation / 8) lives in the live-sampling panel (panel3), not in the G2 BPB metric.
- No T4 true-bedrock certificate exists for the 1.608489 component. Tag: FALSE_BEDROCK_SUSPECT, keep peeling via the ranked list below.

Fraction answer for the 2.317791 BPB gap: (i) T1 masking/objective/exposure/step-count: not separately quantifiable from frozen data, evidenced non-dominant by the v2.0 parity control; (ii) T2 representation/head/geometry/context-mixing: owns 100 percent of the gap in the frozen chain (27.56 percent compact representation + 3.04 percent residual drag + 69.39 percent context mixing); (iii) T3/T4 fundamental non-AR or joint-entropy lower bound: 0 percent certified for the G2 metric.

## 3. Future-back inversion: ranked minimal surgical fix list for v2.2

Standing inside a Tidepool v2.2/v3.0 that beats both MDLM and passes G2+G5 on bare AVX-512, the absurd default is treating certification economics and context channels as properties of the algorithm rather than of the current wiring. Ranked by frozen-exact value first, then expected value:

| Rank | Fix | Tag | Exact target | Expected quantitative delta | Falsifiable kill gate |
|---|---|---|---|---|---|
| 1 | Gate the Walsh residual behind a learned zero-initialized scalar, or train the residual around the prior with an explicit improvement constraint | T2 | `model.hpp:305` (`contextual_readout`) and the residual readout slots | Frozen floor -0.070521 BPB (4.751508 to 4.680987 if zeroed) | Frozen compact_model_bpb - compact_prior_only_bpb must be <= -0.05; today +0.070521 |
| 2 | Frequency-adaptive allocation of the same 8,192 prior scalars (the report's own G2 next peel) | T2 | `model.hpp:285-287` (`prior_slot`/`prior_row`/`prior_col`) plus slot layout | Up to -0.638781 BPB at full-table parity; first kill threshold -0.302 BPB | Frozen null/compact_prior_only_bpb >= 4.378688703 means kill |
| 3 | Give the sphere residual a positively-valued multi-byte left-context channel: train left-context CE at every scan on revealed-prefix tasks, or extend the prior to 2-byte context within the same 8,192 scalars | T2/T3 | `model.hpp:361-429` (scan loop) plus early-CE loss wiring `model.hpp:640-739` | Up to -1.608489 BPB (AR parity on this axis); capture >= 25 percent (-0.40) to matter | Paired BPB improvement >= 0.10 over the prior-only null at matched exposure, else kill |
| 4 | G5 certificate economics: cheap top-2-gap pre-filter before the full certificate so failing hard rounds cost about 1 site-check; move the hard latch gate k+1>=4 to k+1>=5; vectorize the 255-competitor loop | T1 | `codecs.hpp:132-137` (`byte_logits_top2_double`); `model.hpp:421`; `model.hpp:328-330` (510 nextafter calls per check) | Recovers most of the 64-66 ms residual, ratio toward the 0.841x scan-only bound | Speed ratio >= 1.10 with certified_fraction >= 0.5, flips = 0, certified_scan2_easy >= 64 |
| 5 | Attack the common-mode fixed cost: skip the vacuous final-depth certification when depth == 6 (tail = 0 at k = 5, test degenerates to gap > 2^-38), removing 16,160 wasted site-checks from both timed arms | T1 | `model.hpp:413-414` and `model.hpp:330`, final labels block `model.hpp:431-447` | With fix 4, projected ratio about (60+206)/(60+270) = 1.24x | full_median_sec reduction >= 20 percent plus the fix-4 clause set |
| 6 | Restore text exposure: undo the target halving from the sampled revealed-prefix substitution (696,192 in v2.0 P4 to 320,282 in Final_95; AR 670,208) | T1 | `experiment.hpp` suffix-mask training branch | Enabler for fixes 2-3, no frozen BPB delta | text_targets >= 600k at matched wall with G1 overhead < 15 percent |

Conditional last resort [T3], only if fixes 1-6 fail: explicit chain-rule suffix factorization for the live panel (conditional total correlation bound). No T4 certificate exists; it remains FALSE_BEDROCK_SUSPECT.

Instrumentation note for the next pilot: log the per-round first-failure site index in the latch (`model.hpp:423`). Today only a range is derivable (2,354 to 33,881 intermediate site-checks, per-check cost 1.9 to 27.9 us); the exact split would pin the certificate cost model.

## 4. Stop boundary

Both surprises survive the four-test sieve as engineering candidates with explicitly bounded restrictions. Surprise A: a certified T1/T2 accounting identity, FALSE_BEDROCK_SUSPECT on any inherent-inefficiency claim, no T3 bound. Surprise B: an exact frozen telescoping chain owning 100 percent of the gap in T2 channels, FALSE_BEDROCK_SUSPECT on the 69.39 percent context component because no T4 certificate exists, T1 overlay evidenced non-dominant. No training runs, no heavy benchmarks, no source edits, and no writes outside the two requested scratch outputs were performed.
