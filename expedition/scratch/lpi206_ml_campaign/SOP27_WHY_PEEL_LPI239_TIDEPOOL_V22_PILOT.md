# LPI-239 | SOP-25 x SOP-27 | Tidepool v2.2 pilot expectation-mismatch inversion peel (T1-T4 sieve)

**Verdict: all three expectation mismatches peel to T1/T2 engineering causes with exact accounting identities. The T3 "apples-to-oranges" hypothesis for G2 is REFUTED by the harness code: both arms are scored under the identical chain-rule teacher-forced protocol. T4: FALSE_BEDROCK_SUSPECT on the 2.268 BPB gap, with the exact missing operator identified (the frozen diagnostics suite was never run on v2.2 weights; the receipt `diagnostics` field is empty). Pure read-and-diagnose pass: no training, no benchmarks, no source edits, no lock taken. Only the two requested scratch outputs were written.**

Inputs read: `REPORT_W22_LPI239_TIDEPOOL_V22_PILOT.md`, `SOP27_WHY_PEEL_LPI239_TIDEPOOL_V21_PILOT.md`, `STAGE3B_TIDEPOOL_RECEIPT_S23901_V22_PILOT.json` plus arm receipts `Final_95.json`, `AR_final.json`, `MDLM_final.json`, and the v2.2 C++20 source at `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/` (`model.hpp`, `experiment.hpp`, `quant.hpp`). Cross-pilot numbers from `stage3b_v21_pilot/` (`AR.json`, `AR_final.json`, `Final_95.json`). All line citations are from the v2.2 source tree. All arithmetic below was recomputed exactly in Python from the receipt values.

## 1. Mismatch 1 (G2 invariance): gap 2.318 -> 2.268 despite fixes #1-#3

### Layer 0: exact cross-pilot arithmetic (the gap moved because the CONTROL moved)

- Gap v2.1 = 4.751508485 - 2.433717596 = 2.317790889 BPB. Gap v2.2 = 4.846769820 - 2.578578410 = 2.268191410 BPB. Delta = -0.049599479.
- Tidepool delta = +0.095261335 (WORSE). AR control delta = +0.144860814 (WORSE). Identity, exact to 9 decimals: delta_gap = delta_tidepool - delta_AR = 0.095261335 - 0.144860814 = -0.049599479.
- Provenance: the v2.2 AR_final weights (9783f3bf...) are bit-identical to the v2.1 PRELIMINARY AR arm (`stage3b_v21_pilot/AR.json`, BPB 2.578578410), not to the v2.1 final AR arm (0fd27759..., BPB 2.433717596, 754 updates). So 100 percent of the gap narrowing came from swapping in a worse AR control; Tidepool itself regressed +0.095261 on validation while its train suffix BPB improved -0.036431144 (4.719498983 -> 4.683067839). The train-to-validation gap widened from 0.032009502 to 0.163701981, a 5.1x generalization blowout at the 30 s budget.

### Layer 1: the expectation itself was a category error

The v2.1 peel's "up to -2.31 BPB recovery" was the sum of FROZEN-WEIGHT counterfactuals computed at v2.1 weights (fix 1: -0.070521 residual drag; fix 2: up to -0.638781 compact representation; fix 3: up to -1.608489 beyond-previous-byte context; sum -2.317791). Those are representation ceilings of the v2.1 model, not predictions of what 30 s of training with the new channels achieves. Realized on validation: +0.095261335, the wrong sign. Realized on the train suffix: -0.036431144, directionally right but 58x smaller than the largest single frozen promise. The v2.2 pilot treated frozen-exact deltas as training predictions; that is the root expectation mismatch.

### Layer 2: T1 sieve (bug / wiring / grad / init / masking-of-context-features)

- (a) Control instability (wiring of the pilot, not the model): the AR control changed between pilots by +0.144861 BPB with no code change to the AR path (bit-identical reuse of the preliminary run). Any sub-0.15 BPB "improvement" claim is inside control noise.
- (b) Masking-of-context-features / train-eval distribution shift: fix #6 gated OFF the v2.1 sampled revealed-prefix substitution (`experiment.hpp:122-129`, condition `variant.v21&&!variant.v22`). In v2.1 some training examples were revealed-prefix, time=1, i.e. protocol-matched to the panel1 chain-rule eval; in v2.2 training is pure random-mask infilling only (mask counts {1,8,16,32,48,56,64}, time in {1, 0.875}). Text targets rose 320,282 -> 720,384, but the eval-like example class was removed entirely. This is a plausible T1 contributor to the validation regression alongside the widened train-val gap.
- (c) Init/grad: fix #1's gate is zero-initialized (`model.hpp:288-291`, self-test `v22.gate.zero_init`), so at init the readout is bias+prior only; the gate gradient (`model.hpp:336-341`) moves it during the 30 s budget. The gate value itself is NOT logged in any receipt metric (the `visual_gain` metric reads slot index [0], not the gate at [63]); the learned pixel gain collapsed 0.012443315 -> 0.000178270. Unlogged gate value = instrumentation gap, flagged.
- (d) The expectation mis-set itself (Layer 1) is a T1 process error.

### Layer 3: T2 sieve (metric / architecture / basis mismatch)

Not a metric mismatch (see T3 below), but an architecture/basis gap: fixes #2 and #3 extend only the LOCAL channel (bigram radius 1, skip-1 radius 2, both reading the same 8,192-scalar prior table). The v2.1 frozen chain attributed 69.39 percent of the gap (1.608489 BPB) to beyond-previous-byte, i.e. long-range, context, a regime carried only by the sphere residual, which is net-negative (residual drag +0.070521 in the v2.1 frozen chain). New local channels cannot own a long-range gap. This is representation debt, frozen-exact at v2.1 weights, and nothing in the v2.2 artifacts shows it moved.

### Layer 4: T3 sieve (dual / factorization flip) - REFUTED for the G2 metric

Question asked: is G2 asking a 1-step simultaneous masked predictor to beat an autoregressive chain-rule predictor on H(X_i | X_unmasked) vs H(X_i | X_<i)? Answer from the code: NO.

- `conditional_scores` (`experiment.hpp:621-641`) hides only the last 8 bytes (`hide(e,8,true)`, `experiment.hpp:35-41`, reverse order hides sites 56..63) and then scores j = 56..63 SEQUENTIALLY, revealing the TRUE byte after each score: `scores[i]-=std::log2(p[e.bytes[j]])/8; e.obs[j]=true;` (`experiment.hpp:635`). When scoring byte j, sites 0..j-1 are observed with true bytes; sites j..63 are hidden.
- Both arms are therefore scored under the identical chain-rule teacher-forced protocol, score = -(1/8) sum_j log2 p(x_j | x_<j):
  - AR: `lookup_site` returns i-1 always (`model.hpp:620`), so the input at position r holds byte r-1, and query i attends keys r = 0..i (`model.hpp:643`, `n = i+1`). Query j sees bytes < j only; byte j's true value sits in input position j+1, which query j cannot attend. No leakage, exact chain rule.
  - Tidepool: hidden sites initialize to pure noise at time = 1 (`initial()`, `model.hpp:148-172`; `text_example` leaves time=1, `experiment.hpp:29-31`), so no true byte is read at hidden sites; the prior channels read only observed left bytes (`previous_byte` requires `e.obs[site-1]`, `model.hpp:277-278`; skip-1 requires `e.obs[site-2]`, `model.hpp:313-316`). No right-context leakage.
  - MDLM: mask embedding (row 256) at unobserved sites (`model.hpp:630`), full attention over observed sites only. Also chain-rule matched.
- Adjacent context bytes are NOT masked at eval time: when scoring byte j, x_{j-1} and x_{j-2} are revealed true and feed the prior and skip-1 channels.
- The simultaneous-masked structure exists only in training (random masks, bidirectional after fix #6) and in panel3 (iterative greedy unmasking with generated context). The genuine T3 structure (independent suffix marginals exceed chain coding by conditional total correlation) lives in panel3, not in the G2 metric. The v2.1 peel's compiled-probe result (teacher-forced protocol discrepancy = 0 BPB) is consistent with this code reading.

Conclusion: G2 compares two chain-rule conditional predictors on identical conditioning. There is no factorization flip and no apples-to-oranges in the G2 metric. No gate redesign is needed for protocol reasons.

### Layer 5: T4 sieve - FALSE_BEDROCK_SUSPECT with the exact missing operator

What can be certified exactly from the artifacts:

1. Protocol certificate (Layer 4): the 2.268 BPB gap is a chain-rule conditional gap under matched conditioning, not a masking artifact. The "true bedrock under simultaneous masking" quantity is not what G2 measures.
2. Achievability bound: AR at 2.578578 BPB is an achievable reference on the same panel, so the conditional entropy satisfies H <= 2.578578 BPB. The 2.268 gap is therefore entirely sub-optimality unless a lower bound above 2.578578 for the tidepool architecture class is proven. No artifact in the pilot proves any such bound.
3. Cross-pilot arithmetic (Layer 0): 100 percent of the -0.0496 gap movement is AR-control regression; Tidepool regressed +0.0953 on validation.

What cannot be certified: the decomposition of the 2.268 gap into context / compact-representation / residual components. The v2.1 telescoping chain (1.608489 + 0.638781 + 0.070521, frozen-exact at v2.1 weights) cannot be re-derived for v2.2 because the v2.2 receipt's `diagnostics` field is empty: the frozen null suite was never run on the v2.2 Final_95 weights.

**Tag: FALSE_BEDROCK_SUSPECT.** Exact missing operator: the frozen diagnostic null suite of `diagnostics_v21.hpp` (compact_prior_only, full_bigram_only, shuffled_context, unigram-only, residual-zeroed counterfactuals, FP64, same 128 windows x 8 suffix targets) executed on the v2.2 Final_95 weights and recorded in the receipt `diagnostics` field. The v2.1 pilot has `Final_95_diagnostics.json`; the v2.2 pilot has none. Running that suite is the decisive next move before any further training claims.

## 2. Mismatch 2 (G4): KL 0.000258 -> 0.005753 while W4 delta BPB is only +0.000315

### Pinpointed C++ quantization sensitivity line

`model.hpp:316`, inside `contextual_readout` (fix #3 skip-1 channel):

```cpp
if(variant.v22&&site>1&&e.obs[site-2]){
  int previous2=e.bytes[site-2];
  for(int g=0;g<32;++g)
    prior[g]+=0.5*m.value(prior_slot(previous2),prior_row(previous2),prior_col(previous2,g));
}
```

Mechanism, exact:

- The previous-byte prior row IS quantization-simulated in the FP32 path: `model.hpp:298` loads the row via `m.value`, then `model.hpp:304-305` rounds every value onto the G32 grid `step = half_to_float(half_from_float(peak/7))`, clamped to [-7,7]. This straight-through simulation exists so the FP32 training path sees the same representation as the W4 payload (prior slots 0 and 9 are packed W4 tiles; `Model::value`, `model.hpp:87-95`, returns dequantized nibbles when `packed` is non-empty and latent FP32 otherwise).
- The skip-1 row is added AFTER that rounding block, RAW. In the FP32 model `m.value` returns the latent FP32 value; in the W4 model it returns the dequantized grid value. So the FP32-vs-W4 logit difference now contains `0.5 x (latent - grid)` on the site-2 row, a mismatch class that v2.1 did not have (v2.1 had no skip-1 channel).
- During v2.2 training the skip-1 gradient (`model.hpp:330-335`) optimizes the raw latent value through this unsimulated path, so the model learns to rely on values the W4 model never sees. At W4 eval the skip-1 term shifts by the full rounding error.
- Order-of-magnitude consistency check (estimate, not measurement): prior rows hold centered log-ratios with per-row peak p, step p/7, rounding error up to p/14 per value. With p in roughly 1 to 4, the 0.5-weighted skip-1 perturbation is rms ~0.1 on the 256 logits, and KL ~ 0.5 x rms^2 ~ 0.005 nats, exactly the observed 0.005753 order. The previous-byte channel alone produced 0.000258 in v2.1 under the same simulation, so the new unsimulated term is the dominant delta.
- Secondary contributors, clearly labeled as not exactly quantifiable from artifacts: (a) fix #2's new prior init (probability-weighted log-space averaging, adaptive pseudocounts alpha 4/8/16, `experiment.hpp:52-90`) changes the latent value distribution and therefore both grids; (b) the learned gate multiplies the raw 256 logits (`model.hpp:320`, gate at `model.hpp:290` = slot 23 index [63], trained at `model.hpp:336-341`), amplifying the W4 state noise in the raw logits if the gate exceeds the v2.1 fixed 0.75. The gate value is not logged in any receipt metric (instrumentation gap). The bias/gate slot 23 is unpacked FP32 (`model.hpp:11-27`, 384 FP32 scalars = slots 7,8,16,17,22,23), so the gate itself introduces no FP32/W4 mismatch, only amplification.
- Why BPB stayed tight while KL jumped 22.3x: BPB measures only the true byte's log-probability (delta +0.000314822), while `conditional_kl` (`experiment.hpp:900-915`) sums KL over all 256 bytes per site. Probability mass can redistribute among the 255 wrong bytes, moving KL by 0.0055 nats, while the true byte's probability barely moves. The strict cutoff 0.004727 is failed by 0.001025846; the controls-relative limit 0.006997363 still passes.

Fix direction: apply the same per-row step rounding to the skip-1 row in the FP32 path (or route both rows through one shared rounding), and log the trained gate value in the wall-run metrics.

## 3. Mismatch 3 (G5): cert2 10 -> 95, early cert 579/579, yet speed only 1.0159x

### Exact millisecond budget (endpoint-slope method, same as the v2.1 peel)

From `panel4/fixed/2..6` (`timed(k,false,false)`, `experiment.hpp:894-897`): scan round s = (fixed/6 - fixed/2)/4, common-mode F = fixed/6 - 6s, per-window-scan c = s/1024. The budget identity net = saved_scans x c - C = full_median - adaptive_median closes EXACTLY for both pilots.

| Quantity | v2.1 | v2.2 |
|---|---:|---:|
| Scan round (1024 windows) | 45.04 ms | 43.79 ms |
| Per window-scan c | 43.99 us | 42.77 us |
| Common-mode F (init + encoders + final labels + post-scoring, paid by BOTH arms) | 133.11 ms | 116.34 ms |
| Full arm (F + 6144 scans) | 403.37 ms (fixed/6) | 379.09 ms (fixed/6) |
| Scans saved (6144 - total_scans) | 1454 | 1604 |
| Saved scan cost | 63.96 ms | 68.60 ms |
| Scan-only adaptive prediction | 340.69 ms | 308.48 ms |
| Measured adaptive median | 405.00 ms | 371.19 ms |
| Certificate residual C (adaptive-only, by elimination) | 64.32 ms | 62.71 ms |
| Net (saved - C) = full - adapt | -0.36 ms | +5.89 ms |
| Throughput ratio | 0.999114 | 1.015867 |

(C range 60.7 to 62.7 ms depending on whether full_median 377.08 or fixed/6 379.09 is the full-arm reference; the identity holds either way.)

### Why cert2 10 -> 95 did not translate into speed

1. Scan savings rose only +150 scans (+4.6 ms). The hard panel holds 97 percent of hidden sites (16,384 of 16,896) and still runs 5.87 of 6 scans: only 68 hard windows exit early, each saving exactly 1 scan (68 scans total). All real savings come from the easy panel (1,536 of 1,604 saved scans). cert2 rising 10 -> 95 changed easy exit depth from 3.17 to 3.0, worth only ~150 scans.
2. The certificate residual barely fell (64.32 -> 62.71 ms) despite the pre-filter (fix #4) and the halved hard latch rounds (fix #5 moved the hard gate from k+1>=4 to k+1>=5, `model.hpp:480`, so 1024 -> 512 hard rounds). The offsetting cause is fix #5's depth-6 special case (`model.hpp:493-504`): it made the final-labels block ASYMMETRIC. The full arm (all windows at depth 6) now pays cheap top-2 scans (2 nextafter) for all 16,896 hidden sites, while the adaptive arm pays FULL `contextual_certificate` for the 2,687 hidden sites of the 579 early-exited windows (511 easy x 1 + 68 hard x 32, via `model.hpp:507`). In v2.1 the final-labels block was common-mode: both arms paid the full-cost certificate for every hidden site (at depth 6 the tail loop is empty but the 255-competitor loop still ran). So fix #5 removed ~16.8 ms of common-mode cost (F 133.11 -> 116.34 ms) but introduced a new adaptive-only cost of up to 2,687 full certificates, which ate most of the latch savings.
3. The exact split of C between latch rounds and final-labels recomputation is NOT derivable from the receipt (per-round first-failure site indices are not logged; the v2.1 peel's instrumentation note is still open). The budget identity itself is exact.

### True hard upper bound on G5 speedup under the current loop

ratio = (F + 6144c) / (F + scans_adapt x c + C), with F = 116.34 ms, c = 42.77 us:

- C = 0 at current exit depths (4,540 scans): 379.09 / 310.52 = **1.2209x** (free-certificate bound at current depths).
- Latch-gate floor: easy can exit no earlier than depth 2 (gate k+1>=2) and hard no earlier than depth 5 (gate k+1>=5), so minimum total scans = 512x2 + 512x5 = 3,584. With C = 0: 379.09 / 269.61 = **1.4061x** (pure scan-count ratio 6144/3584 = 1.7143x with F = 0 as absolute ceiling).
- With C unchanged at 62.71 ms even at the 3,584-scan floor: **1.1407x**. More early exits also grow C (each early-exited window's hidden sites get full final certificates), so the realistic ceiling is below this.
- The 1.10x gate needs net (saved - C) >= 34.28 ms; current net is 5.89 ms. Equivalently: either C <= 32.30 ms at current savings (cut certificate cost ~48 percent), or total_scans <= 3,876 at current C (save 2,268 scans instead of 1,604).

Conclusion: the measured 1.0159x is certificate-cost-dominated, not scan-starved. The true hard upper bound under the current loop is 1.22x at current exit depths (1.41x at the latch-schedule floor with free certificates). Common-mode F dilutes any ratio toward 1.0; the v2.2 F reduction slightly helped mechanically, but the binding constraint is C versus saved scans.

## 4. LPI-255 bare crossover connection (Stage A -> B, Law 5, 0 smuggling)

- Two regimes exist architecturally: O_loc = the compact prior (previous byte plus skip-1, radius 1-2, exact bigram statistics within the 8,192-scalar budget); O_glob = the sphere residual (neighbor mixing, effective radius up to 12 over 6 scans, plus global pressure). The crossover applies to CHANNELS, not to the G2 schedule: G2 is multi-step chain-rule teacher forcing (matched across arms), not single-shot. Under G2 both channels see the full revealed left context, and the v2.1 frozen chain shows O_glob is currently net-negative (residual drag +0.070521) while O_loc owns 55.6 percent of the bigram signal within budget. The 69.39 percent beyond-previous-byte component is exactly O_glob territory. v2.2 fixes #2/#3 extended O_loc only (radius 2); they cannot own a long-range gap. The crossover prediction (local regime handles short-range, global regime needed for long-range) is qualitatively consistent with where the gap lives.
- Schedule check: training = simultaneous masked infilling (random masks, bidirectional after fix #6 restored the complementary pass); panel1/G2 = chain-rule teacher forcing; panel3 = iterative greedy unmasking with generated context, where the conditional-total-correlation T3 structure genuinely enters. The three schedules are not interchangeable, and G2 does not exercise the simultaneous-masked regime at all.
- 0 smuggling verified in code: the skip-1 channel reads only `e.obs[site-2]` bytes (observed left context, `model.hpp:313-316`); hidden right sites are pure noise at eval (`initial()`, time=1); the AR arm's weights are bit-identical to the v2.1 preliminary run and its code path is untouched. No causal structure was merged into the tidepool arm.
- Decisive next moves for v2.3, ranked:
  1. Run the frozen diagnostics suite (`diagnostics_v21.hpp` nulls) on the v2.2 Final_95 weights first. This is the missing T4 operator; without it the 2.268 gap cannot be re-attributed and no further training claim is certifiable.
  2. Fix the skip-1 quantization asymmetry (`model.hpp:316`: apply the same step rounding as `model.hpp:304-305`) and log the trained gate value. This is the G4 blocker (KL 0.005753 vs cutoff 0.004727).
  3. For G5: make the final-labels block common-mode again (reuse the latch certificate result at exit depth instead of recomputing a full certificate, or use the cheap top-2 path for final labels at any depth), and log per-round first-failure site indices. With C <= 32.30 ms the current scan savings already clear the 1.10x gate.
  4. The long-range gap needs O_glob to become positively valued (scan-level left-context CE on revealed-prefix tasks), not more local prior channels. The v2.2 report's own next peel (constrain/re-initialize the residual gate, require val BPB <= 4.751508485 and KL < 0.004727 on a repeat pilot) is consistent with items 1-2 and should precede any G5 work.
- Honest gate note: G2 as wired is a fair chain-rule comparison, so no protocol redesign is warranted. The G2 BPB limits (2.686 / 2.829) assume a training budget the 30 s pilot cannot reach; that is a budget/gate calibration question, not a metric mismatch.

## 5. Stop boundary

Mismatch 1: T1 (control swap +0.144861 BPB, train-val blowout 0.032 -> 0.164, removed revealed-prefix training class, mis-set frozen-delta expectation) plus T2 (local-only channel fixes against a long-range gap); T3 refuted for G2 by direct code reading; T4 FALSE_BEDROCK_SUSPECT with the exact missing operator named. Mismatch 2: exact sensitivity line `model.hpp:316` (unsimulated skip-1 quantization), secondary gate amplifier unlogged. Mismatch 3: exact ms budget with the identity closing to the millisecond for both pilots; hard upper bound 1.2209x at current depths, 1.4061x at the latch floor with free certificates; the residual is certificate-cost-dominated and fix #5's depth-6 special case introduced a new adaptive-only final-certificate cost of 2,687 sites. No training runs, no heavy benchmarks, no source edits, and no writes outside the two requested scratch outputs were performed.
