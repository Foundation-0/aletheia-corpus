# SOP-27 Retrodictive Future-Back Inversion and Recursive "Why?" Peel
## Bare-operator analysis of the four headline outcomes (three honest fails, one bit-exact pass)

Audit context: independent blinded CPU-only audit of the sealed deliverable. All proper
nouns (model names, project codenames, vendor names) are stripped below; every claim is
treated as a bare operator on tensors, floats and wall-clock intervals. All numbers cited
were independently recomputed from the raw `results/` JSON by zero-shared-code scripts
during this audit (28/28 checks reproduced exactly).

---

## 1. Stage A -> B: bare-operator extraction

| # | Public claim (stripped) | Bare operator |
|---|--------------------------|---------------|
| A1 | Chunked BF16 projection kernel: 0 / 37,306,368 mismatches, 0 ULP, 2.395x / 2.245x / 2.892x at W = 4 / 6 / 8 | **Reduction-tree associativity equivalence + weight-read bandwidth amortization.** The kernel serves one weight row to W inputs; the order of floating-point additions per output is kept identical to the scalar per-shape implementation (lane-residue accumulation, high-to-low warp fold). Bit-exactness is *associativity equivalence of the reduction tree*, not approximation. Speed is *bandwidth amortization*: arithmetic intensity scales with W while weight bytes per output fall by ~W. |
| A2 | Speculative delta-pass decoder: 13,824/13,824 exact tokens, 108/108 cache hashes, best paired speed 0.51608x, verdict FAIL vs 1.15x target | **Draft/verify cost-accounting identity.** Speedup = `Commit / (t_draft + t_verify)` relative to fixed decoding, where `Commit` is accepted+correction tokens per block. Measured `Commit` = 1.2492–1.7794 tokens/block against a *need* of 3.47–7.60 for the 1.15x target; acceptance 3.7%–24.3%. Parity is exact (bit-identical tokens and final cache hashes); only the cost ratio fails. |
| A3 | Four-bit weight fit "v5.1": KL 0.048625 (vs v4 0.051950, NF4 0.060461), Top-1 88.67% (vs 87.99% / 85.60%), raw PPL 21.101 (vs v4 21.016), speed 0.994866x vs 0.995 threshold; verdict NO-GO, keep v4 | **Diagonal second-moment proxy vs cross-entropy tail curvature.** The fit weights each input channel by a per-channel RMS activation (a *diagonal* Fisher-like second moment), floors and exponents it, and folds the inverse scale into a signed transform. KL and Top-1 measure distribution similarity to the teacher; raw PPL is a proper scoring rule on observed text. The diagonal proxy improves the former while misallocating bits on the tail positions that dominate NLL. |
| A4 | Adaptive early-exit LM (3 seeds): C80 beats 4-pass B on PPL (-12.6%..-14.8%) and speed (1.541x–1.550x) yet loses to dedicated 2-pass A (PPL 74.43–75.15 vs 71.75–72.15); verdict FAIL | **Depth-monotonicity precondition.** Adaptive early exit can only Pareto-dominate a dedicated shallow model if `L(K_deep) < L(K_shallow)` holds for the shared-weight network — i.e. the deep pass must be strictly better per token so that exiting early trades a *known, bounded* quality loss for time. The exit score (gap between top two logits at pass 2) is a confidence proxy, not a loss bound. Joint training (0.35/0.65 depth loss weights + 0.1 damped pass-3->4 residual) compromised both depths after one epoch. |

---

## 2. Future-back inversion

Method: start from the desired endpoint of the *next* strike and invert the causal chain,
layer by layer, asking at each layer "what must be true here for the endpoint to hold?",
then compare against what was actually measured.

Desired endpoint (next strike):
- E1: a 4-bit LUT kernel that keeps v4-quality bit-exactness while capturing the NF4
  bandwidth win (24.72 vs 19.60 tok/s, 1.26x), at >= 2.9x isolated projection speedup;
- E2: a speculative decoder whose verify path reads **zero weights** for accepted
  suffixes, moving `t_verify` toward zero in the A2 identity;
- E3: an adaptive-depth result that Pareto-dominates the dedicated shallow model, with
  the depth-monotonicity precondition **tested a priori on validation** before any
  speed claim is made.

Inversion:
- E1 requires (i) associativity-equivalent reduction trees in the LUT gather (A1
  operator), and (ii) weight-read reuse across W inputs (A1 bandwidth operator). Both
  were *proven* in this strike for BF16; neither was attempted for the 4-bit LUT path,
  where only the naive per-token NF4 loader was timed.
- E2 requires the verify graph to be decomposable into a prefix part (cache-only, zero
  weight reads) and a suffix part. This strike measured `t_verify` = 31.7–91.8 ms per
  block, dominated by full shared-weight passes; the decomposition was not attempted.
- E3 requires `L(K_deep) < L(K_shallow)` on validation. This strike measured the
  opposite after joint training (A dominates the whole C curve on all three axes), and
  — credit where due — reported the failure honestly instead of retreating to the
  beat-B comparison.

---

## 3. Five-layer recursive "Why?" peel with T1–T4 false-bedrock sieve

Sieve definitions (applied at every layer; a peel step that trips a sieve is rejected
and peeling continues):
- **T1 Tautology** — the "explanation" restates the observation ("it failed because it
  was too slow").
- **T2 Teleology** — explains by purpose or design intent, not mechanism ("the draft
  head was meant to be lightweight").
- **T3 Untestable residue** — invokes uncontrolled variables the measurement design
  already excludes (thermal noise, fan curves). Rejected here: parity was bit-exact and
  all timings are medians of *paired* ratios on the same board, same session.
- **T4 False bedrock** — stops at a level that further peeling would move (blaming "the
  GPU" when the same GPU delivered 2.892x bit-exact on A1).

### 3.1 Why did the speculative decoder fail the speed gate? (FAIL, honestly reported)
1. *Why fail?* Best paired speed 0.51608x < 1.15x target on both prompt sets.
2. *Why is the ratio below 1?* `Commit/(t_draft+t_verify)` = 1.5432/(102.48+52.22 ms
   scaled) < required 3.476 committed tokens per block at d2/W4 fresh.
3. *Why is Commit so low?* Acceptance 18.1% on fresh, 8.3% on standard; a token outside
   the 4,096-candidate list forces a correction, and each block proposes only W-1 tokens.
4. *Why is acceptance structurally capped?* The draft head reads the saved state
   directly, skipping all 14 output layers, and proposes only from the teacher's
   training-prediction candidate list; the verify pass still re-runs the remaining
   shared-weight passes over the full block.
5. *Why can't amortization close the gap?* The draft skips only the output layers
   (14 of 52); `t_verify` retains the dominant shared-weight cost, so the identity
   demands Commit >= 3.48–7.60 that the acceptance distribution cannot supply.
   **Sieve check:** T1 rejected (layer 1 is arithmetic, not restatement); T2 rejected
   (layer 4 is mechanism, not intent); T3 rejected (paired medians exclude thermal
   residue); T4 rejected (same board passed A1 at 2.892x).
   **Certified bedrock:** a cost-accounting identity with measured inputs. The fail is
   arithmetic, not excuse — and the parity half (13,824/13,824 tokens, 108/108 hashes,
   54/54 vs the earlier reference) is separately certified bit-exact.

### 3.2 Why was the four-bit fit a NO-GO? (keep v4, honestly reported)
1. *Why no-go?* Raw PPL 21.101 > v4 21.016 and speed 0.994866 < 0.995 threshold.
2. *Why did PPL rise while KL and Top-1 improved?* KL/Top-1 reward distributional
   similarity to the teacher; PPL scores the observed text. The fit moved mass toward
   the teacher's mode and away from observed tail tokens.
3. *Why did the fit misallocate bits?* Channel importance came from a diagonal
   (per-channel RMS) second moment — a proxy for curvature that ignores cross-channel
   terms and tail-position weighting.
4. *Why did validation not catch it?* Selection minimized missed comparisons against v4
   on 1,024 validation positions; the gain seen on validation (18.91 -> 18.52 PPL)
   disappeared on the fresh test — classic proxy overfitting, honestly disclosed with
   per-window win counts (4/8 and 3/8 against v4).
5. *Why is the speed margin inconclusive?* 0.994866 vs 0.995 sits inside run-to-run
   noise; the report says so explicitly ("small margins around the threshold leave the
   size of any hardware penalty uncertain") instead of rounding up to a pass.
   **Sieve check:** T1/T2/T3/T4 all rejected at each layer (mechanism at 3, disclosed
   uncertainty at 5, no hardware blame anywhere).
   **Certified bedrock:** metric semantics — a diagonal second-moment proxy optimized
   for teacher-similarity does not bound proper-score loss on observed text; when the
   two disagree, the proper score governs the keep/drop decision.

### 3.3 Why did adaptive depth lose to the dedicated two-pass model? (FAIL, honestly reported)
1. *Why fail?* C80 PPL 74.43–75.15 vs A 71.75–72.15 on all three seeds, while beating B.
2. *Why does beating B not suffice?* The gate required beating A on PPL, staying within
   1.5% of B, and 1.20x both rates vs B; A dominated the entire C curve on all axes.
3. *Why is A better?* A allocates all capacity to the two-pass exit; C splits capacity
   across depths (0.35/0.65 loss weights) plus a 0.1 damped pass-3->4 residual term.
4. *Why doesn't the exit score protect quality?* The logit-gap confidence at pass 2 is
   not a bound on the loss increase from exiting; flips vs A (468–539 of 2,048 queries)
   show the proxy misranks real quality differences.
5. *Why was the precondition not enforced?* `L(K_deep) < L(K_shallow)` was implicitly
   assumed, not tested a priori on validation; after one epoch of joint training it
   does not hold for the shared-weight network.
   **Sieve check:** T4 rejected — "one epoch was too short" would be false bedrock
   (a longer schedule might fix it, but the claim as measured fails); T3 rejected —
   three seeds with consistent direction exclude seed noise.
   **Certified bedrock:** the depth-monotonicity precondition is *necessary* for
   adaptive early-exit Pareto dominance; it was tested (implicitly, by the A control)
   and failed, and the report says so in its headline.

### 3.4 Why did the chunked BF16 kernel pass at 2.892x bit-exact? (the one huge win)
1. *Why fast?* One weight row serves all W inputs; weight bytes per output fall ~W-fold
   while the board is bandwidth-bound on these projections.
2. *Why bit-exact?* The per-shape reduction tree (lane-residue accumulation mod 32,
   high-to-low warp fold, tensor-core 16-column tiles for the up projection) is kept
   identical to the scalar implementation; only *which inputs share a weight read*
   changes, never the order of additions.
3. *Why is that provable here?* Exhaustive comparison: 0 / 37,306,368 mismatches, 0 ULP
   across 77 projections x 3 widths, plus width-one self-consistency and a timing-control
   parity check (0 diff at each width). The first, shape-agnostic attempt differed from
   the library on 5,645 outputs — the failure that *identified* the associativity
   requirement, then was engineered away.
4. *Why does this generalize?* Bandwidth amortization with associativity-equivalent
   trees is a *bare operator*: it applies to any weight-stationary kernel (BF16, FP16,
   4-bit LUT) independent of the model it serves.
5. *Why is this the transferable bedrock?* Because the win is certified at the level of
   floating-point semantics (0 ULP over the full output space), not at the level of
   benchmark noise.
   **Sieve check:** no sieve trips — each layer is mechanism, culminating in a
   certified semantic property.
   **Certified bedrock:** *reassociation-equivalent reduction trees + weight-read reuse
   = bit-exact bandwidth amortization.* This is the single reusable law from the strike.

---

## 4. Concrete bare-operator transfers for the next GPU strike

1. **`chunk_lut4_gemv` (single-weight-read LUT4 kernel) vs NF4.** Compose A1's two
   operators with the 4-bit path: one packed weight row (plus its LUT scales) serves
   all W inputs; the LUT gather and accumulation keep an associativity-equivalent
   reduction tree. Target: capture the NF4 bandwidth win (measured 1.26x end-to-end,
   24.72 vs 19.60 tok/s) *without* the NF4 quality loss (KL 0.060461, Top-1 85.60%),
   by starting from the v4 matrices that already won the keep/drop decision. Verify
   with the same exhaustive 0-ULP protocol over the full output space, plus a
   shape-agnostic first attempt *expected* to fail (as the 5,645-output probe did) to
   map the associativity requirements before matching them.
2. **Zero-weight suffix verification for the speculative decoder.** Attack the A2
   identity at `t_verify`: decompose the verify graph into a prefix part that reads
   only caches (zero weight reads for accepted suffixes) and a suffix part that runs
   only on rejected positions. Even halving `t_verify` (52.22 -> ~26 ms at d2/W4 fresh)
   raises the achievable ratio from 0.516x toward ~0.75x; combined with a larger
   candidate list (attacking the acceptance cap at layer 3 of peel 3.1), the 1.15x
   gate becomes reachable *arithmetically* — the peel gives the exact levers and their
   measured elasticities.
3. **Depth-essential damped-residual benchmarks.** Treat the 0.1·MSE(pass3->pass4)
   damped residual as the essential control operator for any adaptive-depth claim:
   benchmark dedicated-shallow (A) vs joint (C) vs joint+damped under an a-priori
   validation test of `L(K_deep) < L(K_shallow)`; only if the precondition holds does
   an early-exit speed claim enter the report. This converts peel 3.3's certified
   bedrock into a standing gate for the next strike.

---

## 5. Audit-trail note

Every number above was recomputed from raw `results/*.json` by an independent
zero-shared-code script during this audit (SSCLV token/hash parity, paired-ratio
medians with the documented round pooling, gemv mismatch/ULP sums and per-width speed
ratios, quality metrics and paired speed ratios, per-seed language PPL/speed deltas,
NVML peaks/post-exit/cleanup). 28/28 checks reproduced the published values exactly;
the three FAIL/NO-GO verdicts and the one bit-exact PASS are all arithmetic
consequences of the certified bedrock identified above.
