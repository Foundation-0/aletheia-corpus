# SOP-27 Retrodictive Future-Back Inversion & Recursive "Why?" Peel
## Subject: GPU_STRIKE10 (v4-Turbo / chunk-LUT4 / depth-eq) — audited package

Method: SOP-27. Stage A describes each win in domain language; Stage B strips
the domain nouns and keeps only the bare operator. Future-back inversion starts
from the verified endpoint (bit-identical outputs at higher throughput) and
reasons backwards to what must have been true. The recursive peel then asks
"why?" five times per win and sieves false bedrock (T1-T4). All numbers below
were independently recomputed from the raw result files during the blinded
7-gate audit (512/512 checks, 0 discrepancies); nothing here relies on the
package's own summary code.

Verified endpoints used as inversion anchors:

| Anchor | Value | Meaning |
| --- | --- | --- |
| v4 reference decode | 19.5738 tok/s, 0.266549 tok/J | prior exact path |
| v4-Turbo decode | 36.8849 tok/s, 0.540099 tok/J | same weights, same outputs |
| Turbo / v4 paired ratio | 1.8804x speed, 2.0256x efficiency | median of 6 paired rounds |
| Greedy equivalence | 0/384 flips, max abs logit diff 0.0, 6/6 logit hashes | bit-identical |
| First kernel (16-entry table) | 30.9154 tok/s = 0.9895x library speed | honest failed intermediate |
| Suite A lookup | 59.4579 tok/s = 1.6438x Turbo, 3.0730x reference | zero-weight host draft |
| Suite A exactness | 2304/2304 tokens, 18/18 cache hashes | speculative path is exact |
| Depth C/B | 1.2921-1.3021x speed, 1.2881-1.3011x tok/J, repeat parity PASS | static two-graph dispatch |

---

## Stage A -> B: bare-operator extraction

### Win 1 — v4-Turbo decode (19.57 -> 36.88 tok/s, bit-identical)

- **Stage A (domain):** "We moved the input rotation ahead of the row loop and
  used the same weight load for up to eight input vectors; a half2 pair table
  replaces sixteen separate shared-memory entries; a 128-bit load supplies four
  rows on four successive visits by one lane."
- **Stage B (bare operators):**
  1. **Loop-invariant hoisting**: a per-token transform (sign modulation +
     butterfly rotation via warp shuffles) is computed once per input vector
     instead of once per (vector, row) pair.
  2. **Load amortization**: one weight-byte load feeds R=4 rows x W=8 token
     positions; bytes moved per output scale as 1/(R*W) instead of 1.
  3. **Packed-pair indirection**: two 4-bit codes are decoded through one
     packed 16-bit table entry (`half2`) with one shared-memory lookup per
     code byte, trading possible bank conflicts for half the lookups.
  4. **Vectorized coalesced decode**: a single 128-bit (`uint4`) load delivers
     four rows to one lane across four successive visits; the byte layout
     permutes complete bytes only, so no cross-lane shuffle is needed.
  5. **Associativity preservation**: the reduction tree
     `(p0+p2)+(p1+p3)` and per-lane FMA order are kept identical to the
     reference, which is why outputs are bit-identical rather than
     merely close.

### Win 2 — chunk GEMV + prompt lookup (isolated 2.22-2.86x; Suite A 59.46 tok/s)

- **Stage A (domain):** "The chunk shares each weight across four, six or eight
  inputs. The host indexes prompt spans by suffixes of four to twelve tokens,
  takes the longest match, and the verifier commits through the first
  disagreement."
- **Stage B (bare operators):**
  1. **Weight-read amortization (width W)**: the inner loop accumulates
     `acc[W][R]` so one weight fetch serves W independent input vectors; the
     per-vector load count is independent of token count.
  2. **Exact reduction-tree associativity**: warp-shuffle butterfly plus the
     fixed `(p0+p2)+(p1+p3)` cross-warp tree reproduces the scalar reference
     bit-for-bit (0 mismatches over 3,018,880 / 4,528,320 / 6,037,760 LUT4
     values and 518,144 / 777,216 / 1,036,288 BF16 values at W=4/6/8).
  3. **Zero-weight suffix speculation**: a host-side suffix index (keys are
     token spans, not weights) proposes up to 7 successors; the device only
     verifies. The draft needs zero weights and zero device memory; on a miss
     the cost is one scalar step (Suite B measured 0.9999x, i.e. the miss
     penalty is visible and honestly reported).
  4. **Commit-through-first-disagreement**: verification consumes the current
     token plus 7 proposals and commits a prefix; accepted 774/798 on Suite A.

### Win 3 — adaptive depth (C/B 1.29-1.30x with repeat parity)

- **Stage A (domain):** "A trains for two passes and B for four. C exits when
  the gap between its top two logits reaches the threshold... C copies a
  four-byte flag into pinned memory. A host loop polls the stream and launches
  the second graph only for a deep query."
- **Stage B (bare operators):**
  1. **Causal bounded-depth monotonicity**: under a one-parent mask, a pointer
     starts with zero content and bias-free projections keep it zero until
     information arrives; information about a k-hop literal is provably absent
     at depth < k. Depth is therefore a monotone information variable, which
     makes early exit *sound* (not just fast) on this task family.
  2. **Static two-graph zero-sync dispatch**: both path lengths are captured
     as static graphs; a 4-byte pinned flag decides; the batch-one path polls
     with `cudaStreamQuery` and returns the selected graph's own output buffer
     with no staging copy. No re-capture, no allocator traffic, no
     synchronization beyond the flag read.
  3. **Validation-calibrated margin**: the exit threshold (0.25) is selected on
     validation as the most exits within 0.5% of the four-pass loss — the
     accuracy/efficiency trade is bought with a measured currency, not guessed.

---

## Future-back inversion: why did v4 sit at 19.57 tok/s?

Invert from the endpoints. The same weight bits, the same prompts, the same
outputs ran at 36.885 tok/s (Turbo) and 59.46 tok/s (lookup, zero-weight draft).
Therefore, retrodictively:

1. **The weights were never the bottleneck.** Identical bits at 1.88x throughput
   proves the 19.57 baseline was not paying for *information content* but for
   *data movement pattern*: at width one, every token re-fetches every weight
   byte and re-computes the input rotation per row.
2. **The arithmetic was never the bottleneck either.** Turbo performs the same
   FMAs in the same order (bit-identical logits) yet finishes in 53% of the
   time. What changed is bytes-per-token and loop-invariant work per token.
3. **The residual floor is not projection at all.** Lookup at 59.46 tok/s with a
   zero-weight host draft shows the remaining ~27 ms/step equivalent is attention
   state upkeep, verification and host indexing — the four-bit projection had
   already been driven near zero marginal cost by amortization.
4. **The first kernel (30.92 tok/s) isolates the variables.** It kept per-row
   conditioning recomputation and a 16-entry table and *failed* against the
   library control (0.9895x speed, 0.9405x efficiency). The delta between
   30.92 and 36.88 is therefore attributable to exactly two operators:
   precomputed conditioning (hoisting) and the packed half2 pair table
   (lookup halving). This is a clean ablation the package reports honestly.
5. **Conclusion (retrodictive):** v4's 19.57 tok/s was an artifact of
   width-one kernel authorship — a gemv-shaped loop applied to a problem that
   is actually a *reuse* problem. The 35 ms/50 ms profile attribution
   ("four-bit projections") measured *time inside a labeled kernel*, not bytes
   moved; the label was correct and the implication (arithmetic-bound) was
   false.

---

## Recursive "Why?" peel (5 layers) and T1-T4 false-bedrock sieve

**Win 1 peel:**
- L1 Why did Turbo beat v4 with identical outputs? — Fewer bytes moved and
  fewer invariant recomputations per token.
- L2 Why were more bytes moved? — The weight load sat inside the per-row loop
  at width one, so each token paid full price per row.
- L3 Why was the load inside the row loop? — The kernel was authored as a
  gemv (one vector, one pass over weights), the natural shape for batch-one
  decoding.
- L4 Why did gemv authorship persist through profiling? — The profiler
  attributed 35 of 50 ms to "the four-bit projection," and optimization
  targeted the labeled line item's arithmetic.
- L5 Why did time attribution mislead? — At width one, arithmetic and memory
  latency are fused in one kernel; milliseconds cannot separate them. Only a
  bytes-per-token count can, and no hardware transaction counter was available
  (the package says so explicitly).

**Win 2 peel:**
- L1 Why is the chunk faster at W=4/6/8? — One weight fetch serves W vectors.
- L2 Why does that not change results? — The reduction tree is fixed and
  order-preserving; amortization changes *how many times* a load happens, not
  *the order* of any sum.
- L3 Why is exactness required at all? — Because the verifier commits token
  prefixes; any drift would compound across the 128-decision budget.
- L4 Why can the draft use zero weights? — The proposal source is a suffix
  index over *past tokens*, not a model; the device remains the only arithmetic
  authority.
- L5 Why is Suite B only 0.9999x? — Miss cost is real (one scalar step plus
  host indexing); the package reports it instead of hiding it, which is what
  makes the Suite A 1.64x claim trustworthy.

**Win 3 peel:**
- L1 Why does C match B's accuracy at 1.30x speed? — Most queries need only
  two hops; the mask makes deep information provably absent at shallow depth.
- L2 Why is early exit sound here? — Monotone information accrual under the
  one-parent mask: no signal can arrive early, so exiting early loses nothing
  that was present.
- L3 Why two static graphs instead of a dynamic loop? — Capture removes launch
  overhead; the flag decides between two fixed costs.
- L4 Why does repeat parity hold? — Both graphs are deterministic and the
  dispatch adds no floating-point work; five rounds produce identical hashes.
- L5 Why is this NOT a result about language models? — The task is synthetic
  pointer chains under a chosen mask; the package states it "says little about
  a transformer with unrestricted causal attention" and claims no fixed-point
  convergence. The bare operator (monotone depth + static dispatch) transfers;
  the task conclusion does not.

**False-bedrock sieve:**

| ID | Tempting bedrock | Verdict | Evidence |
| --- | --- | --- | --- |
| T1 | "Batch-one decode is compute-bound" | FALSE | Same FMAs at 1.88x throughput; bytes/token, not FLOPs, was the binding constraint |
| T2 | "4-bit quantization is the speed source" | FALSE | Library 4-bit ran 31.23 tok/s; custom 4-bit v4 ran 19.57; identical quantization, different layout/reuse |
| T3 | "Bit-identical outputs imply identical work" | FALSE | 0/384 flips and 6/6 hashes coexist with 1.88x less time and 2.03x better tok/J |
| T4 | "Energy tracks compute" | FALSE | Efficiency ratio (2.0256x) exceeds speed ratio (1.8804x); board energy followed time-and-bytes, and the uncontrolled-laptop disclaimer bounds all energy claims |

Surviving bedrock (verified, not assumed): order-preserving reduction trees
give bit-identical reuse; loop-invariant hoisting is free accuracy; host-side
zero-weight speculation with device verification is exact under
commit-through-first-disagreement; static graph pairs plus a pinned flag give
deterministic conditional depth.

---

## Bare-operator transfer matrix

| Bare operator | LPI-411 medium deconvolution / static mirror-aberration equalization | SphereMap | Weft | Dory |
| --- | --- | --- | --- | --- |
| Loop-invariant hoisting (Win 1.1) | Precompute the aberration correction field once per mirror state, not per ray/sample; equalization coefficients become loop-invariant | Hoist per-direction basis evaluation out of the per-sample loop | Hoist weave-pattern modulation out of the per-thread loop | Hoist rotary/position modulation out of the row loop (direct analogue of Win 1) |
| Load amortization R x W (Win 1.2, 2.1) | One deconvolution kernel tap fetch serves a tile of rays x wavelengths | One direction-lut fetch serves a batch of sample points | One thread-pattern fetch serves a warp of weave cells | One weight fetch serves W tokens (already deployed here) |
| Packed-pair indirection (Win 1.3) | Pack (low,high) coefficient pairs into one 16-bit shared entry; halve lookups in the equalization inner loop | Pack adjacent spherical-harmonic coefficients | Pack adjacent thread coefficients | half2 codebook pairs (deployed) |
| Order-preserving reduction tree (Win 1.5, 2.2) | Mandatory: deconvolution must remain bit-stable across tile shapes so aberration maps are reproducible | Keep fixed tree so maps are hash-stable across batch sizes | Keep fixed tree so woven outputs are reproducible | Deployed; 0 mismatches at all widths |
| Zero-weight host speculation (Win 2.3) | Hypothesis: host-side index over past *solutions* (not weights) proposes correction candidates; device verifies | Hypothesis: cache of past direction queries proposes samples; renderer verifies | Hypothesis: suffix index over past weave rows proposes continuations | Deployed as prompt lookup; 2304/2304 exact |
| Monotone depth + static two-graph dispatch (Win 3) | Hypothesis: if correction convergence is monotone in iterations, exit early on a pinned flag with two captured graphs | Hypothesis: monotone refinement of map resolution | Hypothesis: monotone row completion | Deployed as depth-eq; C/B 1.29-1.30x |
| Honesty operators (ablation reporting, miss-cost reporting, scope disclaimers) | Report failed intermediates (like the 30.92 tok/s first kernel) and unmeasured counters | Same | Same | Deployed; audited 7/7 gates PASS |

Caveats: transfers marked "Hypothesis" are operator-level analogies, not
validated results; each requires its own monotonicity or exactness proof
before any performance claim. The T1-T4 sieve applies at every destination:
do not assume compute-bound, do not credit the quantization/encoding, do not
conflate identical outputs with identical work, and do not let energy claims
outrun the measurement disclaimer.

---

*Prepared under SOP-27 as part of the blinded 7-gate audit of GPU_STRIKE10.
All quoted numbers trace to the audited raw result files; see
AUDIT_FLASH_GPU_STRIKE10_VERDICT.md for the gate receipts.*
