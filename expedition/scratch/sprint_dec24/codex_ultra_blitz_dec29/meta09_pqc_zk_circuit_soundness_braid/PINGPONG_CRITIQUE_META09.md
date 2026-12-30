# PINGPONG CRITIQUE — META-09 (adversarial, pre-PR)

Round-1 attacker: Mistral-5-Flash. Target: `META09_PQC_ZK_CIRCUIT_SOUNDNESS_BRAID_REPORT.md`,
`CryptoCircuitSoundness.lean`, `verify_meta09_exact.py`. All numbers below were re-derived
independently (exhaustive int16 sweep, norm/lower-bound recomputation, op census), not copied.

## 1. Exactness & constant-time/overflow audit

### 1a. Poseidon2 depth reductions attain the binary-model lower bound — CONFIRMED, model-scoped

- Lower bound: a depth-d binary signed-addition circuit produces coefficient vectors of
  1-norm <= 2^d. Plonky3 circulant B rows all have norm 7 -> lb = ceil(log2 7) = **3**.
  New schedule depth **3**. ATTAINED. Horizen/Plonky3 H rows max norm 16 -> lb = **4**.
  New schedule depth **4**. ATTAINED. Composed width-24: B norm 49 -> lb 6 (8->6 attained);
  H norm 112 -> lb 7 (9->7 attained). All confirmed by recomputation.
- Field-lift soundness: every target coefficient is in [0,14] < p/2 for all six fields
  (smallest p = 3329), so the centered lift of each coefficient is itself and no
  field-equivalent row has smaller norm. The bound transfers to all six residue fields.
- DAG re-count from the Lean definitions: blockB = 13 gates / depth 3; blockH = 15 gates /
  depth 4. Matches certificates.
- ATTACK (survives): the bound is relative to the cost model. With unit-cost multiply by
  small constants, H row (5,7,1,3) is realizable at depth 3 (5a, 7b at depth 1; pairs at
  depth 2; root at depth 3). The report scopes this correctly ("binary-addition model",
  shift-model section) but any upstream PR must state the model in the first paragraph or
  the depth claim will be attacked as model-shopping.

### 1b. Gate-count trade-off vs depth gain — CONFIRMED, and it cuts against upstream adoption

| Block | Gates | Depth | Gate cost of depth gain |
|---|---|---|---|
| B standalone | 11 -> 13 (+18.2%) | 4 -> 3 | +2 gates per -1 depth |
| H standalone | 14 -> 15 (+7.1%) | 5 -> 4 | +1 gate per -1 depth |
| B width 24 | 110 -> 142 (+29.1%) | 8 -> 6 | +32 gates per -2 depth |
| H width 24 | 128 -> 154 (+20.3%) | 9 -> 7 | +26 gates per -2 depth |

In Plonky3's own cost model, external-layer gates are AIR constraints: the width-24 depth
rewrite is a **20-29% constraint-count regression** for a depth metric their proving stack
does not price. No wall-time evidence exists either way (supplied native measurements found
delayed-reduction wins in only 12 of 28 comparisons, all BabyBear). The depth result is
mathematically sharp; its engineering value is unproven.

### 1c. ML-KEM 896 -> 48 (18.67x): overflow, equivalence, constant-time

**Overflow audit — CONFIRMED with two mandatory scopings.**
- Sum/difference lanes: invariant radius <= 16,383 before each pair, W <= 32,766 < 32,768.
  Max pre-reduction cap across the 48-cut plan stages: 32,039 (margin 728 to int16 max).
  All-plus extremum 8*3,328 = 26,624 after three levels is attained, so the bound is real,
  not slack. ZERO int16 overflow on the sum lanes for every input with |x| <= 3,328, which
  strictly contains both the FIPS 203 canonical domain [0, 3328] and the Kyber ref
  Montgomery-domain input (-3329, 3329).
- Scoping 1: the Barrett quotient product t*q reaches **33,290** at |t| = 10 (attained at
  x = 32,767; verified by exhaustive sweep of all 65,536 int16 inputs). t*q OVERFLOWS int16
  and must be computed in int32. The report states this; any implementation summary that
  says "fits in int16" without this caveat is wrong.
- Scoping 2: twiddle products reach 1,664 * 32,766 = 54,522,624 and the REDC numerator
  |x - m*q| < 163,607,296. These need int32 (they fit with 13x margin to 2^31). "ZERO
  signed int16 overflow" is true of the sum lanes only; the plan as a whole is an
  int16-lane + int32-product-lane design.
- Entry precondition |x| <= 3,328 is load-bearing: an unnormalized chained input at
  radius 3,329+ breaks the level-3 invariant (all-plus 53,248 > 32,767). Garbage-in is out
  of contract, but the contract must be enforced at the API boundary.

**Exact equivalence mod 3329 — CONFIRMED.** Exhaustive sweep: 0 failures in 65,536 int16
inputs; output range exactly [-1664, 1664] (endpoints attained). Lean `centered` theorem
proves it over the full int16 domain; replay checks byte-equality against a direct DFT
oracle on 14 edge vectors (all-max, alternating, pseudorandom). Raw signed representatives
may differ from the reference; the canonical output contract is restored by the final sign
repair. Confirmed as stated.

**Strictly constant-time — CONFIRMED at schedule level, UNPROVEN at instruction level.**
- The 48 cut positions are fixed public indices (zero-based sum indices, independent of
  coefficient values, pinned by digest). The reset decision uses propagated radius bounds,
  never data. No data-dependent control flow in the schedule. PASS.
- ATTACK (survives): the final sign repair (add q if negative) and any conditional
  subtraction are data-dependent in a naive rendering; branchless select is required and
  was NOT audited. The report itself disclaims ("results do not include ... constant-time
  audit"). Claim must be phrased "data-independent reduction schedule", not "strictly
  constant-time implementation".
- ATTACK (partially survives): the 52/48 counts assume uniform per-lane radius histories;
  the report flags that mixed-history vectors "may require masks or rearrangement". The
  table-specific plan propagates all 256 radii separately, so its cuts stay per-position
  fixed and data-independent; the uniform 52-cut plan does not have this property per-lane.

**Headline-number attack (survives, material):** 18.67x applies ONLY to the sum-Barrett
subset (896 -> 48). The 896 twiddle Montgomery ops and 256 final scale ops remain in every
plan. End-to-end reduction-op census: reference 896+896+256 = 2,048 vs 48-cut plan
48+896+256 = 1,200 -> **1.71x**; widened 32-bit plan 1,152 -> **1.78x**. Any PR or README
quoting 18.67x without this census overstates end-to-end impact by ~11x. Additionally these
are scalar coefficient sites; AVX2 processes 16 lanes/instruction, so wall-time savings are
not 18.67x either.

### 1d. Checker-strength attack (noted, accepted)

The 18,840 rejected mutations cover enumerated classes (single-gate corrupts, reference
swap, endpoint/cut changes, digest pins). This is not a proof that all semantically wrong
certificates are rejected. Accepted as a defined finite suite; do not market it as exhaustive.

## 2. Upstream civilizational impact (SOP-23: assessment only, NO third-party PRs without PI sign-off)

| Target | Technical cleanliness | Real-world impact | Caveats | Verdict |
|---|---|---|---|---|
| Plonky3/Plonky3 | Clean: exact equivalence mod all six fields; matrix unchanged so the 69-nonzero-minor census is preserved | Depth 4->3 / 5->4 sharp in binary model | Gate count IS their metric (AIR constraints): +20-29% at width 24; no native benchmarks; pre-existing full-MDS failure at width > 4 (proportional columns, rows 0/1 x cols 0/4) will attract scrutiny unrelated to the rewrite | Candidate, but value proposition misaligned with maintainer cost model |
| HorizenLabs/poseidon2 | Clean; internal layers are naive (lifts depth 25-26, 346-694 gates) so headroom is large | Large gate-count headroom on internal layers | Low repo activity; same metric caveat; plain_implementations is a reference, not production | Candidate for internal-layer gate reduction, not the external depth rewrite |
| pq-crystals/kyber | Clean | 1.71x end-to-end reduction-op ratio (not 18.67x) | Ref code is deliberately minimal/auditable; optimization PRs against ref are conventionally rejected; repo in post-standardization maintenance mode | Poor candidate |
| mlkem-native | Clean at schedule level | Best realistic home for the 48-cut plan on the generic C path | Cuts are pinned to the exact twiddle table (digest-pinned); any table change requires re-derivation; instruction-level constant-time audit still owed; mixed-history vectors may need masks | Best candidate, pending PI sign-off and a constant-time implementation audit |

No third-party PRs opened. All four assessments are contingent on SOP-23 PI sign-off.

## 3. Surgical round-2 amplification targets (exact specs)

1. **ML-DSA (q = 8,380,417): NO target on inverse sums.** The reference already runs all
   eight addition levels with zero intermediate reductions, and the lane exactly saturates:
   all-plus radius after 8 levels = 256 * 8,380,416 = 2,145,386,496, leaving 2,097,151
   below int32 max; a ninth level needs 4,290,772,992 > 2^31 - 1. Zero is the exact lower
   bound and it is already met. Round-2 targets instead: (a) the fused radix-4 reassociation
   (depth 4 -> 3 at +1 multiply, already known, no N1); (b) a documentation-correctness
   finding: the exact reduce32 output range is [-6,283,009, 6,283,008], whose negative
   endpoint differs by one from the symmetric comment in the pinned pq-crystals/dilithium
   revision — a one-line upstream comment fix, candidate with PI sign-off.
2. **Falcon (q = 12,289, n = 1,024, 10 levels): strong int32 target.** Capacity
   floor((2^31-1)/12,288) = 174,762 -> 17 raw levels available, 10 needed. Exact spec:
   int32 sum lanes + int64 product lane (twiddle |z| <= 6,144 centered; worst product
   radius 12,582,912 * 6,144 ~ 7.7e10), ZERO intermediate reductions across all 10 levels,
   all-plus radius 1024 * 12,288 = 12,582,912 < 2^31 confirmed; one final centered Barrett
   per output (1,024) vs 5,120 eager sum sites. int16 variant is NOT attractive: capacity
   floor(32,767/12,288) = 2 -> one raw level, so 4,608 of 5,120 sites still need cuts.
   Caveat: spec assumes an eagerly-reducing target implementation; Falcon's actual ref
   reduction schedule must be checked before claiming savings.
3. **BabyBear/KoalaBear/Goldilocks Poseidon2 width 16/24:** external layers are already at
   the proven depth bound with lazy terminal reduction (one reciprocal reduction per
   coordinate at 31 bits; two-limb fold at Goldilocks, verified 0 <= F < 2p). Round-2
   targets: (a) Horizen Labs INTERNAL layers width 16/24 — BabyBear 333/487 gates at depth
   14, Goldilocks 526/694 at depth 25/26 — apply shared-tail sum plus per-constant
   depth-optimal signed-digit addition chains (the same operator as the external rewrite);
   exact target gate counts to be produced by synthesize.py, depth target
   ceil(log2(n)) + chain depth per diagonal; (b) Plonky3 Mersenne31 internal width 24
   (69 gates, depth 7, 54-bit lift) for one-gate partial-sum savings — but the report notes
   the partial-sum trick is already used in the Bear/Mersenne implementations, so NO
   novelty label; (c) Goldilocks external width 16/24 two-limb fold: implementation plus
   native benchmark target, given delayed-reduction wins appeared in only 12 of 28 supplied
   comparisons.
4. **Cross-cutting:** the lazy-Barrett carry-budgeting operator generalizes to any
   radix-2 NTT whose per-level radius recurrence stays under the lane cap; the exact
   capacity table (36 capacities, all proved in Lean `all_capacities`) is the selection
   instrument. ML-KEM 64-bit (51-52 raw levels) and ML-DSA 64-bit (40-41) have enormous
   headroom but no current implementation needs it.

## Verdict

Ship-worthy as a verified study with three mandatory phrasing fixes in external text:
(1) quote 1.71x/1.78x end-to-end reduction-op ratios alongside 18.67x subset ratio;
(2) say "data-independent reduction schedule", not "strictly constant-time";
(3) state the binary-addition cost model in the first paragraph of any depth claim.
No third-party PRs without SOP-23 PI sign-off.
