# SOP-27 Why-Peel: The Weight-19 Non-Cofactor Logical at P=61

## Decisive Surprise

A weight-19 non-cofactor logical exists on the pair-deleted 4x10 quasi-cyclic CSS family at
P=61, despite a cofactor ceiling of 24. The block-count profile is monotone decreasing:
24 (5 blocks) -> 23 (6 blocks) -> 21 (7 blocks) -> 19 (10 blocks).

## Bare Operators (stripped to coding theory / polynomial algebra)

The 4x10 quasi-cyclic parity-check matrix over R = GF(2)[t]/(t^P - 1) has:

- **Rate**: 1 - 4/10 = 0.6, so k = n - 2*rank(H) = 10P - 8P = 2P for CSS (rank(H_X) = rank(H_Z) = 4P).
- **5-block shortened subcode (4x5)**: rate 1 - 4/5 = 0.2. The minimal syzygy space over R is
  1-dimensional (cofactor space). Any word supported on <= 4 blocks must lie in rank-deficient
  cyclotomic components; at P=61 these are F_2 and F_{2^60}, forcing nonzero block weight >= P.
- **Expanding 5 -> 10 column blocks**: kernel dimension grows from P to 6P. This admits sparse
  multi-block cancellations where per-block polynomial weight is only 1..4, summing to total
  weight 19 across all 10 blocks.

The cofactor ceiling (24) only bounds words supported on exactly 5 blocks. It says nothing
about words supported on 6..10 blocks, where the enlarged kernel permits lighter cancellations.

## Recursive Why-Peel

**Why-1: Why does a weight-19 logical exist?**
Because the kernel of H_X over the full 10-block support has dimension 6P = 366 at P=61,
and within this large kernel there exist vectors whose per-block polynomial weights are
small (1..4 per block) yet sum to only 19 total. The 5-block restriction (kernel dim P = 61)
is too tight to admit such cancellations below weight 24.

**Why-2: Why did the cofactor ceiling (24) fail to predict this?**
Because "cofactor" was defined as a word supported on exactly 5 column blocks (the minimal
syzygy space of the 4x5 shortened matrix). The ceiling computation exhaustively searched
5-block subsets and found minimum 24. But the true distance is the minimum over ALL supports,
and 6..10-block supports have strictly larger kernels that admit lighter words.

**Why-3: Why is the block-count profile monotone (24 -> 23 -> 21 -> 19)?**
Because each additional column block adds P more kernel dimensions. More kernel dimensions
means more opportunities for low-weight cancellations across blocks. The trend is
monotone decreasing in block count, suggesting the full 10-block minimum (19) is the
true distance upper bound for this instance.

**Why-4: Why is this not a bug in the CSS construction?**
Because the witness is certified in Lean: H_X v = 0, H_Z x = 0, |v cap x| = 3 (odd).
The odd overlap proves v is not in rowspace(H_Z) = (ker H_Z)^perp, making v a genuine
nontrivial Z-logical. Independent re-verification confirms all 17 properties.

## T1-T4 False-Bedrock Sieve

### T1: Prototype/Capacity/Bug Split

**Question**: Is weight 19 a bug in the CSS construction or a real logical?

**Answer**: REAL LOGICAL. Certified in Lean 4.37.1 with `decide +kernel`:
- `v_cycle`: `inKer A 61 v = true` (H_X v = 0), `v.length = 19`, coordinates distinct and < 610
- `x_cycle`: `inKer B 61 x = true` (H_Z x = 0)
- `odd_overlap`: `cnt v x % 2 = 1` (overlap = 3, odd)
- `css`: `cssPoly A B 61 = true` (the pair is CSS)

Independent Python re-verification (written from scratch, not using deliverable code)
confirms all 17 properties including H_X H_Z^T = 0, row weight 8, ranks 244/244, k=122.

**Verdict**: NOT A BUG. Genuine mathematical object.

### T2: Basis/Metric/Representation Swap

**Question**: Was "cofactor ceiling = distance proxy" a false bedrock?

**Answer**: YES — FALSE BEDROCK CONFIRMED.

The cofactor weight only controls 5-block syzygies (words in the minimal 1D syzygy space
of the 4x5 shortened matrix). It does NOT constrain 6..10-block multi-syzygy words.
The representation swap from "5-block shortened code" to "full 10-block code" changes
the kernel dimension from P to 6P, fundamentally altering the minimum-weight landscape.

The metric swap from "cofactor weight" to "true minimum logical weight" reveals:
- 5-block minimum: 24 (cofactor ceiling — correct for that subspace)
- 6-block minimum: 23 (lighter!)
- 7-block minimum: 21 (lighter still!)
- 10-block minimum: 19 (lightest — the true upper bound)

**Verdict**: FALSE BEDROCK. The cofactor ceiling is not the distance.

### T3: Dual/Quotient/Inversion Flip

**Question**: What determines whether the 19-parameter matching family can EVER reach
d >= 25 at P=127 (n=1270), or does a universal 6..10-block low-weight logical family
bound d independently of P?

**Analysis**:

The inversion flip asks: instead of "what is the minimum weight at fixed P", ask
"does there exist a P-independent algebraic identity that produces low-weight words
at ALL P?"

Two scenarios:

**Scenario A — P-dependent cancellation (hopeful)**:
The weight-19 word at P=61 arises from specific exponent collisions modulo 61.
At P=127, those same exponents mod 127 may not collide, forcing higher weight.
The 5-block and 6-block searches at P=127 both found minimum 36 (not lower),
suggesting the P=61 low-weight words may not lift to P=127.

**Scenario B — P-independent algebraic family (pessimistic)**:
There may exist a polynomial identity over GF(2)[t] (independent of the modulus t^P-1)
that produces a low-weight syzygy for ALL P. If such an identity exists on 6..10 blocks,
it would cap d at some constant regardless of P, just as 5-block cofactors capped d at 24.

**Exact falsifier**:
- **Computational**: Run collision ISD (Stern/Dumer) or BPOSD on the full P=127 code
  (n=1270, k=254) with enough iterations to either find a word < 36 or exhaust the
  search space enough to suggest d >= 25.
- **Algebraic**: Search for a 6-block syzygy identity over GF(2)[t] that holds
  independent of P. If found, it proves d is bounded by a constant for all P.
  If exhaustively none exists on <= 6 blocks, it suggests (but does not prove) d grows with P.

**Current status at P=127**:
- 5-block search: min 36 (25200 iterations, p<=3)
- 6-block search: min 36 (42000 iterations, p<=2)
- 7-block search: min 118 (6000 iterations — too few to be evidence)
- Full search: min 88 (19805 iterations, p=2 — too weak at rate 0.6)

The 7-block and full-code runs are too weak. No lower bound d >= 25 is established.

**Verdict**: OPEN. The exact falsifier is a stronger full-length search at P=127
(Stern/Dumer collision ISD or BPOSD) or an algebraic proof of a P-independent
6-block syzygy identity.

### T4: Explicit True-Bedrock Certificate

**Certificate status**:

| Claim | Status | Evidence |
|---|---|---|
| d_Z(P=61) <= 19 | **CERTIFIED TRUE BEDROCK** | Lean 4.37.1 `decide +kernel`, fresh leanchecker exit 0, independent Python re-verification (17/17 checks pass) |
| d_X(P=61) <= 19 | Upper bound only | C++ exact rowspace test, not Lean-certified |
| d(P=127) >= 25 | **UNPROVED / OPEN** | Only d <= 36 known (5-block and 6-block searches) |
| d(P=127) <= 36 | Upper bound | ISD search found weight-36 words on 5 and 6 blocks |

**TRUE BEDROCK**: d_Z(P=61) <= 19. This is certified and independently verified.

**FALSE_BEDROCK_SUSPECT**: "d(P=127) >= 25". No evidence supports this; the full-code
search is too weak and the 7-block search is too sparse. This claim should be treated
as unproved until a stronger search or algebraic argument settles it.

## Summary

The weight-19 logical exists because expanding from 5 to 10 column blocks increases
the kernel dimension from P to 6P, admitting sparse multi-block cancellations that
the 5-block cofactor analysis cannot see. The cofactor ceiling was a false bedrock:
it correctly bounded 5-block words but was mistakenly treated as the distance.
The true bedrock (d_Z <= 19 at P=61) is Lean-certified. Whether the family can
achieve d >= 25 at P=127 remains open, with the exact falsifier being a stronger
full-length ISD search or an algebraic P-independent syzygy identity.
