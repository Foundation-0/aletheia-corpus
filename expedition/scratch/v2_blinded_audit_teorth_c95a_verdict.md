I'm finishing the audit now: all files are read and I've hand-checked the remaining finite arithmetic.

# Referee report: C₉₅ ≤ 24895/19996

I found no counterexample and no critical gap. I could not run `verify.py` or `z3`, since only read and search tools were available. Everything below comes from reading the code and checking the arithmetic by hand. No files were modified.

## 1. Prose argument (winding grid and descent)

I checked by hand every numerical inequality the case analysis depends on. None fails, and none has a strict/non-strict sign the wrong way.

**The cases at exactly k = 42 hold.** Three bounds are met with equality there:
- `02-lifts.md:21`: 45.94+4A = 141.94 = W−0.04.
- `02-lifts.md:36`: D+4A ≤ q+2k+12 = 141.99 = W+0.01.
- `verify.py:154`: the same equality.

Equality is allowed in each, so none breaks.

**The 1/100 overrun is fully absorbed.** The bound |A| ≤ W+0.01 combined with the near-period lemma (`03-orientation.md:138-144`, which forces v₀ < 0) rules out A ≥ W. It leaves only A ∈ [−W−0.01, −W). That is exactly the extra negative case handled in `04-descent.md:42,66` with L = W+4.1.

**The descent classification (D3) is complete.** Across all four threshold regimes (L = W, W−2.1, W+4.1, and the retained exceptional edge), I checked every wrong choice of the multiplier j by hand. Each is infeasible. This agrees with the code's 99 = 24+48+24+3 systems (`verify.py:51-77`).

**Odd cycles and the winding grid line up.**
- Each cycle has 47 edges: the step 2→a of length q, then 23 × (−Q−δ, +Q) with δ = q/23. The modular sum is q + 23(Q−δ) + 23Q = 46Q.
- The 48-label grid is a separate object, as stated at `05-entrance.md:3` and `verify.py:177`. Its steps are 22 × 2 plus 1.99 at position 12, and it satisfies g(i+24) − g(i) = Q.
- The parity count (47−σ)/2 ∈ {23, 24} is consistent with the 24-step antipodes.

**Other spot-checks hold:**
- The junction claims at `03-orientation.md:197-202`. W/2−k−19.8 = M−b+0.2 is an identity, and A_G < M−3 < 35.
- D5–D11 and the "inset" step at `04-descent.md:148-239`, including f > 2/3, H+17 < d < H+20, and Q+24 < 2Q−25.
- The anchor chains at `02-lifts.md:19-36` (horizontal sums q±1, 2·diameter ≤ 45.92, link distances ≤ 22.96), and the T2 table at `06-tests.md:40-46`.

**Real splits are never discretised.** No step assumes the input splits (u_i, v_i) take rational or grid values. Only the auxiliary labels and anchors are discrete, as `README.md:31` says.

## 2. Code versus prose

**The check count is right.** Rebuilding it by hand from `verify.py` gives exactly **6,354** checks:

| Category | Checks |
|---|---|
| anchors | 4709 |
| grid | 1340 |
| cycles | 99 |
| descent | 99 |
| antipodes | 36 |
| everything else | 71 |
| **Total** | **6,354** |

**The elimination is sound.** The Fourier–Motzkin routine (`verify.py:18-48`) keeps a combined inequality strict whenever either input is strict, and keeps only the tightest bound in each direction.

**The SMT file is correct.** `margins.smt2` contains 45 `check-sat` queries. I re-derived about 30 of them by hand, and each is unsat as intended.

**Some checks test only endpoints, which is valid.** Several checks are run only at k ∈ {0, 42} or f ∈ {2/3, 2} / {0, 2}. Every expression involved is affine (or convex where an upper bound is checked), so testing the endpoints covers the whole range.

**The antipodal encoding matches the prose.** In `verify.py:80-110`, m = Cᵢ−Cⱼ−2(1−χ), and the threshold signs and both extreme cases B₀ match `07-count.md:58-64`.

## 3. The Xu comparison and the statement's hypotheses

- With Q = 50, (5Q−1)/(4Q) = 249/200, and the bound increases with Q. So `README.md:14` (width 50, grid 2→48 in 23 steps, radius 42) is consistent with Q = 50, T = 42.
- The gain is exactly 1/999800.
- The manuscript claims no lower bound.
- **Not checked:** whether the hypothesis "u_i + v_i ≤ 1" at `README.md:5` matches the problem definition at teorth 95a. I could not look up the source.

## Findings (all minor)

1. **`04-descent.md:42`** says ε ≤ 0.02 and "τ > 41.9", but `03-orientation.md:160` gives −0.01 ≤ v₀, so ε ≤ 0.01, and the condition there is stated on k. It does no harm because the weaker bound is still enough, but the constants should be made consistent.
2. **`verify.py:146-150`** checks anchor coverage only at whole hundredths, while `02-lifts.md:25` rounds arbitrary real values. The prose argument still holds: the diameter is at most 22.905, below 22.96. But the code does not prove it.
3. **`README.md:44`** presents "6,354 conditions", but 4,700 of them (74%) are those sampled anchor checks. The headline figure overstates how much the checker actually covers.
4. **`verify.py:225` together with the mutation `("long","5")` at `verify.py:234`:** this mutation is caught only by the hard-coded parameter tuple. That makes the "22 rejected mutations" claim at `README.md:44` partly circular.
5. **`README.md:5`:** the statement should cite the exact hypothesis convention it shares with the 95a definition and with Xu (u_i + v_i ≤ 1, versus u_i, v_i ∈ [0, 1]).

## Limits of this audit

- I could not execute `verify.py` or `margins.smt2`.
- The universal proof rests on prose path arguments, as `README.md:48` acknowledges. I checked every numerical step, but the combinatorial path lemmas were checked only by careful reading, not by formal replay.
- The argument is unrefereed.

```
VERDICT_C95A_UPPER: PASS_WITH_MINOR_FIX
CRITICAL_GAPS_COUNT: 0
MINOR_FIXES_COUNT: 5
SUBMISSION_READINESS: NEEDS_PATCH
```

Citations:
- `04-descent.md:42` against `03-orientation.md:160` (ε constant)
- `verify.py:146-150` and `02-lifts.md:25` (anchor checks at hundredths only)
- `README.md:44` (6,354 total and 22 mutations overstated)
- `verify.py:225,234` (mutation caught only by the hard-coded tuple)
- `README.md:5` (hypothesis convention not shown to match 95a)
- Equality cases at k = 42 checked and holding: `02-lifts.md:21`, `02-lifts.md:36`, `verify.py:154`, and `margins.smt2` query 19
