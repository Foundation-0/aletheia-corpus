# Bala supercongruences in Lean 4.36.0

**Wave 3 completes the universal classification.** For every positive step, the tower holds at zero. Its only other rational base is −4, and that base works exactly at steps 1 and 2. The proof covers every reduced denominator and every signed integer parameter. The exact finite-depth locus at 5 is also proved in both directions.

Run `import Bala` to load all three waves. The signatures below use the `Bala` namespace.

## Universal classification

[UniversalIff.lean](Bala/UniversalIff.lean) exports the two classifications and a numerator form.

```lean
theorem rationalClassification (c : Base) (s : Nat) (hs : 1 ≤ s) :
    TowerQ s c ↔ c = integralBase 0 ∨ (s ≤ 2 ∧ c = integralBase (-4))

theorem integerClassification (a : Int) (s : Nat) (hs : 1 ≤ s) :
    Tower s a ↔ a = 0 ∨ (s ≤ 2 ∧ a = -4)

theorem rationalNumeratorIff (c : Base) (s : Nat) (hs : 1 ≤ s) :
    TowerQ s c ↔ c.num = 0 ∨ (s ≤ 2 ∧ c = integralBase (-4))
```

## Conventions

The only external import is `Init`. [Sequence.lean](Bala/Sequence.lean) defines the signed sum

$$
 B_s(N,M;c)=\sum_{k=0}^{N}c^{N-k}\binom Nk\binom{M+sk}{sk}\binom{2k}k,
 \qquad v_{m,s}(N;c)=B_s(N,mN;c).
$$

The Lean argument order is `B M s N c` and `v m s N c`. The signed binomial `bin x k` is the product from x+1 through x+k divided by k!. Theorems `integral` and `exactBin` justify exact division. `Tower` compares lengths $np^r$ and $np^{r-1}$ modulo $p^{3r}$ for every signed integer m, every prime p ≥ 5 and every n,r ≥ 1.

`Base` represents a rational by a signed numerator a and a positive natural denominator b, with no common natural divisor other than 1. The numerator in `vQ` uses $a^{N-k}b^k$ in place of the rational power, and its denominator is $b^N$. For a cross-multiplied difference $X/D$, `TowerQ` requires $p^{3r}D\mid uX$ for some integer u prime to p. The pair need not be reduced. `rationalSpecialization` identifies this condition with `Tower` on integer bases.

## Exact finite-depth locus at 5

[FiveAdic.lean](Bala/FiveAdic.lean), [Balls.lean](Bala/Balls.lean) and [Local.lean](Bala/Local.lean) give the following statements.

```lean
theorem fiveAdicLocus (x : FiveAdic) (s R : Nat) (hs : 1 ≤ s) (hR : 1 ≤ R) :
    FiveAdicTower s R x ↔ x.InBall 0 (R+2) ∨ (s ≤ 2 ∧ x.InBall (-4) (R+2))

theorem fiveAdicLocusQ (c : Base) (s R : Nat) (hs : 1 ≤ s) (hR : 1 ≤ R) :
    FiveTowerQ s R c ↔ ¬5 ∣ c.den ∧
      ((5:Int)^(R+2) ∣ c.num ∨ s ≤ 2 ∧ (5:Int)^(R+2) ∣ c.num + 4*↑c.den)

theorem rationalFiveNecessary (c : Base) (s R : Nat) (hs : 1 ≤ s) (hR : 1 ≤ R)
    (ht : FiveTowerQ s R c) :
    (5:Int)^(R+2) ∣ c.num ∨ s ≤ 2 ∧ (5:Int)^(R+2) ∣ c.num + 4*↑c.den
```

All three local towers quantify over every signed m, every n ≥ 1 and each 1 ≤ r ≤ R at **p = 5 alone**. `restrictFive` supplies `FiveTowerQ s R c` from `TowerQ s c`. The integer version is `integerFiveLocus`.

| Step | Admissible classes for a/b, with 5 ∤ b | All depths for reduced rationals |
| --- | --- | --- |
| 1 or 2 | $a\equiv0\pmod{5^{R+2}}$ or $a+4b\equiv0\pmod{5^{R+2}}$ | 0 or −4 |
| 3 or 4 | $a\equiv0\pmod{5^{R+2}}$ | 0 |
| ≥ 5 | $a\equiv0\pmod{5^{R+2}}$ | 0 |

### Representation of the 5-adic input

`FiveAdic` presents $x=A/5^e$ by an integer representative `num i` of A at each precision $5^i$. Compatibility means that for i ≤ j the two representatives agree modulo $5^i$. If e > 0, normalization requires A to be a unit. This is a representation by coherent residues and a denominator exponent. It allows non-rational inputs and uses no general field library.

`x.InBall b k` tests $A-b5^e$ modulo $5^{k+e}$. For lengths N and L, `FiveAdicTower` tests the cross product of cleared sums modulo $5^{3r+e(N+L)}$ on every sufficiently accurate representative. `localFivePower` identifies this with the single rational comparison `LocalQ` for denominator $5^e$. The first comparison rules out e > 0 by `firstDenominator` and `fiveIntegral`. For e = 0, `fiveRepresentative` reduces the full test through depth R to `FiveTower` on `num (3*R)`. Compatibility transfers the answer to precision R+2.

### Necessity and lifting around −4

1. `firstDenominator` uses m = 0 and n = r = 1. It excludes a denominator divisible by the prime when the numerator is a unit. For reduced rationals, `fiveDenominator` and `representFive` then give one integer representative modulo $5^{3R}$ for every comparison. `ballsTransfer` carries the answer back to a and a+4b.
2. In [Filter.lean](Bala/Filter.lean), `fiveRoots` checks all 125 residues with m = 0. Only 0, 49, 72, 121 and 123 survive. The m = −1 test in `secondTest` leaves 0 and 121 at steps 1 and 2, and only 0 at steps 3 and 4. Both private computations use kernel reduction and have empty axiom lists. For s ≥ 5, `firstFilter` uses `firstWall` to eliminate units.
3. [Translate.lean](Bala/Translate.lean) proves binomial translation with fixed upper parameter M. At m = 0 this gives the exact symmetry `baseReflection`, namely $v_{0,s}(N;-4-z)=(-1)^N v_{0,s}(N;z)$. Both comparison lengths at n = 1 are odd, so the same lifting argument works at both centers.
4. For $q=5^r$ dividing the length, `linearApprox` controls all terms beyond the linear one modulo $q^2 5^{j+1}$ when $5q\mid z$ and $5^j\mid z$. The quadratic coefficient gains q after multiplication by the unit 2. Higher terms contain at least three powers of z. `liftAtZero` uses the m = 0 comparison at depth r+1, `previousC` and `cenUnit` to deduce $5^{j+1}\mid z$ for $r+1\le j\le r+2$. Taking j = r+2 in `liftThrough` gives the exact exponent R+2 in `fiveNecessary`.
5. If 5 divides the numerator, `zeroRigidity` forces it to vanish. Otherwise `minusFourRigidity` applies the local bound with $R=|a+4b|+1$. The zero class is impossible, so s ≤ 2 and a+4b is divisible by a number larger than its absolute value. Thus a = −4b. Reducedness forces b = 1 by `reducedMinusFour`. The universal proof combines this with `largeIff` for s ≥ 5 and `rationalSufficient` for the converse.

### Why every point of each ball works

`shiftBase` expands at a permitted center b with upper parameter M fixed. At depth r+1 put $q=5^r$. Both lengths N are divisible by q and so is $M=mN$. The lemmas `previousZero`, `previousOne` and `previousTwo` in [Previous.lean](Bala/Previous.lean) prove $q\mid B_s(N-1,M;b)$ at the relevant centers. They use the central and half-binomial recurrences, with `upperMod` covering signed M in step 2.

For a displacement d divisible by $5^{r+3}$, the linear term $dN B_s(N-1,M;b)$ is divisible by $5^{3(r+1)}$. The same precision for the remaining terms follows from `linearApprox` with j = r+2. Thus `nearCenter` reduces each length to the center, and `nearTower` applies the center congruence at every requested depth. This establishes the converse of the [prose locus theorem](../track1a_cm_asd/FINDINGS.md#5-exact-locus-at-5) using only the first-order expansion and a bound on its remainder.

## Earlier results used by Wave 3

* `stepOneTower : Tower 1 (-4)` and `stepTwoTower : Tower 2 (-4)` discharge every local bound and scaling condition. For each of these two values of s they prove

  ```lean
  ∀ (m : Int) (p n r : Nat), Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    (p:Int)^(3*r) ∣ v m s (n*p^r) (-4) - v m s (n*p^(r-1)) (-4)
  ```

* `zeroTower` gives the identical quantifiers at base 0 for every natural step. `sufficient` combines all three cases at integer bases. `rationalSufficient` gives TowerQ for every reduced Base c and natural step s satisfying c.num = 0 or (c = integralBase (−4) and s = 1 or 2).
* `minusFourIff` and `rationalMinusFourIff` prove, for every s ≥ 1, that the integer and rational towers at −4 respectively hold if and only if s = 1 or s = 2.
* `largeIff` proves `∀ (c : Base) (s : Nat), 5 ≤ s → (TowerQ s c ↔ c.num = 0)`. There is no extra restriction on the reduced denominator.

### Center congruences

`centralDiv` proves that choose (i+j) i divides central i times central j for all natural i,j. Its proof constructs the quotient recursively. `jointCarry`, `Ucarry`, `Hcarry` and `Tcarry` turn this into the divisibility of the weighted summands by the square of the level. `splitOrder`, `midCut` and `changeByRate` convert the adjacent recurrences into the precise cuts used by the Wave 1 inverse-square cancellation. The two applications are `Uchange` and `Tchange`.

`squareRelative` pairs the product over units with its reversal. `relativeStrip` removes the square using a unit and supplies the stronger precision needed for intermediate orders. `chooseRatio`, `jointStrip`, `jointRatio` and `Hjoint` compare the factors together. `closeIndex` combines the relative precision with the carry bound. This gives `scaleU` and `scaleT`.

For step two, H X l is the integral convolution representing the product of 4X+4i−2 over 1 ≤ i ≤ l divided by l!. `Hstep` proves its recurrence. `reflectionT` identifies B M 2 n (−4) with the sum over 0 ≤ j ≤ n of choose M (2j) times central j times H (M−n) (n−j), for every natural M and n. `Bstep` and `Tstep` prove the same recurrence in M. `Hprod` and `HscaleExact` give the factor comparison where the canceled binomial is nonzero. `scalePositive` uses M ≥ n. For arbitrary signed M, `scaleTwo` replaces M by n plus the nonnegative remainder of M−n modulo a multiple of both factorials and the target cube. `upperMod` justifies this replacement at both sizes. Thus the signed tower has no positivity assumption on m.

### Earlier necessity results

`First s p a m` is the congruence at n = r = 1. `primeWall` gives the requested implication for every s ≥ 3 and prime p ≥ 5 with p ≤ s < 2p, in the form `¬∀ m, First s p (-4) m`. More generally `firstWall` gives a contradiction for every prime p ≥ 5, s ≥ p and integer a prime to p, assuming the first congruence for every m. The proof compares m = −1 and m = −(⌊s/p⌋+1). By `shortB` only the terms with indices 0 and 1 can survive. `lastUnit` makes the second contribution nonzero modulo p² for the latter m. Taking p = 5 covers every s ≥ 5. The finite witnesses cover 3 and 4. No prime interval theorem is needed. These results refute universal tower statements directly. They do not extract a general existential counterexample tuple.

`denominatorObstruction` excludes every prime ≥ 5 in the denominator for any step. `specializeQ` transfers the rational tower to integer representatives modulo p^(3r) at n = 1. `rationalLarge` forces p to divide the numerator whenever p is prime and 5 ≤ p ≤ s. For every s, `pertApprox` controls the terms near zero, `rigidStep` lifts divisibility of the numerator by 5^(r+1) to 5^(r+2) for each r ≥ 0 under TowerQ, and `zeroRigidity` forces the numerator to vanish whenever 5 divides it.

## Verification

The toolchain is `leanprover/lean4:v4.36.0`. Running `./verify.sh` sets `PYTHONDONTWRITEBYTECODE=1`, executes both locked commands and runs `python3 audit.py`.

```bash
flock /tmp/lean_build.lock lake build
export LEAN_PATH="$PWD/.lake/build/lib/lean"
flock /tmp/lean_build.lock "$HOME/.local/bin/leanchecker" --fresh Bala
```

The [build](build.log) returned RC=0 with 80 jobs, 0 errors and 0 warnings. The [fresh checker](checker.log) returned RC=0. All 39 project modules are reachable from `Bala`. The only external import is `Init`, with zero Mathlib dependencies, proof placeholders or new axiom declarations.

The audit matches every explicit theorem, including private helpers, with its query and [individual axiom report](axioms.log).

| Explicit theorems | `[]` | `[propext]` | Other | Total |
| --- | ---: | ---: | ---: | ---: |
| Public | 9 | 248 | 0 | 257 |
| Private | 2 | 15 | 0 | 17 |
| All | 11 | 263 | 0 | 274 |

`Bala.rationalClassification`, `Bala.integerClassification`, `Bala.fiveAdicLocus` and `Bala.fiveAdicLocusQ` each depend only on `propext`. No theorem uses `Classical.choice` or `Quot.sound`. Wave 3 adds 45 public theorems and 2 private ones.
