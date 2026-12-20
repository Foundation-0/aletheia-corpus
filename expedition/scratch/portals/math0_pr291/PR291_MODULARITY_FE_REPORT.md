# PR 291 · Modularity and the functional equation over ℚ

**A — OBSTRUCTED.** The given definition forces the coefficient required to be 1 to equal 0, for every possible level. [ModularityObstruction.lean](ModularityObstruction.lean) proves the negation. It also verifies a separate dependence of `ap` on the supplied equation.

**B — DIRECT_BRIDGE with the analytic completion.** [HasseWeilFEDraft.lean](HasseWeilFEDraft.lean) obtains a single modular witness with `N > 1`, both entire functions, the signed reflection on all of ℂ, convergence and agreement with Mathlib, and nonvanishing at 4. The literal product with Lean's totalized `Gamma` fails at −2. The exact arithmetic conductor is outside this result.

## Source key

Paths start in `scratch/portals/math0_pr291` unless otherwise specified. `FC` is [scout_fc/ModularityConjecture.lean](scout_fc/ModularityConjecture.lean), `A` is `ModularityObstruction.lean` and `B` is `HasseWeilFEDraft.lean`. `H` is [pr291_repo/studies/bsd-further-transfers/hasse-weil/HasseWeilRat.lean](pr291_repo/studies/bsd-further-transfers/hasse-weil/HasseWeilRat.lean). The package manifest there pins bsd-further `1446e4a2e8e4e4ca21710aa47ace935c2db14e9f` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Lean is `4.34.1`.

* `R`, `D` and `T` respectively denote `OAI/NumberTheory/RankCircuits`, `OAI/NumberTheory/BSD` and `OAI/NumberTheory/Transcendence` under `../bsd_further_1337/repo`. `X` is `R/XL`. All 1,405 OAI sources in the pinned wrapper closure compared byte-for-byte equal to those in that checkout, whose branch head is `70a78b2`.
* `M` denotes the pinned `Mathlib` directory. `MF` is `M/NumberTheory/ModularForms` and `EC` is `M/AlgebraicGeometry/EllipticCurve`. The verification uses the PR package's separate dependency cache.

## A · Exact target and obstruction

The supplied source is 96 lines. `FC:16–18,38–43,92–96` uses `FormalConjecturesUtil`, a public section, a category attribute and a proof hole. `A:18–64` reproduces `FC:40–86` verbatim under `import Mathlib`. No upstream theorem or proof hole enters the check. This tests the supplied definitions on the PR pin. It makes no claim to have built a separate live formal-conjectures checkout.

```lean
-- FC:84–86,93, in namespace ModularityConjecture
def modularityConjecture (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop :=
  ∃ (N : ℕ+) (f : CuspForm (Gamma0 N) 2), IsNormalisedEigenform f ∧
    ∀ (p : ℕ), p.Prime → (N : ZMod p) ≠ 0 → a_[p]f = E.ap p

-- FC:93
theorem modularity_conjecture (E : WeierstrassCurve ℚ) [E.IsElliptic] : modularityConjecture E

-- A:111–113
theorem refute (E : WeierstrassCurve ℚ) [E.IsElliptic] : ¬ modularityConjecture E
```

| Part | Exact interpretation |
|---|---|
| Curve and level | `WeierstrassCurve ℚ` has five rational coefficients. `IsElliptic` asserts `IsUnit E.Δ` over ℚ (`EC/Weierstrass.lean:77–87,362–372`). There is no integral-model or minimality premise. `N : ℕ+` coerces to ℕ. For prime `p` the guard is equivalent to `¬ p ∣ N.val` by `ZMod.natCast_eq_zero_iff` (`M/Data/ZMod/Basic.lean:519`). |
| Form | Both use Mathlib's `CuspForm (Gamma0 N) (2 : ℤ)`. `Gamma0` uses the lower-left entry mod N, coerced via `Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)`. A cusp form extends `SlashInvariantForm` by holomorphy and vanishing at all cusps (`MF/CongruenceSubgroups.lean:76–91`, `MF/Basic.lean:69–84`). |
| Coefficients | `FC:45–49` defines `modularFormAn n f := (qExpansion N f).coeff n`. Here `UpperHalfPlane.qExpansion` takes a **real period**. `Function.Periodic.qParam h z = exp (2 * π * I * z / h)` (`MF/QExpansion.lean:167–176`, `M/Analysis/Complex/Periodic.lean:39–40`). |
| Eigenform | `FC:74–81` requires `a₁ = 1`, coprime multiplicativity `a(n*m) = a(n)*a(m)` for natural m,n including zero, the two-step recurrence for prime p and `r ≥ 2` off the level, and `a(p^r) = a(p)^r` on the level. The subtracted factor is `(p : ℂ) ^ (k - 1 : ℤ)`, hence p in weight two. No abstract Hecke operator or newform predicate occurs. |
| Trace | `FC:51–72` uses the integer difference `(p : ℤ) - Cardinal.toNat (Cardinal.mk (setOfPointsModN E p))`, cast to ℂ in the equality. The set contains all affine solutions, with no nonsingularity filter. `apFintype` is for positive moduli. The full name is `ModularityConjecture.WeierstrassCurve.ap`. |

### Why no level works

1. `CongruenceSubgroup.strictPeriods_Gamma0` gives `AddSubgroup.zmultiples 1` (`MF/Cusps.lean:432–437`). For `N > 0`, 1 and N are strict periods. Put `g m = N*m` and extend the width-one coefficients by zero off its range. Since `qParam N z ^ N = qParam 1 z`, `Function.Injective.hasSum_iff` reindexes `ModularForm.hasSum_qExpansion`. Uniqueness at period N gives `a_[j]f = 0` whenever `N ∤ j` (`MF/QExpansion.lean:730–735,794–798`, `A:66–90`). For `N > 1` this forces the coefficient at `j = 1` to vanish.
2. At `N = 1`, `Gamma0 1 = Gamma 1 = ⊤` and its real image is `𝒮ℒ` (`MF/CongruenceSubgroups.lean:57–66,90`). `CuspForm.rank_eq_zero_of_weight_lt_twelve` applies since `(2 : ℤ) < 12` (`MF/LevelOne/DimensionFormula.lean:154–157`). Every such form is zero, hence its first coefficient vanishes (`A:92–109`).
3. `A:111–113` contradicts the first conjunct alone. This is a refutation of the supplied formulation. It leaves the usual modularity theorem intact. No positive `ModularityBridgeDraft.lean` is possible for this statement.

### What the core actually gives

`R/LT/Coda.lean:6–11` exports `OAI.NumberTheory.RankCircuits.LT.modularity : XL.Modularity`. The namespace ends at `LT`. `R/LT/Might.lean:21–36` and `X/CommonFinal.lean:12–20` discharge the internal inputs. `X/Modularity.lean:14–23` states

```lean
def Modularity : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    ∃ A : Atlas, A.Strong ∧ ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q
```

`X/Classic/Stages.lean:15–17,30–38` defines `A.Strong := ∃ N, A.StrongAt N`. Its fields give positivity, `A.good q ↔ N.factorization q.val = 0`, the bad-prime criterion `A.trace q ≠ 0 ↔ N.factorization q.val = 1` for `¬ A.good q`, and a weight-two cusp form with `Score f (fun n => A.coeff n)` and either Fricke sign. `Score` is a `HasSum` at every `z : ℍ` in `Function.Periodic.qParam 1 z`. It contains no newness assertion.

`X/Classic/Atlas.lean:15–20,31–43` gives `det = p` at good primes and 0 elsewhere, `poly = 1 - C trace * X + C det * X^2`, and the recurrence for `pp` starting at 1 and the trace. `coeff` is the finite-support prime-power product for nonzero n and zero at 0. `X/Classic/Notes.lean:65–100` supplies `coeff_one`, `coeff_pp`, `coeff_prime` and `coeff_mul`. `X/Classic/Growth.lean:43–50` supplies `pp_bad`. `B:254–286` proves all four FC coefficient laws at **width one** by uniqueness and these identities. `B:142–146,164–175` connects the very same coefficients to `E.LFunction` for every n. This also specifies a working corrected coefficient target if one uses the minimal local trace `E.LFunction p`.

### The count and its separate model issue

`EC/Affine/Basic.lean:149–158,211–219` gives the same affine equation and the separate nonsingularity predicate. `EC/Affine/Point.lean:478–482,541–554,578–582` includes the point at infinity and gives `pointEquiv` with `WithZero` of the solution subtype for an elliptic equation. `Nat.card` is `Cardinal.toNat ∘ Cardinal.mk` on types (`M/SetTheory/Cardinal/Finite.lean:41–46`). `Finite.card_option` adds one (`M/SetTheory/Cardinal/NatCard.lean:82–84`).

`A:117–133` proves `ap_of_smooth_raw` for any prime, including 2 and 3. On the same smooth reduction, `p − #affine = p + 1 − #Point` exactly. Even for a singular Weierstrass cubic the full projective equation adds one point at infinity, but Mathlib's `Affine.Point` omits singular affine points. Its bad local polynomials use separate branches. The point-count convention creates no off-by-one error.

The issue is *which equation* is reduced. `FC:53–61` reduces each raw coefficient as `q.num * q.den⁻¹` in `ZMod p`. A denominator divisible by p gives zero (`A:166–168`). An integral equation can also be nonminimal. `EC/Reduction.lean:300–305,315–339` chooses a minimal equation locally before reduction, and `EC/LFunction.lean:43–50` uses that equation. The guard on N excludes intrinsically bad primes for the core witness. It need not exclude a bad presentation at an intrinsically good prime.

`A:135–164` verifies by kernel computation that `y² + y = x³ − x` (discriminant 37) is smooth mod 2 and 3, with FC traces −2 and −3 respectively. For each of these primes p the rational variable changes `u = 1/p` and `u = p`, `r = s = t = 0`, both give FC trace 0 at p. The changed coefficient pairs `(a₃,a₄)` are `(p³,−p⁴)` and `(1/p³,−1/p⁴)` (`EC/VariableChange.lean:125–144`). Both raw reductions give `y² = x³`. This disproves model invariance and rules out simply identifying every raw trace with the core trace at its level. It does not by itself rule out changing the level in a modified statement. `R/Analytic/HW/Model.lean:77–99` gives a cofinite comparison for an integral model, insufficient for this universal guard.

## B · Exact completion and functional equation

`B:32–35,192–197` gives the requested public statement in `Math0.HasseWeilFE`. Its completion depends only on N and L. In particular, the sign does not enter its definition.

```lean
def arch (N : ℕ) (s : ℂ) : ℂ := ((√N / (2 * π) : ℝ) : ℂ) ^ s

def Lambda (N : ℕ) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  limUnder (𝓝[≠] s) (fun z => arch N z * Complex.Gamma z * L z)

theorem functionalEquation (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ N : ℕ, 0 < N ∧ ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∃ L : ℂ → ℂ,
      (∀ z, AnalyticAt ℂ L z) ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      (∀ s, Lambda N L (2 - s) = w * Lambda N L s)
```

The stronger statement (`B:142–189`) records the witnesses and the nonvacuity checks together.

```lean
def Realized (E : WeierstrassCurve ℚ) (N : ℕ) (w : ℂ) (L : ℂ → ℂ) : Prop :=
  ∃ (A : Atlas) (f : CuspForm (Gamma0 N) 2), A.StrongAt N ∧
    (∀ q : Nat.Primes, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q) ∧
    Score f A.tune ∧ (∀ n, (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧
    fricke N f = -w • (f : ℍ → ℂ) ∧ L = plain f ∧ Lambda N L = completed f

theorem certified (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ) (w : ℂ) (L : ℂ → ℂ), 1 < N ∧ (w = 1 ∨ w = -1) ∧ Realized E N w L ∧
      (∀ z, AnalyticAt ℂ L z) ∧ (∀ z, AnalyticAt ℂ (Lambda N L) z) ∧
      (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable ((↑) ∘ E.LFunction) s ∧ L s = E.LSeries s) ∧
      (∀ s : ℂ, Complex.Gamma s ≠ 0 → Lambda N L s = arch N s * Complex.Gamma s * L s) ∧
      (∀ s, Lambda N L (2 - s) = w * Lambda N L s) ∧
      1 / 3 ≤ ‖L 4‖ ∧ Lambda N L 4 ≠ 0
```

### Derivation and T3 checks

1. **Fricke sign.** `T/MixedTate/Modular/Fricke.lean:28–31` defines `W N` by the matrix with rows `(0, −1)` and `(N, 0)` and `fricke` by weight-two slash. `A.Strong` supplies the disjunction. Choose `w = −1` for `fricke N f = f` and `w = 1` for `fricke N f = −f`. Thus `fricke N f = -w • (f : ℍ → ℂ)` and `w ≠ 0`. This is `D/RADCOM/C09/Energy/Analytic.lean:203–211` and `B:155–163`. `continuation` at lines 196–220 packages a different conclusion, so the draft keeps the witnesses before that packaging. No later nonvanishing, arithmetic, or RH input is needed.
2. **Mellin transform.** In `X/Classic/Cadence.lean:20,39–42,64–89`, `completed f := mellin (fun x => f (ray (√N) x))`. For `x > 0` the ray is `i x / √N`. `fe` takes `w ≠ 0` and the displayed Fricke identity and returns `Differentiable ℂ (completed f) ∧ ∀ s, completed f (2 - s) = w * completed f s`. Inverting the ray gives the sign w. `scale N s := ((2 * π / √N : ℝ) : ℂ) ^ (-s)` at line 91 equals `arch N s` by the complex inverse-power identity on a positive real base (`B:62–66`).
3. **Euler transport.** `D/AtlasEuler.lean:15–28,78–89` identifies the arithmetic function with the formal Euler product by its prime powers. `T/Modularity/GalEC/Model.lean:135–153,195–210` transports the minimal local pair across the completion isomorphisms. `H:44–67` is private and is reproduced in `B:37–60`. It proves `((↑) ∘ E.LFunction : ℕ → ℂ) = A.tune`. `EC/LFunction.lean:43–58,79–85` uses good, split multiplicative, nonsplit multiplicative and additive factors. This is pointwise equality at every coefficient, stronger than cofinite prime agreement.
4. **Convergence and agreement.** `X/Classic/Song.lean:18–35` defines `tune` by integer cast and proves `tune_summable` for `3/2 < s.re`. `M/NumberTheory/LSeries/Basic.lean:72–75,161–165,177–179` defines the term, total sum and absolute summability. `Cadence.lean:105–135,141–165` gives `equals_L`, `plain_diff`, `plain_complete` and `plain_eq`. The witness is `plain f s = completed f s * (scale N s)⁻¹ * (Complex.Gamma s)⁻¹`. Both differentiable functions are analytic everywhere. `B:200–205` gives the literal identity `Lambda N L s = arch N s * Complex.Gamma s * E.LSeries s` on the requested half-plane.
5. **Removable values.** `B:68–86` uses `Complex.differentiable_one_div_Gamma` (`M/Analysis/SpecialFunctions/Gamma/Beta.lean:522`). Its entire reciprocal cannot vanish identically since its value at 1 is 1. Isolated zeros give `Gamma z ≠ 0` eventually in each punctured neighborhood. There the product cancels to `completed f z`. Continuity proves an actual limit at every s, so `limUnder` has no arbitrary fallback here. `B:181–186` also proves the pointwise product formula wherever Gamma is nonzero, including `0 < s.re` (`Beta.lean:454`).
6. **Raw product obstruction.** `Complex.Gamma_neg_nat_eq_zero` (`M/Analysis/SpecialFunctions/Gamma/Basic.lean:344`) makes the unextended product zero at −2. At `s = 4` the other side of the proposed equation is nonzero. `B:233–249` proves `raw_impossible` for every positive N, nonzero w and L agreeing on the stated half-plane. A global identity with that literal product would be false.
7. **Level.** `B:121–139,164–168` derives `1 < N` from the normalized width-one coefficient and the level-one rank computation. `Realized.support` (`B:210–230`) proves `¬ q.val ∣ N ↔ ((E.baseChange ℚ_[q]).minimal ℤ_[q]).HasGoodReduction ℤ_[q]` for all `q : Nat.Primes` by comparing the quadratic coefficient. No restriction at 2 or 3 enters. At bad primes, comparing linear terms gives traces +1, −1, 0 respectively for `1-X`, `1+X`, `1`. By `StrongAt.bad` the multiplicative primes have exponent 1 and additive primes have exponent at least 2. This leaves the exact additive exponents unspecified. Neither equality with the arithmetic conductor nor minimality of the modular level is claimed (`X/Modularity.lean:14–18`).
8. **Nonzero witness.** `B:89–119,169–171,187–189` proves the quantitative bound in Lean. `X/Classic/Growth.lean:93–103` gives `|A.coeff n| ≤ n²`. At 4 the initial terms are 0 and 1, and the norm of the rest is at most `∑ n≥2, 1/n² = π²/6 − 1 < 2/3` by `hasSum_zeta_two` and `Real.pi_lt_d2` (`M/NumberTheory/ZetaValues.lean:453`, `M/Analysis/Real/Pi/Bounds.lean:163`). Thus `1/3 ≤ ‖L 4‖`. Nonzero scale and Gamma give `Lambda N L 4 ≠ 0`.

## Verification method

The protected checkout lacked `LT/Coda.olean`. A private temporary directory under `math0_pr291` held a copy of the PR package's 457 cached OAI modules and the 1,405 source files reachable from `H:11–17`. A dependency-ordered Make build invoked the pinned Lean binary with `-j2 -DautoImplicit=false` and the two RADCOM options from `bsd-further/lakefile.lean:12–18`. Its output directory was separate from both source repositories. The Mathlib and support package search paths came from the pinned PR cache. No Lake build ran in the protected tree. No Python audit was run, so 3× R4 is inapplicable.

For either file, once the pinned OAI objects are available, the checks can be repeated from `math0_pr291` with `LEAN_PATH` pointing to those objects and the pinned dependencies. Use Lean 4.34.1. The following writes only to a new temporary directory.

```bash
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
lean -j2 -DautoImplicit=false -o "$out/ModularityObstruction.olean" ModularityObstruction.lean
lean -j2 -DautoImplicit=false -o "$out/HasseWeilFEDraft.olean" HasseWeilFEDraft.lean
leanchecker -v ModularityObstruction
leanchecker -v HasseWeilFEDraft
```

`leanchecker` replays the target module's declarations in the environment of its imports (`LeanChecker.lean:13–34,55–68` in the toolchain). This check reuses dependencies, including Mathlib. It is distinct from a fresh kernel replay of every dependency.

### Local results

Both files elaborated cleanly with `-DautoImplicit=false`. A second process imported B, checked an `example` with the exact requested signature by `functionalEquation E` and checked the eight B axiom sets by `Lean.collectAxioms`. The formal-conjectures reproduction imports zero OAI modules. The closed FE draft imports **1,378** OAI modules, all present among the **1,405** in the independently elaborated PR wrapper. These are actual `Environment.header.moduleNames` counts filtered by the `OAI` prefix. The set difference B minus H was empty. H minus B contained 27 modules, including `Energy.Analytic`. The FE draft uses its sign argument directly.

The following output comes from the final closed files and the PR wrapper. The three named `leanchecker` replays exited successfully.

```text
'ModularityConjecture.refute' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularityConjecture.ap_of_smooth_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularityConjecture.smallPrimes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularityConjecture.goodExamples' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularityConjecture.ratRed_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.RankCircuits.LT.modularity' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.RankCircuits.XL.Classic.Cadence.fe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Math0.HasseWeilFE.certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Math0.HasseWeilFE.functionalEquation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Math0.HasseWeilFE.Realized.right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Math0.HasseWeilFE.Realized.support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Math0.HasseWeilFE.raw_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Math0.HasseWeilFE.widthOneLaws' depends on axioms: [propext, Classical.choice, Quot.sound]
'Math0.HasseWeilRat.exists_hasAnalyticContinuation_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
replaying ModularityObstruction
replaying OAI.NumberTheory.RankCircuits.LT.Coda
replaying HasseWeilFEDraft
```

SHA-256 for the tested sources

```text
65fc2d13d682c5353068e9a13083f4e98c02b84c5a50a8f1aea81f5b2374ce59  ModularityObstruction.lean
85b264643b3cdca19a0659f87d26f59bcb26bc2002f14395ce8d2e71e7c77784  HasseWeilFEDraft.lean
e700d4f0899a4c82e8983ec2424653c43ea03f224a8063bb72aaf2fa52bd0d39  scout_fc/ModularityConjecture.lean
```
