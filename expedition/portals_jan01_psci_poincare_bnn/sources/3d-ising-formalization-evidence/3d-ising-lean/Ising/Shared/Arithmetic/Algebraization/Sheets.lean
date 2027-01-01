import Ising.Shared.Arithmetic.Algebraization.Definitions
import Ising.Shared.Arithmetic.Algebraization.SheetsAlg
import Ising.Shared.Arithmetic.Algebraization.SheetsRoots
import Ising.Shared.Arithmetic.Algebraization.SheetsBound

/-!
# Proposition 9.3, Stage S: the minimal relation and the sheets (Steps 0-1 of Route P)

Locked statements, with the proof plan of Route P (repairs of the referee included).

**Step 0 (algebra).** `artMerMer` is a field (`artAlg_mer_isField`). A germ `F` that is not
transcendental over `Mer(ℂ)` has a monic relation of minimal degree `n ≥ 1` with coefficients
meromorphic on `ℂ` (`artAlg_exists_minRel`; take the top nonzero coefficient of a relation,
divide by it, then `Nat.find`). The ambient ring `Germ (𝓝[≠] 0) ℂ` is not a domain, so
`minpoly` (which needs `IsDomain`) is NOT used: minimality is part of `artAlgMinRel`. The
polynomial is irreducible over `artMerMer` (`artAlg_germPoly_irreducible`): germs
`Σ cᵢ Fⁱ` with `cᵢ` meromorphic at `0` and `F` analytic at `0` vanish identically or nowhere
on a punctured neighbourhood of `0` (as in `artMer_noZeroDivisors`). With `IsField.toField`,
`CharZero` and `Irreducible.separable` it is separable; choosing meromorphic representatives of
a Bezout pair and using the identity theorem on `ℂ` gives `artAlg_bezout`. The bad set is then
discrete (`artAlg_bad_discrete`, proved here from `artAlg_bezout`).

**Step 1 (sheets).** At a good point the roots are simple; the implicit function theorem over
`ℂ` (`ContDiffAt.implicitFunction` with smoothness `1`, then `ContDiffAt.eventually` to get
differentiability on a neighbourhood, then analyticity) gives `n` holomorphic root functions
(`artAlg_local_roots`); continuity separates them (`artAlg_root_eventuallyEq`). Cauchy's root
bound (`artAlg_root_bound`) and a pole-clearing lemma for all coefficients at once, centred at
any point and also clearing `(z - σ)^b` at the centre (`artAlg_pole_clearing`), give the bounds
on the roots used in Stages C and J.

The proofs are in `ArtAlgSheetsAlg.lean` (Step 0), `ArtAlgSheetsRoots.lean` (local roots by
the implicit function theorem, uniqueness) and `ArtAlgSheetsBound.lean` (Cauchy's bound, pole
clearing).
-/

noncomputable section

open Filter Topology
open scoped Polynomial PowerSeries

namespace Ising3D

/-! ## Step 0: the monic minimal relation -/

/-- `Mer(ℂ)` is a field: a meromorphic germ at `0` that is not zero is nonzero on a punctured
neighbourhood of `0`, and the reciprocal of a function meromorphic on `ℂ` is meromorphic on
`ℂ`. -/
theorem artAlg_mer_isField : IsField artMerMer :=
  artAlgS_mer_isField

/-- **Step 0 (a monic minimal relation).** If the sum of `h` is not transcendental over
`Mer(ℂ)`, it satisfies a monic relation over the meromorphic germs at `0` of minimal degree
`n ≥ 1`. -/
theorem artAlg_exists_minRel (h : ℂ⟦X⟧) (hnt : ¬ artMerTranscendental h) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ a : Fin n → ℂ → ℂ, artAlgMinRel (artMerSum h) n a :=
  artAlgS_exists_minRel h hnt

/-- **Step 0 (irreducibility).** The polynomial of a monic minimal relation of a germ `F`
analytic at `0` is irreducible over the ring `artMerMer` of meromorphic germs: a factorisation
`P = P₁ P₂` gives `P₁(F) P₂(F) = 0`, the germs `Pᵢ(F)` cannot both be nonzero, and a vanishing
factor would be a relation of smaller degree. -/
theorem artAlg_germPoly_irreducible {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) {n : ℕ}
    {a : Fin n → ℂ → ℂ} (hrel : artAlgMinRel F n a) :
    Irreducible (artAlgGermPoly a hrel.1) :=
  artAlgS_germPoly_irreducible hF hrel

/-- **Step 0 (separability, Bezout form).** For a monic minimal relation of a germ `F` analytic
at `0` there are `A_k, B_k` (`k < n`) meromorphic on `ℂ` with `A_z P_z + B_z P_z' = 1` at every
`z` where all `a_j, A_k, B_k` are analytic. (`P` is irreducible over the field `Mer(ℂ)` of
characteristic zero, hence separable, so `P, P'` are coprime; the identity of germs at `0`
holds at every point of analyticity by the identity theorem on `ℂ`.) -/
theorem artAlg_bezout {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) {n : ℕ} {a : Fin n → ℂ → ℂ}
    (hrel : artAlgMinRel F n a) :
    ∃ A B : Fin n → ℂ → ℂ, (∀ k, MeromorphicOn (A k) Set.univ) ∧
      (∀ k, MeromorphicOn (B k) Set.univ) ∧
      ∀ z, (∀ j, AnalyticAt ℂ (a j) z) → (∀ k, AnalyticAt ℂ (A k) z) →
        (∀ k, AnalyticAt ℂ (B k) z) →
        artAlgCoeffPoly A z * artAlgPoly a z +
          artAlgCoeffPoly B z * Polynomial.derivative (artAlgPoly a z) = 1 :=
  artAlgS_bezout hF hrel

/-- **Step 0 (the bad set is discrete).** For a monic minimal relation of a germ analytic at `0`,
the bad set has no accumulation point in `ℂ`: near any point all `a_j, A_k, B_k` are analytic
(off the point itself), and there the Bezout identity makes `P_z` separable. -/
theorem artAlg_bad_discrete {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) {n : ℕ} {a : Fin n → ℂ → ℂ}
    (hrel : artAlgMinRel F n a) : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ artAlgBad a := by
  obtain ⟨A, B, hA, hB, hAB⟩ := artAlg_bezout hF hrel
  intro z
  have h₁ : ∀ᶠ w in 𝓝[≠] z, ∀ j, AnalyticAt ℂ (a j) w :=
    eventually_all.2 fun j ↦ (hrel.1 j z (Set.mem_univ z)).eventually_analyticAt
  have h₂ : ∀ᶠ w in 𝓝[≠] z, ∀ k, AnalyticAt ℂ (A k) w :=
    eventually_all.2 fun k ↦ (hA k z (Set.mem_univ z)).eventually_analyticAt
  have h₃ : ∀ᶠ w in 𝓝[≠] z, ∀ k, AnalyticAt ℂ (B k) w :=
    eventually_all.2 fun k ↦ (hB k z (Set.mem_univ z)).eventually_analyticAt
  filter_upwards [h₁, h₂, h₃] with w hw₁ hw₂ hw₃ hbad
  exact hbad ⟨hw₁, Polynomial.nodup_roots ⟨_, _, hAB w hw₁ hw₂ hw₃⟩⟩

/-! ## Step 1: local holomorphic roots -/

/-- **Step 1 (local holomorphic roots).** Off the bad set the roots of `P_z` are given near `z₀`
by `n` functions holomorphic on a disc around `z₀` (implicit function theorem at the simple
roots of `P_{z₀}`), and the points of that disc are good. -/
theorem artAlg_local_roots {n : ℕ} (a : Fin n → ℂ → ℂ) {z₀ : ℂ} (hz₀ : z₀ ∉ artAlgBad a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ y : Fin n → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (y i) (Metric.ball z₀ δ)) ∧
      ∀ z ∈ Metric.ball z₀ δ, z ∉ artAlgBad a ∧
        (artAlgPoly a z).roots = Multiset.map (fun i ↦ y i z) Finset.univ.val :=
  artAlgS_local_roots a hz₀

/-- **Step 1 (uniqueness of root functions).** Two root functions of `P`, continuous at a good
point `z₀` and equal there, agree near `z₀` (the roots of `P_{z₀}` are simple). -/
theorem artAlg_root_eventuallyEq {n : ℕ} (a : Fin n → ℂ → ℂ) {z₀ : ℂ} (hz₀ : z₀ ∉ artAlgBad a)
    {y y' : ℂ → ℂ} (hy : ContinuousAt y z₀) (hy' : ContinuousAt y' z₀)
    (hry : ∀ᶠ z in 𝓝 z₀, (artAlgPoly a z).IsRoot (y z))
    (hry' : ∀ᶠ z in 𝓝 z₀, (artAlgPoly a z).IsRoot (y' z)) (h₀ : y z₀ = y' z₀) :
    y =ᶠ[𝓝 z₀] y' :=
  artAlgS_root_eventuallyEq a hz₀ hy hy' hry hry' h₀

/-! ## Bounds on the roots -/

/-- **Root bound.** If `w` is a root of `P_z` and `q ∈ ℂ`, then
`‖q w‖ ≤ 1 + Σ_j ‖q^(n - j) a_j(z)‖`: `q w` is a root of the monic polynomial with coefficients
`q^(n - j) a_j(z)` (for `q ≠ 0`), and every root `u` of a monic `Yⁿ + Σ c_j Yʲ` has
`‖u‖ ≤ max 1 (Σ ‖c_j‖)` (Cauchy's bound). -/
theorem artAlg_root_bound {n : ℕ} (a : Fin n → ℂ → ℂ) (z q w : ℂ)
    (hw : (artAlgPoly a z).IsRoot w) :
    ‖q * w‖ ≤ 1 + ∑ j : Fin n, ‖q ^ (n - (j : ℕ)) * a j z‖ :=
  artAlgS_root_bound a z q w hw

/-- **Clearing the poles of all coefficients at once.** For `a_j` meromorphic on `ℂ`, a centre
`σ` and a radius `R` there are `b ∈ ℕ` and a polynomial `Q` with `Q(σ) = 1` such that
`‖(z - σ)^b Q(z) y‖ ≤ B` for every good `z` with `‖z - σ‖ ≤ R` and every root `y` of `P_z`.
(`(z - σ)^b Q(z)` clears the finitely many poles of all `a_j` in the closed disc, including the
centre; then `artAlg_root_bound` with `q = (z - σ)^b Q(z)` and `n - j ≥ 1`.) -/
theorem artAlg_pole_clearing {n : ℕ} (a : Fin n → ℂ → ℂ)
    (ha : ∀ j, MeromorphicOn (a j) Set.univ) (σ : ℂ) (R : ℝ) :
    ∃ (b : ℕ) (Q : ℂ[X]), Q.eval σ = 1 ∧ ∃ B : ℝ, ∀ z ∈ Metric.closedBall σ R,
      z ∉ artAlgBad a → ∀ y, (artAlgPoly a z).IsRoot y →
        ‖(z - σ) ^ b * Q.eval z * y‖ ≤ B :=
  artAlgS_pole_clearing a ha σ R

end Ising3D
