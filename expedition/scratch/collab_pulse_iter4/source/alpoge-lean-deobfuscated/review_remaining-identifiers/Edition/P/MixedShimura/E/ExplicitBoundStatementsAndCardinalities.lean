/- Reading edition
Defines effective statements for small integer solutions of bounded linear systems,
bounded Lie algebra equations and quasi-parallelogram height inequalities, and bounds
cardinalities of the symplectic and coordinate index types by an explicit tower function.
-/

import P.MixedShimura.T.TowerBoundedIntermediateStatements
import P.AdditionalResults.P.PolynomialGrowthPredicate
import P.MixedShimura.O.OptimalSubvarietyFinitenessStatements
import P.MixedShimura.T.ThetaHeightAndDependencePrinciples
set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2
open GrowthBounds (E ScaleAtLeast65536)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def SmallIntegerSolutionStatement : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ E 5 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def BoundedLiftNormalizerStatement : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (𝔩 : Lie (g + r)) T N, IsReducedMixedPoint c T → TorsionMatrixCompatibility 𝔩 T → SizeAtMost2 𝔩 N →
  ∃ (q : ℕ) (v₀ : IsPowerProductForm g r ℤ) (s₀ : ReducedFourVertexData r ℤ) (liePrime : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    HasBoundedDuplicationModel (jacobiBlockMatrix 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) liePrime 𝔩 ∧ lowerRightBlock2 g r ∈ liePrime.normalizer ∧
    (IsAdmissibleExtension 𝔩 T → lowerRightBlock2 g r ∈ liePrime) ∧ SpannedByBounded (baseBlockLieSubalgebra liePrime).toSubmodule ((N + 2) ^ e) ∧ SpannedByBounded (weight_polynomial_matrix_bound liePrime) ((N + 2) ^ e) ∧
    SpannedByBounded (two_pow_mono liePrime) ((N + 2) ^ e)
def BoundedLieEquationsStatement : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (𝔥 : Lie (g + r)) T N, IsReducedMixedPoint c T → IsAdmissibleExtension 𝔥 T → SizeAtMost2 𝔥 N →
  ∃ (h l : SymplecticIndex (g + r) × SymplecticIndex (g + r) → MatrixFamily (g + r) ℤ), (∀ k i j, |h k i j| ≤ (N + 2) ^ e ∧ |l k i j| ≤ (N + 2) ^ e) ∧
    degreeBlock 𝔥 = Submodule.span ℂ (Set.range fun k => toC (intToRat (h k))) ∧
    ∀ Y, Y ∈ degreeBlock 𝔥 ↔ ∀ k, (toC (intToRat (l k)) * Y).trace = 0
namespace Special2
def QuasiParallelogramBoundStatement : Prop := ∃ e : ℕ, e = 6 ∧ ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), BoxRow j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)
theorem LambdaSystemBound.mono {g r M b b' : ℕ} (h : LambdaSystemBound g r M b) (e : b ≤ b') : LambdaSystemBound g r M b' := fun m n R hR hb =>
  h m n R hR (e.trans hb)
end Special2
end MixedShimura2

namespace ZilberPink3.R
open Siegel2 GrowthBounds
variable {g r M a b R₀ : ℕ} (hB₀ : ScaleAtLeast65536 R₀)
include hB₀
theorem add_le_E_one (ha : a ≤ R₀) (hb : b ≤ R₀) : a + b ≤ E 1 R₀ := le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide))
theorem card_symplectic_index_le (hg : g ≤ R₀) : Fintype.card (SymplecticIndex g) ≤ E 1 R₀ := le_E_succ_of_Le (k := 0) hB₀ (by simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide))
theorem card_symplectic_index_sq_le (hg : g ≤ R₀) : Fintype.card (SymplecticIndex g × SymplecticIndex g) ≤ E 1 R₀ := le_E_one_of_Le hB₀ (Le.card_prod_self_le (Le.pairSub hg))
theorem card_symplectic_index_fourth_le (hg : g ≤ R₀) : Fintype.card ((SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g)) ≤ E 1 R₀ := le_E_one_of_Le hB₀ (Le.card_prod_prod_le (Le.pairSub hg))
theorem card_layered_index_le (hg : g ≤ R₀) (hM : M ≤ R₀) : Fintype.card (LayeredIndex g M) ≤ E 1 R₀ :=
  le_E_succ_of_Le (k := 0) hB₀ (by simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide))
theorem card_paired_coord_index_le (hg : g ≤ R₀) (hr : r ≤ R₀) (hM : M ≤ R₀) : Fintype.card (MixedShimura2.PreservesUpper g r M) ≤ E 1 R₀ := by
  have : Fintype.card (MixedShimura2.PreservesUpper g r M) ≤ (r * r + 1) * M ^ (g + g) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right ((Fintype.card_subtype_le _).trans (by simp)) 1)
  exact this.trans (le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide)))
theorem shift {j B c X Y : ℕ} (hb : b ≤ R₀) (hc : c ≤ R₀) (hY : Y ≤ 2 ^ X ^ c) (h : B ≤ E j (b + Y)) :
    B ≤ E (j + 1) (R₀ + X) := by
  have h1 := hb.trans (Nat.le_add_right R₀ X)
  have h2 := hc.trans (Nat.le_add_right R₀ X)
  have h3 := Nat.le_add_left X R₀
  replace hB₀ := hB₀.mono (Nat.le_add_right R₀ X)
  generalize R₀ + X = R at *
  rw [← E_comp]
  exact h.trans (E_mono j ((Nat.add_le_add_left hY b).trans (le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide)))))
omit hB₀ in
theorem exists_const_mul_pow_le_pow (C k : ℕ) : ∃ c : ℕ, c = C + k ∧ ∀ N : ℕ, C * (N + 2) ^ k ≤ (N + 2) ^ c := ⟨C + k, rfl, fun N => by
  rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le⟩
end ZilberPink3.R
