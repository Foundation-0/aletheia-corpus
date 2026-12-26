/- Reading edition
Relates congruence of integer matrices modulo N to integral differences, defines Galois
conjugacy up to the modular group, and bounds orders and field degrees for points fixed by
field automorphisms.
-/

import P.PureShimura.I.IntegralRationalMatrices
import P.Siegel.G.GaloisLiftsOfSiegelThetaValues
import P.Siegel.R.ReductionAndMetricComparisonStatements
import P.Siegel.A.ArithmeticActionLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex Siegel2 Siegel2.GaloisActionOnDomainPoints IntermediateField
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 ValuationMatrixBounds frobeniusData_and2 isPrimitiveRoot_level)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem submoduleComap2 (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x => ?_⟩
    have := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [Polynomial.eval_add, pow_succ, mul_add]
    omega
  | monomial k a =>
    refine ⟨a + k, fun x => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) k)

theorem matrix_congr_iff_exists_smul {N : ℕ} {A B : MatrixFamily g ℤ} : CongruentMod N A B ↔ ∃ K, A = B + N • K := by
  refine ⟨fun h => ?_, fun ⟨K, h⟩ i j => ⟨K i j, by rw [h, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩⟩
  choose K hK using h
  refine ⟨Matrix.of K, eq_add_of_sub_eq' ?_⟩
  ext i j; rw [hK, Matrix.smul_apply, nsmul_eq_mul, of_apply]
theorem exists_integral_of_congr {N : ℕ} {A B : MatrixFamily g ℤ} (h : CongruentMod N A B) : ∃ K, Wi2 K ∧ intToRat A = intToRat B + (N : ℚ) • K := by
  obtain ⟨K, rfl⟩ := matrix_congr_iff_exists_smul.1 h
  exact ⟨height_mul2 K, is_integral_cast_int K, by rw [← cast_int_nsmul]; exact cast_int_add _ _⟩
def IsGaloisConjugateUpToGroup (σ : ℂ ≃+* ℂ) (τ : CoordinateFamily g) : Prop := ∃ (τ' : CoordinateFamily g) (u : _) (γ : SubFamily g), GaloisCompatibleData σ τ τ' u ∧ act2 γ.1 τ' = τ

theorem first_joint_of_inputs (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (a1 : NormalizedThetaGaloisExistence) {σ : ℂ ≃+* ℂ} {τ : CoordinateFamily g} {u : ℕ → MatrixFamily g ℤ} (h : GaloisCompatibleData σ τ τ u) {α : MatrixFamily g ℚ}
    (hα : α ∈ symplecticGroup (Fin g) ℚ) {N₀ : ℕ} (h0 : 0 < N₀) (hs : ∀ N, 0 < N → N₀ ∣ N → Wi2 (α * intToRat (u N) * α⁻¹)) :
    IsGaloisConjugateUpToGroup σ (rationalSymplecticAction α τ) := by
  obtain ⟨M, hM, a1⟩ := a1 g
  obtain ⟨τ', v, hTau, -⟩ := a1 M hM dvd_rfl σ _ (periodComplexStructure_action routing_lower_bound hα h.src).1
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, hc⟩, rfl⟩ := galois_symplectic_action_transport l1 routing_lower_bound g σ τ τ τ' u v α hα h hTau
  obtain ⟨w, -, hw⟩ := (compatibleLift_iff_transport.1 hTau).2.2.inv2 (theta_datum l1 hTau.tgt)
  obtain ⟨δ, hδ, e⟩ : ∃ δ ∈ symplecticGroup (Fin g) ℚ, δ * β = α :=
    ⟨_, (⟨α, hα⟩ * (⟨β, hβ⟩ : symplecticGroup (Fin g) ℚ)⁻¹).2,
      congrArg Subtype.val (inv_mul_cancel_right (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ) ⟨β, hβ⟩)⟩
  have z : Wi2 δ := by
    obtain ⟨a, a0, hADen⟩ := exists_nat_smul_is_integral δ
    obtain ⟨b, hBProd, hBDen⟩ := exists_nat_smul_is_integral α⁻¹
    have hDenPos : 0 < D * (N₀ * (a * b)) := by positivity
    have s := hs _ hDenPos ((Dvd.intro _ rfl).mul_left D)
    obtain ⟨K, hKMem2, e1⟩ := exists_integral_of_congr (hc _ hDenPos)
    obtain ⟨K', hKMem, e2⟩ := exists_integral_of_congr (congr_iff_limMatrix_eq.2 (((rho2 _).map_mul _ _).trans ((hw _ hDenPos).2.trans (rho2 _).map_one.symm)))
    rw [rat_matrix_mul, show intToRat (1 : MatrixFamily g ℤ) = 1 from cast_int_one] at e2
    rw [rat_matrix_mul, rat_matrix_mul, hA, hB, Nat.cast_mul, mul_smul, mul_smul_comm, smul_mul_assoc, ← smul_add] at e1
    replace e1 := smul_right_injective _ (by exact_mod_cast hD.ne' : (D : ℚ) ≠ 0) e1
    have hInt : Wi2 (intToRat (w (D * (N₀ * (a * b))))) := is_integral_cast_int _
    generalize intToRat (v _) = x, intToRat (u _) = y, intToRat (w _) = x' at *
    have hDeltaX : δ * x = α * y * α⁻¹ + (N₀ : ℚ) • (((a : ℚ) • δ) * K * ((b : ℚ) • α⁻¹)) := by
      rw [← mul_nonsing_inv_cancel_right α x (SymplecticGroup.symplectic_det hα), e1, ← mul_assoc, mul_add, add_mul,
        ← mul_assoc, e]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]
    have hDeltaEq : δ = δ * x * x' - ((D * (N₀ * b) : ℕ) : ℚ) • (((a : ℚ) • δ) * K') := by
      rw [mul_assoc, e2, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_mul,
        show D * (N₀ * b) * a = D * (N₀ * (a * b)) by ring, add_sub_cancel_right]
    rw [hDeltaEq, hDeltaX]
    exact ((s.add (((hADen.mul hKMem2).mul hBDen).smul _)).mul hInt).sub2 ((hADen.mul hKMem).smul _)
  obtain ⟨γ, rfl⟩ := z.ex
  refine ⟨_, v, ⟨γ, SymplecticGroup.mem_iff'.2 (cast_injective6 ?_)⟩, hTau, ?_⟩
  · rw [cast_int_mul, cast_int_mul, cast_int_symplectic_form]; exact SymplecticGroup.mem_iff'.1 hδ
  · rw [(routing_lower_bound g).1, ← e]; exact ((((routing_lower_bound g).2.2.2 β hβ).2 τ h.src).2.2 _ hδ).symm

theorem support_degree_bot_of_supported {M : ℕ} {k : ComplexSubfield} {τ : CoordinateFamily g} (h : Support2 M k τ) : BoundedAlgebraicDegree ⊥ M (Module.finrank ℚ k) τ := by
  have := h.2.1
  let L : IntermediateField (⊥ : Subfield ℂ) ℂ := k.toSubfield.toIntermediateField fun q => bot_le (a := k.toSubfield) q.2
  have e : Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  exact ⟨L, Module.finite_of_finrank_pos (e ▸ Module.finrank_pos), e.ge, h.2.2.2⟩

theorem indexWeight (base : Siegel2.ThetaBaseExistence) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (g : ℕ) : EventuallyOnPositiveMultiples fun M => ∃ C : ℕ, ∀ (k : ComplexSubfield) (τ : CoordinateFamily g), FiniteDimensional ℚ k →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → IsGaloisConjugateUpToGroup σ τ) → ∃ k₁, Support2 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k := by
  obtain ⟨M₀, h0, H⟩ := base g 1 one_pos
  refine ⟨M₀, h0, fun M hM d => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM d
  obtain ⟨C, zilber_pink_of_orthogonal_to_both⟩ := zilber_pink_of_orthogonal_to_both g M 1 𝒯 b hM
  have hIntegral : IsIntegral ℚ _ := ((isPrimitiveRoot_level hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional hIntegral
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fun k τ f h => ?_⟩
  obtain ⟨k₁, a, b⟩ := zilber_pink_of_orthogonal_to_both τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := h σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  refine ⟨k₁, a, b.trans ?_⟩
  rw [Finset.card_singleton, mul_one, mul_right_comm]
  exact Nat.mul_le_mul_right _ (finrank_sup_le _ _)

theorem den (locUnif : LocalUniformization) (energyBounds : SubvarietyBasicProperties) (minLie : MinimalLieDomainProperties) (hBlock5 : BlockLieProducts) (defectIdeal : LatticeIndexBound) (base : Siegel2.ThetaBaseExistence) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (hBaseAux9 : Siegel2.torsionLevelFromThreeBounds) (g : ℕ) :
    ∃ c : ℕ, ∀ (k : ComplexSubfield) (τ : CoordinateFamily g) (𝔩 : Lie g), FiniteDimensional ℚ k → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → IsGaloisConjugateUpToGroup σ τ) →
      IsMinimalLie 𝔩 τ → 𝔩 ≤ Siegel2.partner τ → ∃ N ≤ (Module.finrank ℚ k + 2) ^ c, PrimePowerOrbitLocalSpec (𝔩 : Set (MatrixFamily g ℚ)) N := by
  obtain ⟨M, hM, H⟩ := frobeniusData_and2 (indexWeight base zilber_pink_of_orthogonal_to_both g) (hBaseAux9 g)
  obtain ⟨⟨C, dg⟩, a, b, hBSpec⟩ := H M hM dvd_rfl
  obtain ⟨e, defectIdeal⟩ := defectIdeal g
  obtain ⟨c, hc⟩ := submoduleComap2 (((Polynomial.C a * (Polynomial.C C * Polynomial.X) ^ b + 2) ^ e + 2) ^ e)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hc
  refine ⟨c, fun k τ 𝔩 f s t m => ?_⟩
  obtain ⟨k₁, i, d⟩ := dg k τ f s
  obtain ⟨𝔥, N, h1, h2, h3, h4⟩ := hBSpec _ τ i.1 (support_degree_bot_of_supported i)
  obtain ⟨m1, hMOne⟩ := (locUnif g).2.2.2.2 τ i.1
  have n1 := ((hBlock5 g τ).2.1 _ h1).1
  have hNOne := ((hBlock5 g τ).2.1 _ m1).1
  have mono : ∀ {x y : Lie g}, x ≤ y → lieLocus x τ ⊆ lieLocus y τ := fun l _ p =>
    ⟨p.1, Submodule.span_mono (Set.image_mono l) p.2⟩
  have w : lieLocus (Siegel2.partner τ) τ = lieLocus 𝔥 τ := ((((energyBounds g _ τ hNOne).2.2.2.1 _ n1).2 (mono (hMOne _ h1.2.2))).2 h2.le)
  obtain ⟨ambientLie, hOneLeI, hThreeLeTwoPow, hOneLeCo, hKCoLe⟩ := (minLie g 𝔥 τ).1 n1
  obtain ⟨-, p1, p2⟩ := (minLie g ambientLie τ).2 hThreeLeTwoPow
  obtain ⟨-, hTSpec, hScalarsFormula⟩ := (minLie g 𝔩 τ).2 t
  obtain ⟨N₁, r1, r2⟩ := defectIdeal 𝔥 ambientLie τ N n1 hThreeLeTwoPow.1 hOneLeI hKCoLe p1 h3
  obtain ⟨N₂, hImageEq, hImageSpec⟩ := defectIdeal ambientLie 𝔩 τ N₁ hThreeLeTwoPow.1 t.1 (hScalarsFormula _ τ hThreeLeTwoPow.1 (by rw [hOneLeCo, ← w]; exact mono m))
    ((p2 _ τ hNOne (by rw [hOneLeCo, w])).trans (hMOne _ (((locUnif g).2.2.1 𝔩 _).2 t.1.2.2))) hTSpec r2
  refine ⟨N₂, hImageEq.trans (le_trans ?_ (hc _)), hImageSpec⟩
  gcongr
  refine r1.trans ?_
  gcongr
  refine h4.trans ?_
  gcongr

end PureShimura2.HasPermutationExpansion
