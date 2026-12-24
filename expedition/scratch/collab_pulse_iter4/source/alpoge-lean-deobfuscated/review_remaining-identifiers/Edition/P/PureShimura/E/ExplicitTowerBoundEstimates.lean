/- Reading edition
Gives explicit iterated exponential bounds and builds integer polynomial relations with
bounded coefficients that cut out all algebraic dependencies among boundedly algebraic
elements of a characteristic zero field.
-/

import P.SpecialPoints.B.BoundedIntegralityOfAlgebraicCombinations
import P.AdditionalResults.A.AlgebraicCutAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.LocalExpansionGalois.BoundedDatumAssembly
open MvPolynomial Siegel2.FrobeniusProjectiveFiltration.Height3 PureShimura2.H.SpecializationSeparation
open Siegel2.FrobeniusProjectiveFiltration hiding encodedChartWitness
open GrowthBounds (E)
open PureShimuraBounds2.EffectiveResidueSeparation (Condition tower_bound_of_le poly_bound_sum_monomials rename_bound)

theorem exists_E_bounds_le_E_nine {B N M n : ℕ} (hB : GrowthBounds.ScaleAtLeast65536 B) (h1 : N ≤ B) (h2 : M ≤ B) (h3 : n ≤ B) : ∃ W slotLabels hPowerLower2, GrowthBounds.ScaleAtLeast65536 W ∧ B + 9 ≤ W ∧
    E 1 B + N * M + 1 ≤ W ∧ n ^ n ≤ W ∧ W ≤ slotLabels ∧ E 1 W = slotLabels ∧ slotLabels ≤ E 9 B ∧ E 5 (E 1 B) = hPowerLower2 ∧ hPowerLower2 ≤ E 9 B := by
  have l := GrowthBounds.le_E 1 B
  have a1 := h1.trans l
  have a2 := h2.trans l
  have a3 := h3.trans l
  refine ⟨E 1 (E 1 B), _, _, (hB.E 1).E 1, tower_bound_of_le (hB.E 1), tower_bound_of_le (hB.E 1), tower_bound_of_le (hB.E 1), GrowthBounds.le_E 1 _, rfl, ?_, rfl, ?_⟩
  · rw [GrowthBounds.E_comp, GrowthBounds.E_comp]; exact GrowthBounds.E_mono_index (by decide) B
  · rw [GrowthBounds.E_comp]; exact GrowthBounds.E_mono_index (by decide) B
theorem rel {σ L : Type} [Field L] {T : σ → L} {a : L} {N B : ℕ} (hB : GrowthBounds.ScaleAtLeast65536 B) (hPos13 : 0 < N) (hN : N ≤ B) (h : Condition T (N * a) B) :
    ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ productCoeff P (E 1 B) ∧ aeval (fun o : Option σ => o.elim a T) P = 0 := by
  obtain ⟨p, u, z⟩ := h
  have ev : ∀ {F : Type} [Field F] (v : F) (w : σ → F), intPolyEval (fun o : Option σ => o.elim v w)
      (p.eval₂ (rename some : _ →ₐ[ℤ] _).toRingHom (C (N : ℤ) * X none)) = p.eval₂ (intPolyEval w) (N * v) := fun v w => by
    rw [Polynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun f => aeval_rename _ _ f
    · simp [intPolyEval]
  refine ⟨_, fun e => (u.1.map (intPolyEval fun _ : σ => (0 : ℂ))).ne_zero (Polynomial.zero_of_eval_zero _ fun x => ?_), ?_, (ev a T).trans z⟩
  · rw [Polynomial.eval_map, ← mul_div_cancel₀ x (Nat.cast_ne_zero.2 hPos13.ne' : (N : ℂ) ≠ 0), ← ev, e, map_zero]
  · rw [Polynomial.eval₂_eq_sum_range]
    refine permutation_expansion_mono (poly_bound_sum_monomials (X := B) (Y := B + B * (B + 1)) (fun i m => permutation_expansion_mono (boundedPoly_mul (rename_bound some (u.2.2 i))
      (coeffBound_pow (boundedPoly_mul (natConst_polyBounded (hN.trans Nat.lt_two_pow_self.le)) (poly_bound_X none)) i)) ?_) ?_) (tower_bound_of_le hB)
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.lt_succ_iff.1 (Finset.mem_range.1 m)).trans u.2.1)) _
    · rw [Finset.card_range]
      exact u.2.1.trans_lt Nat.lt_two_pow_self
theorem cut2 {K σ : Type} [Field K] [CharZero K] {N B : ℕ} (hB : GrowthBounds.ScaleAtLeast65536 B) (j : K →+* ℂ) (Ψ : Finset K) {t : σ → K}
    (ht : AlgebraicIndependent ℚ t) (m : ∀ r, t r ∈ Ψ) (c : Ψ.card ≤ B) (hPos13 : 0 < N) (hN : N ≤ B) (h : ∀ ψ ∈ Ψ, Condition t (N * ψ) B) :
    ∃ 𝓔 : Finset (MvPolynomial Ψ ℤ), (∀ f ∈ 𝓔, productCoeff f (E 5 (E 1 B)) ∧ aeval Subtype.val f = 0) ∧
      ∀ (F : Type) [Field F] [CharZero F] (_ : F →+* ℂ) (x : Ψ → F), (∀ f ∈ 𝓔, aeval x f = 0) →
        ∀ f : MvPolynomial Ψ ℤ, aeval Subtype.val f = 0 → aeval x f = 0 := by
  obtain ⟨𝓔, a, b⟩ := GrowthBounds.Q.algebraic_cut_proof Ψ σ (fun ψ => j ψ) (fun r => ⟨t r, m r⟩) (E 1 B) (hB.E 1)
    ((Fintype.card_coe Ψ).trans_le (c.trans (GrowthBounds.le_E 1 B))) (ht.map' (f := j.toRatAlgHom) j.injective) fun ψ => by
      obtain ⟨P, p, q, r⟩ := rel hB hPos13 hN (h ψ ψ.2)
      refine ⟨P, p, q, Eq.trans ?_ ((map_aeval8 j _ P).symm.trans (by rw [r, map_zero]))⟩
      exact congrArg (aeval · P) (funext fun o => by cases o <;> rfl)
  refine ⟨𝓔, fun f m => ⟨(a f m).1, (map_eq_zero j).1 ((map_aeval8 j _ f).trans (a f m).2)⟩, fun F _ _ J x u f v =>
    (map_eq_zero J).1 ((map_aeval8 J _ f).trans (b _ (fun g m => ?_) f ?_))⟩
  · rw [← map_aeval8, u g m, map_zero]
  · rw [← map_aeval8 j Subtype.val, v, map_zero]

end PureShimura2.H.LocalExpansionGalois.BoundedDatumAssembly
