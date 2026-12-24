/- Reading edition
Extends specialization points along field embeddings, proves compatibility with polynomial
evaluation, and translates identities for derivations into identities of Kähler
differentials.
-/

module
public import P.Arithmetic.R.RegularDifferentialSpecialization

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial ArithmeticCore.V ArithmeticResults.Curves2

namespace CurveSpecializationFromCover

variable {k F K' : Type} [Field k] [Field F] [Field K'] [Algebra F K']

def extendPoint2 (z : RationalPoint2 k F) : RationalPoint2 k K' := ⟨z.A, (algebraMap F K').comp z.φ⟩

theorem val_extend_point (z : RationalPoint2 k F) (c : k) :
    (extendPoint2 (K' := K') z).val c = algebraMap F K' (z.val c) := by
  unfold extendPoint2 RationalPoint2.val
  split_ifs <;> simp_all

theorem val_one2 {K L : Type} [Field K] [Field L] (z : RationalPoint2 K L) : z.val 1 = 1 := by
  simp only [RationalPoint2.val, z.A.one_mem, ↓reduceDIte]
  exact z.φ.map_one

theorem mem_and_val_mul {K L : Type} [Field K] [Field L] (z : RationalPoint2 K L) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  simp only [RationalPoint2.val, z.A.mul_mem ha hb, ha, hb, ↓reduceDIte, ← map_mul]
  rfl

theorem specialize_polynomial_extend_point (z : RationalPoint2 k F) (B : k[X]) :
    specializePolynomial (extendPoint2 (K' := K') z) B = (specializePolynomial z B).map (algebraMap F K') := by
  simp [specializePolynomial, Polynomial.map_sum, val_extend_point]

theorem eval_eval_spec_extend_point (z : RationalPoint2 k F) (G : k[X][X]) (t' y' : K') :
    (spec (extendPoint2 (K' := K') z) G).evalEval t' y' =
      (spec z G).eval₂ (aeval t' : F[X] →ₐ[F] K').toRingHom y' := by
  simp [spec, evalEval_finsetSum, eval₂_finsetSum, specialize_polynomial_extend_point, evalEval, eval_map_algebraMap]

theorem specializePolynomial_ne_zero_of_monic (z : RationalPoint2 k F) {B : k[X]} (hB : B.Monic) : specializePolynomial z B ≠ 0 := by
  intro h
  have hc := congrArg (fun p => p.coeff B.natDegree) h
  have hmem : B.natDegree ∈ B.support := by
    rw [mem_support_iff, hB.coeff_natDegree]
    exact one_ne_zero
  simp [specializePolynomial, coeff_monomial, hmem, hB.coeff_natDegree, val_one2] at hc

theorem kaehler_D_eq_smul_of_derivations (t' x c : K')
    (h : ∀ D' : Derivation ℤ K' K', (∀ a : F, D' (algebraMap F K' a) = 0) → D' x = c * D' t') :
    KaehlerDifferential.D F K' x = c • KaehlerDifferential.D F K' t' := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff K' _).mp fun φ => ?_
  have hD := h ((φ.compDer (KaehlerDifferential.D F K')).restrictScalars ℤ) fun a => by simp
  simpa [sub_eq_zero] using hD

end CurveSpecializationFromCover

open CurveSpecializationFromCover in
theorem derive_curve_specialization : CurveSpecializationFromCover := by
  intro hcover hSplit k K _ _ _ _ G t y 𝓑 hK hG hBasis hHomog Γ''
  subst hBasis
  classical
  obtain ⟨Ξ, hXiProp, S, N, hNProp, hcov⟩ := hcover k K 𝓑.D 𝓑.t hK 𝓑.hTrans4 𝓑.Index2 𝓑.s hHomog
  let coeffSet2 : Finset K := Γ'' ∪ hXiProp ∪ Ξ ∪ Ξ.image 𝓑.D ∪ (Finset.univ ×ˢ Ξ).image fun p => 𝓑.s p.1 / 𝓑.D p.2
  obtain ⟨Γ₀, B, hB, -, hst⟩ := hSplit k K G 𝓑.t y 𝓑.D hG coeffSet2
  refine ⟨Γ₀ ∪ S, fun F _ _ z hz K' _ _ t' y' hSpec => ?_⟩
  have hz₀ : HasFiniteFieldModel (extendPoint2 (K' := K') z) Γ₀ := ⟨fun g hg => hz.1 g (Finset.mem_union_left _ hg), hz.2⟩
  have hSpecEval : (spec (extendPoint2 (K' := K') z) G).evalEval t' y' = 0 := by
    rw [eval_eval_spec_extend_point]
    exact hSpec.root
  have hB' : (specializePolynomial (extendPoint2 (K' := K') z) B).eval t' ≠ 0 := by
    rw [specialize_polynomial_extend_point, eval_map_algebraMap]
    exact fun h => hSpec.transcendental ⟨_, specializePolynomial_ne_zero_of_monic z hB, h⟩
  obtain ⟨w, hw, hwMem, hwt, hwy, hchain⟩ := hst K' (extendPoint2 z) hz₀ t' y' hSpecEval hB'
  have hmem : ∀ g ∈ coeffSet2, g ∈ w.A := hw.1
  have hd : ∀ g ∈ coeffSet2, KaehlerDifferential.D F K' (w.val g) = w.val (𝓑.D g) • KaehlerDifferential.D F K' t' :=
    fun g hg => kaehler_D_eq_smul_of_derivations t' _ _ fun D' hD' =>
      hchain D' 𝓑.hTrans4 (fun c => by rw [val_extend_point]; exact hD' _) g hg
  refine ⟨w, ⟨fun g hg => hmem g (by simp [coeffSet2, hg]), hw.2⟩, fun c hc => ?_, hwt, hwy, fun a => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hwMem c hc
    exact ⟨h₁, h₂.trans (val_extend_point z c)⟩
  · refine Submodule.mem_iInf _ |>.mpr fun O => Submodule.mem_iInf _ |>.mpr fun hO => ?_
    have hS : ∀ c ∈ S, w.val (algebraMap k K c) ∈ O := fun c hc => by
      rw [(hwMem c (hz.1 c (Finset.mem_union_right _ hc))).2, val_extend_point]
      exact hO _
    obtain ⟨u, hu, huMem, huProp, -⟩ := (hcov K' w fun g hg => hmem g (by simp [coeffSet2, hg])).2 O hS
    refine Submodule.subset_span ⟨w.val (𝓑.s a / 𝓑.D u), huProp a, w.val u, (O.valuation_le_one_iff _).mp huMem.le, ?_⟩
    have h₁ : 𝓑.s a / 𝓑.D u ∈ w.A := hmem _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(a, u), Finset.mem_product.mpr ⟨Finset.mem_univ a, hu⟩, rfl⟩))
    have h₂ : 𝓑.D u ∈ w.A := hmem _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)))
    have h₃ : w.val (𝓑.s a / 𝓑.D u) * w.val (𝓑.D u) = w.val (𝓑.s a) := by
      rw [← mem_and_val_mul w h₁ h₂, div_mul_cancel₀ _ (hNProp u hu)]
    have h₄ := hd u (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu)))
    rw [h₄, smul_smul, h₃]

end ArithmeticCore.HankelDeterminantsAndCurves
