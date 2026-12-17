/- Reading edition
Establishes point-evaluation compatibility for multivariate polynomials, the derivation
chain rule, and spanning of germ derivations by a maximal linearly independent family to
prove a germ derivation statement.
-/

module
public import P.Vojta.T.TangentFrameRelationTransferStatements
public import P.Vojta.M.MaximalMinorCramerBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial Matrix
open Fintype (card)

namespace GermDerivationEvaluation

section Values
variable {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F)

theorem val_eq_phi_of_mem6 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [ArithmeticCore.V.RationalPoint2.val, h]

theorem val_zero2 : z.val 0 = 0 := by
  rw [val_eq_phi_of_mem6 z (zero_mem z.A)]
  exact map_zero z.φ

theorem mem_and_val_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_phi_of_mem6 z (add_mem hx hy), val_eq_phi_of_mem6 z hx, val_eq_phi_of_mem6 z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem mem_and_val_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_phi_of_mem6 z (mul_mem hx hy), val_eq_phi_of_mem6 z hx, val_eq_phi_of_mem6 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem val_sum_of_mem3 {σ : Type} (s : Finset σ) (g : σ → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [val_zero2]
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, mem_and_val_add z (h i) (sum_mem fun j _ => h j), ih]

theorem aeval_mem_and_val_aeval13 {σ : Type} (Y : σ → K) (hY : ∀ o, Y o ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval Y P ∈ z.A ∧ z.val (aeval Y P) = aeval (z.val ∘ Y) P := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    have hn : (n : K) ∈ z.A := intCast_mem z.A n
    refine ⟨by simp [hn], ?_⟩
    have : (⟨(n : K), hn⟩ : z.A) = (n : z.A) := Subtype.ext (by simp)
    simp [val_eq_phi_of_mem6 z hn, this]
  | add p q hp hq =>
    rw [map_add, map_add, mem_and_val_add z hp.1 hq.1, hp.2, hq.2]
    exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p o hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, mem_and_val_mul z hp.1 (hY o), hp.2]
    exact ⟨mul_mem hp.1 (hY o), rfl⟩

end Values

theorem derivation_aeval_eq_sum_pderiv10 {K σ : Type} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ] (d : Derivation ℚ K K)
    (Y : σ → K) (P : MvPolynomial σ ℤ) : d (aeval Y P) = ∑ o, aeval Y (pderiv o P) * d (Y o) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p o hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X, apply_ite (aeval Y),
      map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [add_comm]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => by ring) rfl

theorem derivation_apply_eq_sum_basis_apply (𝒢 : Germ ℚ) (hDerivDecomp : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i)
    (d : Derivation ℚ 𝒢.K 𝒢.K) (y : 𝒢.K) : d y = ∑ i, d (𝒢.T i) * 𝒢.D i y := by
  conv_lhs => rw [hDerivDecomp d]
  simp

theorem span_eq_top_of_independent_card_eq_dim (𝒢 : Germ ℚ) (hDerivDecomp : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i)
    (hD : LinearIndependent 𝒢.K 𝒢.D) {μ : Type} [Fintype μ] (w : μ → Derivation ℚ 𝒢.K 𝒢.K)
    (hw : LinearIndependent 𝒢.K w) (hcard : card μ = 𝒢.s) : Submodule.span 𝒢.K (Set.range w) = ⊤ := by
  let derivBasis : Module.Basis (Fin 𝒢.s) 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Basis.mk hD fun d _ => by
    rw [hDerivDecomp d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Finite.of_basis derivBasis
  exact Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hw, Module.finrank_eq_card_basis derivBasis, Fintype.card_fin, hcard])

end GermDerivationEvaluation

open GermDerivationEvaluation in
theorem germ_derivation_evaluation : GermDerivationEvaluation := by
  intro hWeight _ hSize 𝒢 a X L ι κ β _ _ _ _ f v u hR hU hB hv2 hHeightTensorLe
  have weightData := hWeight ℚ 𝒢 a X L
  have hDerivDecomp := weightData.2.2.1
  have hLinearIndependent2 : LinearIndependent 𝒢.K 𝒢.D := (weightData.2.1 hR.2.2.1).1.1
  have hmem : ∀ b l, u b (f l) ∈ 𝒢.z.A := fun b l =>
    (weightData.2.2.2.2.2.1 (f l) (u b) hR (hU.2 l).1 fun i => hB.1.2 (Sum.inr b) i).1
  have hrank : (𝒢.derivationEvalMatrix u f)ᵀ.rank = card β := by
    rw [rank_transpose, rank_eq_finrank_span_row, finrank_span_eq_card hHeightTensorLe]
  obtain ⟨I, hI⟩ := MatrixMinors.RelativeTangentHeightAdditivityBound.MaximalMinorFactorization.exists_submatrix_det_ne_zero_of_rank _ hrank
  have hInj := MatrixMinors.RelativeTangentHeightAdditivityBound.MaximalMinorFactorization.injective_of_submatrix_det_ne_zero _ I hI
  have hDetNe2 : (Matrix.of fun b c => 𝒢.derivationEvalMatrix u f b (I c)).det ≠ 0 := by
    have : (Matrix.of fun b c => 𝒢.derivationEvalMatrix u f b (I c)) = ((𝒢.derivationEvalMatrix u f)ᵀ.submatrix I id)ᵀ := rfl
    rwa [this, det_transpose]
  let intMat : Matrix β β 𝒢.z.A := Matrix.of fun b c => ⟨u b (f (I c)), hmem b (I c)⟩
  let fieldMat : Matrix β β 𝒢.K := Matrix.of fun b c => u b (f (I c))
  have hDetNe : fieldMat.det ≠ 0 := by
    intro h0
    have h1 : 𝒢.z.A.subtype intMat.det = fieldMat.det := by rw [RingHom.map_det]; rfl
    have h2 : intMat.det = 0 := Subtype.ext (by simpa using h1.trans h0)
    apply hDetNe2
    have h3 : 𝒢.z.φ intMat.det = (Matrix.of fun b c => 𝒢.derivationEvalMatrix u f b (I c)).det := by
      rw [RingHom.map_det]
      congr 1
      ext b c
      simp [intMat, Germ.derivationEvalMatrix, val_eq_phi_of_mem6 _ (hmem b (I c))]
    rw [← h3, h2, map_zero]
  have hAI : AlgebraicIndependent ℚ (f ∘ I) := by
    refine (hSize ℚ 𝒢 β (f ∘ I)).1.mpr (Fintype.linearIndependent_iff.mpr fun g hg => ?_)
    have hgi : ∀ i, ∑ c, g c * 𝒢.D i (f (I c)) = 0 := fun i => by
      simpa using congrFun hg i
    have hMg : fieldMat *ᵥ g = 0 := by
      funext b
      calc (fieldMat *ᵥ g) b = ∑ c, (∑ i, u b (𝒢.T i) * 𝒢.D i (f (I c))) * g c :=
            Finset.sum_congr rfl fun c _ => by rw [← derivation_apply_eq_sum_basis_apply 𝒢 hDerivDecomp (u b) (f (I c))]; rfl
        _ = ∑ i, u b (𝒢.T i) * ∑ c, g c * 𝒢.D i (f (I c)) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := by simp [hgi]
    exact congrFun (eq_zero_of_mulVec_eq_zero hDetNe hMg)
  have hDerivVanish : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ c, d (f (I c)) = 0) → ∀ l, d (f l) = 0 := by
    intro d hd l
    have htop := span_eq_top_of_independent_card_eq_dim 𝒢 hDerivDecomp hLinearIndependent2 (Sum.elim v u) hB.1.1 (by rw [Fintype.card_sum, hB.2])
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (htop ▸ Submodule.mem_top : d ∈ _)
    rw [Fintype.sum_sum_type] at hw
    have happ : ∀ y, (∀ k, v k y = 0) → d y = ∑ b, w (Sum.inr b) * u b y := fun y hy => by
      rw [← hw]
      simp [hy]
    have hw0 : (fun b => w (Sum.inr b)) = 0 := eq_zero_of_vecMul_eq_zero hDetNe (by
      funext c
      rw [Pi.zero_apply, ← hd c, happ _ fun k => hv2 k (I c)]
      rfl)
    rw [happ _ fun k => hv2 k l]
    simp [congrFun hw0]
  choose P hP using fun l => (hSize ℚ 𝒢 β (f ∘ I)).2 a X L (f l) hR hAI (fun c => (hU.2 (I c)).1) (hU.2 l).1
    fun d hd => hDerivVanish d hd l
  refine ⟨I, P, hInj, hDetNe2, hAI, fun l => ?_⟩
  obtain ⟨Y, hYDef⟩ : ∃ Y : Option β → 𝒢.K, Y = fun o => o.elim (f l) (f ∘ I) := ⟨_, rfl⟩
  have hYNone : Y none = f l := by rw [hYDef]; rfl
  have hYSome : ∀ c, Y (some c) = f (I c) := fun c => by rw [hYDef]; rfl
  have hY : ∀ o, Y o ∈ 𝒢.z.A := fun o => by
    cases o with
    | none => rw [hYNone]; exact (hU.2 l).1.1
    | some c => rw [hYSome]; exact (hU.2 (I c)).1.1
  have hValComp : (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I)) = 𝒢.z.val ∘ Y := by
    rw [hYDef]
    funext o
    cases o <;> rfl
  obtain ⟨hS, h0, hd⟩ := hP l
  rw [← hYDef] at h0
  rw [hValComp]
  refine ⟨hS, ?_, by rw [hYDef]; exact hd, fun b => ?_⟩
  · rw [← (aeval_mem_and_val_aeval13 𝒢.z Y hY (P l)).2, h0, val_zero2]
  · have hc := derivation_aeval_eq_sum_pderiv10 (u b) Y (P l)
    rw [h0, map_zero, Fintype.sum_option, hYNone] at hc
    simp only [hYSome] at hc
    have hm : ∀ o, aeval Y (pderiv o (P l)) ∈ 𝒢.z.A := fun o => (aeval_mem_and_val_aeval13 𝒢.z Y hY _).1
    have hv' := congrArg 𝒢.z.val hc
    rw [val_zero2, mem_and_val_add _ (mul_mem (hm _) (hmem b l)) (sum_mem fun c _ => mul_mem (hm _) (hmem b (I c))),
      mem_and_val_mul _ (hm _) (hmem b l), val_sum_of_mem3 _ _ _ fun c => mul_mem (hm _) (hmem b (I c))] at hv'
    simp only [mem_and_val_mul _ (hm _) (hmem _ _), (aeval_mem_and_val_aeval13 𝒢.z Y hY _).2] at hv'
    exact hv'.symm

end ArithmeticCore.V.AtlasAssembly
