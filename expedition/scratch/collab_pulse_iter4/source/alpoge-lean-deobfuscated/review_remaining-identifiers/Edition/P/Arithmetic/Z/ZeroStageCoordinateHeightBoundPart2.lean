/- Reading edition
Shows that when a tangent system has no remaining stage rows, each coordinate height is
bounded by thrice-iterated growth times the parameter height, using Jacobian size and
regularity lemmas.
-/

import P.Arithmetic.P.PointBoundStageStatementsPart2
import P.Vojta.I.IntegerPolynomialBoundProperties

noncomputable section
namespace ArithmeticCore.PointBounds2
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.PolynomialBoundProperties StatementData Height
open ArithmeticCore.V.Main7.SubstMap (subst)
open Fintype (card)
open ArithmeticCore.UniformExplicitBoundsForm (IsTangentFrameAt IsTangentVectorAt height2)
variable {F : Type} [Field F]

namespace ZeroParameterBoundFromRelations
variable {γ ι : Type}

theorem aeval_subst_eq_aeval_sum_elim3 (c : γ → F) (y : ι → F) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with k | l <;> simp

theorem subst_rename_inl_comm {σ ν : Type} (c : γ → F) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    subst c (rename (Sum.map id (Sum.inl : σ → σ ⊕ ν)) f) = rename Sum.inl (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with k | l <;> simp

theorem pderiv_inr_rename_inl4 {σ ν : Type} (j : ν) (q : MvPolynomial σ F) :
    pderiv (Sum.inr j) (rename (Sum.inl : σ → σ ⊕ ν) q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hj => ?_
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (vars_rename Sum.inl q hj)
  exact Sum.inl_ne_inr hi

def jacobianMatrix {σ : Type} {r : ℕ} (𝓛 : RationalPolynomialData σ r) (i : σ ⊕ Fin r) : MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => rename (Sum.map id Sum.inl) (𝓛.R i)) 𝓛.ρ i

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem bounded_jacobian_matrix_of_size {𝓛 : RationalPolynomialData σ r} {g : ℕ} (h : 𝓛.Size2 g) (i : σ ⊕ Fin r) : Bounded2 g (jacobianMatrix 𝓛 i) := by
  rcases i with i | j
  · exact bounded_rename25 (h.2.1 i) _
  · exact h.2.2 j

theorem is_regular_system_at_empty_of_s_eq_zero {𝓛 : RationalPolynomialData σ r} {c₀ : 𝓛.γ → F}
    {x : σ ⊕ Fin r → F} {V A} (h : IsTangentFrameAt 𝓛 c₀ x V A) (hs : 𝓛.s = 0) :
    IsRegularSystemAt (∅ : Finset (σ ⊕ Fin r)) (fun i => subst c₀ (jacobianMatrix 𝓛 i)) x := by
  have hT : ∀ i, i ∉ Finset.univ.map 𝓛.e := fun i hi => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 hi
    exact absurd j.2 (by omega)
  refine ⟨fun i _ => ?_, fun v _ hv => ?_⟩
  · rcases i with i | j
    · simp only [jacobianMatrix, Sum.elim_inl, subst_rename_inl_comm, aeval_rename]
      exact h.etale.1 i (hT i)
    · have := h.zero j
      simp only [jacobianMatrix, Sum.elim_inr, aeval_subst_eq_aeval_sum_elim3]
      simpa [evaluationHom2, aeval_def] using this
  · have hInlZero : (fun i => v (.inl i)) = 0 := by
      refine h.etale.2 _ (fun l hl => absurd hl (hT l)) fun i _ => ?_
      have := hv (.inl i) (Finset.notMem_empty _)
      simpa [Fintype.sum_sum_type, jacobianMatrix, subst_rename_inl_comm, pderiv_rename Sum.inl_injective,
        pderiv_inr_rename_inl4, aeval_rename, eval_rename] using this
    have hInrZero : (fun j => v (.inr j)) = 0 := by
      by_contra hNonzero
      apply h.isGood2
      rw [jacobian5, AlgHom.map_det]
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hNonzero, funext fun j => ?_⟩
      have := hv (.inr j) (Finset.notMem_empty _)
      rw [Fintype.sum_sum_type] at this
      simp only [jacobianMatrix, Sum.elim_inr, fun i => congrFun hInlZero i, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    funext l
    rcases l with l | l
    · exact congrFun hInlZero l
    · exact congrFun hInrZero l

theorem eval_option_equiv_left_eq_aeval8 (c : γ → F) (y : F) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp

theorem mul_le_and_le_of_admissible {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : a * b ≤ G b ∧ b ≤ G b := by
  have key : a * b ≤ (a + b + 2) ^ 2 ∧ b ≤ (a + b + 2) ^ 2 :=
    ⟨by nlinarith, (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow two_ne_zero _)⟩
  have hSqLe : (a + b + 2) ^ 2 ≤ baseGrowth a b :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  exact ⟨key.1.trans (hSqLe.trans (hG.2 b)), key.2.trans (hSqLe.trans (hG.2 b))⟩

theorem le_growth_iterate {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (mul_le_and_le_of_admissible hG _).2

theorem ht_coord_le_of_s_eq_zero [NumberField F] {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (hEvalZero41 : Lang2.ImplicitDerivativeHeightBound G)
    (growthLabelVertex : boundedAlgebraicRelation a G) {g : ℕ} {𝓛 : RationalPolynomialData σ r} {c₀ : 𝓛.γ → F}
    {x : σ ⊕ Fin r → F} {V A} (hcard : card σ + r ≤ a)
    (hsize : 𝓛.Size2 g) (h : IsTangentFrameAt 𝓛 c₀ x V A) (hs : 𝓛.s = 0) (l : σ ⊕ Fin r) :
    ht (x l) ≤ G (G (G g)) * height2 c₀ := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < baseGrowth a g := by unfold baseGrowth; positivity
    exact hpos.trans_le (hG.2 g)
  obtain ⟨P, hPb, hP0, hPx⟩ := growthLabelVertex (G g) F F 𝓛.γ (σ ⊕ Fin r) c₀ ∅ (jacobianMatrix 𝓛) (X (.inr l)) x
    (by simp [Fintype.card_sum]; omega)
    (fun i => polynomial_bound_mono ((mul_le_and_le_of_admissible hG g).2) (bounded_jacobian_matrix_of_size hsize i))
    (polynomial_bound_mono hg (bounded_X _)) (is_regular_system_at_empty_of_s_eq_zero h hs)
  set e : 𝓛.γ ⊕ Option ↥(∅ : Finset (σ ⊕ Fin r)) → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ (f : Option ↥(∅ : Finset (σ ⊕ Fin r)) → F), f = fun _ => f none := by
    intro f; funext o; rcases o with _ | ⟨t, ht⟩
    · rfl
    · exact absurd ht (Finset.notMem_empty t)
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c₀).toRingHom y =
      aeval (Sum.elim c₀ fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c₀) ∘ e = Sum.elim c₀ fun _ => y := by
      funext o; rcases o with k | o <;> rfl
    rw [eval_option_equiv_left_eq_aeval8, aeval_rename, hcomp]
  have hsub : ∀ f : Option ↥(∅ : Finset (σ ⊕ Fin r)) → F, aeval f (subst c₀ P) =
      aeval (Sum.elim c₀ fun _ => f none) P := by
    intro f; rw [aeval_subst_eq_aeval_sum_elim3]; conv_lhs => rw [hunique f]
  have hbound := hEvalZero41 (G (G g)) F 𝓛.γ c₀ (x l) _ (univariate_bound_option_equiv_left (bounded_rename25 hPb e))
    (by
      by_contra imported_bound_spec
      push Not at imported_bound_spec
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c₀ P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [imported_bound_spec])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  exact hbound

omit [Fintype σ] [DecidableEq σ] in
theorem height_nonneg19 [NumberField F] {𝓛 : RationalPolynomialData σ r} {c₀ : 𝓛.γ → F}
    : 0 ≤ height2 c₀ := by
  unfold height2
  have : ∀ k, 0 ≤ ht (c₀ k) := fun k => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => this k
  linarith

end ZeroParameterBoundFromRelations

open ZeroParameterBoundFromRelations in
theorem zero_stage_height_bound_holds : ZeroParameterBoundFromRelations := by
  intro a G G' hG2 hEvalZero41 growthLabelVertex F _ _ σ _ _ r g 𝓛 c₀ x V A hcard hsize h hs
  have hMain := ht_coord_le_of_s_eq_zero hG2.1 hEvalZero41 growthLabelVertex hcard hsize h hs
  have hconst : ((a * G (G (G g)) : ℕ) : ℝ) ≤ G' g := by
    have h1 : a * G (G (G g)) ≤ G^[4] g := (mul_le_and_le_of_admissible hG2.1 _).1
    have h2 : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact le_growth_iterate hG2.1 5 _
    exact_mod_cast (h1.trans h2).trans (hG2.2 g)
  calc ∑ l, ht (x l) ≤ ∑ _l : σ ⊕ Fin r, (G (G (G g)) : ℝ) * height2 c₀ :=
        Finset.sum_le_sum fun l _ => hMain l
    _ = ((card σ + r : ℕ) : ℝ) * (G (G (G g)) * height2 c₀) := by
        simp [Finset.sum_const, Fintype.card_sum]
    _ ≤ ((a * G (G (G g)) : ℕ) : ℝ) * height2 c₀ := by
        rw [Nat.cast_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (mul_nonneg (Nat.cast_nonneg _) height_nonneg19)
    _ ≤ G' g * height2 c₀ := mul_le_mul_of_nonneg_right hconst height_nonneg19

end ArithmeticCore.PointBounds2
