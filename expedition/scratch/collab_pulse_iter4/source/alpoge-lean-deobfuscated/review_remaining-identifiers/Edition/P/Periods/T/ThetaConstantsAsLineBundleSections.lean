/- Reading edition
Shows that theta constants with characteristics, viewed as functions of the translation
parameter, are periodic holomorphic sections, closed under sums, products and homogeneous
polynomial evaluation, with dimension bounds and nonvanishing of products.
-/

import P.Periods.T.ThetaNullHeightStatements
import P.AdditionalResults.L.LevelTwoThetaNondegeneracy

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential MvPolynomial Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N k k' : ℕ} {F G : V ν → ℂ}

structure IsWeightedAutomorphic (N : ℕ) (Ω : Matrix ν ν ℂ) (k : ℕ) (F : V ν → ℂ) : Prop where
  holomorphic : IsHolomorphicAtIdentity Ω k F
  period : ∀ l, translateWitt k ((N : ℝ) • localShiftPoint l) F = F

omit [DecidableEq ν] in
theorem characteristic_quadratic_expand (h : Ω.IsSymm) (a : V ν) (L : ν → ℂ) :
    (fun i => L i + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => L i + a.1 i) + (fun i => 2 * L i + a.1 i) ⬝ᵥ hcLe2 a.2 =
      hcLe2 a.1 ⬝ᵥ remaining_condition Ω a + L ⬝ᵥ (Ω *ᵥ L + 2 • remaining_condition Ω a) := by
  have e₁ : (fun i => L i + a.1 i) = L + hcLe2 a.1 := rfl
  have e₂ : (fun i => 2 * L i + a.1 i) = L + L + hcLe2 a.1 := by funext i; simp [hcLe2, two_mul]
  rw [e₁, e₂, remaining_condition]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, two_smul, dotProduct_mulVec_symm h (hcLe2 a.1) L]
  ring

omit [DecidableEq ν] in
theorem theta_const_eq_translate (h : CellAssignment Ω) (a : V ν) (b : LayeredIndex ν N) : trivialAbelianVariety N Ω a b = translateWitt 1 (point2 b) (thetaChar Ω) a := by
  simp only [trivialAbelianVariety, jetMatrix, of_apply, translateWitt, jets, thetaChar, doubleLowerThreshold, Option.elim, one_mul, Complex.ofReal_one, ← tsum_mul_left,
    ← ex_add2]
  exact tsum_congr fun l => by rw [characteristic_quadratic_expand h.1 (a + point2 b) fun i => l i]

theorem trivialAbelianVariety_ne_zero (h : CellAssignment Ω) (hN : Even N) (N₀ : N ≠ 0) (a : V ν) : trivialAbelianVariety N Ω a ≠ 0 := by
  have e : trivialAbelianVariety N Ω a = scaledTranslatedThetaChar N Ω ((N : ℝ)⁻¹ • a) := funext fun b => by
    rw [theta_const_eq_translate h, Transcendence.K.scaledTranslatedThetaChar, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀)]
  exact e ▸ h.thetaTorsion_ne_zero hN N₀ _

theorem isSection_theta_const (h : CellAssignment Ω) (hN : Even N) (b : LayeredIndex ν N) : IsWeightedAutomorphic N Ω 1 fun a => trivialAbelianVariety N Ω a b := by
  simp only [theta_const_eq_translate h]
  refine ⟨by simpa using h.holomorphic.translateWitt h (point2 b), fun l => funext fun a => ?_⟩
  obtain ⟨u, hu⟩ := equivariant b
  obtain ⟨j, hj⟩ := hN
  have e := translateTheta_add_lattice h (point2 b) a ((N : ℤ) • l)
  rw [latticePoint_zsmul, Int.cast_natCast, sym_smul_right, ← sym_smul_left (point2 b), hu, sym_latticePoint, ← ex_intCast] at e
  rw [translateWitt, e, ← mul_assoc, ← ex_add, ← ex_add, ← ex_add, ex_eq_of_sub_even (t := 0)
    (j * N * (l.1 ⬝ᵥ l.2) + (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1)), ex_zero, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [show (N : ℂ) = j + j by exact_mod_cast hj]
  ring

namespace IsWeightedAutomorphic

section
omit [DecidableEq ν]

theorem const (c : ℂ) : IsWeightedAutomorphic N Ω 0 fun _ => c :=
  ⟨⟨fun _ => c, differentiable_const _, by simp [ex_zero]⟩, fun l => funext fun a => by simp [translateWitt, ex_zero]⟩

theorem topPath : IsWeightedAutomorphic N Ω k 0 :=
  ⟨⟨fun _ => 0, differentiable_const _, by simp⟩, fun l => funext fun a => by simp [translateWitt]⟩

theorem mul (hF : IsWeightedAutomorphic N Ω k F) (hG : IsWeightedAutomorphic N Ω k' G) : IsWeightedAutomorphic N Ω (k + k') (F * G) := by
  obtain ⟨f, f₁, f₂⟩ := hF.holomorphic
  obtain ⟨g, g₁, g₂⟩ := hG.holomorphic
  refine ⟨⟨f * g, f₁.mul g₁, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [Pi.mul_apply, f₂, g₂, Nat.cast_add, Complex.ofReal_add, add_mul, ex_add]
    ring
  · rw [Pi.mul_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [translateWitt, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, ex_add]
    ring

theorem abelianProd {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ} (hF : ∀ i ∈ s, IsWeightedAutomorphic N Ω (d i) (F i)) :
    IsWeightedAutomorphic N Ω (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact (hF i (by simp)).mul (ih fun j hj => hF j (by simp [hj]))

theorem pow (hF : IsWeightedAutomorphic N Ω k F) (n : ℕ) : IsWeightedAutomorphic N Ω (n * k) (F ^ n) := by
  simpa using abelianProd (Finset.range n) fun _ _ => hF

end

theorem add (hF : IsWeightedAutomorphic N Ω k F) (hG : IsWeightedAutomorphic N Ω k G) : IsWeightedAutomorphic N Ω k (F + G) :=
  ⟨hF.holomorphic.add hG.holomorphic, fun l => funext fun a => by
    rw [Pi.add_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [translateWitt, Pi.add_apply, mul_add]⟩

theorem eval {σ : Type} {w : σ → ℕ} {x : V ν → σ → ℂ} (hx : ∀ v, IsWeightedAutomorphic N Ω (w v) fun a => x a v)
    {Q : MvPolynomial σ ℂ} (hQ : Q.IsWeightedHomogeneous w k) : IsWeightedAutomorphic N Ω k fun a => eval (x a) Q := by
  have e : (fun a => MvPolynomial.eval (x a) Q) =
      ∑ d ∈ Q.support, (fun _ => Q.coeff d) * ∏ v ∈ d.support, (fun a => x a v) ^ d v := by
    funext a
    simp [eval_eq]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => add) topPath fun d hd => ?_
  have := (const (Q.coeff d)).mul (abelianProd d.support fun v _ => (hx v).pow (d v))
  rwa [zero_add, show ∑ v ∈ d.support, d v * w v = k from hQ (mem_support_iff.1 hd)] at this

theorem prod_ne_zero2 (h : CellAssignment Ω) {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ}
    (hF : ∀ i ∈ s, IsWeightedAutomorphic N Ω (d i) (F i)) (F₀ : ∀ i ∈ s, F i ≠ 0) : ∏ i ∈ s, F i ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hF i (by simp)).holomorphic.mul_ne_zero2 h (abelianProd s fun j hj => hF j (by simp [hj])).holomorphic (F₀ i (by simp))
      (ih (fun j hj => hF j (by simp [hj])) fun j hj => F₀ j (by simp [hj]))

theorem card_le_of_linearIndependent2 (h : CellAssignment Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {α : Type} [Fintype α] {F : α → V ν → ℂ}
    (hF : ∀ i, IsWeightedAutomorphic N Ω k (F i)) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (k * N ^ 2) ^ Fintype.card ν := by
  refine h.ring_krull_dim_le_of_trdeg_le (F := fun i a => F i ((N : ℝ) • a)) (by positivity) (fun i => ?_) (fun i l => funext fun a => ?_) ?_
  · obtain ⟨f, f₁, f₂⟩ := (hF i).holomorphic
    refine ⟨fun z => f ((N : ℂ) • z), f₁.comp (by fun_prop), fun a => ?_⟩
    simp only [f₂, periodMap_smul, Prod.smul_fst, complexify_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    ring
  · rw [Even.neg_one_zpow (by
      push_cast
      exact ((((Int.even_coe_nat N).2 hN).pow_of_ne_zero two_ne_zero).mul_left _).mul_right _), one_smul,
      ← congrFun ((hF i).period l) _]
    simp only [translateWitt, smul_add, sym_smul_left, sym_smul_right]
    push_cast
    congr 2
    ring
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun a => ?_)
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀ : (N : ℝ) ≠ 0)] using congrFun hc ((N : ℝ)⁻¹ • a)

end IsWeightedAutomorphic

theorem isSection_eval_homogeneous (h : CellAssignment Ω) (hN : Even N) {σ : Type} (f : σ → LayeredIndex ν N) {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) : IsWeightedAutomorphic N Ω k fun a => eval (trivialAbelianVariety N Ω a ∘ f) Q :=
  IsWeightedAutomorphic.eval (w := 1) (fun v => isSection_theta_const h hN (f v)) hQ

theorem exists_nontrivial_linear_relation (h : CellAssignment Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {σ α : Type} [Fintype α] (f : σ → LayeredIndex ν N)
    {Q : α → MvPolynomial σ ℂ} (hQ : ∀ i, (Q i).IsHomogeneous k)
    (hc : (k * N ^ 2) ^ Fintype.card ν < Fintype.card α) :
    ∃ c : α → ℂ, c ≠ 0 ∧ ∀ a, ∑ i, c i * eval (trivialAbelianVariety N Ω a ∘ f) (Q i) = 0 := by
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun hi =>
    (IsWeightedAutomorphic.card_le_of_linearIndependent2 h hN N₀ k₀ (fun i => isSection_eval_homogeneous h hN f (hQ i)) hi).not_gt hc
  exact ⟨c, Function.ne_iff.2 ⟨i, hi⟩, fun a => by simpa using congrFun hc a⟩

theorem eval_mul_ne_zero_of_factors (h : CellAssignment Ω) (hN : Even N) {σ : Type} (f : σ → LayeredIndex ν N) {Q Q' : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (hQ' : Q'.IsHomogeneous k') (Q₀ : ∃ a, eval (trivialAbelianVariety N Ω a ∘ f) Q ≠ 0)
    (Q₁ : ∃ a, eval (trivialAbelianVariety N Ω a ∘ f) Q' ≠ 0) : ∃ a, eval (trivialAbelianVariety N Ω a ∘ f) (Q * Q') ≠ 0 := by
  simpa [Function.ne_iff] using (isSection_eval_homogeneous h hN f hQ).holomorphic.mul_ne_zero2 h (isSection_eval_homogeneous h hN f hQ').holomorphic
    (Function.ne_iff.2 Q₀) (Function.ne_iff.2 Q₁)

end PeriodLatticeRealization
