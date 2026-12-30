import AbelianVarieties.EffectiveTheta.Theta.Parts
import AbelianVarieties.ThetaFunctions.ThetaSeries.ProjectiveMap

namespace ThetaBound

open AnalyticThetaSeries.K AnalyticThetaSeries.K.ThetaTorsionValues MvPolynomial Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N k k' : ℕ} {F G : V ν → ℂ}

structure IsSection (N : ℕ) (Ω : Matrix ν ν ℂ) (k : ℕ) (F : V ν → ℂ) : Prop where
  hol : Hol Ω k F
  period : ∀ l, tr k ((N : ℝ) • lat l) F = F

omit [DecidableEq ν] in
theorem exponent_eq (h : Ω.IsSymm) (a : V ν) (L : ν → ℂ) :
    (fun i => L i + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => L i + a.1 i) + (fun i => 2 * L i + a.1 i) ⬝ᵥ cx a.2 =
      cx a.1 ⬝ᵥ per Ω a + L ⬝ᵥ (Ω *ᵥ L + 2 • per Ω a) := by
  have e₁ : (fun i => L i + a.1 i) = L + cx a.1 := rfl
  have e₂ : (fun i => 2 * L i + a.1 i) = L + L + cx a.1 := by funext i; simp [cx, two_mul]
  rw [e₁, e₂, per]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, two_smul, dotProduct_mulVec_comm_of_isSymm₂ h (cx a.1) L]
  ring

omit [DecidableEq ν] in
theorem point_eq_tr (h : InSiegelHalfSpace₂ Ω) (a : V ν) (b : ThetaIndex ν N) : point N Ω a b = tr 1 (pt b) (ThetaSeriesValue Ω) a := by
  simp only [point, frame, of_apply, tr, jet, ThetaSeriesValue, theta, Option.elim, one_mul, Complex.ofReal_one, ← tsum_mul_left,
    ← ex_add₂]
  exact tsum_congr fun l => by rw [exponent_eq h.1 (a + pt b) fun i => l i]

theorem point_ne_zero (h : InSiegelHalfSpace₂ Ω) (hN : Even N) (N₀ : N ≠ 0) (a : V ν) : point N Ω a ≠ 0 := by
  have e : point N Ω a = vec N Ω ((N : ℝ)⁻¹ • a) := funext fun b => by
    rw [point_eq_tr h, AnalyticThetaSeries.K.vec, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀)]
  exact e ▸ h.vec_ne hN N₀ _

theorem isSection_point (h : InSiegelHalfSpace₂ Ω) (hN : Even N) (b : ThetaIndex ν N) : IsSection N Ω 1 fun a => point N Ω a b := by
  simp only [point_eq_tr h]
  refine ⟨by simpa using h.hol.tr h (pt b), fun l => funext fun a => ?_⟩
  obtain ⟨u, hu⟩ := smul_pt b
  obtain ⟨j, hj⟩ := hN
  have e := tr_thetaSeriesValue_add_lat h (pt b) a ((N : ℤ) • l)
  rw [lat_smul, Int.cast_natCast, sym_smul_right, ← sym_smul_left (pt b), hu, sym_lat, ← ex_int] at e
  rw [tr, e, ← mul_assoc, ← ex_add, ← ex_add, ← ex_add, ex_congr (t := 0)
    (j * N * (l.1 ⬝ᵥ l.2) + (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1)), ex_zero, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [show (N : ℂ) = j + j by exact_mod_cast hj]
  ring

namespace IsSection

section
omit [DecidableEq ν]

theorem const (c : ℂ) : IsSection N Ω 0 fun _ => c :=
  ⟨⟨fun _ => c, differentiable_const _, by simp [ex_zero]⟩, fun l => funext fun a => by simp [tr, ex_zero]⟩

theorem zero : IsSection N Ω k 0 :=
  ⟨⟨fun _ => 0, differentiable_const _, by simp⟩, fun l => funext fun a => by simp [tr]⟩

theorem mul (hF : IsSection N Ω k F) (hG : IsSection N Ω k' G) : IsSection N Ω (k + k') (F * G) := by
  obtain ⟨f, f₁, f₂⟩ := hF.hol
  obtain ⟨g, g₁, g₂⟩ := hG.hol
  refine ⟨⟨f * g, f₁.mul g₁, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [Pi.mul_apply, f₂, g₂, Nat.cast_add, Complex.ofReal_add, add_mul, ex_add]
    ring
  · rw [Pi.mul_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [tr, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, ex_add]
    ring

theorem prod {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ} (hF : ∀ i ∈ s, IsSection N Ω (d i) (F i)) :
    IsSection N Ω (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact (hF i (by simp)).mul (ih fun j hj => hF j (by simp [hj]))

theorem pow (hF : IsSection N Ω k F) (n : ℕ) : IsSection N Ω (n * k) (F ^ n) := by
  simpa using prod (Finset.range n) fun _ _ => hF

end

theorem add (hF : IsSection N Ω k F) (hG : IsSection N Ω k G) : IsSection N Ω k (F + G) :=
  ⟨hF.hol.add hG.hol, fun l => funext fun a => by
    rw [Pi.add_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [tr, Pi.add_apply, mul_add]⟩

theorem eval {σ : Type} {w : σ → ℕ} {x : V ν → σ → ℂ} (hx : ∀ v, IsSection N Ω (w v) fun a => x a v)
    {Q : MvPolynomial σ ℂ} (hQ : Q.IsWeightedHomogeneous w k) : IsSection N Ω k fun a => eval (x a) Q := by
  have e : (fun a => MvPolynomial.eval (x a) Q) =
      ∑ d ∈ Q.support, (fun _ => Q.coeff d) * ∏ v ∈ d.support, (fun a => x a v) ^ d v := by
    funext a
    simp [eval_eq]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => add) zero fun d hd => ?_
  have := (const (Q.coeff d)).mul (prod d.support fun v _ => (hx v).pow (d v))
  rwa [zero_add, show ∑ v ∈ d.support, d v * w v = k from hQ (mem_support_iff.1 hd)] at this

theorem prod_ne_zero (h : InSiegelHalfSpace₂ Ω) {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ}
    (hF : ∀ i ∈ s, IsSection N Ω (d i) (F i)) (F₀ : ∀ i ∈ s, F i ≠ 0) : ∏ i ∈ s, F i ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hF i (by simp)).hol.mul_ne_zero h (prod s fun j hj => hF j (by simp [hj])).hol (F₀ i (by simp))
      (ih (fun j hj => hF j (by simp [hj])) fun j hj => F₀ j (by simp [hj]))

theorem card_le (h : InSiegelHalfSpace₂ Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {α : Type} [Fintype α] {F : α → V ν → ℂ}
    (hF : ∀ i, IsSection N Ω k (F i)) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (k * N ^ 2) ^ Fintype.card ν := by
  refine h.dim_le (F := fun i a => F i ((N : ℝ) • a)) (by positivity) (fun i => ?_) (fun i l => funext fun a => ?_) ?_
  · obtain ⟨f, f₁, f₂⟩ := (hF i).hol
    refine ⟨fun z => f ((N : ℂ) • z), f₁.comp (by fun_prop), fun a => ?_⟩
    simp only [f₂, per_smul₂, Prod.smul_fst, cx_smul₂, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    ring
  · rw [Even.neg_one_zpow (by
      push_cast
      exact ((((Int.even_coe_nat N).2 hN).pow_of_ne_zero two_ne_zero).mul_left _).mul_right _), one_smul,
      ← congrFun ((hF i).period l) _]
    simp only [tr, smul_add, sym_smul_left, sym_smul_right]
    push_cast
    congr 2
    ring
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun a => ?_)
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀ : (N : ℝ) ≠ 0)] using congrFun hc ((N : ℝ)⁻¹ • a)

end IsSection

theorem isSection_form (h : InSiegelHalfSpace₂ Ω) (hN : Even N) {σ : Type} (f : σ → ThetaIndex ν N) {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) : IsSection N Ω k fun a => eval (point N Ω a ∘ f) Q :=
  IsSection.eval (w := 1) (fun v => isSection_point h hN (f v)) hQ

theorem exists_relation (h : InSiegelHalfSpace₂ Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {σ α : Type} [Fintype α] (f : σ → ThetaIndex ν N)
    {Q : α → MvPolynomial σ ℂ} (hQ : ∀ i, (Q i).IsHomogeneous k)
    (hc : (k * N ^ 2) ^ Fintype.card ν < Fintype.card α) :
    ∃ c : α → ℂ, c ≠ 0 ∧ ∀ a, ∑ i, c i * eval (point N Ω a ∘ f) (Q i) = 0 := by
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun hi =>
    (IsSection.card_le h hN N₀ k₀ (fun i => isSection_form h hN f (hQ i)) hi).not_gt hc
  exact ⟨c, Function.ne_iff.2 ⟨i, hi⟩, fun a => by simpa using congrFun hc a⟩

theorem exists_eval_mul_ne_zero (h : InSiegelHalfSpace₂ Ω) (hN : Even N) {σ : Type} (f : σ → ThetaIndex ν N) {Q Q' : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (hQ' : Q'.IsHomogeneous k') (Q₀ : ∃ a, eval (point N Ω a ∘ f) Q ≠ 0)
    (Q₁ : ∃ a, eval (point N Ω a ∘ f) Q' ≠ 0) : ∃ a, eval (point N Ω a ∘ f) (Q * Q') ≠ 0 := by
  simpa [Function.ne_iff] using (isSection_form h hN f hQ).hol.mul_ne_zero h (isSection_form h hN f hQ').hol
    (Function.ne_iff.2 Q₀) (Function.ne_iff.2 Q₁)

end ThetaBound
