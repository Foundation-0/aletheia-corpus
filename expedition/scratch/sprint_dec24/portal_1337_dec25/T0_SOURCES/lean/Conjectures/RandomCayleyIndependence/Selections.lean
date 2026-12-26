import Conjectures.RandomCayleyIndependence.Weights

/-!
# Independent sets selected from correlated colour samples

Two consequences of the fixed weights estimate, with no dependence on the number of vertices:
a bound on the expected overlap of arbitrary selections from two correlated samples, and a bound
for selections made from polynomial scores of bounded degree.
-/

namespace RandomCayleyIndependence

open Finset

set_option linter.unusedSectionVars false

variable {V γ : Type*} [Fintype V] [DecidableEq V] [Fintype γ] [DecidableEq γ]

/-! ### Couplings built coordinate by coordinate -/

/-- The image of a product weight under a coordinatewise map. -/
lemma sum_prod_map {κ β : Type*} [Fintype κ] [Fintype β] [DecidableEq β] (ν : γ → κ → ℝ)
    (h : κ → β) (F : (γ → β) → ℝ) :
    ∑ g : γ → κ, (∏ c, ν c (g c)) * F (fun c => h (g c))
      = ∑ o : γ → β, (∏ c, ∑ k, if h k = o c then ν c k else 0) * F o := by
  have e : ∀ o : γ → β, (∏ c, ∑ k, if h k = o c then ν c k else 0)
      = ∑ g : γ → κ, ∏ c, if h (g c) = o c then ν c (g c) else 0 :=
    fun o => Fintype.prod_sum fun c k => if h k = o c then ν c k else 0
  simp_rw [e, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_eq_single fun c => h (g c)]
  · simp
  · intro o ho
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ho
    rw [prod_eq_zero (mem_univ c), zero_mul]
    exact ite_eq_right fun e => hc e.symm

/-- The weight of one bit. -/
def bw (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

lemma Ex_eq_bw (p : ℝ) (F : (γ → Bool) → ℝ) : Ex p F = ∑ ξ, (∏ c, bw p (ξ c)) * F ξ := rfl

/-- Three independent samples as one sample of triples. -/
lemma Ex_three (p q r : ℝ) (G : (γ → Bool) → (γ → Bool) → (γ → Bool) → ℝ) :
    Ex p (fun a => Ex q (fun b => Ex r (fun d => G a b d)))
      = ∑ g : γ → Bool × Bool × Bool,
          (∏ c, bw p (g c).1 * bw q (g c).2.1 * bw r (g c).2.2)
            * G (fun c => (g c).1) (fun c => (g c).2.1) (fun c => (g c).2.2) := by
  let φ : (γ → Bool) × (γ → Bool) × (γ → Bool) ≃ (γ → Bool × Bool × Bool) :=
    { toFun := fun x c => (x.1 c, x.2.1 c, x.2.2 c)
      invFun := fun g => (fun c => (g c).1, fun c => (g c).2.1, fun c => (g c).2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv φ (fun x => (∏ c, bw p (x.1 c) * bw q (x.2.1 c) * bw r (x.2.2 c))
    * G x.1 x.2.1 x.2.2) _ fun _ => rfl]
  simp only [Fintype.sum_prod_type, Ex_eq_bw, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib]
  ring

/-- The sample obtained by resampling the bits selected by `R`. -/
def resample (X R Z : γ → Bool) : γ → Bool := fun c => if R c then Z c else X c

/-- The union of two samples. -/
def union (U W : γ → Bool) : γ → Bool := fun c => U c || W c

/-- Resampling has the law of two unions with a common part. -/
lemma resample_coupling {p θ : ℝ} (h : θ * p ≠ 1) (F : (γ → Bool) → (γ → Bool) → ℝ) :
    Ex p (fun X => Ex θ (fun R => Ex p (fun Z => F X (resample X R Z))))
      = Ex ((p - θ * p) / (1 - θ * p)) (fun U => Ex (θ * p) (fun W => Ex (θ * p) (fun W' =>
          F (union U W) (union U W')))) := by
  rw [Ex_three p θ p (fun X R Z => F X (resample X R Z)),
    Ex_three _ (θ * p) (θ * p) (fun U W W' => F (union U W) (union U W'))]
  let G : (γ → Bool × Bool) → ℝ := fun o => F (fun c => (o c).1) (fun c => (o c).2)
  have a := sum_prod_map (γ := γ) (fun _ (k : Bool × Bool × Bool) => bw p k.1 * bw θ k.2.1
    * bw p k.2.2) (fun k => (k.1, if k.2.1 then k.2.2 else k.1)) G
  have b := sum_prod_map (γ := γ) (fun _ (k : Bool × Bool × Bool) =>
    bw ((p - θ * p) / (1 - θ * p)) k.1 * bw (θ * p) k.2.1
    * bw (θ * p) k.2.2) (fun k => (k.1 || k.2.1, k.1 || k.2.2)) G
  refine a.trans (Eq.trans ?_ b.symm)
  refine sum_congr rfl fun o _ => ?_
  congr 1
  refine prod_congr rfl fun c _ => ?_
  have h' : 1 - θ * p ≠ 0 := sub_ne_zero.2 h.symm
  set r := (p - θ * p) / (1 - θ * p) with hr
  have hr' : r * (1 - θ * p) = p - θ * p := by rw [hr, div_mul_cancel₀ _ h']
  clear_value r
  obtain ⟨x, y⟩ := o c
  cases x <;> cases y <;> simp [Fintype.sum_prod_type, bw, Prod.ext_iff]
  · linear_combination (1 - θ * p) * hr'
  · linear_combination (θ * p) * hr'
  · linear_combination (θ * p) * hr'
  · linear_combination (-(1 + θ * p)) * hr'

/-! ### Small facts -/

lemma Ex_one (F : (γ → Bool) → ℝ) : Ex 1 F = F (fun _ => true) := by
  unfold Ex
  rw [Fintype.sum_eq_single fun _ => true]
  · simp [wt]
  · intro ξ hξ
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hξ
    have : wt 1 ξ = 0 := by
      refine prod_eq_zero (mem_univ c) ?_
      cases h : ξ c
      · simp
      · exact (hc h).elim
    rw [this, zero_mul]

lemma card_le_one_of_all {f : Sym2 V → γ} {S : Finset V} (h : IsIndep f (fun _ => true) S) :
    S.card ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  by_contra hne
  exact absurd (h a ha b hb hne) (by simp)

lemma Ex_cauchy {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (f g : (ι → Bool) → ℝ) :
    (Ex p fun ξ => f ξ * g ξ) ^ 2 ≤ (Ex p fun ξ => f ξ ^ 2) * Ex p fun ξ => g ξ ^ 2 := by
  unfold Ex
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ξ _ => ?_) (fun ξ _ => ?_)
    fun ξ _ => le_of_eq (by ring)
  · exact mul_nonneg (wt_nonneg h0 h1 ξ) (sq_nonneg _)
  · exact mul_nonneg (wt_nonneg h0 h1 ξ) (sq_nonneg _)

lemma rate_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ rate t := mul_nonneg ht (sq_nonneg _)

lemma rate_one_le {f : ℝ} (hf : 1 ≤ f) : 1 ≤ weightConst * rate f := by
  have := mul_le_mul weightConst_ge (rate_ge hf) (by norm_num) weightConst_pos.le
  linarith

/-! ### Overlap -/

/-- The marginal selection probabilities of one side of the coupling have bounded square sum. -/
lemma marginal_sq_le (f : Sym2 V → γ) {Δ : ℕ} (hΔ : 0 < Δ) (hf : LocalDegreeLE f Δ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (I : (γ → Bool) → Finset V) (hI : ∀ ξ, IsIndep f ξ (I ξ))
    (U : γ → Bool) :
    ∑ v, (Ex q fun W => if v ∈ I (union U W) then (1:ℝ) else 0) ^ 2
      ≤ weightConst * rate (Δ / q) := by
  set b : V → ℝ := fun v => Ex q fun W => if v ∈ I (union U W) then (1:ℝ) else 0 with hb
  have b0 : ∀ v, 0 ≤ b v := fun v =>
    Ex_nonneg hq0.le hq1 fun _ => by split <;> norm_num
  set S := ∑ v, b v ^ 2 with hS
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have e : S = Ex q fun W => ∑ v ∈ I (union U W), |b v| := by
    have : ∀ W : γ → Bool, ∑ v ∈ I (union U W), |b v|
        = ∑ v, b v * (if v ∈ I (union U W) then (1:ℝ) else 0) := by
      intro W
      simp only [mul_ite, mul_one, mul_zero]
      rw [sum_ite_mem, univ_inter]
      exact sum_congr rfl fun v _ => abs_of_nonneg (b0 v)
    simp_rw [this]
    rw [Ex_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [Ex_const_mul, sq]
  have le : S ≤ Ex q fun W => weight f W b := by
    refine e.le.trans (Ex_mono hq0.le hq1 fun W => le_weight ?_ b)
    refine (hI (union U W)).mono fun c hc => ?_
    simp [union, hc]
  have main := weight_sq_le f hΔ hf hq0 hq1 b
  have jen := pow_Ex_le (p := q) hq0.le hq1 (f := fun W => weight f W b)
    (fun W => weight_nonneg f W b) 2
  have : S ^ 2 ≤ weightConst * rate (Δ / q) * S :=
    (pow_le_pow_left₀ S0 le 2).trans (jen.trans main)
  rcases S0.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg weightConst_pos.le (rate_nonneg (by positivity))
  · rw [sq] at this
    exact le_of_mul_le_mul_right this h

/-- **Overlap of arbitrary selections.** Resample every colour bit with probability `θ`.  Any two
rules choosing an independent set from their own sample have expected overlap
`O((Δ/(θp)) log² (2Δ/(θp)))`, with no dependence on the number of vertices. -/
theorem overlap_resample (f : Sym2 V → γ) {Δ : ℕ} (hΔ : 0 < Δ) (hf : LocalDegreeLE f Δ)
    {p θ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (I J : (γ → Bool) → Finset V) (hI : ∀ ξ, IsIndep f ξ (I ξ)) (hJ : ∀ ξ, IsIndep f ξ (J ξ)) :
    Ex p (fun X => Ex θ (fun R => Ex p (fun Z => ((I X ∩ J (resample X R Z)).card : ℝ))))
      ≤ weightConst * rate (Δ / (θ * p)) := by
  have q0 : 0 < θ * p := mul_pos hθ0 hp0
  have q1 : θ * p ≤ 1 := (mul_le_mul hθ1 hp1 hp0.le zero_le_one).trans (one_mul _).le
  have t1 : 1 ≤ (Δ:ℝ) / (θ * p) := by
    rw [le_div_iff₀ q0, one_mul]
    exact q1.trans (by exact_mod_cast hΔ)
  rcases hp1.eq_or_lt with hp | hp
  · subst hp
    refine le_trans ?_ (rate_one_le t1)
    rw [Ex_one]
    refine (Ex_mono hθ0.le hθ1 (g := fun _ => (1:ℝ)) fun R => ?_).trans_eq (Ex_const _ _)
    rw [Ex_one]
    exact_mod_cast (card_le_card inter_subset_left).trans (card_le_one_of_all (hI _))
  have qlt : θ * p < 1 := lt_of_le_of_lt (mul_le_of_le_one_left hp0.le hθ1) hp
  set r := (p - θ * p) / (1 - θ * p) with hr
  have r0 : 0 ≤ r := by
    refine div_nonneg ?_ (by linarith)
    have := mul_le_of_le_one_left hp0.le hθ1
    linarith
  have r1 : r ≤ 1 := by
    rw [hr, div_le_one (by linarith)]
    linarith
  rw [resample_coupling qlt.ne (fun X Y => ((I X ∩ J Y).card : ℝ)), ← hr]
  refine (Ex_mono r0 r1 (g := fun _ => weightConst * rate (Δ / (θ * p))) fun U => ?_).trans_eq
    (Ex_const _ _)
  set b : V → ℝ := fun v => Ex (θ * p) fun W => if v ∈ I (union U W) then (1:ℝ) else 0 with hb
  set b' : V → ℝ := fun v => Ex (θ * p) fun W => if v ∈ J (union U W) then (1:ℝ) else 0 with hb'
  have e : Ex (θ * p) (fun W => Ex (θ * p) fun W' => ((I (union U W) ∩ J (union U W')).card : ℝ))
      = ∑ v, b v * b' v := by
    have card : ∀ W W' : γ → Bool, ((I (union U W) ∩ J (union U W')).card : ℝ)
        = ∑ v, (if v ∈ I (union U W) then (1:ℝ) else 0)
            * (if v ∈ J (union U W') then (1:ℝ) else 0) := by
      intro W W'
      have : ∀ v, (if v ∈ I (union U W) then (1:ℝ) else 0)
          * (if v ∈ J (union U W') then (1:ℝ) else 0)
          = if v ∈ I (union U W) ∩ J (union U W') then 1 else 0 := by
        intro v
        by_cases h1 : v ∈ I (union U W) <;> by_cases h2 : v ∈ J (union U W') <;> simp [h1, h2]
      simp_rw [this]
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    simp_rw [card]
    have inner : ∀ W : γ → Bool, Ex (θ * p) (fun W' => ∑ v,
        (if v ∈ I (union U W) then (1:ℝ) else 0) * (if v ∈ J (union U W') then (1:ℝ) else 0))
        = ∑ v, (if v ∈ I (union U W) then (1:ℝ) else 0) * b' v := by
      intro W
      rw [Ex_sum]
      exact sum_congr rfl fun v _ => Ex_const_mul _ _ _
    simp_rw [inner]
    rw [Ex_sum]
    exact sum_congr rfl fun v _ => Ex_mul_const _ _ _
  rw [e]
  have h1 := marginal_sq_le f hΔ hf q0 q1 I hI U
  have h2 := marginal_sq_le f hΔ hf q0 q1 J hJ U
  set C := weightConst * rate (Δ / (θ * p)) with hC
  have C0 : 0 ≤ C := mul_nonneg weightConst_pos.le (rate_nonneg (by positivity))
  refine (pow_le_pow_iff_left₀ (sum_nonneg fun v _ => mul_nonneg
    (Ex_nonneg q0.le q1 fun _ => by split <;> norm_num)
    (Ex_nonneg q0.le q1 fun _ => by split <;> norm_num)) C0 two_ne_zero).1 ?_
  refine (sum_mul_sq_le_sq_mul_sq univ b b').trans ?_
  rw [sq C]
  exact mul_le_mul h1 h2 (sum_nonneg fun _ _ => sq_nonneg _) C0

/-! ### Polynomial scores -/

/-- A polynomial in the centred bits, given by its coefficients. -/
def poly (p : ℝ) (coef : Finset γ → ℝ) (ξ : γ → Bool) : ℝ :=
  ∑ T, coef T * ∏ c ∈ T, (bit (ξ c) - p)

/-- Centred monomials are orthogonal. -/
lemma Ex_monomial (p : ℝ) (T T' : Finset γ) :
    Ex p (fun ξ : γ → Bool => (∏ c ∈ T, (bit (ξ c) - p)) * ∏ c ∈ T', (bit (ξ c) - p))
      = if T = T' then (p * (1 - p)) ^ T.card else 0 := by
  have e : ∀ ξ : γ → Bool, (∏ c ∈ T, (bit (ξ c) - p)) * ∏ c ∈ T', (bit (ξ c) - p)
      = ∏ c, (if c ∈ T then bit (ξ c) - p else 1) * (if c ∈ T' then bit (ξ c) - p else 1) := by
    intro ξ
    rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter]
  simp_rw [e]
  rw [Ex_prod p (fun c b => (if c ∈ T then bit b - p else 1) * (if c ∈ T' then bit b - p else 1))]
  have t : bit true = 1 := rfl
  have f : bit false = 0 := rfl
  simp only [t, f]
  split_ifs with h
  · subst h
    have : ∀ c : γ, (p * ((if c ∈ T then 1 - p else 1) * (if c ∈ T then 1 - p else 1))
        + (1 - p) * ((if c ∈ T then 0 - p else 1) * (if c ∈ T then 0 - p else 1)))
        = if c ∈ T then p * (1 - p) else 1 := by
      intro c; split <;> ring
    simp_rw [this]
    rw [prod_ite_mem, univ_inter, prod_const]
  · have : ∃ c, ¬ (c ∈ T ↔ c ∈ T') := by
      by_contra hc
      push Not at hc
      exact h (Finset.ext hc)
    obtain ⟨c, hc⟩ := this
    refine prod_eq_zero (mem_univ c) ?_
    by_cases h1 : c ∈ T <;> by_cases h2 : c ∈ T'
    · exact (hc (iff_of_true h1 h2)).elim
    · simp only [h1, h2, ite_true, ite_false]; ring
    · simp only [h1, h2, ite_true, ite_false]; ring
    · exact (hc (iff_of_false h1 h2)).elim

lemma Ex_poly_sq (p : ℝ) (coef : Finset γ → ℝ) :
    Ex p (fun ξ => poly p coef ξ ^ 2) = ∑ T, coef T ^ 2 * (p * (1 - p)) ^ T.card := by
  have e : ∀ ξ : γ → Bool, poly p coef ξ ^ 2 = ∑ T, ∑ T', coef T * coef T'
      * ((∏ c ∈ T, (bit (ξ c) - p)) * ∏ c ∈ T', (bit (ξ c) - p)) := by
    intro ξ
    rw [sq, poly, sum_mul_sum]
    exact sum_congr rfl fun T _ => sum_congr rfl fun T' _ => by ring
  simp_rw [e]
  rw [Ex_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [Ex_sum]
  have : ∀ T', Ex p (fun ξ : γ → Bool => coef T * coef T'
      * ((∏ c ∈ T, (bit (ξ c) - p)) * ∏ c ∈ T', (bit (ξ c) - p)))
      = if T = T' then coef T * coef T' * (p * (1 - p)) ^ T.card else 0 := by
    intro T'
    rw [Ex_const_mul, Ex_monomial, mul_ite, mul_zero]
  simp_rw [this]
  rw [sum_ite_eq univ T, ite_eq_left (mem_univ _), sq]

/-- The common part `U` sees a centred monomial of the union with a constant factor. -/
lemma Ex_union_monomial {p q r : ℝ} (hr : r + q - r * q = p) (hp : p ≠ 0) (T : Finset γ)
    (G : (γ → Bool) → ℝ) :
    Ex r (fun U => Ex q (fun W => (∏ c ∈ T, (bit (U c) - r)) * G (union U W)))
      = (r / p) ^ T.card * Ex p (fun X => (∏ c ∈ T, (bit (X c) - p)) * G X) := by
  have two : Ex r (fun U => Ex q (fun W => (∏ c ∈ T, (bit (U c) - r)) * G (union U W)))
      = ∑ g : γ → Bool × Bool,
          (∏ c, bw r (g c).1 * bw q (g c).2 * (if c ∈ T then bit (g c).1 - r else 1))
            * G (fun c => (g c).1 || (g c).2) := by
    let φ : (γ → Bool) × (γ → Bool) ≃ (γ → Bool × Bool) :=
      (Equiv.arrowProdEquivProdArrow γ (fun _ => Bool) (fun _ => Bool)).symm
    rw [← Fintype.sum_equiv φ (fun x => (∏ c, bw r (x.1 c) * bw q (x.2 c)
      * (if c ∈ T then bit (x.1 c) - r else 1)) * G (union x.1 x.2)) _ fun _ => rfl]
    simp only [Fintype.sum_prod_type, Ex_eq_bw, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_ite_mem, univ_inter]
    ring
  rw [two, sum_prod_map (fun c (k : Bool × Bool) => bw r k.1 * bw q k.2
      * (if c ∈ T then bit k.1 - r else 1)) (fun k => k.1 || k.2) G]
  have rhs : (r / p) ^ T.card * Ex p (fun X => (∏ c ∈ T, (bit (X c) - p)) * G X)
      = ∑ X : γ → Bool, (∏ c, bw p (X c) * (if c ∈ T then r / p * (bit (X c) - p) else 1)) * G X := by
    rw [Ex_eq_bw, mul_sum]
    refine sum_congr rfl fun X _ => ?_
    rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_mul_distrib, prod_const]
    ring
  rw [rhs]
  refine sum_congr rfl fun o _ => ?_
  congr 1
  refine prod_congr rfl fun c _ => ?_
  have t : bit true = 1 := rfl
  have f : bit false = 0 := rfl
  have h1 : 1 - p = (1 - r) * (1 - q) := by rw [← hr]; ring
  cases o c
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, bw, Bool.or_true,
      Bool.or_false, Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false,
      zero_add, t, f, h1]
    split <;> field_simp; ring
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, bw, Bool.or_true,
      Bool.or_false, Bool.false_eq_true, ite_true, ite_false, add_zero, t, f]
    split
    · have : p * (r / p * (1 - p)) = r * (1 - p) := by field_simp
      rw [this, h1]; ring
    · rw [← hr]; ring

/-- **Polynomial scores.** If every coordinate of `g` is a polynomial of degree at most `D` in the
colour bits, then the largest total score of an independent set of the sampled graph has second
moment at most `C B(Δ(D+1)/p) E‖g‖²`. -/
theorem polynomial_scores (f : Sym2 V → γ) {Δ : ℕ} (hΔ : 0 < Δ) (hf : LocalDegreeLE f Δ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (D : ℕ) (coef : V → Finset γ → ℝ)
    (hdeg : ∀ v T, D < T.card → coef v T = 0) :
    Ex p (fun X => weight f X (fun v => poly p (coef v) X) ^ 2)
      ≤ 3 * weightConst * rate (Δ * (D + 1) / p)
          * Ex p (fun X => ∑ v, poly p (coef v) X ^ 2) := by
  have hΔ1 : (1:ℝ) ≤ Δ := by exact_mod_cast hΔ
  have t1 : 1 ≤ (Δ:ℝ) * (D + 1) / p := by
    rw [le_div_iff₀ hp0, one_mul]
    exact hp1.trans (one_le_mul_of_one_le_of_one_le hΔ1
      (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have C0 : 0 ≤ weightConst * rate (Δ * (D + 1) / p) :=
    mul_nonneg weightConst_pos.le (rate_nonneg (by positivity))
  have E0 : 0 ≤ Ex p (fun X => ∑ v, poly p (coef v) X ^ 2) :=
    Ex_nonneg hp0.le hp1 fun _ => sum_nonneg fun _ _ => sq_nonneg _
  rcases hp1.eq_or_lt with hp | hp
  · subst hp
    rw [Ex_one, Ex_one] at *
    refine le_trans ?_ (le_mul_of_one_le_left E0 (show (1:ℝ) ≤ 3 * weightConst
      * rate (Δ * (D + 1) / 1) by linarith [rate_one_le t1]))
    obtain ⟨S, hS, h⟩ := exists_weight f (fun _ => true) (fun v => poly 1 (coef v) fun _ => true)
    rw [← h]
    rcases S.eq_empty_or_nonempty with he | ⟨v, hv⟩
    · rw [he, sum_empty, zero_pow two_ne_zero]; exact E0
    have : S = {v} := eq_singleton_iff_unique_mem.2
      ⟨hv, fun w hw => card_le_one.1 (card_le_one_of_all hS) w hw v hv⟩
    rw [this, sum_singleton, sq_abs]
    exact single_le_sum (f := fun v => poly 1 (coef v) (fun _ => true) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ v)
  rcases Nat.eq_zero_or_pos D with hD | hD
  · have const : ∀ (v : V) (X : γ → Bool), poly p (coef v) X = coef v ∅ := by
      intro v X
      unfold poly
      rw [Fintype.sum_eq_single ∅, prod_empty, mul_one]
      intro T hT
      rw [hdeg v T (by rw [hD]; exact card_pos.2 (nonempty_iff_ne_empty.2 hT)), zero_mul]
    simp only [const]
    rw [Ex_const]
    have := weight_sq_le f hΔ hf hp0 hp1 (fun v => coef v ∅)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    have e : (Δ:ℝ) * (D + 1) / p = Δ / p := by rw [hD]; simp
    rw [e] at C0 ⊢
    linarith
  -- the coupling with `θ = 1 / (D + 1)`
  set θ : ℝ := 1 / (D + 1) with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ < 1 := by
    rw [hθ, div_lt_one (by positivity)]
    have : (1:ℝ) ≤ D := by exact_mod_cast hD
    linarith
  set q := θ * p with hq
  have q0 : 0 < q := mul_pos θ0 hp0
  have qp : q < p := mul_lt_of_lt_one_left hp0 θ1
  have q1 : q < 1 := qp.trans hp
  set r := (p - q) / (1 - q) with hr
  have r0 : 0 < r := div_pos (by linarith) (by linarith)
  have r1 : r < 1 := by
    rw [hr, div_lt_one (by linarith)]
    linarith
  have rq : r + q - r * q = p := by
    have : 1 - q ≠ 0 := by linarith
    rw [hr]; field_simp; ring
  have eqt : (Δ:ℝ) / q = Δ * (D + 1) / p := by
    rw [hq, hθ]; field_simp
  set κ := r / p with hκ
  have κ0 : 0 < κ := div_pos r0 hp0
  set H : V → (γ → Bool) → ℝ := fun v => poly r (fun T => coef v T / κ ^ T.card) with hH
  -- the conditional expectation identity
  have cond : ∀ (v : V) (G : (γ → Bool) → ℝ),
      Ex r (fun U => Ex q (fun W => H v U * G (union U W)))
        = Ex p (fun X => poly p (coef v) X * G X) := by
    intro v G
    have lhs : ∀ U W : γ → Bool, H v U * G (union U W)
        = ∑ T, coef v T / κ ^ T.card * ((∏ c ∈ T, (bit (U c) - r)) * G (union U W)) := by
      intro U W
      simp only [hH, poly]
      rw [sum_mul]
      exact sum_congr rfl fun T _ => by ring
    have rhs : ∀ X : γ → Bool, poly p (coef v) X * G X
        = ∑ T, coef v T * ((∏ c ∈ T, (bit (X c) - p)) * G X) := by
      intro X
      unfold poly
      rw [sum_mul]
      exact sum_congr rfl fun T _ => by ring
    simp_rw [lhs, rhs, Ex_sum, Ex_const_mul]
    refine sum_congr rfl fun T _ => ?_
    have h := Ex_union_monomial rq hp0.ne' T G
    simp_rw [Ex_const_mul] at h
    rw [h, ← hκ]
    have : κ ^ T.card ≠ 0 := (pow_pos κ0 _).ne'
    field_simp
  -- the norm of `H`
  have normH : ∀ v, Ex r (fun U => H v U ^ 2)
      ≤ Real.exp 1 * Ex p (fun X => poly p (coef v) X ^ 2) := by
    intro v
    simp only [hH]
    rw [Ex_poly_sq, Ex_poly_sq, mul_sum]
    refine sum_le_sum fun T _ => ?_
    by_cases hT : D < T.card
    · simp [hdeg v T hT]
    have ratio : r * (1 - r) / κ ^ 2 = (p * (1 - p)) * (1 + 1 / D) := by
      have d0 : (D:ℝ) ≠ 0 := by
        have : (0:ℝ) < D := by exact_mod_cast hD
        positivity
      have e1 : 1 - r = (1 - p) / (1 - q) := by
        have : 1 - q ≠ 0 := by linarith
        rw [eq_div_iff this, ← rq]; ring
      have e2 : r * (1 - q) = p * (D / (D + 1)) := by
        have : 1 - q ≠ 0 := by linarith
        rw [hr, div_mul_cancel₀ _ this, hq, hθ]
        field_simp; ring
      have e3 : r * (1 - r) / κ ^ 2 = p ^ 2 * (1 - p) / (r * (1 - q)) := by
        rw [e1, hκ]
        have a := r0.ne'
        have b := hp0.ne'
        have : 1 - q ≠ 0 := by linarith
        clear_value r q
        field_simp
      rw [e3, e2]
      have a := hp0.ne'
      field_simp
    have pow1 : (1 + 1 / (D:ℝ)) ^ T.card ≤ Real.exp 1 := by
      have d0 : (0:ℝ) < D := by exact_mod_cast hD
      have b1 : (1:ℝ) ≤ 1 + 1 / D := le_add_of_nonneg_right (by positivity)
      refine (pow_le_pow_right₀ b1 (not_lt.1 hT)).trans ?_
      have : 1 + 1 / (D:ℝ) ≤ Real.exp (1 / D) := by
        rw [add_comm]; exact Real.add_one_le_exp _
      refine (pow_le_pow_left₀ (le_trans zero_le_one b1) this D).trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1; field_simp
    have e : (coef v T / κ ^ T.card) ^ 2 * (r * (1 - r)) ^ T.card
        = coef v T ^ 2 * (p * (1 - p)) ^ T.card * (1 + 1 / (D:ℝ)) ^ T.card := by
      have h1 : (coef v T / κ ^ T.card) ^ 2 * (r * (1 - r)) ^ T.card
          = coef v T ^ 2 * (r * (1 - r) / κ ^ 2) ^ T.card := by
        rw [div_pow (coef v T), div_pow (r * (1 - r)), ← pow_mul, ← pow_mul, mul_comm T.card 2]
        ring
      rw [h1, ratio, mul_pow, mul_assoc]
    rw [e, mul_comm (Real.exp 1)]
    refine mul_le_mul_of_nonneg_left pow1 (mul_nonneg (sq_nonneg _) (pow_nonneg ?_ _))
    exact mul_nonneg hp0.le (by linarith)
  -- conditional Jensen
  set Wg : (γ → Bool) → ℝ := fun X => weight f X (fun v => poly p (coef v) X) with hWg
  have Wg0 : ∀ X, 0 ≤ Wg X := fun X => weight_nonneg _ _ _
  choose S hS hSw using fun X => exists_weight f X (fun v => poly p (coef v) X)
  set sgn : V → (γ → Bool) → ℝ := fun v X => if 0 ≤ poly p (coef v) X then 1 else -1 with hsgn
  have sabs : ∀ v X, sgn v X * poly p (coef v) X = |poly p (coef v) X| := by
    intro v X
    simp only [hsgn]
    split
    · next h => rw [one_mul, abs_of_nonneg h]
    · next h => rw [neg_one_mul, abs_of_neg (not_le.1 h)]
  set G : V → (γ → Bool) → ℝ := fun v X => (if v ∈ S X then sgn v X else 0) * Wg X with hG
  have sumG : ∀ (X : γ → Bool) (a : V → ℝ),
      ∑ v, a v * G v X = (∑ v ∈ S X, sgn v X * a v) * Wg X := by
    intro X a
    rw [sum_mul]
    have : ∀ v, a v * G v X = if v ∈ S X then sgn v X * a v * Wg X else 0 := by
      intro v
      simp only [hG]
      split <;> ring
    simp_rw [this]
    rw [sum_ite_mem, univ_inter]
  have sq_eq : Ex p (fun X => Wg X ^ 2) = Ex p (fun X => ∑ v, poly p (coef v) X * G v X) := by
    congr 1
    funext X
    rw [sumG X (fun v => poly p (coef v) X), sq]
    congr 1
    rw [sum_congr rfl fun v _ => sabs v X]
    exact (hSw X).symm
  have transfer : Ex p (fun X => ∑ v, poly p (coef v) X * G v X)
      = Ex r (fun U => Ex q (fun W => ∑ v, H v U * G v (union U W))) := by
    rw [Ex_sum]
    have : ∀ U : γ → Bool, Ex q (fun W => ∑ v, H v U * G v (union U W))
        = ∑ v, Ex q (fun W => H v U * G v (union U W)) := fun U => Ex_sum _ _ _
    simp_rw [this]
    rw [Ex_sum]
    exact sum_congr rfl fun v _ => (cond v (G v)).symm
  -- bound the right side
  set Y : (γ → Bool) → (γ → Bool) → ℝ := fun U W => weight f (union U W) (fun v => H v U) with hY
  have Y0 : ∀ U W, 0 ≤ Y U W := fun U W => weight_nonneg _ _ _
  have le : Ex p (fun X => Wg X ^ 2)
      ≤ Ex r (fun U => Ex q (fun W => Y U W * Wg (union U W))) := by
    rw [sq_eq, transfer]
    refine Ex_mono r0.le r1.le fun U => Ex_mono q0.le q1.le fun W => ?_
    rw [sumG (union U W) (fun v => H v U)]
    refine mul_le_mul_of_nonneg_right ?_ (Wg0 _)
    refine le_trans (sum_le_sum fun v _ => ?_) (le_weight (hS (union U W)) (fun v => H v U))
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have : |sgn v (union U W)| = 1 := by
      simp only [hsgn]; split <;> simp
    rw [this, one_mul]
  -- Cauchy-Schwarz over the pair
  have cs : (Ex r (fun U => Ex q (fun W => Y U W * Wg (union U W)))) ^ 2
      ≤ Ex r (fun U => Ex q (fun W => Y U W ^ 2))
        * Ex r (fun U => Ex q (fun W => Wg (union U W) ^ 2)) := by
    set a : (γ → Bool) → ℝ := fun U => Ex q (fun W => Y U W ^ 2) with ha
    set b : (γ → Bool) → ℝ := fun U => Ex q (fun W => Wg (union U W) ^ 2) with hb
    have a0 : ∀ U, 0 ≤ a U := fun U => Ex_nonneg q0.le q1.le fun _ => sq_nonneg _
    have b0 : ∀ U, 0 ≤ b U := fun U => Ex_nonneg q0.le q1.le fun _ => sq_nonneg _
    have pt : ∀ U, Ex q (fun W => Y U W * Wg (union U W)) ≤ √(a U) * √(b U) := by
      intro U
      rw [← Real.sqrt_mul (a0 U)]
      exact Real.le_sqrt_of_sq_le (Ex_cauchy q0.le q1.le _ _)
    have h1 := pow_le_pow_left₀ (n := 2) (Ex_nonneg r0.le r1.le fun U =>
      Ex_nonneg q0.le q1.le fun W => mul_nonneg (Y0 U W) (Wg0 _)) (Ex_mono r0.le r1.le pt)
    refine h1.trans ((Ex_cauchy r0.le r1.le _ _).trans_eq ?_)
    congr 1 <;> congr 1 <;> funext U
    · exact Real.sq_sqrt (a0 U)
    · exact Real.sq_sqrt (b0 U)
  have back : Ex r (fun U => Ex q (fun W => Wg (union U W) ^ 2)) = Ex p (fun X => Wg X ^ 2) := by
    have := Ex_union_monomial rq hp0.ne' ∅ (fun X => Wg X ^ 2)
    simpa using this
  have Ybound : Ex r (fun U => Ex q (fun W => Y U W ^ 2))
      ≤ weightConst * rate (Δ * (D + 1) / p)
          * (Real.exp 1 * Ex p (fun X => ∑ v, poly p (coef v) X ^ 2)) := by
    have each : ∀ U : γ → Bool, Ex q (fun W => Y U W ^ 2)
        ≤ weightConst * rate (Δ * (D + 1) / p) * ∑ v, H v U ^ 2 := by
      intro U
      rw [← eqt]
      refine (Ex_mono q0.le q1.le fun W => ?_).trans
        (weight_sq_le f hΔ hf q0 q1.le (fun v => H v U))
      refine pow_le_pow_left₀ (Y0 U W) (weight_mono (fun c hc => ?_) _) 2
      simp [union, hc]
    refine (Ex_mono r0.le r1.le each).trans ?_
    rw [Ex_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ C0
    rw [Ex_sum, Ex_sum, mul_sum]
    exact sum_le_sum fun v _ => normH v
  set M := Ex p (fun X => Wg X ^ 2) with hM
  have M0 : 0 ≤ M := Ex_nonneg hp0.le hp1 fun _ => sq_nonneg _
  have final : M ≤ Ex r (fun U => Ex q (fun W => Y U W ^ 2)) := by
    have h1 := (pow_le_pow_left₀ M0 le 2).trans cs
    rw [back] at h1
    rcases M0.eq_or_lt with h | h
    · rw [← h]
      exact Ex_nonneg r0.le r1.le fun U => Ex_nonneg q0.le q1.le fun _ => sq_nonneg _
    · rw [sq] at h1
      exact le_of_mul_le_mul_right h1 h
  -- the factor `e` is absorbed
  refine final.trans (Ybound.trans ?_)
  have e3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e3 E0) C0
  refine this.trans_eq ?_
  ring

/-- A large independent set among the vertices with large score is improbable. -/
theorem polynomial_scores_probability (f : Sym2 V → γ) {Δ : ℕ} (hΔ : 0 < Δ)
    (hf : LocalDegreeLE f Δ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (D : ℕ)
    (coef : V → Finset γ → ℝ) (hdeg : ∀ v T, D < T.card → coef v T = 0) {γ₀ k : ℝ} (hk : 0 < k)
    (hnorm : Ex p (fun X => ∑ v, poly p (coef v) X ^ 2) ≤ γ₀ * k) :
    Pr p (fun X => ∃ S : Finset V, IsIndep f X S ∧ (∀ v ∈ S, 1 ≤ |poly p (coef v) X|) ∧
        k ≤ S.card)
      ≤ 3 * weightConst * γ₀ / k * rate (Δ * (D + 1) / p) := by
  classical
  have main := polynomial_scores f hΔ hf hp0 hp1 D coef hdeg
  set W : (γ → Bool) → ℝ := fun X => weight f X (fun v => poly p (coef v) X) with hW
  have pt : ∀ X : γ → Bool, (if (∃ S : Finset V, IsIndep f X S ∧
        (∀ v ∈ S, 1 ≤ |poly p (coef v) X|) ∧ k ≤ S.card) then (1:ℝ) else 0)
      ≤ (k ^ 2)⁻¹ * W X ^ 2 := by
    intro X
    split_ifs with h
    swap
    · exact mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (sq_nonneg _)
    · obtain ⟨S, hS, h1, hk'⟩ := h
      have h2 : k ≤ W X := by
        refine hk'.trans (le_trans ?_ (le_weight hS _))
        have := sum_le_sum h1
        simpa using this
      rw [inv_mul_eq_div, one_le_div (by positivity)]
      exact pow_le_pow_left₀ hk.le h2 2
  have C0 : 0 ≤ 3 * weightConst * rate (Δ * (D + 1) / p) :=
    mul_nonneg (mul_nonneg (by norm_num) weightConst_pos.le) (rate_nonneg (by positivity))
  unfold Pr
  refine (Ex_mono hp0.le hp1 (g := fun X => (k ^ 2)⁻¹ * W X ^ 2) fun X =>
    le_trans (le_of_eq (by split_ifs <;> rfl)) (pt X)).trans ?_
  rw [Ex_const_mul]
  refine (mul_le_mul_of_nonneg_left (main.trans (mul_le_mul_of_nonneg_left hnorm C0))
    (inv_nonneg.2 (sq_nonneg _))).trans_eq ?_
  field_simp

/-- **A restriction on the Fourier expansion of every selection.** Let `g v` be the orthogonal
projection of `h · 1_{v ∈ I(X)}` onto polynomials of degree at most `D` (only the identity
`E g² = E[h 1_{v ∈ I} g]` of the projection is used).  Then `∑ E g_v² ≤ C B(Δ(D+1)/p) E h²`. -/
theorem selection_low_degree (f : Sym2 V → γ) {Δ : ℕ} (hΔ : 0 < Δ) (hf : LocalDegreeLE f Δ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (D : ℕ) (I : (γ → Bool) → Finset V)
    (hI : ∀ ξ, IsIndep f ξ (I ξ)) (h : (γ → Bool) → ℝ) (coef : V → Finset γ → ℝ)
    (hdeg : ∀ v T, D < T.card → coef v T = 0)
    (hproj : ∀ v, Ex p (fun X => poly p (coef v) X ^ 2)
      = Ex p (fun X => (if v ∈ I X then h X else 0) * poly p (coef v) X)) :
    ∑ v, Ex p (fun X => poly p (coef v) X ^ 2)
      ≤ 3 * weightConst * rate (Δ * (D + 1) / p) * Ex p (fun X => h X ^ 2) := by
  have main := polynomial_scores f hΔ hf hp0 hp1 D coef hdeg
  set M := ∑ v, Ex p (fun X => poly p (coef v) X ^ 2) with hM
  set W : (γ → Bool) → ℝ := fun X => weight f X (fun v => poly p (coef v) X) with hW
  set C := 3 * weightConst * rate (Δ * (D + 1) / p) with hC
  have C0 : 0 ≤ C :=
    mul_nonneg (mul_nonneg (by norm_num) weightConst_pos.le) (rate_nonneg (by positivity))
  have M0 : 0 ≤ M := sum_nonneg fun _ _ => Ex_nonneg hp0.le hp1 fun _ => sq_nonneg _
  have H0 : 0 ≤ Ex p (fun X => h X ^ 2) := Ex_nonneg hp0.le hp1 fun _ => sq_nonneg _
  have eM : Ex p (fun X => ∑ v, poly p (coef v) X ^ 2) = M := Ex_sum _ _ _
  rw [eM] at main
  have le : M ≤ Ex p (fun X => |h X| * W X) := by
    have e : M = Ex p (fun X => h X * ∑ v ∈ I X, poly p (coef v) X) := by
      rw [hM, sum_congr rfl fun v _ => hproj v, ← Ex_sum]
      congr 1
      funext X
      simp only [ite_mul, zero_mul]
      rw [sum_ite_mem, univ_inter, mul_sum]
    rw [e]
    refine Ex_mono hp0.le hp1 fun X => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (abs_sum_le_sum_abs _ _).trans (le_weight (hI X) _)
  have h1 := (pow_le_pow_left₀ M0 le 2).trans (Ex_cauchy hp0.le hp1 (fun X => |h X|) W)
  simp only [sq_abs] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left main H0)
  rcases M0.eq_or_lt with hz | hz
  · rw [← hz]; exact mul_nonneg C0 H0
  refine le_of_mul_le_mul_right ?_ hz
  rw [← sq]
  refine h2.trans_eq ?_
  ring

end RandomCayleyIndependence
