import GaussianModel.Foundations.CodesAndCurves.Divisors.VisibleSets

noncomputable section
namespace GaussianFoundations.Parts
open Filter Topology MeasureTheory Places Probe Set
variable {α X : Type} {Z : Flow} {t : Finset Z}

theorem measurable_choice {_ : MeasurableSpace X} {g : Z → X → ℝ} (m : ∀ τ, Measurable (g τ)) {σ : X → Z} (h : Measurable σ) (k : ∀ v, σ v ∈ t) :
    Measurable fun v => g (σ v) v := by
  classical
  simpa [indicator_apply, k] using t.measurable_sum fun τ _ => (m τ).indicator (h (measurableSet_singleton τ))

theorem exists_best {_ : MeasurableSpace X} {g : Z → X → ℝ} (m : ∀ τ, Measurable (g τ)) (n : t.Nonempty) :
    ∃ σ : X → Z, Measurable σ ∧ (∀ v, σ v ∈ t) ∧ ∀ v, ∀ τ ∈ t, g (σ v) v ≤ g τ v := by
  induction n using Finset.Nonempty.cons_induction with
  | singleton τ => exact ⟨fun _ => τ, by simp⟩
  | cons τ t _ _ ih =>
    obtain ⟨σ, h, k, l⟩ := ih
    exact ⟨fun v => if g τ v < g (σ v) v then τ else σ v, .ite (measurableSet_lt (m τ) (measurable_choice m h k)) measurable_const h,
      by grind, by grind⟩

theorem exists_greedy {Q : Type} (s : Finset α) (N : ℕ) (ok : Q → Prop) (d : α → Q → ℕ → ℝ) (m : α → ℝ)
    (h : ∀ a (u : ℕ → ℝ), ∃ q, ok q ∧ ∑ j ∈ .range N, u j * d a q j ≤ 0 ∧ ∀ j, |d a q j| ≤ m a) :
    ∃ q : α → Q, (∀ a, ok (q a)) ∧ ∑ j ∈ .range N, (1 / 2) ^ j * (∑ a ∈ s, d a (q a) j) ^ 2 ≤ 2 * ∑ a ∈ s, m a ^ 2 := by
  classical
  induction s using Finset.cons_induction with
  | empty => choose q o _ using (h · 0); exact ⟨q, o, by simp⟩
  | cons a s n ih =>
    obtain ⟨q, o, l⟩ := ih
    obtain ⟨r, o', k, b⟩ := h a fun j => 2 * (1 / 2) ^ j * ∑ a ∈ s, d a (q a) j
    refine ⟨Function.update q a r, fun c => by by_cases e : c = a <;> simp [*], ?_⟩
    have e j : ∑ c ∈ s, d c (Function.update q a r c) j = ∑ c ∈ s, d c (q c) j :=
      Finset.sum_congr rfl fun c m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m n)]
    have i := add_le_add (add_le_add l k) (mul_le_mul_of_nonneg_right (sum_geometric_two_le N) (sq_nonneg (m a)))
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at i
    simp only [Finset.sum_cons, e, Function.update_self]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (i.trans_eq (by ring))
    linarith [mul_le_mul_of_nonneg_left (sq_le_sq.2 ((b j).trans (le_abs_self _))) (show (0 : ℝ) ≤ (1 / 2) ^ j by positivity)]

variable {L : Lin} [World L] [Sheaves L] [Places L] {V : L.Div} {f : L.Place → ℝ} {G : Set L.Place}

structure Test (f : L.Place → ℝ) : Prop where
  measurable : Measurable f
  mem (v) : f v ∈ Icc 0 1

theorem Test.integrable (h : Test f) (V : L.Div) : Integrable fun v => order V v * f v :=
  (integrable_order V).mul_bdd (c := 1) h.1.aestronglyMeasurable (.of_forall fun v => (abs_of_nonneg (h.2 v).1).trans_le (h.2 v).2)

theorem Test.integral_mem (h : Test f) (p : 0 ≤ V) (G) : ∫ v in G, order V v * f v ∈ Icc 0 (ddeg V) :=
  have q v := mul_nonneg (order_nonneg V v) (h.2 v).1
  ⟨integral_nonneg q, (setIntegral_le_integral (h.integrable V) (.of_forall q)).trans <|
    (integral_mono (h.integrable V) (integrable_order V) fun v => mul_le_of_le_one_right (order_nonneg V v) (h.2 v).2).trans_eq (integral_order p)⟩

structure Choice (t : Finset Z) (q : Set L.Place × (L.Place → Z)) : Prop where
  given : Visible q.1
  offset : Measurable[visible L] q.2
  mem (v) : q.2 v ∈ t

theorem exists_choice (N : ℕ) (u : ℕ → ℝ) (ne : t.Nonempty) (p : 0 ≤ V) {g : ℕ → Z → L.Place → ℝ} (m : ∀ j τ, Measurable[visible L] (g j τ))
    (b : ∀ j τ v, g j τ v ∈ Icc 0 1) (e : MeasurableSet G) {σ : L.Place → Z} (h : Measurable σ) (k : ∀ v, σ v ∈ t) :
    ∃ q, Choice t q ∧ letI d j := (∫ v in q.1, order V v * g j (q.2 v) v) - ∫ v in G, order V v * g j (σ v) v
      ∑ j ∈ .range N, u j * d j ≤ 0 ∧ ∀ j, |d j| ≤ ddeg V := by
  let c τ v := ∑ j ∈ .range N, u j * g j τ v
  have n τ : Measurable[visible L] (c τ) := Finset.measurable_sum _ fun j _ => (m j τ).const_mul _
  obtain ⟨ρ, h', k', best⟩ := exists_best n ne
  have e' : Visible {v | c (ρ v) v < 0} := measurable_choice n h' k' measurableSet_Iio
  have test {σ : L.Place → Z} (h : Measurable σ) (k : ∀ v, σ v ∈ t) j : Test fun v => g j (σ v) v :=
    ⟨measurable_choice (fun τ => (m j τ).mono visible_le le_rfl) h k, fun _ => b ..⟩
  have sum {σ : L.Place → Z} (h : Measurable σ) (k : ∀ v, σ v ∈ t) {G} (e : MeasurableSet G) : Integrable (G.indicator fun v => order V v * c (σ v) v) ∧
      ∑ j ∈ .range N, u j * ∫ v in G, order V v * g j (σ v) v = ∫ v, G.indicator (fun v => order V v * c (σ v) v) v := by
    have i j (_ : j ∈ Finset.range N) := ((test h k j).integrable V).const_mul (u j)
    simp only [c, Finset.mul_sum, mul_left_comm (order V _), integral_indicator e, ← integral_const_mul]
    exact ⟨(integrable_finsetSum _ i).indicator e, (integral_finsetSum _ fun j l => (i j l).restrict).symm⟩
  have r := h'.mono visible_le le_rfl
  refine ⟨({v | c (ρ v) v < 0}, ρ), ⟨e', h', k'⟩, ?_, fun j => ?_⟩
  · simp only [mul_sub, Finset.sum_sub_distrib, sub_nonpos]
    rw [(sum h k e).2, (sum r k' e'.measurableSet).2]
    refine integral_mono (sum r k' e'.measurableSet).1 (sum h k e).1 fun v => ?_
    simp only [indicator_mul_right]
    have := best v _ (k v)
    classical exact mul_le_mul_of_nonneg_left (by simp only [indicator_apply, mem_ofPred_eq]; split_ifs <;> linarith) (order_nonneg V v)
  · have x := (test h k j).integral_mem p G
    have y := (test r k' j).integral_mem p {v | c (ρ v) v < 0}
    exact abs_sub_le_of_nonneg_of_le y.1 y.2 x.1 x.2

variable {b : Bounds Z} {A : Z → L.Sub Unit} (S : Spread b A α)

def mean (P : ℝ) (G : α → Set L.Place) (f : α → L.Place → ℝ) : ℝ := ∑ a ∈ S.s P, ∫ v in G a, order (S.V P a) v * f a v

theorem exists_choices {γ : Type} [Countable γ] [Nonempty γ] {g : γ → ℝ → α → Z → L.Place → ℝ} (m : ∀ j P a τ, Measurable[visible L] (g j P a τ))
    (b : ∀ j P a τ v, g j P a τ v ∈ Icc 0 1) {σ : ℝ → α → L.Place → Z} {t : ℝ → Finset Z} (n : ∀ P, (t P).Nonempty) (h : ∀ P a, Measurable (σ P a))
    (k : ∀ P a v, σ P a v ∈ t P) : ∃ q : ℝ → α → Set L.Place × (L.Place → Z), (∀ P a, Choice (t P) (q P a)) ∧ ∀ j, Tendsto (fun P =>
      mean S P (fun a => (q P a).1) (fun a v => g j P a ((q P a).2 v) v) - mean S P (S.given P) fun a v => g j P a (σ P a v) v) atTop (𝓝 0) := by
  obtain ⟨e, onto⟩ := exists_surjective_nat γ
  choose q c l using fun P : ℝ => exists_greedy (S.s P) ⌈P⌉₊ (Choice (t P)) (fun a q j => (∫ v in q.1, order (S.V P a) v * g (e j) P a (q.2 v) v) -
      ∫ v in S.given P a, order (S.V P a) v * g (e j) P a (σ P a v) v) (fun a => ddeg (S.V P a))
    fun a u => exists_choice _ u (n P) (S.nonneg P a) (fun j => m (e j) P a) (fun j => b (e j) P a) (S.measurableSet P a) (h P a) (k P a)
  refine ⟨q, c, onto.forall.2 fun j => squeeze_zero_norm' ((eventually_gt_atTop (j : ℝ)).mono fun P p => Real.abs_le_sqrt ?_)
    (((S.small.const_mul 2).div_const ((1 / 2) ^ j)).sqrt.mono_right (by simp))⟩
  rw [le_div_iff₀' (by positivity), mean, mean, ← Finset.sum_sub_distrib]
  exact ((Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_range.2 (Nat.lt_ceil.2 p))).trans (l P) :)

end GaussianFoundations.Parts
