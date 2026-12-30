module
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.Gauges
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace SpectralPoints
open Finset Filter
set_option linter.unusedSectionVars false

lemma le_of_pow {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra hc
  have hr : 1 < x / y := (one_lt_div hy).2 (not_le.1 hc)
  have := ((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))
  rw [mul_zero] at this
  refine absurd (ge_of_tendsto' (b := 1) this fun n => ?_) (by norm_num)
  have hx : 0 < x := hy.trans (not_le.1 hc)
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]
  rw [mul_div_assoc', one_le_div (by positivity), pow_succ, mul_right_comm, div_pow]
  gcongr
  rw [div_le_iff₀ (by positivity)]; exact h n

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
  [Inhabited V] {φ : BundledTensor K V → ℝ}

noncomputable def uni (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  ind (x u = x v ∧ x u = x w)

noncomputable def g (φ : BundledTensor K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (tn (uni K Bool u v w))) / Real.log 2
noncomputable def d (φ : BundledTensor K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma Sp.uni_mono (h : Sp φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (tn (uni K X u v w)) ≤ φ (tn (uni K Y u v w)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.res (Res.sub' (fun _ => e) fun x => by simp [uni])

lemma Sp.uni_pow (h : Sp φ) (n u v w) :
    φ (tn (uni K (Fin n → X) u v w)) = φ (tn (uni K X u v w)) ^ n := by
  rw [← h.pow]; congr 2; ext z
  simp [uni, pw, prod_ind, funext_iff, forall_and]

lemma Sp.one_le_uni (h : Sp φ) [Nonempty X] (u v w) : 1 ≤ φ (tn (uni K X u v w)) :=
  h.one_le _ (fun _ => Classical.arbitrary X) (by simp [uni])

lemma Sp.g_nonneg (h : Sp φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.one_le_uni u v w)) (Real.log_nonneg one_le_two)
lemma Sp.d_nonneg (h : Sp φ) (u v) : 0 ≤ d φ u v := h.g_nonneg ..

lemma Sp.uni_bool (h : Sp φ) (u v w) : φ (tn (uni K Bool u v w)) = 2 ^ g φ u v w := by
  rw [g, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.one_le_uni u v w))]

lemma Sp.uni_eq (h : Sp φ) [Nonempty X] (u v w) :
    φ (tn (uni K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have hq : 0 < Fintype.card X := Fintype.card_pos
  have hg := h.g_nonneg u v w
  have e : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (a ^ g φ u v w) ^ n = (a ^ n) ^ g φ u v w := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (le_of_pow (C := 2 ^ g φ u v w) 0 (by positivity) fun n => ?_)
    (le_of_pow (C := 2 ^ g φ u v w) 0 (one_pos.trans_le (h.one_le_uni u v w)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.uni_pow, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.uni_mono (Y := Fin (k + 1) → Bool) (by simpa using h2) u v w).trans ?_
    rw [h.uni_pow, h.uni_bool, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.uni_mono (X := Fin k → Bool) (by simpa using h1) u v w) (by positivity))
    rw [h.uni_pow, h.uni_bool, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2

lemma Sp.uni_le (h : Sp φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (tn (uni K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Subsingleton.elim (uni K X u v w) 0, h.zero]; positivity
  · rw [h.uni_eq, Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow (by positivity) hr (h.g_nonneg ..)

lemma Sp.uni_ge (h : Sp φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (tn (uni K X u v w)) := by
  have : Nonempty X := Fintype.card_pos_iff.1 (by
    have : (0:ℝ) < Fintype.card X := lt_of_lt_of_le (by positivity) hr
    exact_mod_cast this)
  rw [h.uni_eq, Real.rpow_mul two_pos.le]
  exact Real.rpow_le_rpow (by positivity) hr (h.g_nonneg ..)

lemma le_of_two {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma Res.move (u v : V) (G : X → (V → Y) → K) : Res (attachIndex₂ u G) (kr (uni K X u v v) (attachIndex₂ v G)) := by
  classical
  by_cases huv : u = v
  · subst huv
    exact Res.sub' (fun _ s => (s.1, s)) fun x => by simp [kr, uni]
  · refine Res.trans (T := attachIndex₂ v fun (t : X) (z : V → X × Y) =>
      ind ((z u).1 = t) * G t fun w => (z w).2) ?_ ?_
    · exact Res.restricts_of_local_sum v (fun _ _ => (1:K)) fun z => by simp [attachIndex₂]
    · exact Res.sub' (fun w s => (if w = v then s.1 else s.2.1, s.1, s.2.2)) fun x => by
        simp [kr, uni, attachIndex₂, huv]

lemma Sp.move (h : Sp φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (tn (attachIndex₂ u G)) ≤ 2 ^ (r * d φ u v) * φ (tn (attachIndex₂ v G)) := by
  refine (h.res (Res.move u v G)).trans ?_
  rw [h.mul']
  exact mul_le_mul_of_nonneg_right (h.uni_le hr ..) (h.nonneg _)

lemma d_comm (u v) : d φ u v = d φ v u := by
  unfold d g; congr 4; ext x; simp only [uni]; congr 1; grind

lemma Sp.d_self (h : Sp φ) (u) : d φ u u = 0 := by
  refine le_antisymm (le_of_two ?_) (h.d_nonneg ..)
  rw [d, ← h.uni_bool, Real.rpow_zero]
  convert h.loc_le u fun _ : Bool => (1:K) using 3; ext; simp [uni]

lemma Sp.d_le_one (h : Sp φ) (u v) : d φ u v ≤ 1 := by
  refine le_of_two ?_
  rw [d, ← h.uni_bool, Real.rpow_one]
  refine (h.sum_le (fun (b : Bool) x => (if x u = b then 1 else 0) * if x v = b then 1 else 0)
    (fun x => ?_) (b := 1) fun b => ?_).trans (by simp)
  · simp only [uni]; cases x u <;> cases x v <;> simp
  · refine le_trans ?_ (h.loc_le v fun s => if s = b then 1 else 0)
    exact h.res (Res.loc u (fun s => if s = b then 1 else 0) (fun _ s => s) fun x => rfl)

lemma Sp.tri (h : Sp φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  refine le_of_two ?_
  have := h.move (X := Bool) (r := 1) (by simp) u v fun s (z : V → Bool) => ind (s = z w)
  rw [Real.rpow_add two_pos, d, d, d, ← h.uni_bool u w, ← h.uni_bool v w]
  refine (h.res (Res.sub' (fun _ s => (s, s)) fun x => by simp [uni, attachIndex₂])).trans
    (this.trans ?_)
  rw [one_mul, d]
  gcongr
  by_cases hv : v = w
  · subst hv
    exact (h.loc_le v fun s : Bool × Bool => ind (s.1 = s.2)).trans (h.one_le_uni ..)
  · exact h.res (Res.sub' (fun t s => if t = w then s.2 else s.1) fun x => by
      simp [uni, attachIndex₂, hv])

lemma Sp.rank (h : Sp φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (tn fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) := by
  refine (h.res (Res.res_local_sum_attachIndex p a fun i z => b (z q) i)).trans 
    ((h.move hr p q fun i z => b (z q) i).trans ?_)
  exact mul_le_of_le_one_right (by positivity) (h.loc_le q fun s : X × Y => b s.2 s.1)

end SpectralPoints
