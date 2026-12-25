import Conjectures.RandomCayleyIndependence.Prob
import Conjectures.RandomCayleyIndependence.Spectral
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The matrix prediction family and a Rademacher moment bound

The prediction family follows Aaronson, Chen, Hazan, Kale and Nayak, *Online Learning of Quantum
States*.  The moment bound is a form of the noncommutative Khintchine inequality.
-/

namespace RandomCayleyIndependence

open Finset Matrix

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

lemma abs_coef_le_one {U : Matrix V V ℝ} {l : V → ℝ} {A D : Matrix V V ℝ} (hA : Diag U l A)
    (hD : Dᵀ = D) (hD2 : ∀ x, qf (D * D) x ≤ 1 * (x ⬝ᵥ x)) (i : V) :
    |Diag.coef U D U i i| ≤ 1 := by
  set w : V → ℝ := fun k => U k i with hw
  have hww : w ⬝ᵥ w = 1 := by
    have := congrFun (congrFun hA.orth i) i
    rwa [one_apply_eq] at this
  have e : Diag.coef U D U i i = w ⬝ᵥ (D *ᵥ w) := by
    unfold Diag.coef
    rw [Matrix.mul_assoc]
    rfl
  have h2 : (D *ᵥ w) ⬝ᵥ (D *ᵥ w) ≤ 1 := by
    have := hD2 w
    rw [qf_sq hD, hww] at this
    linarith
  have cs : (w ⬝ᵥ (D *ᵥ w)) ^ 2 ≤ (w ⬝ᵥ w) * ((D *ᵥ w) ⬝ᵥ (D *ᵥ w)) := by
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset V) w (D *ᵥ w)
    simpa [dotProduct, sq] using this
  rw [e, ← sq_le_one_iff_abs_le_one]
  rw [hww, one_mul] at cs
  linarith

/-! ### The prediction family -/

section Predict

variable (M : Γ → Matrix V V ℝ) (u : ℝ)

/-- The sign attached to a bit. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

/-- The matrix described by a list of signed colours. -/
noncomputable def state : List (Γ × Bool) → Matrix V V ℝ
  | [] => 0
  | (c, b) :: t => state t + (u / 2) • (sg b • M c)

variable {M u}

lemma state_symm (hM : ∀ c, (M c)ᵀ = M c) (t : List (Γ × Bool)) :
    (state M u t)ᵀ = state M u t := by
  induction t with
  | nil => simp [state]
  | cons a t ih =>
    obtain ⟨c, b⟩ := a
    simp only [state, transpose_add, transpose_smul, ih, hM]

open Classical in
/-- A chosen diagonalisation of `state`. -/
noncomputable def dec (M : Γ → Matrix V V ℝ) (u : ℝ) (t : List (Γ × Bool)) :
    Matrix V V ℝ × (V → ℝ) :=
  if h : ∃ d : Matrix V V ℝ × (V → ℝ), Diag d.1 d.2 (state M u t) then h.choose else (0, 0)

lemma dec_spec (hM : ∀ c, (M c)ᵀ = M c) (t : List (Γ × Bool)) :
    Diag (dec M u t).1 (dec M u t).2 (state M u t) := by
  have h : ∃ d : Matrix V V ℝ × (V → ℝ), Diag d.1 d.2 (state M u t) := by
    obtain ⟨U, l, h⟩ := exists_diag (state_symm hM t)
    exact ⟨(U, l), h⟩
  unfold dec
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The trace of the exponential of the state. -/
noncomputable def mass (M : Γ → Matrix V V ℝ) (u : ℝ) (t : List (Γ × Bool)) : ℝ :=
  ∑ i, Real.exp ((dec M u t).2 i)

/-- The prediction of the quadratic form of `M c` decoded from a list. -/
noncomputable def pred (M : Γ → Matrix V V ℝ) (u : ℝ) (t : List (Γ × Bool)) (c : Γ) : ℝ :=
  (∑ i, Diag.coef (dec M u t).1 (M c) (dec M u t).1 i i * Real.exp ((dec M u t).2 i))
    / mass M u t

lemma mass_pos [Nonempty V] (t : List (Γ × Bool)) : 0 < mass M u t :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

lemma abs_pred_le [Nonempty V] (hM : ∀ c, (M c)ᵀ = M c)
    (hM2 : ∀ c x, qf (M c * M c) x ≤ 1 * (x ⬝ᵥ x)) (t : List (Γ × Bool)) (c : Γ) :
    |pred M u t c| ≤ 1 := by
  unfold pred
  rw [abs_div, abs_of_pos (mass_pos t), div_le_one (mass_pos t)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (abs_coef_le_one (dec_spec hM t) (hM c) (hM2 c) i)
    (Real.exp_pos _).le).trans_eq (one_mul _)

lemma qf_state_le (hM : ∀ c, (M c)ᵀ = M c) (t : List (Γ × Bool)) {v : V → ℝ}
    (hv : v ⬝ᵥ v = 1) : Real.exp (qf (state M u t) v) ≤ mass M u t :=
  convex_qf_le (dec_spec hM t) convexOn_exp (fun _ => (Real.exp_pos _).le) hv

lemma mass_nil (hM : ∀ c, (M c)ᵀ = M c) : mass M u [] = Fintype.card V := by
  have h := dec_spec (u := u) hM []
  have h0 : diagonal (dec M u []).2 = 0 := by
    have e := congrArg (fun A => (dec M u []).1ᵀ * A * (dec M u []).1) h.eq
    simp only [state, Matrix.mul_zero, Matrix.zero_mul] at e
    simp only [← Matrix.mul_assoc] at e
    rw [h.orth, Matrix.one_mul, Matrix.mul_assoc, h.orth, Matrix.mul_one] at e
    exact e.symm
  unfold mass
  have : ∀ i, (dec M u []).2 i = 0 := by
    intro i
    have := congrFun (congrFun h0 i) i
    rwa [diagonal_apply_eq] at this
  simp [this]

/-- One update lowers the potential. -/
lemma potential_step [Nonempty V] (hM : ∀ c, (M c)ᵀ = M c)
    (hM2 : ∀ c x, qf (M c * M c) x ≤ 1 * (x ⬝ᵥ x)) (hu0 : 0 < u) (hu1 : u ≤ 1)
    {v : V → ℝ} (t : List (Γ × Bool)) (c : Γ)
    (hbad : u < |qf (M c) v - pred M u t c|) :
    ∃ b : Bool, Real.log (mass M u ((c, b) :: t)) - qf (state M u ((c, b) :: t)) v
      ≤ Real.log (mass M u t) - qf (state M u t) v - u ^ 2 / 4 := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, u < sg b * (qf (M c) v - pred M u t c) := by
    rcases lt_abs.1 hbad with h | h
    · exact ⟨true, by simpa [sg] using h⟩
    · exact ⟨false, by rw [sg]; simpa using h⟩
  refine ⟨b, ?_⟩
  set D := sg b • M c with hDdef
  have hD : Dᵀ = D := by rw [hDdef, transpose_smul, hM]
  have hDD : D * D = M c * M c := by
    rw [hDdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sg_sq, one_smul]
  have hD2 : ∀ x, qf (D * D) x ≤ 1 * (x ⬝ᵥ x) := fun x => hDD ▸ hM2 c x
  have key := sum_exp_add_le (dec_spec (u := u) hM t) hD hD2 (u := u / 2) (by positivity)
    (dec_spec (u := u) hM ((c, b) :: t))
  have hco : ∑ i, Diag.coef (dec M u t).1 D (dec M u t).1 i i * Real.exp ((dec M u t).2 i)
      = sg b * pred M u t c * mass M u t := by
    have e : ∀ i, Diag.coef (dec M u t).1 D (dec M u t).1 i i
        = sg b * Diag.coef (dec M u t).1 (M c) (dec M u t).1 i i := by
      intro i
      unfold Diag.coef
      rw [hDdef, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    unfold pred
    rw [mul_assoc, div_mul_cancel₀ _ (mass_pos t).ne', mul_sum]
    exact sum_congr rfl fun i _ => by rw [e, mul_assoc]
  rw [hco] at key
  set ρ := sg b * pred M u t c with hρ
  set h := u / 2 with hh
  have h0 : 0 ≤ h := by positivity
  have h1 : h ≤ 1 := by rw [hh]; linarith
  have hρ1 : |ρ| ≤ 1 := by
    have hs : |sg b| = 1 := by cases b <;> simp [sg]
    rw [hρ, abs_mul, hs, one_mul]
    exact abs_pred_le hM hM2 t c
  have hcs : Real.cosh h + Real.sinh h * ρ ≤ Real.exp (h * ρ + h ^ 2) := by
    have a1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le
      (x := h) (by rwa [abs_of_nonneg h0]))).2
    have a2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le
      (x := -h) (by rwa [abs_neg, abs_of_nonneg h0]))).2
    rw [neg_sq] at a2
    obtain ⟨r1, r2⟩ := abs_le.1 hρ1
    have m1 := mul_le_mul_of_nonneg_left (show Real.exp h ≤ 1 + h + h ^ 2 by linarith)
      (show (0:ℝ) ≤ (1 + ρ) / 2 by linarith)
    have m2 := mul_le_mul_of_nonneg_left (show Real.exp (-h) ≤ 1 - h + h ^ 2 by linarith)
      (show (0:ℝ) ≤ (1 - ρ) / 2 by linarith)
    have e : Real.cosh h + Real.sinh h * ρ
        = (1 + ρ) / 2 * Real.exp h + (1 - ρ) / 2 * Real.exp (-h) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have := Real.add_one_le_exp (h * ρ + h ^ 2)
    rw [e]
    nlinarith
  have hmass : mass M u ((c, b) :: t) ≤ Real.exp (h * ρ + h ^ 2) * mass M u t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcs (mass_pos t).le)
    refine key.trans_eq ?_
    unfold mass
    ring
  have hlog := Real.log_le_log (mass_pos _) hmass
  rw [Real.log_mul (Real.exp_pos _).ne' (mass_pos t).ne', Real.log_exp] at hlog
  have hqf : qf (state M u ((c, b) :: t)) v = qf (state M u t) v + h * (sg b * qf (M c) v) := by
    simp only [state, qf, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hh]
  have h3 : h * u ≤ h * (sg b * qf (M c) v - ρ) := by
    refine mul_le_mul_of_nonneg_left ?_ h0
    rw [hρ, ← mul_sub]; exact hb.le
  rw [hqf]
  have e2 : h * u = u ^ 2 / 2 := by rw [hh]; ring
  have e3 : h ^ 2 = u ^ 2 / 4 := by rw [hh]; ring
  nlinarith

/-- Every unit vector has all its quadratic forms predicted by a short list. -/
theorem exists_prediction [Nonempty V] (hM : ∀ c, (M c)ᵀ = M c)
    (hM2 : ∀ c x, qf (M c * M c) x ≤ 1 * (x ⬝ᵥ x)) (hu0 : 0 < u) (hu1 : u ≤ 1)
    {v : V → ℝ} (hv : v ⬝ᵥ v = 1) :
    ∃ t : List (Γ × Bool), (t.length : ℝ) ≤ 4 * Real.log (Fintype.card V) / u ^ 2 ∧
      ∀ c, |qf (M c) v - pred M u t c| ≤ u := by
  by_contra hcon
  push Not at hcon
  set L := Real.log (Fintype.card V) with hL
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg _
  have nonneg : ∀ t, 0 ≤ Real.log (mass M u t) - qf (state M u t) v := by
    intro t
    have := Real.log_le_log (Real.exp_pos _) (qf_state_le (u := u) hM t hv)
    rw [Real.log_exp] at this
    linarith
  have chain : ∀ n : ℕ, (n : ℝ) ≤ 4 * L / u ^ 2 + 1 → ∃ t : List (Γ × Bool), t.length = n ∧
      Real.log (mass M u t) - qf (state M u t) v ≤ L - n * (u ^ 2 / 4) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨[], rfl, ?_⟩
      rw [mass_nil hM]
      simp [state, qf, hL]
    | succ n ih =>
      intro hn
      push_cast at hn
      obtain ⟨t, htl, ht⟩ := ih (by linarith)
      obtain ⟨c, hc⟩ := hcon t (by rw [htl]; linarith)
      obtain ⟨b, hb⟩ := potential_step hM hM2 hu0 hu1 t c hc
      refine ⟨(c, b) :: t, by simp [htl], hb.trans ?_⟩
      push_cast
      linarith
  have hu2 : 0 < u ^ 2 := by positivity
  have hfl : (0:ℝ) ≤ 4 * L / u ^ 2 := by positivity
  set n := ⌊4 * L / u ^ 2⌋₊ + 1 with hn
  have h1 : (n : ℝ) ≤ 4 * L / u ^ 2 + 1 := by
    rw [hn]; push_cast
    linarith [Nat.floor_le hfl]
  have h2 : 4 * L / u ^ 2 < n := by
    rw [hn]; push_cast
    exact Nat.lt_floor_add_one _
  obtain ⟨t, _, ht⟩ := chain n h1
  have := nonneg t
  rw [div_lt_iff₀ hu2] at h2
  linarith

end Predict

/-! ### The moment bound -/

lemma wt_half (ξ : Γ → Bool) : wt (1 / 2) ξ = (1 / 2 : ℝ) ^ Fintype.card Γ := by
  unfold wt
  rw [← card_univ, ← prod_const]
  exact prod_congr rfl fun i _ => by split <;> norm_num

lemma Ex_half_flip (c : Γ) (g : (Γ → Bool) → ℝ) :
    Ex (1 / 2) g
      = Ex (1 / 2) (fun ξ => (g (Function.update ξ c true) + g (Function.update ξ c false)) / 2) := by
  set f : (Γ → Bool) → (Γ → Bool) := fun ξ => Function.update ξ c (!ξ c) with hf
  have inv : Function.Involutive f := by
    intro ξ
    funext d
    by_cases h : d = c
    · subst h; simp [hf]
    · simp [hf, h]
  have e1 : Ex (1 / 2) g = Ex (1 / 2) (fun ξ => g (f ξ)) := by
    unfold Ex
    simp_rw [wt_half]
    exact (Equiv.sum_comp (inv.toPerm f) fun ξ => (1 / 2 : ℝ) ^ Fintype.card Γ * g ξ).symm
  have e2 : ∀ ξ, (g (Function.update ξ c true) + g (Function.update ξ c false)) / 2
      = (g ξ + g (f ξ)) / 2 := by
    intro ξ
    have : Function.update ξ c (ξ c) = ξ := Function.update_eq_self c ξ
    cases h : ξ c <;> rw [h] at this <;> simp only [hf, h, Bool.not_false, Bool.not_true, this]
    rw [add_comm]
  have e3 : (fun ξ => (g ξ + g (f ξ)) / 2) = fun ξ => 1 / 2 * (g ξ + g (f ξ)) := by
    funext ξ; ring
  simp_rw [e2]
  rw [e3, Ex_const_mul, Ex_add, ← e1]
  ring

lemma pow_sub_pow_eq {R : Type*} [Ring R] (a b : R) (n : ℕ) :
    a ^ n - b ^ n = ∑ j ∈ range n, a ^ j * (a - b) * b ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have : ∑ j ∈ range n, a ^ j * (a - b) * b ^ (n - j)
        = (∑ j ∈ range n, a ^ j * (a - b) * b ^ (n - 1 - j)) * b := by
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [mul_assoc _ _ b, ← pow_succ, show n - 1 - j + 1 = n - j by omega]
    rw [this, ← ih, pow_succ a, pow_succ b, sub_mul, mul_sub]
    abel

section Moment

variable (A : Γ → Matrix V V ℝ)

/-- A signed sum of matrices. -/
noncomputable def rad (ξ : Γ → Bool) : Matrix V V ℝ := ∑ c, sg (ξ c) • A c

variable {A}

lemma rad_symm (hA : ∀ c, (A c)ᵀ = A c) (ξ : Γ → Bool) : (rad A ξ)ᵀ = rad A ξ := by
  simp [rad, transpose_sum, transpose_smul, hA]

lemma rad_update (ξ : Γ → Bool) (c : Γ) (b : Bool) :
    rad A (Function.update ξ c b)
      = (∑ d ∈ univ.erase c, sg (ξ d) • A d) + sg b • A c := by
  unfold rad
  rw [← sum_erase_add _ _ (mem_univ c), Function.update_self]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hd)]

lemma trace_rad_step (hA : ∀ c, (A c)ᵀ = A c) (c : Γ) (k : ℕ) :
    Ex (1 / 2) (fun ξ => sg (ξ c) * trace (A c * rad A ξ ^ (2 * k + 1)))
      ≤ (2 * k + 1) * Ex (1 / 2) (fun ξ => trace (A c * A c * rad A ξ ^ (2 * k))) := by
  rw [Ex_half_flip c, Ex_half_flip c (fun ξ => trace (A c * A c * rad A ξ ^ (2 * k))),
    ← Ex_const_mul]
  refine Ex_mono (by norm_num) (by norm_num) fun ξ => ?_
  set X := rad A (Function.update ξ c true) with hX
  set Y := rad A (Function.update ξ c false) with hY
  have hXY : X - Y = (2:ℝ) • A c := by
    rw [hX, hY, rad_update, rad_update]
    have : sg true = 1 := rfl
    have h2 : sg false = -1 := rfl
    rw [this, h2, two_smul, one_smul, neg_one_smul]
    abel
  simp only [Function.update_self]
  have t1 : sg true = 1 := rfl
  have t2 : sg false = -1 := rfl
  rw [t1, t2, one_mul, neg_one_mul, ← sub_eq_add_neg, ← trace_sub, ← Matrix.mul_sub,
    pow_sub_pow_eq, Finset.mul_sum, trace_sum]
  obtain ⟨U, l, hXd⟩ := exists_diag (rad_symm hA (Function.update ξ c true))
  obtain ⟨W, m, hYd⟩ := exists_diag (rad_symm hA (Function.update ξ c false))
  have key := sum_trace_exchange hXd hYd (hA c) (2 * k) (Or.inl (even_two_mul k))
  have e : ∑ j ∈ range (2 * k + 1), trace (A c * (X ^ j * (X - Y) * Y ^ (2 * k + 1 - 1 - j)))
      = 2 * ∑ j ∈ range (2 * k + 1), trace (A c * X ^ j * A c * Y ^ (2 * k - j)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hXY, Nat.add_sub_cancel]
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
  rw [e]
  rw [← hX, ← hY] at key
  push_cast at key
  linarith

/-- One step of the moment recursion. -/
lemma moment_step (hA : ∀ c, (A c)ᵀ = A c) {v : ℝ}
    (hv : ∀ x, qf (∑ c, A c * A c) x ≤ v * (x ⬝ᵥ x)) (k : ℕ) :
    Ex (1 / 2) (fun ξ => trace (rad A ξ ^ (2 * (k + 1))))
      ≤ (2 * k + 1) * v * Ex (1 / 2) (fun ξ => trace (rad A ξ ^ (2 * k))) := by
  have e : (fun ξ => trace (rad A ξ ^ (2 * (k + 1))))
      = fun ξ => ∑ c, sg (ξ c) * trace (A c * rad A ξ ^ (2 * k + 1)) := by
    funext ξ
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ']
    conv_lhs => arg 1; arg 1; rw [rad]
    rw [Finset.sum_mul, trace_sum]
    exact sum_congr rfl fun c _ => by rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [e, Ex_sum]
  refine (sum_le_sum fun c _ => trace_rad_step hA c k).trans ?_
  rw [← mul_sum, ← Ex_sum, mul_assoc, ← Ex_const_mul (1 / 2) v]
  refine mul_le_mul_of_nonneg_left (Ex_mono (by norm_num) (by norm_num) fun ξ => ?_)
    (by positivity)
  have hX := rad_symm hA ξ
  have hXk : (rad A ξ ^ k)ᵀ = rad A ξ ^ k := by rw [transpose_pow, hX]
  have := trace_mul_sq_le (M := ∑ c, A c * A c) hXk hv
  rw [← pow_add, ← two_mul, Finset.sum_mul, trace_sum] at this
  exact this

/-- The even moments of a Rademacher matrix series. -/
theorem moment_bound (hA : ∀ c, (A c)ᵀ = A c) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ x, qf (∑ c, A c * A c) x ≤ v * (x ⬝ᵥ x)) (k : ℕ) :
    Ex (1 / 2) (fun ξ => trace (rad A ξ ^ (2 * k)))
      ≤ (2 * k * v) ^ k * Fintype.card V := by
  have h : ∀ j ≤ k, Ex (1 / 2) (fun ξ => trace (rad A ξ ^ (2 * j)))
      ≤ (2 * k * v) ^ j * Fintype.card V := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [Ex_const, trace_one]
    | succ j ih =>
      intro hj
      refine (moment_step hA hv j).trans ?_
      have hjk : (2 * (j:ℝ) + 1) ≤ 2 * k := by
        have : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hj
        push_cast at this
        linarith
      have h0 : 0 ≤ Ex (1 / 2) (fun ξ => trace (rad A ξ ^ (2 * j))) := by
        refine Ex_nonneg (by norm_num) (by norm_num) fun ξ => ?_
        obtain ⟨U, l, hd⟩ := exists_diag (rad_symm hA ξ)
        rw [(hd.pow _).trace_eq]
        exact sum_nonneg fun i _ => (even_two_mul j).pow_nonneg _
      refine (mul_le_mul (mul_le_mul_of_nonneg_right hjk hv0) (ih (by omega)) h0
        (by positivity)).trans_eq ?_
      ring
  exact h k le_rfl

end Moment

/-- A power of a quadratic form at a unit vector is at most the trace of the power. -/
lemma qf_pow_le_trace {X : Matrix V V ℝ} (hX : Xᵀ = X) {x : V → ℝ} (hx : x ⬝ᵥ x = 1) (k : ℕ) :
    qf X x ^ (2 * k) ≤ trace (X ^ (2 * k)) := by
  obtain ⟨U, l, hd⟩ := exists_diag hX
  rw [(hd.pow _).trace_eq]
  exact convex_qf_le hd (even_two_mul k).convexOn_pow (fun _ => (even_two_mul k).pow_nonneg _) hx

end RandomCayleyIndependence
