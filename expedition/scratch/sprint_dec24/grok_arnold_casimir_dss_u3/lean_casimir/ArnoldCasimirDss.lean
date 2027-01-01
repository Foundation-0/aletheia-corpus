import Init

/-!
Arnold energy-Casimir algebraic core over the exact rational field `Q = Rat`.

Pure `Init`. Binder-quantified theorems, no concrete-only stubs:
skew Lie-Poisson conservation and Casimir invariance; LDL positivity and
Schur inertia additivity in dimensions 2, 3, and 4; Casimir-fiber restriction
with a universal indefinite ambient family; dissipative Lyapunov decrease on a
preserved fiber; and the Krechetnikov-Marsden Routh-Hurwitz sign flip.
-/

namespace ArnoldCasimirDss

abbrev Q := Rat

/-! ## Order toolkit -/

theorem q_zero_lt_one : (0 : Q) < 1 := by
  rw [Rat.lt_iff]
  decide

theorem q_lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  apply Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt hab) hbc)
  intro hac
  subst hac
  exact (Rat.ne_of_lt hab) (Rat.le_antisymm (Rat.le_of_lt hab) hbc)

theorem q_lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  apply Rat.lt_of_le_of_ne (Rat.le_trans hab (Rat.le_of_lt hbc))
  intro hac
  subst hac
  exact (Rat.ne_of_lt hbc) (Rat.le_antisymm (Rat.le_of_lt hbc) hab)

theorem q_lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c :=
  q_lt_of_lt_of_le hab (Rat.le_of_lt hbc)

theorem q_le_add_right {a b : Q} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := (Rat.add_le_add_left (c := a) (a := (0 : Q)) (b := b)).mpr hb
  rw [Rat.add_zero] at h
  exact h

theorem q_add_pos_of_pos_of_nonneg {a b : Q} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b :=
  q_lt_of_lt_of_le ha (q_le_add_right (a := a) hb)

theorem q_zero_lt_two : (0 : Q) < 2 := by
  rw [Rat.lt_iff]
  decide

theorem q_two_ne_zero : (2 : Q) ≠ 0 :=
  (Rat.ne_of_lt q_zero_lt_two).symm

theorem q_zero_lt_four : (0 : Q) < 4 := by
  rw [Rat.lt_iff]
  decide

theorem q_add_pos_of_pos_of_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  q_add_pos_of_pos_of_nonneg ha (Rat.le_of_lt hb)

theorem q_add_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b :=
  Rat.le_trans ha (q_le_add_right (a := a) hb)

theorem q_add_nonneg_eq_zero {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have hle : a ≤ a + b := q_le_add_right (a := a) hb
  rw [h] at hle
  have ha0 : a = 0 := Rat.le_antisymm hle ha
  refine ⟨ha0, ?_⟩
  rw [ha0, Rat.zero_add] at h
  exact h

theorem q_sum3_nonneg_eq_zero {a b c : Q}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hab : 0 ≤ a + b := q_add_nonneg ha hb
  have hle : a + b ≤ a + b + c := q_le_add_right (a := a + b) hc
  rw [h] at hle
  have hab0 : a + b = 0 := Rat.le_antisymm hle hab
  have hpair := q_add_nonneg_eq_zero ha hb hab0
  refine ⟨hpair.1, hpair.2, ?_⟩
  rw [hpair.1, hpair.2, Rat.zero_add, Rat.add_zero] at h
  exact h

theorem q_sq_eq_zero {t : Q} (h : t * t = 0) : t = 0 := by
  rcases (Rat.mul_eq_zero).mp h with h1 | h1
  · exact h1
  · exact h1

theorem q_one_ne_zero : (1 : Q) ≠ 0 :=
  (Rat.ne_of_lt q_zero_lt_one).symm

theorem q_mul_neg_of_pos_of_neg {a b : Q} (ha : 0 < a) (hb : b < 0) : a * b < 0 :=
  (Rat.mul_neg_iff_of_pos_left ha).mpr hb

theorem q_mul_neg_of_neg_of_pos {a b : Q} (ha : a < 0) (hb : 0 < b) : a * b < 0 :=
  (Rat.mul_neg_iff_of_pos_right hb).mpr ha

theorem q_neg_le_of_add_nonneg {a b : Q} (h : 0 ≤ a + b) : -a ≤ b := by
  rw [Rat.le_iff_sub_nonneg]
  have heq : b - -a = a + b := by grind
  rw [heq]
  exact h

theorem q_add_pos_of_nonneg_of_pos {a b : Q} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h := q_add_pos_of_pos_of_nonneg hb ha
  rw [Rat.add_comm] at h
  exact h

theorem q_add_le_add_left {a b c : Q} (h : a ≤ b) : c + a ≤ c + b :=
  (Rat.add_le_add_left).mpr h

theorem q_add_le_add_right {a b c : Q} (h : a ≤ b) : a + c ≤ b + c :=
  (Rat.add_le_add_right).mpr h

theorem q_add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (q_add_le_add_right h1) (q_add_le_add_left h2)

theorem q_sq_nonneg (t : Q) : 0 ≤ t * t := by
  rcases Rat.nonneg_total t with ht | ht
  · exact Rat.mul_nonneg ht ht
  · have h := Rat.mul_nonneg ht ht
    have heq : (-t) * (-t) = t * t := by grind
    rwa [heq] at h

theorem q_sq_pos (t : Q) (ht : t ≠ 0) : 0 < t * t := by
  apply Rat.lt_of_le_of_ne (q_sq_nonneg t)
  intro hz
  rcases (Rat.mul_eq_zero).mp hz.symm with h1 | h1
  · exact ht h1
  · exact ht h1

theorem q_ne_of_pos {a : Q} (ha : 0 < a) : a ≠ 0 :=
  (Rat.ne_of_lt ha).symm

theorem q_mul_eq_zero_of_pos {a b : Q} (ha : 0 < a) (h : a * b = 0) : b = 0 := by
  rcases (Rat.mul_eq_zero).mp h with h1 | h1
  · exact absurd h1 (q_ne_of_pos ha)
  · exact h1

theorem q_ne_of_neg {a : Q} (ha : a < 0) : a ≠ 0 :=
  Rat.ne_of_lt ha

theorem q_mul_left_cancel {c a b : Q} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h0 : c * (a - b) = 0 := by grind
  rcases (Rat.mul_eq_zero).mp h0 with hz | hz
  · exact absurd hz hc
  · grind

theorem q_pos_of_mul_pos_left {a b : Q} (ha : 0 < a) (h : 0 < a * b) : 0 < b :=
  (Rat.mul_pos_iff_of_pos_left ha).mp h

theorem q_neg_lt_neg_zero {a : Q} (ha : 0 < a) : -a < 0 := by
  have h := Rat.neg_lt_neg ha
  rw [Rat.neg_zero] at h
  exact h

theorem q_pos_of_neg_neg {a : Q} (ha : a < 0) : 0 < -a := by
  have h := Rat.neg_lt_neg ha
  rw [Rat.neg_zero] at h
  exact h

theorem q_nonneg_of_nonpos {a : Q} (ha : a ≤ 0) : 0 ≤ -a := by
  have h := Rat.neg_le_neg ha
  rw [Rat.neg_zero] at h
  exact h

theorem q_mul_le_mul_of_nonpos_left {a b c : Q} (h : a ≤ b) (hc : c ≤ 0) :
    c * b ≤ c * a := by
  have hmul := Rat.mul_le_mul_of_nonneg_left h (q_nonneg_of_nonpos hc)
  have h1 : (-c) * a = -(c * a) := by grind
  have h2 : (-c) * b = -(c * b) := by grind
  have h3 : -(c * a) ≤ -(c * b) := by rwa [h1, h2] at hmul
  have h4 := Rat.neg_le_neg h3
  rw [Rat.neg_neg, Rat.neg_neg] at h4
  exact h4

theorem q_nonpos_of_nonneg {a : Q} (ha : 0 ≤ a) : -a ≤ 0 := by
  have h := Rat.neg_le_neg ha
  rw [Rat.neg_zero] at h
  exact h

theorem q_mul_pos_of_neg_of_neg {a b : Q} (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  have ha0 : 0 < -a := q_pos_of_neg_neg ha
  have hb0 : 0 < -b := q_pos_of_neg_neg hb
  have h := Rat.mul_pos ha0 hb0
  have heq : (-a) * (-b) = a * b := by grind
  rwa [heq] at h

theorem q_mul_nonpos_of_nonpos_of_nonneg {a b : Q} (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  have h := Rat.mul_nonneg (q_nonneg_of_nonpos ha) hb
  have heq : (-a) * b = -(a * b) := by grind
  have h0 : 0 ≤ -(a * b) := by rwa [heq] at h
  have h1 := Rat.neg_le_neg h0
  rw [Rat.neg_neg, Rat.neg_zero] at h1
  exact h1

theorem q_le_of_sub_le_zero {a b : Q} (h : a - b ≤ 0) : a ≤ b := by
  rw [Rat.le_iff_sub_nonneg]
  have heq : b - a = -(a - b) := by grind
  rw [heq]
  exact q_nonneg_of_nonpos h

theorem q_add_neg_of_neg_of_nonpos {a b : Q} (ha : a < 0) (hb : b ≤ 0) : a + b < 0 := by
  have hle : a + b ≤ a + 0 := q_add_le_add_left hb
  rw [Rat.add_zero] at hle
  exact q_lt_of_le_of_lt hle ha

theorem q_div_neg_of_neg_of_pos {a b : Q} (ha : a < 0) (hb : 0 < b) : a / b < 0 := by
  rw [Rat.div_def]
  exact (Rat.mul_neg_iff_of_pos_right ((Rat.inv_pos).mpr hb)).mpr ha

theorem q_div_nonpos_of_nonpos_of_pos {a b : Q} (ha : a ≤ 0) (hb : 0 < b) : a / b ≤ 0 := by
  rw [Rat.div_def]
  exact q_mul_nonpos_of_nonpos_of_nonneg ha (Rat.le_of_lt ((Rat.inv_pos).mpr hb))

theorem q_div_pos_of_pos_of_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha ((Rat.inv_pos).mpr hb)

/-! Pivot sign counts. Inertia is the triple of these counts on an LDL diagonal. -/

def npos (d : Q) : Nat := if 0 < d then 1 else 0
def nzero (d : Q) : Nat := if d = 0 then 1 else 0
def nneg (d : Q) : Nat := if d < 0 then 1 else 0

theorem npos_of_pos {d : Q} (h : 0 < d) : npos d = 1 := by
  unfold npos
  rw [ite_eq_left h]

theorem npos_of_not_pos {d : Q} (h : ¬ 0 < d) : npos d = 0 := by
  unfold npos
  rw [ite_eq_right h]

theorem nneg_of_neg {d : Q} (h : d < 0) : nneg d = 1 := by
  unfold nneg
  rw [ite_eq_left h]

theorem nneg_of_not_neg {d : Q} (h : ¬ d < 0) : nneg d = 0 := by
  unfold nneg
  rw [ite_eq_right h]

theorem nzero_of_eq {d : Q} (h : d = 0) : nzero d = 1 := by
  unfold nzero
  rw [ite_eq_left h]

theorem nzero_of_ne {d : Q} (h : d ≠ 0) : nzero d = 0 := by
  unfold nzero
  rw [ite_eq_right h]

theorem nneg_of_pos {d : Q} (h : 0 < d) : nneg d = 0 := by
  apply nneg_of_not_neg
  intro hlt
  exact Rat.lt_irrefl (q_lt_trans h hlt)

theorem nzero_of_pos {d : Q} (h : 0 < d) : nzero d = 0 :=
  nzero_of_ne (q_ne_of_pos h)

theorem npos_of_neg {d : Q} (h : d < 0) : npos d = 0 := by
  apply npos_of_not_pos
  intro hlt
  exact Rat.lt_irrefl (q_lt_trans hlt h)

theorem nzero_of_neg {d : Q} (h : d < 0) : nzero d = 0 :=
  nzero_of_ne (q_ne_of_neg h)

theorem inertia_opposite_one (d1 d2 : Q) (h1 : 0 < d1) (h2 : d2 < 0) :
    npos d1 + npos d2 = 1 ∧ nzero d1 + nzero d2 = 0 ∧ nneg d1 + nneg d2 = 1 := by
  rw [npos_of_pos h1, npos_of_neg h2, nzero_of_pos h1, nzero_of_neg h2,
    nneg_of_pos h1, nneg_of_neg h2]
  constructor
  · rfl
  · constructor
    · rfl
    · rfl

theorem inertia_positive_two (d1 d2 : Q) (h1 : 0 < d1) (h2 : 0 < d2) :
    npos d1 + npos d2 = 2 ∧ nzero d1 + nzero d2 = 0 ∧ nneg d1 + nneg d2 = 0 := by
  rw [npos_of_pos h1, npos_of_pos h2, nzero_of_pos h1, nzero_of_pos h2,
    nneg_of_pos h1, nneg_of_pos h2]
  constructor
  · rfl
  · constructor
    · rfl
    · rfl

/-! ## Finite sums, skew brackets, gradients -/

def ssum : (n : Nat) → (Fin n → Q) → Q
  | 0, _ => 0
  | n + 1, f => f 0 + ssum n (fun i => f i.succ)

@[simp] theorem ssum_zero_eq (f : Fin 0 → Q) : ssum 0 f = 0 := rfl

@[simp] theorem ssum_succ_eq (n : Nat) (f : Fin (n + 1) → Q) :
    ssum (n + 1) f = f 0 + ssum n (fun i => f i.succ) := rfl

theorem ssum_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) :
    ssum n f = ssum n g := by
  induction n with
  | zero => rw [ssum_zero_eq, ssum_zero_eq]
  | succ n ih =>
    rw [ssum_succ_eq, ssum_succ_eq]
    rw [h 0]
    exact congrArg (fun t => g 0 + t) (ih (fun i => h i.succ))

theorem ssum_add (n : Nat) (f g : Fin n → Q) :
    ssum n (fun i => f i + g i) = ssum n f + ssum n g := by
  induction n with
  | zero =>
    rw [ssum_zero_eq, ssum_zero_eq, ssum_zero_eq]
    grind
  | succ n ih =>
    rw [ssum_succ_eq, ssum_succ_eq, ssum_succ_eq, ih]
    grind

theorem ssum_neg (n : Nat) (f : Fin n → Q) :
    ssum n (fun i => - f i) = - ssum n f := by
  induction n with
  | zero =>
    rw [ssum_zero_eq, ssum_zero_eq]
    grind
  | succ n ih =>
    rw [ssum_succ_eq, ssum_succ_eq, ih]
    grind

theorem ssum_of_zero (n : Nat) : ssum n (fun _ : Fin n => (0 : Q)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ssum_succ_eq, ih]
    grind

theorem mul_ssum (n : Nat) (c : Q) (f : Fin n → Q) :
    ssum n (fun i => c * f i) = c * ssum n f := by
  induction n with
  | zero =>
    rw [ssum_zero_eq, ssum_zero_eq]
    grind
  | succ n ih =>
    rw [ssum_succ_eq, ssum_succ_eq, ih]
    grind

theorem ssum_mul (n : Nat) (f : Fin n → Q) (c : Q) :
    ssum n (fun i => f i * c) = ssum n f * c := by
  induction n with
  | zero =>
    rw [ssum_zero_eq, ssum_zero_eq]
    grind
  | succ n ih =>
    rw [ssum_succ_eq, ssum_succ_eq, ih]
    grind

theorem expand_double (n : Nat) (s : Fin (n + 1) → Fin (n + 1) → Q) :
    ssum (n + 1) (fun i => ssum (n + 1) (fun j => s i j)) =
      s 0 0 + ssum n (fun j => s 0 j.succ) + ssum n (fun i => s i.succ 0)
        + ssum n (fun i => ssum n (fun j => s i.succ j.succ)) := by
  rw [ssum_succ_eq]
  rw [ssum_succ_eq (f := fun j => s 0 j)]
  have htail :
      ssum n (fun i => ssum (n + 1) (fun j => s i.succ j)) =
        ssum n (fun i => s i.succ 0 + ssum n (fun j => s i.succ j.succ)) := by
    apply ssum_congr
    intro i
    rw [ssum_succ_eq]
  rw [htail, ssum_add]
  grind

theorem sum_swap_args (n : Nat) (s : Fin n → Fin n → Q) :
    ssum n (fun i => ssum n (fun j => s i j)) =
      ssum n (fun i => ssum n (fun j => s j i)) := by
  induction n with
  | zero => rw [ssum_zero_eq, ssum_zero_eq]
  | succ n ih =>
    rw [expand_double (s := s)]
    rw [expand_double (s := fun i j => s j i)]
    rw [ih (fun i j => s i.succ j.succ)]
    grind

def mv (n : Nat) (M : Fin n → Fin n → Q) (v : Fin n → Q) : Fin n → Q :=
  fun i => ssum n (fun j => M i j * v j)

def dot (n : Nat) (u v : Fin n → Q) : Q :=
  ssum n (fun i => u i * v i)

def quadForm (n : Nat) (A : Fin n → Fin n → Q) (x : Fin n → Q) : Q :=
  (1 / 2 : Q) * dot n x (mv n A x)

def symPart (n : Nat) (A : Fin n → Fin n → Q) : Fin n → Fin n → Q :=
  fun i j => (A i j + A j i) * (1 / 2 : Q)

def gradQuad (n : Nat) (A : Fin n → Fin n → Q) (x : Fin n → Q) : Fin n → Q :=
  mv n (symPart n A) x

theorem dot_mv (n : Nat) (M : Fin n → Fin n → Q) (u v : Fin n → Q) :
    dot n u (mv n M v) =
      ssum n (fun i => ssum n (fun j => u i * M i j * v j)) := by
  unfold dot mv
  apply ssum_congr
  intro i
  rw [← mul_ssum]
  apply ssum_congr
  intro j
  grind

theorem mv_dot (n : Nat) (M : Fin n → Fin n → Q) (u v : Fin n → Q) :
    dot n (mv n M u) v =
      ssum n (fun i => ssum n (fun j => M i j * u j * v i)) := by
  unfold dot mv
  apply ssum_congr
  intro i
  rw [← ssum_mul]
  apply ssum_congr
  intro j
  grind

theorem dot_mv_transpose (n : Nat) (M : Fin n → Fin n → Q) (u v : Fin n → Q) :
    dot n u (mv n M v) = dot n (mv n (fun i j => M j i) u) v := by
  rw [dot_mv, mv_dot]
  rw [sum_swap_args n (fun i j => u i * M i j * v j)]
  apply ssum_congr
  intro i
  apply ssum_congr
  intro j
  grind

theorem dot_comm (n : Nat) (u v : Fin n → Q) : dot n u v = dot n v u := by
  unfold dot
  apply ssum_congr
  intro i
  grind

theorem dot_zero_left (n : Nat) (v : Fin n → Q) :
    dot n (fun _ => (0 : Q)) v = 0 := by
  unfold dot
  have h : ssum n (fun i => (0 : Q) * v i) = ssum n (fun _ : Fin n => (0 : Q)) := by
    apply ssum_congr
    intro i
    grind
  rw [h, ssum_of_zero]

theorem mv_neg (n : Nat) (M : Fin n → Fin n → Q) (v : Fin n → Q) (i : Fin n) :
    mv n (fun i j => - M i j) v i = - mv n M v i := by
  unfold mv
  have h : ssum n (fun j => (- M i j) * v j) = ssum n (fun j => - (M i j * v j)) := by
    apply ssum_congr
    intro j
    grind
  rw [h, ssum_neg]

theorem dot_neg_left (n : Nat) (u v : Fin n → Q) :
    dot n (fun i => - u i) v = - dot n u v := by
  unfold dot
  have h : ssum n (fun i => (- u i) * v i) = ssum n (fun i => - (u i * v i)) := by
    apply ssum_congr
    intro i
    grind
  rw [h, ssum_neg]

/-- A skew structure matrix is orthogonal to every vector: `vᵀ J v = 0`. -/
theorem skew_dot_self_zero (n : Nat) (J : Fin n → Fin n → Q) (w : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i) :
    dot n w (mv n J w) = 0 := by
  have hswap := dot_mv_transpose n J w w
  have hmv : ∀ i, mv n (fun i j => J j i) w i = - mv n J w i := by
    intro i
    have hterm : ssum n (fun j => J j i * w j) = ssum n (fun j => - (J i j * w j)) := by
      apply ssum_congr
      intro j
      have h := hJ j i
      grind
    unfold mv
    rw [hterm, ssum_neg]
  have hd : dot n (mv n (fun i j => J j i) w) w = - dot n (mv n J w) w := by
    unfold dot
    rw [← ssum_neg]
    apply ssum_congr
    intro i
    have hi := hmv i
    grind
  have hS : dot n w (mv n J w) = - dot n (mv n J w) w := by
    rw [hswap, hd]
  have hcomm : dot n (mv n J w) w = dot n w (mv n J w) := dot_comm n (mv n J w) w
  have hneg : dot n w (mv n J w) = - dot n w (mv n J w) := by
    rw [hcomm] at hS
    exact hS
  have hsum : dot n w (mv n J w) + dot n w (mv n J w) = 0 := by
    rw [hneg]
    grind
  have htwo : (2 : Q) * dot n w (mv n J w) = dot n w (mv n J w) + dot n w (mv n J w) := by
    grind
  exact q_mul_left_cancel q_two_ne_zero (by rw [htwo, hsum]; grind)

theorem grad_of_symmetric (n : Nat) (A : Fin n → Fin n → Q) (x : Fin n → Q)
    (hA : ∀ i j, A i j = A j i) :
    ∀ i, gradQuad n A x i = mv n A x i := by
  intro i
  unfold gradQuad mv symPart
  apply ssum_congr
  intro j
  have h := hA i j
  grind

/-- Directional derivative of `H(x) = 1/2 xᵀ A x` is the symmetric gradient. -/
theorem grad_directional (n : Nat) (A : Fin n → Fin n → Q)
    (x v : Fin n → Q) :
    (1 / 2 : Q) * (dot n x (mv n A v) + dot n v (mv n A x)) =
      dot n (gradQuad n A x) v := by
  rw [dot_mv, dot_mv]
  have hswap := sum_swap_args n (fun i j => x i * A i j * v j)
  rw [hswap]
  rw [← ssum_add]
  have hinner :
      ssum n (fun i =>
          ssum n (fun j => x j * A j i * v i) +
            ssum n (fun j => v i * A i j * x j)) =
        ssum n (fun i =>
          ssum n (fun j => x j * A j i * v i + v i * A i j * x j)) := by
    apply ssum_congr
    intro i
    rw [← ssum_add]
  rw [hinner]
  rw [← mul_ssum]
  unfold gradQuad symPart dot mv
  apply ssum_congr
  intro i
  rw [← mul_ssum, ← ssum_mul]
  apply ssum_congr
  intro j
  grind

/-- Lie-Poisson / skew conservation: `⟨∇H(x), J ∇H(x)⟩ = 0` for every state. -/
theorem liePoisson_energy_conservation (n : Nat)
    (J A : Fin n → Fin n → Q) (x : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i) :
    dot n (gradQuad n A x) (mv n J (gradQuad n A x)) = 0 :=
  skew_dot_self_zero n J (gradQuad n A x) hJ

/-- If `J` is skew and symmetric, the gradient is `A x` and energy is conserved. -/
theorem liePoisson_symmetric_energy (n : Nat)
    (J A : Fin n → Fin n → Q) (x : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i) (hA : ∀ i j, A i j = A j i) :
    dot n (mv n A x) (mv n J (mv n A x)) = 0 := by
  have hgrad : ∀ i, gradQuad n A x i = mv n A x i := grad_of_symmetric n A x hA
  have hdot : dot n (mv n A x) (mv n J (mv n A x)) =
      dot n (gradQuad n A x) (mv n J (gradQuad n A x)) := by
    -- both vectors agree pointwise; rewrite the two dots by congruences
    have h1 : dot n (mv n A x) (mv n J (mv n A x)) =
        dot n (gradQuad n A x) (mv n J (mv n A x)) := by
      unfold dot
      apply ssum_congr
      intro i
      grind
    have hmv : ∀ i, mv n J (mv n A x) i = mv n J (gradQuad n A x) i := by
      intro i
      unfold mv
      apply ssum_congr
      intro j
      have := hgrad j
      grind
    have h2 : dot n (gradQuad n A x) (mv n J (mv n A x)) =
        dot n (gradQuad n A x) (mv n J (gradQuad n A x)) := by
      unfold dot
      apply ssum_congr
      intro i
      have hi := hmv i
      grind
    rw [h1, h2]
  rw [hdot]
  exact liePoisson_energy_conservation n J A x hJ

/-- Casimir invariance: `J ∇C = 0` implies `⟨∇C, J v⟩ = 0` for every `v`,
in particular for `v = ∇H`. -/
theorem casimir_invariance (n : Nat) (J : Fin n → Fin n → Q)
    (g v : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i)
    (hC : ∀ i, mv n J g i = 0) :
    dot n g (mv n J v) = 0 := by
  have hswap := dot_mv_transpose n J g v
  have hmv : ∀ i, mv n (fun i j => J j i) g i = 0 := by
    intro i
    have hterm : ssum n (fun j => J j i * g j) = ssum n (fun j => - (J i j * g j)) := by
      apply ssum_congr
      intro j
      have h := hJ j i
      grind
    unfold mv at hC ⊢
    rw [hterm, ssum_neg]
    have hc : ssum n (fun j => J i j * g j) = 0 := hC i
    rw [hc]
    grind
  have hd : dot n (mv n (fun i j => J j i) g) v = 0 := by
    unfold dot
    have hzero : ssum n (fun i => mv n (fun i j => J j i) g i * v i) =
        ssum n (fun _ : Fin n => (0 : Q)) := by
      apply ssum_congr
      intro i
      rw [hmv i]
      grind
    rw [hzero, ssum_of_zero]
  rw [hswap, hd]

theorem casimir_invariance_of_energy (n : Nat)
    (J A : Fin n → Fin n → Q) (g x : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i)
    (hC : ∀ i, mv n J g i = 0) :
    dot n g (mv n J (gradQuad n A x)) = 0 :=
  casimir_invariance n J g (gradQuad n A x) hJ hC

theorem mv_add (n : Nat) (M : Fin n → Fin n → Q) (u v : Fin n → Q) (i : Fin n) :
    mv n M (fun j => u j + v j) i = mv n M u i + mv n M v i := by
  unfold mv
  have h : ssum n (fun j => M i j * (u j + v j)) =
      ssum n (fun j => M i j * u j + M i j * v j) := by
    apply ssum_congr
    intro j
    grind
  rw [h, ssum_add]

theorem mv_sub (n : Nat) (M : Fin n → Fin n → Q) (u v : Fin n → Q) (i : Fin n) :
    mv n M (fun j => u j - v j) i = mv n M u i - mv n M v i := by
  unfold mv
  have h : ssum n (fun j => M i j * (u j - v j)) =
      ssum n (fun j => M i j * u j - M i j * v j) := by
    apply ssum_congr
    intro j
    grind
  have hsplit : ssum n (fun j => M i j * u j - M i j * v j) =
      ssum n (fun j => M i j * u j) + ssum n (fun j => - (M i j * v j)) := by
    have h2 : ssum n (fun j => M i j * u j + - (M i j * v j)) =
        ssum n (fun j => M i j * u j) + ssum n (fun j => - (M i j * v j)) :=
      ssum_add n (fun j => M i j * u j) (fun j => - (M i j * v j))
    have h3 : ssum n (fun j => M i j * u j - M i j * v j) =
        ssum n (fun j => M i j * u j + - (M i j * v j)) := by
      apply ssum_congr
      intro j
      grind
    rw [h3, h2]
  rw [h, hsplit, ssum_neg]
  grind

theorem dot_sub_right (n : Nat) (u v w : Fin n → Q) :
    dot n u (fun i => v i - w i) = dot n u v - dot n u w := by
  unfold dot
  have h : ssum n (fun i => u i * (v i - w i)) =
      ssum n (fun i => u i * v i - u i * w i) := by
    apply ssum_congr
    intro i
    grind
  have hsplit : ssum n (fun i => u i * v i - u i * w i) =
      ssum n (fun i => u i * v i) + ssum n (fun i => - (u i * w i)) := by
    have h3 : ssum n (fun i => u i * v i - u i * w i) =
        ssum n (fun i => u i * v i + - (u i * w i)) := by
      apply ssum_congr
      intro i
      grind
    rw [h3, ssum_add]
  rw [h, hsplit, ssum_neg]
  grind

/-- Euclidean Lyapunov derivative along `ẋ = (J - D) x`.
`d/dt (xᵀ x) = - xᵀ (D + Dᵀ) x`. -/
theorem lyapunov_derivative_eq_neg_sym (n : Nat)
    (J D : Fin n → Fin n → Q) (x : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i) :
    (2 : Q) * dot n x (fun i => mv n J x i - mv n D x i)
      = - dot n x (mv n (fun i j => D i j + D j i) x) := by
  have hskew : dot n x (mv n J x) = 0 := skew_dot_self_zero n J x hJ
  have hsplit : dot n x (fun i => mv n J x i - mv n D x i) =
      dot n x (mv n J x) - dot n x (mv n D x) :=
    dot_sub_right n x (mv n J x) (mv n D x)
  have hsymmv : ∀ i, mv n (fun i j => D i j + D j i) x i =
      mv n D x i + mv n (fun i j => D j i) x i := by
    intro i
    unfold mv
    have h : ssum n (fun j => (D i j + D j i) * x j) =
        ssum n (fun j => D i j * x j + D j i * x j) := by
      apply ssum_congr
      intro j
      grind
    rw [h, ssum_add]
  have hdotSym : dot n x (mv n (fun i j => D i j + D j i) x) =
      dot n x (mv n D x) + dot n x (mv n (fun i j => D j i) x) := by
    unfold dot
    have h : ssum n (fun i => x i * mv n (fun i j => D i j + D j i) x i) =
        ssum n (fun i => x i * (mv n D x i + mv n (fun i j => D j i) x i)) := by
      apply ssum_congr
      intro i
      rw [hsymmv i]
    rw [h]
    have h2 : ssum n (fun i => x i * (mv n D x i + mv n (fun i j => D j i) x i)) =
        ssum n (fun i => x i * mv n D x i + x i * mv n (fun i j => D j i) x i) := by
      apply ssum_congr
      intro i
      grind
    rw [h2, ssum_add]
  have hadj : dot n x (mv n (fun i j => D j i) x) = dot n x (mv n D x) := by
    have h1 := dot_mv_transpose n D x x
    have h2 := dot_comm n (mv n (fun i j => D j i) x) x
    rw [← h2, ← h1]
  have hdouble : dot n x (mv n (fun i j => D i j + D j i) x) =
      (2 : Q) * dot n x (mv n D x) := by
    rw [hdotSym, hadj]
    grind
  rw [hsplit, hskew, hdouble]
  grind

theorem lyapunov_decrease_of_psd (n : Nat)
    (J D : Fin n → Fin n → Q) (x : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i)
    (hPSD : 0 ≤ dot n x (mv n (fun i j => D i j + D j i) x)) :
    (2 : Q) * dot n x (fun i => mv n J x i - mv n D x i) ≤ 0 := by
  rw [lyapunov_derivative_eq_neg_sym n J D x hJ]
  exact q_nonpos_of_nonneg hPSD

/-- Dissipation preserves a Casimir fiber when `J ∇C = 0` and `D` does not
push a tangent vector off the fiber. -/
theorem dissipation_preserves_casimir_fiber (n : Nat)
    (J D : Fin n → Fin n → Q) (N x : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i)
    (hJN : ∀ i, mv n J N i = 0)
    (hD : dot n N x = 0 → dot n N (mv n D x) = 0)
    (hx : dot n N x = 0) :
    dot n N (fun i => mv n J x i - mv n D x i) = 0 := by
  have hJtan : dot n N (mv n J x) = 0 :=
    casimir_invariance n J N x hJ hJN
  have hsplit := dot_sub_right n N (mv n J x) (mv n D x)
  rw [hsplit, hJtan, hD hx]
  grind

/-- Diagonal damping `diag(d₀,d₁,d₂)` at `e₀` changes the quadratic Casimir
`1/2 ‖x‖²` at rate `-d₀`. Positive damping leaves the Casimir leaf. -/
theorem dissipation_can_break_casimir_leaf (d0 d1 d2 : Q) (hd0 : 0 < d0) :
    (1 : Q) * (-(d0 * (1 : Q))) + (0 : Q) * (-(d1 * 0)) + (0 : Q) * (-(d2 * 0)) = -d0 ∧
      -d0 < 0 := by
  refine ⟨?_, q_neg_lt_neg_zero hd0⟩
  grind

/-! ## Dissipation on a Casimir fiber -/

theorem q_zero_lt_nine : (0 : Q) < 9 := by
  rw [Rat.lt_iff]
  decide

theorem q_mul_div_self (c t : Q) (hc : c ≠ 0) : c * (t / c) = t := by
  rw [Rat.div_def]
  grind

theorem q_sq_div (c t : Q) (hc : c ≠ 0) : (c * c) * (t / c) = c * t := by
  rw [Rat.div_def]
  grind

theorem q_shift_cancel (c p : Q) (hc : c ≠ 0) : c * (-p / c) + p = 0 := by
  rw [q_mul_div_self c (-p) hc]
  grind

theorem dot_smul_right (n : Nat) (u v : Fin n → Q) (c : Q) :
    dot n u (fun i => c * v i) = c * dot n u v := by
  unfold dot
  have h : ssum n (fun i => u i * (c * v i)) = ssum n (fun i => c * (u i * v i)) := by
    apply ssum_congr
    intro i
    grind
  rw [h, mul_ssum]

theorem dot_self_nonneg (n : Nat) (w : Fin n → Q) : 0 ≤ dot n w w := by
  unfold dot
  induction n with
  | zero =>
    rw [ssum_zero_eq]
    exact Rat.le_refl
  | succ n ih =>
    rw [ssum_succ_eq]
    exact q_add_nonneg (q_sq_nonneg (w 0)) (ih (fun i => w i.succ))

theorem mv_congr (n : Nat) {M N : Fin n → Fin n → Q} {v w : Fin n → Q}
    (hM : ∀ i j, M i j = N i j) (hv : ∀ j, v j = w j) (i : Fin n) :
    mv n M v i = mv n N w i := by
  unfold mv
  apply ssum_congr
  intro j
  rw [hM i j, hv j]

theorem dot_mv_of_symmetric (n : Nat) (S : Fin n → Fin n → Q)
    (x y : Fin n → Q) (hS : ∀ i j, S i j = S j i) :
    dot n x (mv n S y) = dot n (mv n S x) y := by
  have htr := dot_mv_transpose n S x y
  rw [htr]
  unfold dot
  apply ssum_congr
  intro i
  rw [mv_congr n (M := fun a b => S b a) (N := S) (v := x) (w := x)
    (fun a b => hS b a) (fun _ => rfl) i]

/-- `S L + Lᵀ S + 2 ν S²` vanishes on `w = S x` when `L w = J w - ν w`. -/
theorem metriplectic_fiber_identity (n : Nat) (J : Fin n → Fin n → Q)
    (w : Fin n → Q) (nu : Q) (hJ : ∀ i j, J i j = - J j i) :
    dot n w (fun i => mv n J w i - nu * w i) +
        dot n (fun i => mv n J w i - nu * w i) w +
        (2 * nu) * dot n w w = 0 := by
  have hskew := skew_dot_self_zero n J w hJ
  have hsub := dot_sub_right n w (mv n J w) (fun i => nu * w i)
  have hsmul := dot_smul_right n w w nu
  have hL : dot n w (fun i => mv n J w i - nu * w i) = -(nu * dot n w w) := by
    rw [hsub, hskew, hsmul]
    grind
  have hcomm := dot_comm n w (fun i => mv n J w i - nu * w i)
  rw [← hcomm, hL]
  grind

theorem dissipation_fiber_lyapunov (n : Nat)
    (J S : Fin n → Fin n → Q) (x : Fin n → Q) (nu : Q)
    (hJ : ∀ i j, J i j = - J j i) (hS : ∀ i j, S i j = S j i) :
    (2 : Q) * dot n x (mv n S (fun i => mv n J (mv n S x) i - nu * mv n S x i)) =
      -((2 * nu) * dot n (mv n S x) (mv n S x)) := by
  have hsym := dot_mv_of_symmetric n S x
    (fun i => mv n J (mv n S x) i - nu * mv n S x i) hS
  have hskew := skew_dot_self_zero n J (mv n S x) hJ
  have hsub := dot_sub_right n (mv n S x) (mv n J (mv n S x))
    (fun i => nu * mv n S x i)
  have hsmul := dot_smul_right n (mv n S x) (mv n S x) nu
  have hL : dot n (mv n S x) (fun i => mv n J (mv n S x) i - nu * mv n S x i) =
      -(nu * dot n (mv n S x) (mv n S x)) := by
    rw [hsub, hskew, hsmul]
    grind
  rw [hsym, hL]
  grind

theorem dissipation_fiber_decrease (n : Nat)
    (J S : Fin n → Fin n → Q) (x : Fin n → Q) (nu : Q)
    (hJ : ∀ i j, J i j = - J j i) (hS : ∀ i j, S i j = S j i) (hnu : 0 ≤ nu) :
    (2 : Q) * dot n x (mv n S (fun i => mv n J (mv n S x) i - nu * mv n S x i)) ≤ 0 := by
  rw [dissipation_fiber_lyapunov n J S x nu hJ hS]
  exact q_nonpos_of_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt q_zero_lt_two) hnu)
      (dot_self_nonneg n (mv n S x)))

/-! ## 2×2 LDL and Schur -/

abbrev disc2 (a b e : Q) : Q := a * e - b * b

@[irreducible] def q2 (a b e x y : Q) : Q :=
  a * (x * x) + (2 * b) * (x * y) + e * (y * y)

theorem q2_zero (a b e : Q) : q2 a b e 0 0 = 0 := by
  unfold q2
  grind

theorem q2_axis (a b e : Q) : q2 a b e 1 0 = a := by
  unfold q2
  grind

theorem q2_isolate_disc (a b e : Q) : q2 a b e (-b) a = a * disc2 a b e := by
  unfold q2 disc2
  grind

theorem ldl2_scaled (a b e x y : Q) :
    a * q2 a b e x y =
      (a * x + b * y) * (a * x + b * y) + disc2 a b e * (y * y) := by
  unfold q2 disc2
  grind

theorem ldl2_pos_of_pivots (a b e x y : Q) (ha : 0 < a) (hd : 0 < disc2 a b e)
    (hne : ¬ (x = 0 ∧ y = 0)) : 0 < q2 a b e x y := by
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by
      intro hx
      exact hne ⟨hx, hy⟩
    have heq : q2 a b e x y = a * (x * x) := by
      unfold q2
      rw [hy]
      grind
    rw [heq]
    exact Rat.mul_pos ha (q_sq_pos x hx)
  · have hscaled := ldl2_scaled a b e x y
    have hsum : 0 < (a * x + b * y) * (a * x + b * y) + disc2 a b e * (y * y) :=
      q_add_pos_of_nonneg_of_pos (q_sq_nonneg (a * x + b * y))
        (Rat.mul_pos hd (q_sq_pos y hy))
    have hmul : 0 < a * q2 a b e x y := by
      rw [hscaled]
      exact hsum
    exact q_pos_of_mul_pos_left ha hmul

theorem ldl2_pivots_of_posdef (a b e : Q)
    (h : ∀ x y, ¬ (x = 0 ∧ y = 0) → 0 < q2 a b e x y) :
    0 < a ∧ 0 < disc2 a b e := by
  have ha : 0 < a := by
    have hpos := h 1 0 (by intro hc; exact q_one_ne_zero hc.1)
    rw [q2_axis a b e] at hpos
    exact hpos
  have hpos2 := h (-b) a (by intro hc; exact q_ne_of_pos ha hc.2)
  rw [q2_isolate_disc a b e] at hpos2
  exact ⟨ha, q_pos_of_mul_pos_left ha hpos2⟩

theorem ldl2_posdef_iff_positive_pivots (a b e : Q) :
    (∀ x y, ¬ (x = 0 ∧ y = 0) → 0 < q2 a b e x y) ↔ 0 < a ∧ 0 < disc2 a b e := by
  constructor
  · intro h
    exact ldl2_pivots_of_posdef a b e h
  · intro h x y hne
    exact ldl2_pos_of_pivots a b e x y h.1 h.2 hne

theorem q2_nonneg_of_pivots (a b e x y : Q) (ha : 0 < a) (hd : 0 < disc2 a b e) :
    0 ≤ q2 a b e x y := by
  by_cases h0 : x = 0 ∧ y = 0
  · rcases h0 with ⟨hx, hy⟩
    rw [hx, hy, q2_zero a b e]
    exact Rat.le_refl
  · exact Rat.le_of_lt (ldl2_pos_of_pivots a b e x y ha hd h0)

theorem schur2_inertia_additivity (a b e : Q) (ha : 0 < a) (hd : 0 < disc2 a b e) :
    npos a + npos (disc2 a b e / a) = 2 ∧
      nzero a + nzero (disc2 a b e / a) = 0 ∧
      nneg a + nneg (disc2 a b e / a) = 0 :=
  inertia_positive_two a (disc2 a b e / a) ha (q_div_pos_of_pos_of_pos hd ha)

/-! ## 3×3 LDL and Schur -/

abbrev d2_3 (a b e : Q) : Q := disc2 a b e
abbrev g_3 (a b c f : Q) : Q := a * f - b * c
abbrev t_3 (a c g : Q) : Q := a * g - c * c
abbrev det3s (a b c e f g : Q) : Q :=
  d2_3 a b e * t_3 a c g - g_3 a b c f * g_3 a b c f

@[irreducible] def q3 (a b c e f g x y z : Q) : Q :=
  a * (x * x) + e * (y * y) + g * (z * z) +
    (2 * b) * (x * y) + (2 * c) * (x * z) + (2 * f) * (y * z)

theorem inertia_positive_three (d1 d2 d3 : Q) (h1 : 0 < d1) (h2 : 0 < d2) (h3 : 0 < d3) :
    npos d1 + npos d2 + npos d3 = 3 ∧
      nzero d1 + nzero d2 + nzero d3 = 0 ∧
      nneg d1 + nneg d2 + nneg d3 = 0 := by
  rw [npos_of_pos h1, npos_of_pos h2, npos_of_pos h3,
    nzero_of_pos h1, nzero_of_pos h2, nzero_of_pos h3,
    nneg_of_pos h1, nneg_of_pos h2, nneg_of_pos h3]
  constructor
  · rfl
  · constructor
    · rfl
    · rfl

set_option maxHeartbeats 800000 in
theorem ldl3_step1 (a b c e f g x y z : Q) :
    a * q3 a b c e f g x y z =
      (a * x + b * y + c * z) * (a * x + b * y + c * z) +
        q2 (d2_3 a b e) (g_3 a b c f) (t_3 a c g) y z := by
  unfold q3 q2 d2_3 g_3 t_3 disc2
  grind

theorem ldl3_scaled (a b c e f g x y z : Q) :
    (a * d2_3 a b e) * q3 a b c e f g x y z =
      d2_3 a b e * ((a * x + b * y + c * z) * (a * x + b * y + c * z)) +
        (d2_3 a b e * y + g_3 a b c f * z) * (d2_3 a b e * y + g_3 a b c f * z) +
        det3s a b c e f g * (z * z) := by
  have h1 := ldl3_step1 a b c e f g x y z
  have h2 := ldl2_scaled (d2_3 a b e) (g_3 a b c f) (t_3 a c g) y z
  have hmul : (a * d2_3 a b e) * q3 a b c e f g x y z =
      d2_3 a b e * (a * q3 a b c e f g x y z) := by grind
  rw [hmul, h1]
  have hdist : d2_3 a b e *
        ((a * x + b * y + c * z) * (a * x + b * y + c * z) +
          q2 (d2_3 a b e) (g_3 a b c f) (t_3 a c g) y z) =
      d2_3 a b e * ((a * x + b * y + c * z) * (a * x + b * y + c * z)) +
        d2_3 a b e * q2 (d2_3 a b e) (g_3 a b c f) (t_3 a c g) y z := by grind
  rw [hdist, h2, Rat.add_assoc]

theorem ldl3_pos_of_pivots (a b c e f g x y z : Q)
    (ha : 0 < a) (hD : 0 < d2_3 a b e) (hδ : 0 < det3s a b c e f g)
    (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) : 0 < q3 a b c e f g x y z := by
  have hAD : 0 < a * d2_3 a b e := Rat.mul_pos ha hD
  by_cases hz : z = 0
  · by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        intro hx
        exact hne ⟨hx, hy, hz⟩
      have heq : q3 a b c e f g x y z = a * (x * x) := by
        unfold q3
        rw [hy, hz]
        grind
      rw [heq]
      exact Rat.mul_pos ha (q_sq_pos x hx)
    · have hscaled := ldl3_scaled a b c e f g x y z
      have hL2 : d2_3 a b e * y + g_3 a b c f * z ≠ 0 := by
        rw [hz]
        intro hzero
        have hy0 : d2_3 a b e * y = 0 := by grind
        exact hy (q_mul_eq_zero_of_pos hD hy0)
      have hsum : 0 < d2_3 a b e * ((a * x + b * y + c * z) * (a * x + b * y + c * z)) +
          (d2_3 a b e * y + g_3 a b c f * z) * (d2_3 a b e * y + g_3 a b c f * z) +
          det3s a b c e f g * (z * z) := by
        have h12 : 0 < d2_3 a b e * ((a * x + b * y + c * z) * (a * x + b * y + c * z)) +
            (d2_3 a b e * y + g_3 a b c f * z) * (d2_3 a b e * y + g_3 a b c f * z) :=
          q_add_pos_of_nonneg_of_pos
            (Rat.mul_nonneg (Rat.le_of_lt hD) (q_sq_nonneg (a * x + b * y + c * z)))
            (q_sq_pos _ hL2)
        exact q_add_pos_of_pos_of_nonneg h12
          (Rat.mul_nonneg (Rat.le_of_lt hδ) (q_sq_nonneg z))
      have hmul : 0 < (a * d2_3 a b e) * q3 a b c e f g x y z := by
        rw [hscaled]
        exact hsum
      exact q_pos_of_mul_pos_left hAD hmul
  · have hscaled := ldl3_scaled a b c e f g x y z
    have hsum : 0 < d2_3 a b e * ((a * x + b * y + c * z) * (a * x + b * y + c * z)) +
        (d2_3 a b e * y + g_3 a b c f * z) * (d2_3 a b e * y + g_3 a b c f * z) +
        det3s a b c e f g * (z * z) := by
      have h12 : 0 ≤ d2_3 a b e * ((a * x + b * y + c * z) * (a * x + b * y + c * z)) +
          (d2_3 a b e * y + g_3 a b c f * z) * (d2_3 a b e * y + g_3 a b c f * z) :=
        q_add_nonneg
          (Rat.mul_nonneg (Rat.le_of_lt hD) (q_sq_nonneg (a * x + b * y + c * z)))
          (q_sq_nonneg (d2_3 a b e * y + g_3 a b c f * z))
      exact q_add_pos_of_nonneg_of_pos h12 (Rat.mul_pos hδ (q_sq_pos z hz))
    have hmul : 0 < (a * d2_3 a b e) * q3 a b c e f g x y z := by
      rw [hscaled]
      exact hsum
    exact q_pos_of_mul_pos_left hAD hmul

theorem ldl3_cancel_L1 (a b c D G : Q) :
    a * (b * G - c * D) + b * (-(a * G)) + c * (a * D) = 0 := by grind

theorem ldl3_cancel_L2 (a D G : Q) : D * (-(a * G)) + G * (a * D) = 0 := by grind

theorem ldl3_pivots_of_posdef (a b c e f g : Q)
    (h : ∀ x y z, ¬ (x = 0 ∧ y = 0 ∧ z = 0) → 0 < q3 a b c e f g x y z) :
    0 < a ∧ 0 < d2_3 a b e ∧ 0 < det3s a b c e f g := by
  have ha : 0 < a := by
    have hpos := h 1 0 0 (by intro hc; exact q_one_ne_zero hc.1)
    have heq : q3 a b c e f g 1 0 0 = a := by unfold q3; grind
    rw [heq] at hpos
    exact hpos
  have hD : 0 < d2_3 a b e := by
    have hpos := h (-b) a 0 (by intro hc; exact q_ne_of_pos ha hc.2.1)
    have heq : q3 a b c e f g (-b) a 0 = a * d2_3 a b e := by
      unfold q3 d2_3 disc2
      grind
    rw [heq] at hpos
    exact q_pos_of_mul_pos_left ha hpos
  let hx : Q := b * g_3 a b c f - c * d2_3 a b e
  let hy : Q := -(a * g_3 a b c f)
  let hz : Q := a * d2_3 a b e
  have hnz : ¬ (hx = 0 ∧ hy = 0 ∧ hz = 0) := by
    intro hc
    exact q_ne_of_pos (Rat.mul_pos ha hD) hc.2.2
  have hpos := h hx hy hz hnz
  have hsc := ldl3_scaled a b c e f g hx hy hz
  have hL1 : a * hx + b * hy + c * hz = 0 := by
    unfold hx hy hz
    exact ldl3_cancel_L1 a b c (d2_3 a b e) (g_3 a b c f)
  have hL2 : d2_3 a b e * hy + g_3 a b c f * hz = 0 := by
    unfold hx hy hz
    exact ldl3_cancel_L2 a (d2_3 a b e) (g_3 a b c f)
  have hsc' : (a * d2_3 a b e) * q3 a b c e f g hx hy hz =
      det3s a b c e f g * (hz * hz) := by
    rw [hL1, hL2] at hsc
    rw [hsc]
    grind
  have hmul : 0 < (a * d2_3 a b e) * q3 a b c e f g hx hy hz :=
    Rat.mul_pos (Rat.mul_pos ha hD) hpos
  rw [hsc'] at hmul
  have hsq : 0 < hz * hz := q_sq_pos hz (q_ne_of_pos (Rat.mul_pos ha hD))
  have hcomm : det3s a b c e f g * (hz * hz) = (hz * hz) * det3s a b c e f g := by grind
  rw [hcomm] at hmul
  exact ⟨ha, hD, q_pos_of_mul_pos_left hsq hmul⟩

theorem ldl3_posdef_iff_positive_pivots (a b c e f g : Q) :
    (∀ x y z, ¬ (x = 0 ∧ y = 0 ∧ z = 0) → 0 < q3 a b c e f g x y z) ↔
      0 < a ∧ 0 < d2_3 a b e ∧ 0 < det3s a b c e f g := by
  constructor
  · intro h
    exact ldl3_pivots_of_posdef a b c e f g h
  · intro h x y z hne
    exact ldl3_pos_of_pivots a b c e f g x y z h.1 h.2.1 h.2.2 hne

theorem schur3_inertia_additivity (a b c e f g : Q)
    (ha : 0 < a) (hD : 0 < d2_3 a b e) (hδ : 0 < det3s a b c e f g) :
    npos a + npos (d2_3 a b e / a) + npos (det3s a b c e f g / d2_3 a b e) = 3 ∧
      nzero a + nzero (d2_3 a b e / a) + nzero (det3s a b c e f g / d2_3 a b e) = 0 ∧
      nneg a + nneg (d2_3 a b e / a) + nneg (det3s a b c e f g / d2_3 a b e) = 0 :=
  inertia_positive_three a (d2_3 a b e / a) (det3s a b c e f g / d2_3 a b e)
    ha (q_div_pos_of_pos_of_pos hD ha) (q_div_pos_of_pos_of_pos hδ hD)

/-! ## 4×4 block LDL and Schur inertia additivity -/

@[irreducible] def bilinA (a b e x0 x1 y0 y1 : Q) : Q :=
  a * (x0 * y0) + b * (x0 * y1 + x1 * y0) + e * (x1 * y1)

@[irreducible] def bilinB (c d f g u0 u1 v0 v1 : Q) : Q :=
  u0 * (c * v0 + d * v1) + u1 * (f * v0 + g * v1)

@[irreducible] def q4 (a b c d e f g h i k u0 u1 v0 v1 : Q) : Q :=
  q2 a b e u0 u1 + (2 : Q) * bilinB c d f g u0 u1 v0 v1 + q2 h i k v0 v1

abbrev p0 (a b e c d f g v0 v1 : Q) : Q :=
  e * (c * v0 + d * v1) - b * (f * v0 + g * v1)

abbrev p1 (a b e c d f g v0 v1 : Q) : Q :=
  (-b) * (c * v0 + d * v1) + a * (f * v0 + g * v1)

abbrev w00 (a b e c f : Q) : Q :=
  e * (c * c) - (2 * b) * (c * f) + a * (f * f)

abbrev w01 (a b e c d f g : Q) : Q :=
  e * (c * d) - b * (c * g + d * f) + a * (f * g)

abbrev w11 (a b e d g : Q) : Q :=
  e * (d * d) - (2 * b) * (d * g) + a * (g * g)

abbrev sp00 (a b e c f h : Q) : Q := disc2 a b e * h - w00 a b e c f
abbrev sp01 (a b e c d f g i : Q) : Q := disc2 a b e * i - w01 a b e c d f g
abbrev sp11 (a b e d g k : Q) : Q := disc2 a b e * k - w11 a b e d g
abbrev spDet (a b e c d f g h i k : Q) : Q :=
  disc2 (sp00 a b e c f h) (sp01 a b e c d f g i) (sp11 a b e d g k)

theorem quad_add (a b e x0 x1 y0 y1 : Q) :
    q2 a b e (x0 + y0) (x1 + y1) =
      q2 a b e x0 x1 + q2 a b e y0 y1 + (2 : Q) * bilinA a b e x0 x1 y0 y1 := by
  unfold q2 bilinA
  grind

theorem quad_scale (a b e c x0 x1 : Q) :
    q2 a b e (c * x0) (c * x1) = (c * c) * q2 a b e x0 x1 := by
  unfold q2
  grind

theorem bilin_scale (a b e c x0 x1 y0 y1 : Q) :
    bilinA a b e (c * x0) (c * x1) y0 y1 = c * bilinA a b e x0 x1 y0 y1 := by
  unfold bilinA
  grind

theorem bilin_adj (a b e u0 u1 t0 t1 : Q) :
    bilinA a b e u0 u1 (e * t0 - b * t1) ((-b) * t0 + a * t1) =
      disc2 a b e * (u0 * t0 + u1 * t1) := by
  unfold bilinA disc2
  exact (by grind : bilinA a b e u0 u1 (e * t0 - b * t1) ((-b) * t0 + a * t1) =
    disc2 a b e * (u0 * t0 + u1 * t1))

theorem quad_adj (a b e t0 t1 : Q) :
    q2 a b e (e * t0 - b * t1) ((-b) * t0 + a * t1) =
      disc2 a b e * (e * (t0 * t0) - (2 * b) * (t0 * t1) + a * (t1 * t1)) := by
  unfold q2 disc2
  exact (by grind : q2 a b e (e * t0 - b * t1) ((-b) * t0 + a * t1) =
    disc2 a b e * (e * (t0 * t0) - (2 * b) * (t0 * t1) + a * (t1 * t1)))

set_option maxHeartbeats 1000000 in
theorem quadW_eq (a b e c d f g v0 v1 : Q) :
    e * ((c * v0 + d * v1) * (c * v0 + d * v1)) -
        (2 * b) * ((c * v0 + d * v1) * (f * v0 + g * v1)) +
        a * ((f * v0 + g * v1) * (f * v0 + g * v1)) =
      q2 (w00 a b e c f) (w01 a b e c d f g) (w11 a b e d g) v0 v1 := by
  unfold q2 w00 w01 w11
  grind

theorem schur_quad_eq (delta wA wB wC h i k v0 v1 : Q) :
    delta * q2 h i k v0 v1 - q2 wA wB wC v0 v1 =
      q2 (delta * h - wA) (delta * i - wB) (delta * k - wC) v0 v1 := by
  unfold q2
  grind

theorem block_combine (delta QA QB QC qW : Q) :
    (delta * delta) * (QA + (2 : Q) * QB + QC) =
      ((delta * delta) * QA + delta * qW + (2 : Q) * (delta * (delta * QB))) +
        delta * (delta * QC - qW) := by
  grind

theorem q4_on_leading (a b c d e f g h i k u0 u1 : Q) :
    q4 a b c d e f g h i k u0 u1 0 0 = q2 a b e u0 u1 := by
  unfold q4 bilinB q2
  grind

theorem inertia_positive_four (d1 d2 d3 d4 : Q)
    (h1 : 0 < d1) (h2 : 0 < d2) (h3 : 0 < d3) (h4 : 0 < d4) :
    npos d1 + npos d2 + npos d3 + npos d4 = 4 ∧
      nzero d1 + nzero d2 + nzero d3 + nzero d4 = 0 ∧
      nneg d1 + nneg d2 + nneg d3 + nneg d4 = 0 := by
  rw [npos_of_pos h1, npos_of_pos h2, npos_of_pos h3, npos_of_pos h4,
    nzero_of_pos h1, nzero_of_pos h2, nzero_of_pos h3, nzero_of_pos h4,
    nneg_of_pos h1, nneg_of_pos h2, nneg_of_pos h3, nneg_of_pos h4]
  constructor
  · rfl
  · constructor
    · rfl
    · rfl

theorem block4_scaled (a b c d e f g h i k u0 u1 v0 v1 : Q) :
    (disc2 a b e * disc2 a b e) * q4 a b c d e f g h i k u0 u1 v0 v1 =
      q2 a b e (disc2 a b e * u0 + p0 a b e c d f g v0 v1)
          (disc2 a b e * u1 + p1 a b e c d f g v0 v1) +
        disc2 a b e * q2 (sp00 a b e c f h) (sp01 a b e c d f g i) (sp11 a b e d g k) v0 v1 := by
  let delta : Q := disc2 a b e
  let t0 : Q := c * v0 + d * v1
  let t1 : Q := f * v0 + g * v1
  let z0 : Q := delta * u0 + p0 a b e c d f g v0 v1
  let z1 : Q := delta * u1 + p1 a b e c d f g v0 v1
  have hp0 : p0 a b e c d f g v0 v1 = e * t0 - b * t1 := by
    unfold t0 t1
    rfl
  have hp1 : p1 a b e c d f g v0 v1 = (-b) * t0 + a * t1 := by
    unfold t1 t0
    rfl
  have hz : q2 a b e z0 z1 =
      (delta * delta) * q2 a b e u0 u1 +
        delta * q2 (w00 a b e c f) (w01 a b e c d f g) (w11 a b e d g) v0 v1 +
        (2 : Q) * (delta * (delta * bilinB c d f g u0 u1 v0 v1)) := by
    calc q2 a b e z0 z1
        = q2 a b e (delta * u0) (delta * u1) +
            q2 a b e (p0 a b e c d f g v0 v1) (p1 a b e c d f g v0 v1) +
            (2 : Q) * bilinA a b e (delta * u0) (delta * u1)
              (p0 a b e c d f g v0 v1) (p1 a b e c d f g v0 v1) := by
            exact quad_add a b e (delta * u0) (delta * u1)
              (p0 a b e c d f g v0 v1) (p1 a b e c d f g v0 v1)
        _ = (delta * delta) * q2 a b e u0 u1 +
            q2 a b e (p0 a b e c d f g v0 v1) (p1 a b e c d f g v0 v1) +
            (2 : Q) * (delta * bilinA a b e u0 u1
              (p0 a b e c d f g v0 v1) (p1 a b e c d f g v0 v1)) := by
            rw [quad_scale a b e delta u0 u1,
              bilin_scale a b e delta u0 u1 (p0 a b e c d f g v0 v1) (p1 a b e c d f g v0 v1)]
        _ = (delta * delta) * q2 a b e u0 u1 +
            q2 a b e (e * t0 - b * t1) ((-b) * t0 + a * t1) +
            (2 : Q) * (delta * bilinA a b e u0 u1 (e * t0 - b * t1) ((-b) * t0 + a * t1)) := by
            rw [hp0, hp1]
        _ = (delta * delta) * q2 a b e u0 u1 +
            delta * (e * (t0 * t0) - (2 * b) * (t0 * t1) + a * (t1 * t1)) +
            (2 : Q) * (delta * (delta * (u0 * t0 + u1 * t1))) := by
            rw [quad_adj a b e t0 t1, bilin_adj a b e u0 u1 t0 t1]
        _ = (delta * delta) * q2 a b e u0 u1 +
            delta * q2 (w00 a b e c f) (w01 a b e c d f g) (w11 a b e d g) v0 v1 +
            (2 : Q) * (delta * (delta * bilinB c d f g u0 u1 v0 v1)) := by
            rw [quadW_eq a b e c d f g v0 v1]
            have hdot : u0 * t0 + u1 * t1 = bilinB c d f g u0 u1 v0 v1 := by
              unfold bilinB t0 t1
              rfl
            rw [hdot]
  have hS : delta * q2 h i k v0 v1 -
      q2 (w00 a b e c f) (w01 a b e c d f g) (w11 a b e d g) v0 v1 =
      q2 (sp00 a b e c f h) (sp01 a b e c d f g i) (sp11 a b e d g k) v0 v1 :=
    schur_quad_eq delta (w00 a b e c f) (w01 a b e c d f g) (w11 a b e d g) h i k v0 v1
  have hcomb := block_combine delta (q2 a b e u0 u1) (bilinB c d f g u0 u1 v0 v1)
    (q2 h i k v0 v1) (q2 (w00 a b e c f) (w01 a b e c d f g) (w11 a b e d g) v0 v1)
  have hq4 : q4 a b c d e f g h i k u0 u1 v0 v1 =
      q2 a b e u0 u1 + (2 : Q) * bilinB c d f g u0 u1 v0 v1 + q2 h i k v0 v1 := by
    unfold q4
    rfl
  rw [hq4, hcomb, ← hz, hS]

theorem ldl4_pos_of_pivots (a b c d e f g h i k u0 u1 v0 v1 : Q)
    (ha : 0 < a) (hδ : 0 < disc2 a b e)
    (hs : 0 < sp00 a b e c f h) (hdet : 0 < spDet a b e c d f g h i k)
    (hne : ¬ (u0 = 0 ∧ u1 = 0 ∧ v0 = 0 ∧ v1 = 0)) :
    0 < q4 a b c d e f g h i k u0 u1 v0 v1 := by
  by_cases hv : v0 = 0 ∧ v1 = 0
  · rcases hv with ⟨hv0, hv1⟩
    have hu : ¬ (u0 = 0 ∧ u1 = 0) := by
      intro hu
      exact hne ⟨hu.1, hu.2, hv0, hv1⟩
    rw [hv0, hv1, q4_on_leading a b c d e f g h i k u0 u1]
    exact ldl2_pos_of_pivots a b e u0 u1 ha hδ hu
  · have hS : 0 < q2 (sp00 a b e c f h) (sp01 a b e c d f g i) (sp11 a b e d g k) v0 v1 :=
      ldl2_pos_of_pivots (sp00 a b e c f h) (sp01 a b e c d f g i) (sp11 a b e d g k)
        v0 v1 hs hdet hv
    have hscaled := block4_scaled a b c d e f g h i k u0 u1 v0 v1
    have hnn : 0 ≤ q2 a b e (disc2 a b e * u0 + p0 a b e c d f g v0 v1)
        (disc2 a b e * u1 + p1 a b e c d f g v0 v1) :=
      q2_nonneg_of_pivots a b e (disc2 a b e * u0 + p0 a b e c d f g v0 v1)
        (disc2 a b e * u1 + p1 a b e c d f g v0 v1) ha hδ
    have hsum : 0 < q2 a b e (disc2 a b e * u0 + p0 a b e c d f g v0 v1)
          (disc2 a b e * u1 + p1 a b e c d f g v0 v1) +
        disc2 a b e * q2 (sp00 a b e c f h) (sp01 a b e c d f g i) (sp11 a b e d g k) v0 v1 :=
      q_add_pos_of_nonneg_of_pos hnn (Rat.mul_pos hδ hS)
    have hmul : 0 < (disc2 a b e * disc2 a b e) * q4 a b c d e f g h i k u0 u1 v0 v1 := by
      rw [hscaled]
      exact hsum
    exact q_pos_of_mul_pos_left (Rat.mul_pos hδ hδ) hmul

theorem ldl4_pivots_of_posdef (a b c d e f g h i k : Q)
    (hpos : ∀ u0 u1 v0 v1, ¬ (u0 = 0 ∧ u1 = 0 ∧ v0 = 0 ∧ v1 = 0) →
      0 < q4 a b c d e f g h i k u0 u1 v0 v1) :
    0 < a ∧ 0 < disc2 a b e ∧ 0 < sp00 a b e c f h ∧ 0 < spDet a b e c d f g h i k := by
  have hlead : ∀ u0 u1, ¬ (u0 = 0 ∧ u1 = 0) → 0 < q2 a b e u0 u1 := by
    intro u0 u1 hne
    have hnz : ¬ (u0 = 0 ∧ u1 = 0 ∧ (0 : Q) = 0 ∧ (0 : Q) = 0) := by
      intro hc
      exact hne ⟨hc.1, hc.2.1⟩
    have hq := hpos u0 u1 0 0 hnz
    rw [q4_on_leading a b c d e f g h i k u0 u1] at hq
    exact hq
  have hp2 := ldl2_pivots_of_posdef a b e hlead
  have ha : 0 < a := hp2.1
  have hδ : 0 < disc2 a b e := hp2.2
  have hSchur : ∀ v0 v1, ¬ (v0 = 0 ∧ v1 = 0) →
      0 < q2 (sp00 a b e c f h) (sp01 a b e c d f g i) (sp11 a b e d g k) v0 v1 := by
    intro v0 v1 hv
    let delta : Q := disc2 a b e
    let u0 : Q := -p0 a b e c d f g v0 v1 / delta
    let u1 : Q := -p1 a b e c d f g v0 v1 / delta
    have hnz : ¬ (u0 = 0 ∧ u1 = 0 ∧ v0 = 0 ∧ v1 = 0) := by
      intro hc
      exact hv ⟨hc.2.2.1, hc.2.2.2⟩
    have hq4pos := hpos u0 u1 v0 v1 hnz
    have hz0 := q_shift_cancel delta (p0 a b e c d f g v0 v1) (q_ne_of_pos hδ)
    have hz1 := q_shift_cancel delta (p1 a b e c d f g v0 v1) (q_ne_of_pos hδ)
    have hsc := block4_scaled a b c d e f g h i k u0 u1 v0 v1
    rw [hz0, hz1, q2_zero a b e] at hsc
    have hclean : (delta * delta) * q4 a b c d e f g h i k u0 u1 v0 v1 =
        delta * q2 (sp00 a b e c f h) (sp01 a b e c d f g i) (sp11 a b e d g k) v0 v1 := by
      rw [hsc]
      grind
    have hdiv : q4 a b c d e f g h i k u0 u1 v0 v1 =
        q2 (sp00 a b e c f h) (sp01 a b e c d f g i) (sp11 a b e d g k) v0 v1 / delta := by
      apply q_mul_left_cancel (q_ne_of_pos (Rat.mul_pos hδ hδ))
      rw [hclean, q_sq_div delta
        (q2 (sp00 a b e c f h) (sp01 a b e c d f g i) (sp11 a b e d g k) v0 v1)
        (q_ne_of_pos hδ)]
    have hquot : 0 < q2 (sp00 a b e c f h) (sp01 a b e c d f g i) (sp11 a b e d g k) v0 v1 / delta := by
      rw [← hdiv]
      exact hq4pos
    rw [(q_mul_div_self delta
      (q2 (sp00 a b e c f h) (sp01 a b e c d f g i) (sp11 a b e d g k) v0 v1)
      (q_ne_of_pos hδ)).symm]
    exact Rat.mul_pos hδ hquot
  have hsp := ldl2_pivots_of_posdef (sp00 a b e c f h) (sp01 a b e c d f g i)
    (sp11 a b e d g k) hSchur
  exact ⟨ha, hδ, hsp.1, hsp.2⟩

theorem ldl4_posdef_iff_positive_pivots (a b c d e f g h i k : Q) :
    (∀ u0 u1 v0 v1, ¬ (u0 = 0 ∧ u1 = 0 ∧ v0 = 0 ∧ v1 = 0) →
      0 < q4 a b c d e f g h i k u0 u1 v0 v1) ↔
      0 < a ∧ 0 < disc2 a b e ∧ 0 < sp00 a b e c f h ∧ 0 < spDet a b e c d f g h i k := by
  constructor
  · intro hpos
    exact ldl4_pivots_of_posdef a b c d e f g h i k hpos
  · intro hpiv u0 u1 v0 v1 hne
    exact ldl4_pos_of_pivots a b c d e f g h i k u0 u1 v0 v1
      hpiv.1 hpiv.2.1 hpiv.2.2.1 hpiv.2.2.2 hne

theorem schur4_inertia_additivity (a b c d e f g h i k : Q)
    (ha : 0 < a) (hδ : 0 < disc2 a b e)
    (hs : 0 < sp00 a b e c f h) (hdet : 0 < spDet a b e c d f g h i k) :
    (npos a + npos (disc2 a b e / a) = 2 ∧
      nzero a + nzero (disc2 a b e / a) = 0 ∧
      nneg a + nneg (disc2 a b e / a) = 0) ∧
    (npos (sp00 a b e c f h / disc2 a b e) +
        npos (spDet a b e c d f g h i k / sp00 a b e c f h) = 2 ∧
      nzero (sp00 a b e c f h / disc2 a b e) +
        nzero (spDet a b e c d f g h i k / sp00 a b e c f h) = 0 ∧
      nneg (sp00 a b e c f h / disc2 a b e) +
        nneg (spDet a b e c d f g h i k / sp00 a b e c f h) = 0) ∧
    (npos a + npos (disc2 a b e / a) + npos (sp00 a b e c f h / disc2 a b e) +
        npos (spDet a b e c d f g h i k / sp00 a b e c f h) = 4 ∧
      nzero a + nzero (disc2 a b e / a) + nzero (sp00 a b e c f h / disc2 a b e) +
        nzero (spDet a b e c d f g h i k / sp00 a b e c f h) = 0 ∧
      nneg a + nneg (disc2 a b e / a) + nneg (sp00 a b e c f h / disc2 a b e) +
        nneg (spDet a b e c d f g h i k / sp00 a b e c f h) = 0) := by
  have h2 : 0 < disc2 a b e / a := q_div_pos_of_pos_of_pos hδ ha
  have h3 : 0 < sp00 a b e c f h / disc2 a b e := q_div_pos_of_pos_of_pos hs hδ
  have h4 : 0 < spDet a b e c d f g h i k / sp00 a b e c f h :=
    q_div_pos_of_pos_of_pos hdet hs
  exact ⟨inertia_positive_two a (disc2 a b e / a) ha h2,
    inertia_positive_two (sp00 a b e c f h / disc2 a b e)
      (spDet a b e c d f g h i k / sp00 a b e c f h) h3 h4,
    inertia_positive_four a (disc2 a b e / a) (sp00 a b e c f h / disc2 a b e)
      (spDet a b e c d f g h i k / sp00 a b e c f h) ha h2 h3 h4⟩

/-! ## Arnold fiber restriction, including an indefinite ambient family -/

@[irreducible] def ambientDiag (alpha beta gamma x0 x1 x2 : Q) : Q :=
  alpha * (x0 * x0) + beta * (x1 * x1) + gamma * (x2 * x2)

@[irreducible] def fiberQuad (alpha beta gamma n0 n2 y0 y1 : Q) : Q :=
  (alpha * (n2 * n2) + gamma * (n0 * n0)) * (y0 * y0) + beta * (y1 * y1)

theorem fiber_as_q2 (alpha beta gamma n0 n2 y0 y1 : Q) :
    fiberQuad alpha beta gamma n0 n2 y0 y1 =
      q2 (alpha * (n2 * n2) + gamma * (n0 * n0)) 0 beta y0 y1 := by
  unfold fiberQuad q2
  grind

theorem fiber_disc (p beta : Q) : disc2 p 0 beta = p * beta := by
  unfold disc2
  grind

theorem fiber_restrict (alpha beta gamma n0 n2 y0 y1 : Q) :
    ambientDiag alpha beta gamma (-n2 * y0) y1 (n0 * y0) =
      fiberQuad alpha beta gamma n0 n2 y0 y1 := by
  unfold ambientDiag fiberQuad
  grind

theorem fiber_tangent_z1 (n0 n2 : Q) : n0 * (-n2) + n2 * n0 = 0 := by grind

theorem fiber_tangent_z2 (n0 n2 : Q) : n0 * (0 : Q) + n2 * (0 : Q) = 0 := by grind

theorem ambient_e1 (alpha beta gamma : Q) : ambientDiag alpha beta gamma 1 0 0 = alpha := by
  unfold ambientDiag
  grind

theorem ambient_e3 (alpha beta gamma : Q) : ambientDiag alpha beta gamma 0 0 1 = gamma := by
  unfold ambientDiag
  grind

theorem arnold_fiber_restriction_of_positive_pivots (a b e : Q)
    (ha : 0 < a) (hd : 0 < disc2 a b e) :
    ∀ y0 y1, ¬ (y0 = 0 ∧ y1 = 0) → 0 < q2 a b e y0 y1 :=
  fun y0 y1 hne => ldl2_pos_of_pivots a b e y0 y1 ha hd hne

theorem arnold_fiber_universal_family (alpha beta gamma n0 n2 : Q)
    (halpha : 0 < alpha) (hbeta : 0 < beta) (hgamma : gamma < 0)
    (hdelta : 0 < alpha * (n2 * n2) + gamma * (n0 * n0)) :
    0 < ambientDiag alpha beta gamma 1 0 0 ∧
      ambientDiag alpha beta gamma 0 0 1 < 0 ∧
      n0 * (-n2) + n2 * n0 = 0 ∧
      n0 * (0 : Q) + n2 * (0 : Q) = 0 ∧
      ∀ y0 y1, ¬ (y0 = 0 ∧ y1 = 0) →
        0 < ambientDiag alpha beta gamma (-n2 * y0) y1 (n0 * y0) := by
  have hpos : 0 < ambientDiag alpha beta gamma 1 0 0 := by
    rw [ambient_e1 alpha beta gamma]
    exact halpha
  have hneg : ambientDiag alpha beta gamma 0 0 1 < 0 := by
    rw [ambient_e3 alpha beta gamma]
    exact hgamma
  have hPD : ∀ y0 y1, ¬ (y0 = 0 ∧ y1 = 0) →
      0 < ambientDiag alpha beta gamma (-n2 * y0) y1 (n0 * y0) := by
    intro y0 y1 hne
    rw [fiber_restrict alpha beta gamma n0 n2 y0 y1, fiber_as_q2 alpha beta gamma n0 n2 y0 y1]
    have hd : 0 < disc2 (alpha * (n2 * n2) + gamma * (n0 * n0)) 0 beta := by
      rw [fiber_disc]
      exact Rat.mul_pos hdelta hbeta
    exact ldl2_pos_of_pivots (alpha * (n2 * n2) + gamma * (n0 * n0)) 0 beta y0 y1 hdelta hd hne
  exact ⟨hpos, hneg, fiber_tangent_z1 n0 n2, fiber_tangent_z2 n0 n2, hPD⟩

theorem arnold_fiber_indefinite_regime (alpha beta gamma n0 n2 : Q)
    (hbeta : 0 < beta) (hdelta : alpha * (n2 * n2) + gamma * (n0 * n0) < 0) :
    fiberQuad alpha beta gamma n0 n2 1 0 < 0 ∧ 0 < fiberQuad alpha beta gamma n0 n2 0 1 := by
  have h0 : fiberQuad alpha beta gamma n0 n2 1 0 = alpha * (n2 * n2) + gamma * (n0 * n0) := by
    unfold fiberQuad
    grind
  have h1 : fiberQuad alpha beta gamma n0 n2 0 1 = beta := by
    unfold fiberQuad
    grind
  rw [h0, h1]
  exact ⟨hdelta, hbeta⟩

/-! ## Krechetnikov–Marsden sign flip and the 2×2 Hamiltonian obstruction -/

def hurwitz3 (a b c d : Q) : Q := a * b * c - a * a * d - c * c

def kmBracket (p q gam nu : Q) : Q :=
  (2 * (p + q)) * (nu * nu) + (2 * (p + q)) * gam + (p - q) * (p - q)

set_option maxHeartbeats 1000000 in
theorem km_config_det (lam nu p q g : Q) :
    (lam * lam + nu * lam + p) * (lam * lam + nu * lam + q) + (g * lam) * (g * lam) =
      lam * lam * lam * lam + (2 * nu) * (lam * lam * lam) +
        (nu * nu + p + q + g * g) * (lam * lam) + (nu * (p + q)) * lam + p * q := by
  grind

set_option maxHeartbeats 1000000 in
theorem km_hurwitz_identity (p q gam nu : Q) :
    hurwitz3 (2 * nu) (nu * nu + p + q + gam) (nu * (p + q)) (p * q) =
      (nu * nu) * kmBracket p q gam nu := by
  unfold hurwitz3 kmBracket
  grind

theorem krechetnikov_marsden_undamped_criterion (B C zeta : Q)
    (hB : 0 < B) (hC : 0 < C) (hz : 0 ≤ zeta) :
    0 < zeta * zeta + B * zeta + C := by
  exact q_add_pos_of_nonneg_of_pos
    (q_add_nonneg (q_sq_nonneg zeta) (Rat.mul_nonneg (Rat.le_of_lt hB) hz)) hC

theorem undamped_vertex_nonpos (B : Q) (hB : 0 ≤ B) : -B / 2 ≤ 0 :=
  q_div_nonpos_of_nonpos_of_pos (q_nonpos_of_nonneg hB) q_zero_lt_two

theorem krechetnikov_marsden_hurwitz_sign_flip (p q gam nu : Q)
    (hp : p < 0) (hq : q < 0) (hgam : 0 ≤ gam) (hnu : 0 < nu)
    (hB : 0 ≤ (p + q) + gam) :
    0 ≤ gam ∧ hurwitz3 (2 * nu) (nu * nu + p + q + gam) (nu * (p + q)) (p * q) < 0 := by
  have hsig : p + q < 0 := q_add_neg_of_neg_of_nonpos hp (Rat.le_of_lt hq)
  have hpi : 0 < p * q := q_mul_pos_of_neg_of_neg hp hq
  have h2sig : 2 * (p + q) < 0 := q_mul_neg_of_pos_of_neg q_zero_lt_two hsig
  have hgamle : -(p + q) ≤ gam := q_neg_le_of_add_nonneg hB
  have hmul := q_mul_le_mul_of_nonpos_left hgamle (Rat.le_of_lt h2sig)
  have h1 := q_add_le_add_left (c := (2 * (p + q)) * (nu * nu)) hmul
  have h2 := q_add_le_add_right (c := (p - q) * (p - q)) h1
  have hrhs : (2 * (p + q)) * (nu * nu) + (2 * (p + q)) * (-(p + q)) + (p - q) * (p - q) =
      (2 * (p + q)) * (nu * nu) + -((p + q) * (p + q)) + -(4 * (p * q)) := by grind
  have hle : kmBracket p q gam nu ≤
      (2 * (p + q)) * (nu * nu) + -((p + q) * (p + q)) + -(4 * (p * q)) := by
    unfold kmBracket
    rw [← hrhs]
    exact h2
  have hnu2 : 0 < nu * nu := q_sq_pos nu (q_ne_of_pos hnu)
  have hA : (2 * (p + q)) * (nu * nu) < 0 := q_mul_neg_of_neg_of_pos h2sig hnu2
  have hBn : -((p + q) * (p + q)) ≤ 0 := q_nonpos_of_nonneg (q_sq_nonneg (p + q))
  have h4pi : 0 < 4 * (p * q) := Rat.mul_pos q_zero_lt_four hpi
  have hC : -(4 * (p * q)) < 0 := q_neg_lt_neg_zero h4pi
  have hAB : (2 * (p + q)) * (nu * nu) + -((p + q) * (p + q)) < 0 :=
    q_add_neg_of_neg_of_nonpos hA hBn
  have hABC : (2 * (p + q)) * (nu * nu) + -((p + q) * (p + q)) + -(4 * (p * q)) < 0 :=
    q_add_neg_of_neg_of_nonpos hAB (Rat.le_of_lt hC)
  have hbr : kmBracket p q gam nu < 0 := q_lt_of_le_of_lt hle hABC
  have hneg : (nu * nu) * kmBracket p q gam nu < 0 := q_mul_neg_of_pos_of_neg hnu2 hbr
  rw [← km_hurwitz_identity p q gam nu] at hneg
  exact ⟨hgam, hneg⟩

theorem krechetnikov_marsden_definite_no_flip (p q gam nu : Q)
    (hp : 0 < p) (hq : 0 < q) (hgam : 0 ≤ gam) (hnu : 0 < nu) :
    0 < hurwitz3 (2 * nu) (nu * nu + p + q + gam) (nu * (p + q)) (p * q) := by
  have hsig : 0 < p + q := q_add_pos_of_pos_of_pos hp hq
  have h2 : 0 < 2 * (p + q) := Rat.mul_pos q_zero_lt_two hsig
  have hnu2 : 0 < nu * nu := q_sq_pos nu (q_ne_of_pos hnu)
  have hsum : 0 < (2 * (p + q)) * (nu * nu) + (2 * (p + q)) * gam :=
    q_add_pos_of_pos_of_nonneg (Rat.mul_pos h2 hnu2) (Rat.mul_nonneg (Rat.le_of_lt h2) hgam)
  have hbr : 0 < kmBracket p q gam nu := by
    unfold kmBracket
    exact q_add_pos_of_pos_of_nonneg hsum (q_sq_nonneg (p - q))
  have hpos : 0 < (nu * nu) * kmBracket p q gam nu := Rat.mul_pos hnu2 hbr
  rw [← km_hurwitz_identity p q gam nu] at hpos
  exact hpos

theorem routh_pencil_disc (nu : Q) :
    (2 * nu) * (2 * nu) - 4 * (nu * nu + 1) = -4 := by grind

theorem routh_stable_poly (nu lam : Q) :
    (lam + nu) * (lam + nu) + 1 = lam * lam + (2 * nu) * lam + (nu * nu + 1) := by grind

theorem routh_unstable_poly (nu lam : Q) :
    (lam - nu) * (lam - nu) + 1 = lam * lam - (2 * nu) * lam + (nu * nu + 1) := by grind

theorem routh_pencil_values_pos (nu lam : Q) :
    0 < (lam + nu) * (lam + nu) + 1 ∧ 0 < (lam - nu) * (lam - nu) + 1 :=
  ⟨q_add_pos_of_nonneg_of_pos (q_sq_nonneg (lam + nu)) q_zero_lt_one,
   q_add_pos_of_nonneg_of_pos (q_sq_nonneg (lam - nu)) q_zero_lt_one⟩

theorem routh_pencil_sign_flip (nu : Q) (hnu : 0 < nu) :
    0 < 2 * nu ∧ (2 * nu) * (-1 : Q) < 0 ∧
      (2 * nu) * (2 * nu) - 4 * (nu * nu + 1) = -4 := by
  have hpos : 0 < 2 * nu := Rat.mul_pos q_zero_lt_two hnu
  have hmul : (2 * nu) * (-1 : Q) = -(2 * nu) := by grind
  refine ⟨hpos, ?_, routh_pencil_disc nu⟩
  rw [hmul]
  exact q_neg_lt_neg_zero hpos

set_option maxHeartbeats 800000 in
theorem km_rayleigh_hurwitz (nu : Q) :
    hurwitz3 (2 * nu) (nu * nu + 5) (-(4 * nu)) 4 =
      (2 * nu) * (-(4 * nu * (nu * nu + 9))) := by
  unfold hurwitz3
  grind

theorem km_quartic_numerator_neg (nu : Q) (hnu : 0 < nu) :
    -4 * nu * (nu * nu + 9) < 0 ∧
      hurwitz3 (2 * nu) (nu * nu + 5) (-(4 * nu)) 4 < 0 := by
  have h9 : 0 < nu * nu + 9 := q_add_pos_of_nonneg_of_pos (q_sq_nonneg nu) q_zero_lt_nine
  have hpos : 0 < 4 * nu * (nu * nu + 9) :=
    Rat.mul_pos (Rat.mul_pos q_zero_lt_four hnu) h9
  have hnum0 : -(4 * nu * (nu * nu + 9)) < 0 := q_neg_lt_neg_zero hpos
  have hwritten : -4 * nu * (nu * nu + 9) < 0 := by
    rw [show -4 * nu * (nu * nu + 9) = -(4 * nu * (nu * nu + 9)) by grind]
    exact hnum0
  have hdelta : (2 * nu) * (-(4 * nu * (nu * nu + 9))) < 0 :=
    q_mul_neg_of_pos_of_neg (Rat.mul_pos q_zero_lt_two hnu) hnum0
  rw [← km_rayleigh_hurwitz nu] at hdelta
  exact ⟨hwritten, hdelta⟩

theorem odd_index_constant_term (lam nu g : Q) :
    (lam * lam + nu * lam + (1 : Q)) * (lam * lam + nu * lam + (-1)) + (g * lam) * (g * lam) =
      lam * lam * lam * lam + (2 * nu) * (lam * lam * lam) +
        (nu * nu + (1 : Q) + (-1) + g * g) * (lam * lam) +
        (nu * ((1 : Q) + (-1))) * lam + (1 : Q) * (-1) ∧
      (1 : Q) * (-1) = -1 := by
  refine ⟨km_config_det lam nu 1 (-1) g, ?_⟩
  grind

theorem odd_stiffness_mu_product (lam g : Q) :
    (lam * lam + (0 : Q) * lam + 2) * (lam * lam + (0 : Q) * lam + (-2)) + (g * lam) * (g * lam) =
      lam * lam * lam * lam + (2 * (0 : Q)) * (lam * lam * lam) +
        ((0 : Q) * 0 + 2 + (-2) + g * g) * (lam * lam) +
        ((0 : Q) * (2 + (-2))) * lam + (2 : Q) * (-2) ∧
      (2 : Q) * (-2) = -4 := by
  refine ⟨km_config_det lam 0 2 (-2) g, ?_⟩
  grind

/-- A 2×2 Hamiltonian block with opposite stiffness signs is already hyperbolic.
The constant term `s1 * s2` is negative, so Krechetnikov–Marsden damping is a
4-dimensional phase-space statement. -/
theorem two_by_two_hamiltonian_char (lam s1 s2 : Q) :
    lam * lam - (-s2) * s1 = lam * lam + s1 * s2 := by grind

theorem two_by_two_hamiltonian_obstruction (s1 s2 : Q) (hs : s1 * s2 < 0) :
    (0 : Q) * 0 + s1 * s2 < 0 ∧ 0 < -(s1 * s2) := by
  have heq : (0 : Q) * 0 + s1 * s2 = s1 * s2 := by grind
  rw [heq]
  exact ⟨hs, q_pos_of_neg_neg hs⟩

theorem deGregorio_balance (a alpha c0 mu : Q) (halpha : alpha ≠ 0)
    (h : alpha * (mu + a * c0) = c0 - 1) :
    mu = (c0 - 1) / alpha - a * c0 := by
  have hdiv : mu + a * c0 = (c0 - 1) / alpha := by
    apply q_mul_left_cancel halpha
    rw [q_mul_div_self alpha (c0 - 1) halpha]
    exact h
  have hsub : mu = (mu + a * c0) - a * c0 := by grind
  rw [hsub, hdiv]

theorem deGregorio_C1_mu (c0 : Q) :
    (c0 - 1) / (1 : Q) - (1 : Q) * c0 = -1 ∧
      (1 : Q) * ((-1 : Q) + (1 : Q) * c0) = c0 - 1 := by
  constructor
  · have hdiv : (c0 - 1) / (1 : Q) = c0 - 1 := by
      have hmul := q_mul_div_self (1 : Q) (c0 - 1) q_one_ne_zero
      have hone : (1 : Q) * ((c0 - 1) / 1) = (c0 - 1) / 1 := by grind
      rw [← hone, hmul]
    rw [hdiv]
    grind
  · grind

end ArnoldCasimirDss
