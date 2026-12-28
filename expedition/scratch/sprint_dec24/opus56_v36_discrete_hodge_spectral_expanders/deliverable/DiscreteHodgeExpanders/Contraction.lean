import DiscreteHodgeExpanders.Spectral

/-!
# Contraction of the discrete heat step

`step η L x = x - η L x`. The Laplacian enters through its form bounds
`a ≤ L ≤ b` on mean-zero vectors.
-/

namespace DiscreteHodgeExpanders

variable {n : Nat}

/-- One explicit heat step. -/
def step (η : Rat) (L : Mat n n) (x : Vec n) : Vec n := x - η * mv L x

/-- `t` heat steps. -/
def iter (η : Rat) (L : Mat n n) : Nat → Vec n → Vec n
  | 0, x => x
  | t + 1, x => step η L (iter η L t x)

theorem step_mean0 {L : Mat n n} (hi : Preserves L) (η : Rat) {x : Vec n} (hx : Mean0 x) :
    Mean0 (step η L x) := mean0_sub hx (mean0_smul _ (hi x hx))

theorem iter_mean0 {L : Mat n n} (hi : Preserves L) (η : Rat) {x : Vec n} (hx : Mean0 x) :
    ∀ t, Mean0 (iter η L t x)
  | 0 => hx
  | t + 1 => step_mean0 hi η (iter_mean0 hi η hx t)

theorem step_norm (η : Rat) (L : Mat n n) (x : Vec n) :
    ip (step η L x) (step η L x)
      = ip x x - 2 * (η * ip x (mv L x)) + η * (η * ip (mv L x) (mv L x)) := by
  unfold step
  simp only [ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right, ip_comm (mv L x) x]
  grind

/-- Sharp rate below the balance point: `(1 - η a)²` whenever `η (a + b) ≤ 2`. -/
theorem step_contract {L : Mat n n} (hs : Symm L) (hi : Preserves L) {a b η : Rat}
    (ha : FormLower L a) (hb : FormUpper L b) (h0 : 0 ≤ η) (h2 : η * (a + b) ≤ 2)
    {x : Vec n} (hx : Mean0 x) :
    ip (step η L x) (step η L x) ≤ (1 - η * a) * (1 - η * a) * ip x x := by
  rw [step_norm]
  have h3 := mul_le_left h0 (mul_le_left h0 (form_sandwich hs hi ha hb hx))
  have h4 := ha x hx
  have h5 := Rat.mul_nonneg (Rat.mul_nonneg h0 (b := 2 - η * (a + b)) (by grind))
    (b := ip x (mv L x) - a * ip x x) (by grind)
  grind

/-- The common sufficient condition `η b ≤ 1` implies the sharp one. -/
theorem step_contract_unit {L : Mat n n} (hs : Symm L) (hi : Preserves L) {a b η : Rat}
    (ha : FormLower L a) (hb : FormUpper L b) (hab : a ≤ b) (h0 : 0 ≤ η) (h2 : η * b ≤ 1)
    {x : Vec n} (hx : Mean0 x) :
    ip (step η L x) (step η L x) ≤ (1 - η * a) * (1 - η * a) * ip x x :=
  step_contract hs hi ha hb h0 (by have := mul_le_left h0 hab; grind) hx

/-- Rate past the balance point: `(1 - η b)²` whenever `η (a + b) ≥ 2`. -/
theorem step_contract_large {L : Mat n n} (hs : Symm L) (hi : Preserves L) {a b η : Rat}
    (ha : FormLower L a) (hb : FormUpper L b) (h0 : 0 ≤ η) (h2 : 2 ≤ η * (a + b))
    {x : Vec n} (hx : Mean0 x) :
    ip (step η L x) (step η L x) ≤ (1 - η * b) * (1 - η * b) * ip x x := by
  rw [step_norm]
  have h3 := mul_le_left h0 (mul_le_left h0 (form_sandwich hs hi ha hb hx))
  have h4 := hb x hx
  have h5 := Rat.mul_nonneg (Rat.mul_nonneg h0 (b := η * (a + b) - 2) (by grind))
    (b := b * ip x x - ip x (mv L x)) (by grind)
  grind

/-- An eigenvector is scaled by `1 - η c`. -/
theorem step_eigen {L : Mat n n} {c : Rat} {v : Vec n} (h : mv L v = c * v) (η : Rat) :
    step η L v = (1 - η * c) * v := by
  unfold step; rw [h]; funext i; simp only [vsub_apply, smul_apply]; grind

/-- The condition `η (a + b) ≤ 2` is necessary once `b` is an eigenvalue above `a`. -/
theorem step_condition_sharp {L : Mat n n} {a b η : Rat} {v : Vec n} (hv : v ≠ 0)
    (hb : mv L v = b * v) (hab : a < b) (h0 : 0 < η)
    (h : ip (step η L v) (step η L v) ≤ (1 - η * a) * (1 - η * a) * ip v v) :
    η * (a + b) ≤ 2 := by
  rw [step_eigen hb, ip_smul_left, ip_smul_right] at h
  have h1 := ip_self_pos hv
  have h2 : ip v v * ((1 - η * b) * (1 - η * b)) ≤ ip v v * ((1 - η * a) * (1 - η * a)) := by grind
  have h3 := le_of_mul h1 h2
  have h4 : 0 ≤ (η * (b - a)) * (2 - η * (a + b)) := by grind
  have := nonneg_of_mul (Rat.mul_pos h0 (b := b - a) (by grind)) h4
  grind

/-- Strict decrease for every step size in the open interval `(0, 2 / b)`. -/
theorem step_strict {L : Mat n n} (hs : Symm L) (hi : Preserves L) {a b η : Rat}
    (ha : FormLower L a) (hb : FormUpper L b) (hpos : 0 < a) (h0 : 0 < η) (h2 : η * b < 2)
    {x : Vec n} (hx : Mean0 x) (hne : x ≠ 0) : ip (step η L x) (step η L x) < ip x x := by
  have hxx := ip_self_pos hne
  have h1 := Rat.mul_pos hpos hxx
  have h4 := ha x hx
  have hz : FormLower L 0 := fun z hz => by
    have := ha z hz
    have := Rat.mul_nonneg (a := a) (by grind) (ip_self_nonneg z)
    grind
  have h3 := mul_le_left (a := η) (by grind)
    (mul_le_left (a := η) (by grind) (form_sandwich hs hi hz hb hx))
  have h5 := Rat.mul_pos (Rat.mul_pos h0 (b := 2 - η * b) (by grind))
    (b := ip x (mv L x)) (by grind)
  rw [step_norm]
  grind

/-- At `η b = 2` an eigenvector for `b` keeps its norm, so the interval is optimal. -/
theorem step_critical {L : Mat n n} {b η : Rat} {v : Vec n} (hb : mv L v = b * v)
    (h : η * b = 2) : ip (step η L v) (step η L v) = ip v v := by
  rw [step_eigen hb, h, ip_smul_left, ip_smul_right]; grind

/-- Decay of the Dirichlet energy itself. -/
theorem dirichlet_decay {L : Mat n n} (hs : Symm L) (hi : Preserves L) {a b η : Rat}
    (ha : FormLower L a) (hb : FormUpper L b) (hpos : 0 < a) (h0 : 0 ≤ η) (h2 : η * b ≤ 2)
    {x : Vec n} (hx : Mean0 x) :
    ip (step η L x) (mv L (step η L x)) ≤ (1 - η * a * (2 - η * b)) * ip x (mv L x) := by
  have e : ip (step η L x) (mv L (step η L x)) = ip x (mv L x)
      - 2 * (η * ip (mv L x) (mv L x)) + η * (η * ip (mv L x) (mv L (mv L x))) := by
    unfold step
    have := ip_mv_symm hs x (mv L x)
    simp only [mv_sub, mv_smul, ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right, ← this]
    grind
  have h3 := mul_le_left h0 (mul_le_left h0 (hb _ (hi x hx)))
  have h4 : a * ip x (mv L x) ≤ ip (mv L x) (mv L x) := by
    have h5 := cauchy_schwarz x (mv L x)
    have h6 := ha x hx
    have h7 := ip_self_nonneg (mv L x)
    have h8 := Rat.mul_nonneg (a := a) (by grind) (ip_self_nonneg x)
    by_cases e0 : ip x (mv L x) = 0
    · rw [e0]; grind
    · have h9 := mul_le_left h7 h6
      have h10 := mul_le_left (a := a) (by grind) h5
      exact le_of_mul (a := ip x (mv L x)) (by grind) (by grind)
  have h5 := mul_le_left (Rat.mul_nonneg h0 (b := 2 - η * b) (by grind)) h4
  rw [e]; grind

/-! ## Powers -/

theorem rat_pow_nonneg {q : Rat} (hq : 0 ≤ q) : ∀ t : Nat, 0 ≤ q ^ t
  | 0 => by rw [Rat.pow_zero]; decide +kernel
  | t + 1 => by rw [Rat.pow_succ]; exact Rat.mul_nonneg (rat_pow_nonneg hq t) hq

/-- Decay of the disagreement over `t` rounds. -/
theorem iter_contract {L : Mat n n} (hs : Symm L) (hi : Preserves L) {a b η : Rat}
    (ha : FormLower L a) (hb : FormUpper L b) (h0 : 0 ≤ η) (h2 : η * (a + b) ≤ 2)
    {x : Vec n} (hx : Mean0 x) :
    ∀ t, ip (iter η L t x) (iter η L t x) ≤ ((1 - η * a) * (1 - η * a)) ^ t * ip x x
  | 0 => by rw [Rat.pow_zero]; simp only [iter]; grind
  | t + 1 => by
    have h3 := step_contract hs hi ha hb h0 h2 (iter_mean0 hi η hx t)
    have h4 := mul_le_left (sq_nonneg (1 - η * a)) (iter_contract hs hi ha hb h0 h2 hx t)
    rw [Rat.pow_succ]; simp only [iter]; grind

/-- An eigenvector follows its rate with equality. -/
theorem iter_eigen {L : Mat n n} {c : Rat} {v : Vec n} (h : mv L v = c * v) (η : Rat) :
    ∀ t, iter η L t v = (1 - η * c) ^ t * v
  | 0 => by funext i; rw [Rat.pow_zero, smul_apply]; simp only [iter]; grind
  | t + 1 => by
    simp only [iter]
    rw [iter_eigen h η t]
    unfold step
    rw [mv_smul, h, Rat.pow_succ]
    funext i; simp only [vsub_apply, smul_apply]; grind

/-! ## Splitting off the mean -/

/-- Deviation from the average value. -/
def center (x : Vec n) : Vec n := x - (fsum x / (n : Rat)) * one

theorem center_mean0 (hn : 0 < n) (x : Vec n) : Mean0 (center x) := by
  unfold Mean0 center
  have h : (n : Rat) ≠ 0 := by simpa using Nat.ne_of_gt hn
  rw [ip_sub_right, ip_smul_right, ip_one_one, ip_one, Rat.div_mul_cancel h]; grind

/-- The average is conserved and the deviation evolves by the same step. -/
theorem center_step {W : Mat n n} (hs : Symm W) (η : Rat) (x : Vec n) :
    center (step η (lapM W) x) = step η (lapM W) (center x) := by
  have h1 : fsum (step η (lapM W) x) = fsum x := by
    rw [← ip_one, step, ip_sub_right, ip_smul_right, ip_one, ip_one, conservation hs]; grind
  have h2 : mv (lapM W) (center x) = mv (lapM W) x := by
    unfold center; rw [mv_sub, lap_const]; funext i; simp only [vsub_apply, vzero_apply]; grind
  unfold center at *
  rw [h1]
  unfold step at *
  rw [h2]; funext i; simp only [vsub_apply, smul_apply]; grind

theorem center_iter {W : Mat n n} (hs : Symm W) (η : Rat) (x : Vec n) :
    ∀ t, center (iter η (lapM W) t x) = iter η (lapM W) t (center x)
  | 0 => rfl
  | t + 1 => by simp only [iter]; rw [center_step hs, center_iter hs η x t]

end DiscreteHodgeExpanders
