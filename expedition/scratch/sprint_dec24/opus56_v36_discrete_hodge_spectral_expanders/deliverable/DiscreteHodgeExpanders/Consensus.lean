import DiscreteHodgeExpanders.Petersen
import DiscreteHodgeExpanders.Bottleneck
import DiscreteHodgeExpanders.Contraction

/-!
# Rounds needed for linear averaging

`ReachedIn L η t ε` says that `t` steps with step size `η` shrink the squared
disagreement of every starting vector by the factor `ε`. Lower bounds on `t` are
stated without logarithms, through Bernoulli's inequality.
-/

namespace DiscreteHodgeExpanders

open Graph

variable {n : Nat}

/-- Worst-case contraction of the squared disagreement by `ε` within `t` rounds. -/
def ReachedIn (L : Mat n n) (η : Rat) (t : Nat) (ε : Rat) : Prop :=
  ∀ x, Mean0 x → ip (iter η L t x) (iter η L t x) ≤ ε * ip x x

theorem center_of_mean0 {x : Vec n} (hx : Mean0 x) : center x = x := by
  unfold Mean0 at hx; rw [ip_one] at hx
  unfold center; rw [hx]; funext i
  simp only [vsub_apply, smul_apply, Rat.div_def]; grind

/-- The definition covers arbitrary starting vectors through their deviation from the mean. -/
theorem reachedIn_iff_center (hn : 0 < n) {W : Mat n n} (hs : Symm W) (η : Rat) (t : Nat)
    (ε : Rat) : ReachedIn (lapM W) η t ε ↔
      ∀ x, ip (center (iter η (lapM W) t x)) (center (iter η (lapM W) t x))
        ≤ ε * ip (center x) (center x) := by
  constructor
  · intro h x; rw [center_iter hs]; exact h _ (center_mean0 hn x)
  · intro h x hx; have := h x; rwa [center_iter hs, center_of_mean0 hx] at this

/-! ## Powers and Bernoulli's inequality -/

theorem rat_pow_le {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) : ∀ t : Nat, a ^ t ≤ b ^ t
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | t + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ]
    have h1 := mul_le_left ha (rat_pow_le ha h t)
    have h2 := mul_le_left (rat_pow_nonneg (q := b) (by grind) t) h
    grind

theorem rat_pow_mul (a : Rat) (j : Nat) : ∀ k, a ^ (j * k) = (a ^ j) ^ k
  | 0 => by rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
  | k + 1 => by rw [Nat.mul_succ, rat_pow_add, rat_pow_mul a j k, Rat.pow_succ]

theorem rat_mul_pow (a b : Rat) : ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => by simp only [Rat.pow_zero]; grind
  | k + 1 => by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, rat_mul_pow a b k]; grind

theorem bernoulli {y : Rat} (hy : 0 ≤ 1 + y) : ∀ t : Nat, 1 + (t : Rat) * y ≤ (1 + y) ^ t
  | 0 => by
    rw [Rat.pow_zero]
    have : ((0 : Nat) : Rat) = 0 := rfl
    rw [this]; grind
  | t + 1 => by
    have h1 := mul_le_left hy (bernoulli hy t)
    have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := t)) (sq_nonneg y)
    rw [Rat.pow_succ, Rat.natCast_add]
    have : ((1 : Nat) : Rat) = 1 := rfl
    rw [this]; grind

/-- `1 - 2 t c ≤ ((1 - c)²)ᵗ` for every rational `c`. -/
theorem bernoulli_sq (c : Rat) (t : Nat) :
    1 - 2 * ((t : Rat) * c) ≤ ((1 - c) * (1 - c)) ^ t := by
  have h1 := sq_nonneg (1 - c)
  have h2 := bernoulli (y := (1 - c) * (1 - c) - 1) (by grind) t
  have h3 : 1 + ((1 - c) * (1 - c) - 1) = (1 - c) * (1 - c) := by grind
  have h4 := Rat.mul_nonneg (Rat.natCast_nonneg (a := t)) (sq_nonneg c)
  rw [h3] at h2; grind

/-! ## Lower bounds from a single test vector -/

theorem step_adj {L : Mat n n} (hs : Symm L) (η : Rat) (x y : Vec n) :
    ip (step η L x) y = ip x (step η L y) := by
  unfold step
  rw [ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right, ip_mv_symm hs]

/-- Successive norm ratios do not decrease, so the first ratio bounds all later ones. The
vector `x` has Rayleigh quotient `ρ`; the step size is unrestricted. -/
theorem iter_ratio {L : Mat n n} (hs : Symm L) {ρ : Rat} (η : Rat) {x : Vec n}
    (hx : ip x (mv L x) = ρ * ip x x) : ∀ t,
      (1 - η * ρ) * (1 - η * ρ) * ip (iter η L t x) (iter η L t x)
        ≤ ip (iter η L (t + 1) x) (iter η L (t + 1) x)
  | 0 => by
    simp only [iter]
    have h1 : ip x (step η L x) = (1 - η * ρ) * ip x x := by
      unfold step; rw [ip_sub_right, ip_smul_right, hx]; grind
    have h2 := cauchy_schwarz x (step η L x)
    rw [h1] at h2
    have h3 := ip_self_nonneg x
    by_cases e : ip x x = 0
    · rw [e]; have := ip_self_nonneg (step η L x); grind
    · exact le_of_mul (a := ip x x) (by grind) (by grind)
  | t + 1 => by
    have ih := iter_ratio hs η hx t
    have h1 : ip (iter η L t x) (iter η L (t + 1 + 1) x)
        = ip (iter η L (t + 1) x) (iter η L (t + 1) x) := (step_adj hs η _ _).symm
    have h2 := cauchy_schwarz (iter η L t x) (iter η L (t + 1 + 1) x)
    rw [h1] at h2
    have h3 := ip_self_nonneg (iter η L t x)
    have h4 := ip_self_nonneg (iter η L (t + 1) x)
    have h5 := ip_self_nonneg (iter η L (t + 1 + 1) x)
    by_cases e : ip (iter η L t x) (iter η L t x) = 0
    · have e1 : ip (iter η L (t + 1) x) (iter η L (t + 1) x) = 0 := by
        apply eq_zero_of_sq
        rw [e] at h2
        have := sq_nonneg (ip (iter η L (t + 1) x) (iter η L (t + 1) x))
        grind
      rw [e1]; grind
    · have h6 := mul_le_left h4 ih
      exact le_of_mul (a := ip (iter η L t x) (iter η L t x)) (by grind) (by grind)

/-- A vector with Rayleigh quotient `ρ` keeps at least the fraction `(1 - η ρ)²ᵗ` of its
squared norm. -/
theorem iter_lower {L : Mat n n} (hs : Symm L) {ρ : Rat} (η : Rat) {x : Vec n}
    (hx : ip x (mv L x) = ρ * ip x x) : ∀ t,
      ((1 - η * ρ) * (1 - η * ρ)) ^ t * ip x x ≤ ip (iter η L t x) (iter η L t x)
  | 0 => by rw [Rat.pow_zero]; simp only [iter]; grind
  | t + 1 => by
    have h1 := iter_ratio hs η hx t
    have h2 := mul_le_left (sq_nonneg (1 - η * ρ)) (iter_lower hs η hx t)
    rw [Rat.pow_succ]; grind

/-- Any achieved contraction factor is at least `(1 - η ρ)²ᵗ`. -/
theorem reached_ge {L : Mat n n} (hs : Symm L) {ρ η ε : Rat} {x : Vec n} {t : Nat} (h0 : x ≠ 0)
    (hm : Mean0 x) (hx : ip x (mv L x) = ρ * ip x x) (h : ReachedIn L η t ε) :
    ((1 - η * ρ) * (1 - η * ρ)) ^ t ≤ ε := by
  have h1 := iter_lower hs η hx t
  have h2 := h x hm
  exact le_of_mul (ip_self_pos h0) (by grind)

/-- Round bound without logarithms: `1 - ε ≤ 2 t η ρ`. -/
theorem rounds_lower {L : Mat n n} (hs : Symm L) {ρ η ε : Rat} {x : Vec n} {t : Nat} (h0 : x ≠ 0)
    (hm : Mean0 x) (hx : ip x (mv L x) = ρ * ip x x) (h : ReachedIn L η t ε) :
    1 - ε ≤ 2 * ((t : Rat) * (η * ρ)) := by
  have h1 := reached_ge hs h0 hm hx h
  have h2 := bernoulli_sq (η * ρ) t
  grind

/-- The same bound solved for `t`. -/
theorem rounds_lower_div {L : Mat n n} (hs : Symm L) {ρ η ε : Rat} {x : Vec n} {t : Nat}
    (h0 : x ≠ 0) (hm : Mean0 x) (hx : ip x (mv L x) = ρ * ip x x) (hp : 0 < η * ρ)
    (h : ReachedIn L η t ε) : (1 - ε) / (2 * (η * ρ)) ≤ (t : Rat) := by
  have h1 := rounds_lower hs h0 hm hx h
  have e : (1 - ε) / (2 * (η * ρ)) * (2 * (η * ρ)) = 1 - ε := Rat.div_mul_cancel (by grind)
  exact le_of_mul (a := 2 * (η * ρ)) (by grind) (by grind)

/-- Exact worst case. If `a` is attained and `η (a + b) ≤ 2`, then `t` rounds reach `ε`
exactly when `(1 - η a)²ᵗ ≤ ε`. -/
theorem reached_iff {L : Mat n n} (hs : Symm L) (hi : Preserves L) {a b η ε : Rat}
    (ha : FormLower L a) (hb : FormUpper L b) (h0 : 0 ≤ η) (h2 : η * (a + b) ≤ 2) {x : Vec n}
    (hx0 : x ≠ 0) (hm : Mean0 x) (hx : ip x (mv L x) = a * ip x x) (t : Nat) :
    ReachedIn L η t ε ↔ ((1 - η * a) * (1 - η * a)) ^ t ≤ ε := by
  constructor
  · exact reached_ge hs hx0 hm hx
  · intro h y hy
    have h3 := iter_contract hs hi ha hb h0 h2 hy t
    have h4 := mul_le_left (ip_self_nonneg y) h
    grind

/-! ## Condition ratio: bounds for every step size -/

/-- For every step size one of the two extreme modes contracts no faster than
`((b - a)/(b + a))²` per round. -/
theorem condition_lower {L : Mat n n} (hs : Symm L) {a b η ε : Rat} (h0 : 0 < a) (hab : a ≤ b)
    {x y : Vec n} (hx0 : x ≠ 0) (hxm : Mean0 x) (hx : ip x (mv L x) = a * ip x x)
    (hy0 : y ≠ 0) (hym : Mean0 y) (hy : ip y (mv L y) = b * ip y y) {t : Nat}
    (h : ReachedIn L η t ε) : ((b - a) / (b + a) * ((b - a) / (b + a))) ^ t ≤ ε := by
  have h1 := reached_ge hs hx0 hxm hx h
  have h2 := reached_ge hs hy0 hym hy h
  have hp : 0 < b + a := by grind
  have e : (b - a) / (b + a) * (b + a) = b - a := Rat.div_mul_cancel (by grind)
  generalize (b - a) / (b + a) = q at *
  have hq : 0 ≤ q := nonneg_of_mul hp (by grind)
  have hqq := Rat.mul_nonneg hq hq
  have mono : ∀ c, q ≤ c → q * q ≤ c * c := fun c hc => by
    have := mul_le_left hq hc
    have := mul_le_left (a := c) (by grind) hc
    grind
  rcases Rat.le_total (a := η * (b + a)) (b := 2) with hη | hη
  · have h3 := mul_le_left (a := a) (by grind) hη
    have h4 : q ≤ 1 - η * a := le_of_mul hp (by grind)
    have h5 := rat_pow_le hqq (mono _ h4) t
    grind
  · have h3 := mul_le_left (a := b) (by grind) hη
    have h4 : q ≤ η * b - 1 := le_of_mul hp (by grind)
    have h6 : (η * b - 1) * (η * b - 1) = (1 - η * b) * (1 - η * b) := by grind
    have h5 := rat_pow_le hqq (mono _ h4) t
    rw [h6] at h5; grind

/-- Round bound in terms of the condition ratio: `(1 - ε)(a + b) ≤ 4 a t` for every step
size. With `κ = b / a` this reads `t ≥ (1 - ε)(κ + 1) / 4`. -/
theorem condition_rounds {L : Mat n n} (hs : Symm L) {a b η ε : Rat} (h0 : 0 < a) (hab : a ≤ b)
    {x y : Vec n} (hx0 : x ≠ 0) (hxm : Mean0 x) (hx : ip x (mv L x) = a * ip x x)
    (hy0 : y ≠ 0) (hym : Mean0 y) (hy : ip y (mv L y) = b * ip y y) {t : Nat}
    (h : ReachedIn L η t ε) : (1 - ε) * (a + b) ≤ 4 * (a * (t : Rat)) := by
  have h1 := condition_lower hs h0 hab hx0 hxm hx hy0 hym hy h
  have hp : 0 < b + a := by grind
  have e : (b - a) / (b + a) * (b + a) = b - a := Rat.div_mul_cancel (by grind)
  generalize (b - a) / (b + a) = q at *
  have h2 := bernoulli_sq (1 - q) t
  have h3 : (1 - (1 - q)) * (1 - (1 - q)) = q * q := by grind
  rw [h3] at h2
  have h4 : 1 - ε ≤ 2 * ((t : Rat) * (1 - q)) := by grind
  have h5 := mul_le_left (a := b + a) (by grind) h4
  have h6 : (b + a) * (1 - q) = 2 * a := by grind
  have h7 : (b + a) * (2 * ((t : Rat) * (1 - q))) = 4 * (a * (t : Rat)) := by
    rw [show (b + a) * (2 * ((t : Rat) * (1 - q))) = 2 * (t : Rat) * ((b + a) * (1 - q)) by grind, h6]
    grind
  grind

/-- The step size `2 / (a + b)` attains the condition-ratio rate. -/
theorem condition_attained {L : Mat n n} (hs : Symm L) (hi : Preserves L) {a b : Rat} (h0 : 0 < a)
    (hab : a ≤ b) (ha : FormLower L a) (hb : FormUpper L b) (t : Nat) :
    ReachedIn L (2 / (b + a)) t (((b - a) / (b + a) * ((b - a) / (b + a))) ^ t) := by
  intro x hx
  have hp : 0 < b + a := by grind
  have e1 : (b - a) / (b + a) * (b + a) = b - a := Rat.div_mul_cancel (by grind)
  have e2 : 2 / (b + a) * (b + a) = 2 := Rat.div_mul_cancel (by grind)
  generalize (b - a) / (b + a) = q at *
  generalize 2 / (b + a) = η at *
  have hη : 0 ≤ η := nonneg_of_mul hp (by grind)
  have h1 := iter_contract hs hi ha hb hη (by grind) hx t
  have h2 : 1 - η * a = q := mul_cancel (a := b + a) (by grind) (by grind)
  rwa [h2] at h1

/-! ## Cuts -/

/-- Every cut limits the speed of averaging on every graph:
`(1 - ε) |S| (1 - |S|/n) ≤ 2 t η |∂S|`. -/
theorem cut_rounds (G : Graph n) (hn : 0 < n) {S : VSet n} {η ε : Rat} {t : Nat}
    (hS : 0 < (card S : Rat) * (1 - (card S : Rat) / (n : Rat))) (h : ReachedIn G.L η t ε) :
    (1 - ε) * ((card S : Rat) * (1 - (card S : Rat) / (n : Rat)))
      ≤ 2 * ((t : Rat) * (η * (G.boundary S : Rat))) := by
  have h0 : ctr S ≠ 0 := fun e => by
    have := ctr_norm hn S
    rw [e, ip_zero_left] at this; grind
  have e := G.ctr_energy S
  have e2 := ctr_norm hn S
  generalize (card S : Rat) * (1 - (card S : Rat) / (n : Rat)) = c at *
  have e3 : (G.boundary S : Rat) / c * c = (G.boundary S : Rat) := Rat.div_mul_cancel (by grind)
  have h1 := rounds_lower (ρ := (G.boundary S : Rat) / c) (symm_lapM G.symm_A) h0
    (ctr_mean0 hn S) (by rw [e2, e3]; exact e) h
  have h2 := mul_le_left (a := c) (by grind) h1
  generalize (G.boundary S : Rat) / c = r at *
  rw [← e3]; grind

/-! ## Logarithmic upper bound -/

/-- `(1 - 1/k)ᵏ ≤ 1/2` for every positive integer `k`. -/
theorem half_life {k : Nat} (hk : 0 < k) : (1 - 1 / (k : Rat)) ^ k ≤ 1 / 2 := by
  have hp := cast_pos hk
  have h1k : (1 : Rat) ≤ (k : Rat) := cast_le hk
  have e : 1 / (k : Rat) * (k : Rat) = 1 := Rat.div_mul_cancel (by grind)
  generalize 1 / (k : Rat) = r at *
  have hr : 0 ≤ r := nonneg_of_mul hp (by grind)
  have hr1 : r ≤ 1 := le_of_mul hp (by grind)
  have h1 := bernoulli (y := r) (by grind) k
  have h2 : ((1 - r) * (1 + r)) ^ k ≤ 1 ^ k := by
    have := Rat.mul_nonneg hr hr
    have := Rat.mul_nonneg (a := 1 - r) (b := 1 + r) (by grind) (by grind)
    exact rat_pow_le this (by grind) k
  have h3 : ∀ j : Nat, (1 : Rat) ^ j = 1 := fun j => by
    induction j with
    | zero => exact Rat.pow_zero _
    | succ j ih => rw [Rat.pow_succ, ih]; grind
  rw [h3, rat_mul_pow] at h2
  have h4 := rat_pow_nonneg (q := 1 - r) (by grind) k
  have h5 := mul_le_left h4 (b := 2) (c := (1 + r) ^ k) (by grind)
  grind

/-- With `1/k ≤ η a`, every block of `k` rounds quarters the squared disagreement. -/
theorem log_rounds {L : Mat n n} (hs : Symm L) (hi : Preserves L) {a b η : Rat}
    (ha : FormLower L a) (hb : FormUpper L b) (h0 : 0 ≤ η) (h2 : η * (a + b) ≤ 2) {k : Nat}
    (hk : 0 < k) (h3 : 1 / (k : Rat) ≤ η * a) (h4 : η * a ≤ 1) (m : Nat) :
    ReachedIn L η (k * m) ((1 / 4) ^ m) := by
  intro x hx
  have h5 := iter_contract hs hi ha hb h0 h2 hx (k * m)
  have h6 := half_life hk
  have h7 := rat_pow_le (a := 1 - η * a) (b := 1 - 1 / (k : Rat)) (by grind) (by grind) k
  have h8 := rat_pow_nonneg (q := 1 - η * a) (by grind) k
  have h9 : ((1 - η * a) * (1 - η * a)) ^ k ≤ 1 / 4 := by
    rw [rat_mul_pow]
    have h10 : (1 - η * a) ^ k ≤ 1 / 2 := by grind
    have h11 := mul_le_left h8 h10
    grind
  have h12 := rat_pow_le (rat_pow_nonneg (sq_nonneg (1 - η * a)) k) h9 m
  rw [← rat_pow_mul] at h12
  have h13 := mul_le_left (ip_self_nonneg x) h12
  grind

theorem quarter_pow {m : Nat} (h : n ≤ 2 ^ m) : (n : Rat) * (n : Rat) * (1 / 4) ^ m ≤ 1 := by
  have h1 : ∀ m : Nat, ((2 ^ m : Nat) : Rat) * ((2 ^ m : Nat) : Rat) * (1 / 4) ^ m = 1 := by
    intro m
    induction m with
    | zero => rw [Rat.pow_zero]; decide +kernel
    | succ m ih =>
      rw [Nat.pow_succ, Rat.natCast_mul, Rat.pow_succ]
      have : ((2 : Nat) : Rat) = 2 := rfl
      rw [this]; grind
  have h2 := h1 m
  have h3 := cast_le h
  have h4 : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have h5 := mul_le_left h4 h3
  have h6 := mul_le_left (a := ((2 ^ m : Nat) : Rat)) (by grind) h3
  have h7 := mul_le_left (rat_pow_nonneg (q := 1 / 4) (by decide +kernel) m)
    (b := (n : Rat) * (n : Rat)) (c := ((2 ^ m : Nat) : Rat) * ((2 ^ m : Nat) : Rat)) (by grind)
  grind

/-- Logarithmic latency on a `d`-regular graph with gap `a`. With step size `1/(2 d)` and
`k ≥ 2 d / a`, the squared disagreement falls by the factor `n²` within
`k (log₂ n + 1)` rounds. -/
theorem regular_log_latency (G : Graph n) {d : Nat} (hd : 0 < d) (h : G.Regular d)
    {a : Rat} (ha : FormLower G.L a) (h1 : a ≤ 2 * (d : Rat)) {k : Nat} (hk : 0 < k)
    (h2 : 2 * (d : Rat) ≤ (k : Rat) * a) {x : Vec n} (hx : Mean0 x) :
    (n : Rat) * (n : Rat) * ip (iter (1 / (2 * (d : Rat))) G.L (k * (Nat.log2 n + 1)) x)
      (iter (1 / (2 * (d : Rat))) G.L (k * (Nat.log2 n + 1)) x) ≤ ip x x := by
  have pd := cast_pos hd
  have pk := cast_pos hk
  have e1 : 1 / (2 * (d : Rat)) * (2 * (d : Rat)) = 1 := Rat.div_mul_cancel (by grind)
  have e2 : 1 / (k : Rat) * (k : Rat) = 1 := Rat.div_mul_cancel (by grind)
  have p2d : 0 < 2 * (d : Rat) := by grind
  have h3 : 1 / (k : Rat) ≤ 1 / (2 * (d : Rat)) * a := by
    refine le_of_mul (Rat.mul_pos p2d pk) ?_
    generalize 1 / (2 * (d : Rat)) = r at *
    generalize 1 / (k : Rat) = s at *
    have l1 : 2 * (d : Rat) * (k : Rat) * s = 2 * (d : Rat) * (s * (k : Rat)) := by grind
    have l2 : 2 * (d : Rat) * (k : Rat) * (r * a) = r * (2 * (d : Rat)) * ((k : Rat) * a) := by grind
    rw [l1, l2, e1, e2]; grind
  have h4 : 1 / (2 * (d : Rat)) * a ≤ 1 := by
    refine le_of_mul p2d ?_
    generalize 1 / (2 * (d : Rat)) = r at *
    have l2 : 2 * (d : Rat) * (r * a) = r * (2 * (d : Rat)) * a := by grind
    rw [l2, e1]; grind
  have h0 : 0 ≤ 1 / (2 * (d : Rat)) := nonneg_of_mul p2d (by grind)
  have h5 := log_rounds (symm_lapM G.symm_A) (preserves_lap G.symm_A) ha (G.lap_upper_two_deg h) h0
    (by rw [show 1 / (2 * (d : Rat)) * (a + 2 * (d : Rat))
          = 1 / (2 * (d : Rat)) * a + 1 / (2 * (d : Rat)) * (2 * (d : Rat)) by grind, e1]; grind)
    hk h3 h4 (Nat.log2 n + 1) x hx
  have h6 := quarter_pow (n := n) (Nat.le_of_lt Nat.lt_log2_self)
  have h7 := mul_le_left (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n))) h5
  have h8 := mul_le_left (ip_self_nonneg x) h6
  unfold Graph.L at h7 ⊢
  grind

/-! ## Quadratic latency on paths -/

/-- Path on `n` vertices. -/
def path (n : Nat) : Graph n where
  adj u v := decide (u.val + 1 = v.val ∨ v.val + 1 = u.val)
  symm u v := by
    by_cases h1 : u.val + 1 = v.val <;> by_cases h2 : v.val + 1 = u.val <;> simp [h1, h2]
  irrefl u := by simp

/-- Centred linear profile `2 u + 1 - n`. -/
def ramp (n : Nat) : Vec n := fun u => 2 * (u.val : Rat) + (1 - (n : Rat))

theorem linear_sum : ∀ (n : Nat) (c : Rat),
    fsum (fun u : Fin n => 2 * (u.val : Rat) + c) = (n : Rat) * ((n : Rat) - 1) + (n : Rat) * c
  | 0, c => by have : ((0 : Nat) : Rat) = 0 := rfl; rw [this]; simp only [fsum]; grind
  | n + 1, c => by
    have e : fsum (fun u : Fin n => 2 * (u.succ.val : Rat) + c)
        = fsum (fun u : Fin n => 2 * (u.val : Rat) + (c + 2)) := fsum_congr (fun u => by
      rw [Fin.val_succ, Rat.natCast_add]; have : ((1 : Nat) : Rat) = 1 := rfl; rw [this]; grind)
    simp only [fsum]
    rw [e, linear_sum n (c + 2), Rat.natCast_add]
    have h0 : (((0 : Fin (n + 1)).val : Nat) : Rat) = 0 := rfl
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h0, h1]; grind

theorem square_sum : ∀ (n : Nat) (c : Rat),
    3 * fsum (fun u : Fin n => (2 * (u.val : Rat) + c) * (2 * (u.val : Rat) + c))
      = 2 * ((n : Rat) * ((n : Rat) - 1) * (2 * (n : Rat) - 1))
        + 6 * (c * ((n : Rat) * ((n : Rat) - 1))) + 3 * ((n : Rat) * (c * c))
  | 0, c => by have : ((0 : Nat) : Rat) = 0 := rfl; rw [this]; simp only [fsum]; grind
  | n + 1, c => by
    have e : fsum (fun u : Fin n => (2 * (u.succ.val : Rat) + c) * (2 * (u.succ.val : Rat) + c))
        = fsum (fun u : Fin n => (2 * (u.val : Rat) + (c + 2)) * (2 * (u.val : Rat) + (c + 2))) :=
      fsum_congr (fun u => by
        rw [Fin.val_succ, Rat.natCast_add]; have : ((1 : Nat) : Rat) = 1 := rfl; rw [this]; grind)
    have ih := square_sum n (c + 2)
    simp only [fsum]
    rw [e, Rat.natCast_add]
    have h0 : (((0 : Fin (n + 1)).val : Nat) : Rat) = 0 := rfl
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h0, h1]; grind

theorem ramp_mean0 (n : Nat) : Mean0 (ramp n) := by
  unfold Mean0; rw [ip_one]
  exact (linear_sum n _).trans (by grind)

theorem ramp_norm (n : Nat) :
    3 * ip (ramp n) (ramp n) = (n : Rat) * ((n : Rat) - 1) * ((n : Rat) + 1) :=
  (square_sum n _).trans (by grind)

theorem path_A_succ (n : Nat) (u v : Fin n) :
    (path (n + 1)).A u.succ v.succ = (path n).A u v := by
  unfold Graph.A path; simp only [Fin.val_succ, Nat.add_right_cancel_iff]

theorem path_first_row (n : Nat) :
    fsum (fun v : Fin (n + 1) => (path (n + 2)).A 0 v.succ) = 1 := by
  have h1 : (path (n + 2)).A 0 (0 : Fin (n + 1)).succ = 1 := by simp [Graph.A, path]
  have h2 : fsum (fun v : Fin n => (path (n + 2)).A 0 v.succ.succ) = 0 := by
    rw [← fsum_zero (n := n)]
    exact fsum_congr (fun v => by simp [Graph.A, path])
  simp only [fsum, h1, h2]; grind

/-- A path on `n + 1` vertices has `n` edges, hence `2 n` ordered adjacent pairs. -/
theorem path_total : ∀ n : Nat,
    fsum (fun u => fsum (fun v => (path (n + 1)).A u v)) = 2 * (n : Rat)
  | 0 => by decide +kernel
  | n + 1 => by
    have ih := path_total n
    have h0 : (path (n + 2)).A 0 0 = 0 := by simp [Graph.A, path]
    have hr := path_first_row n
    have hc : fsum (fun u : Fin (n + 1) => (path (n + 2)).A u.succ 0) = 1 :=
      (fsum_congr (fun u => (path (n + 2)).symm_A u.succ 0)).trans hr
    have hi : fsum (fun u : Fin (n + 1) => fsum (fun v : Fin (n + 1) =>
        (path (n + 2)).A u.succ v.succ)) = 2 * (n : Rat) := by
      rw [← ih]; exact fsum_congr (fun u => fsum_congr (fun v => path_A_succ (n + 1) u v))
    have e : fsum (fun u => fsum (fun v => (path (n + 1 + 1)).A u v))
        = ((path (n + 2)).A 0 0 + fsum (fun v : Fin (n + 1) => (path (n + 2)).A 0 v.succ))
          + fsum (fun u : Fin (n + 1) => (path (n + 2)).A u.succ 0
            + fsum (fun v : Fin (n + 1) => (path (n + 2)).A u.succ v.succ)) := rfl
    rw [e, fsum_add, h0, hr, hc, hi, Rat.natCast_add]
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1]; grind

theorem ramp_energy (n : Nat) :
    ip (ramp (n + 1)) (mv (path (n + 1)).L (ramp (n + 1))) = 4 * (n : Rat) := by
  have h1 := energy_eq (path (n + 1)).symm_A (ramp (n + 1))
  have h2 : fsum (fun u => fsum (fun v => (path (n + 1)).A u v
      * ((ramp (n + 1) u - ramp (n + 1) v) * (ramp (n + 1) u - ramp (n + 1) v))))
      = fsum (fun u => 4 * fsum (fun v => (path (n + 1)).A u v)) := by
    refine fsum_congr (fun u => ?_)
    rw [← fsum_mul_left]
    refine fsum_congr (fun v => ?_)
    have hA : (path (n + 1)).A u v = if u.val + 1 = v.val ∨ v.val + 1 = u.val then 1 else 0 := by
      simp [Graph.A, path]
    rw [hA]
    have h1' : ((1 : Nat) : Rat) = 1 := rfl
    by_cases h : u.val + 1 = v.val ∨ v.val + 1 = u.val
    · simp only [h, ite_true]
      unfold ramp
      rcases h with h | h <;> rw [← h, Rat.natCast_add, h1'] <;> grind
    · simp only [h, ite_false]; grind
  rw [h2, fsum_mul_left, path_total] at h1
  unfold energy at h1
  unfold Graph.L; grind

/-- Exact Rayleigh quotient `12 / (n (n + 1))` of the linear profile. -/
theorem ramp_rayleigh {n : Nat} (hn : 2 ≤ n) :
    ip (ramp n) (mv (path n).L (ramp n))
      = 12 / ((n : Rat) * ((n : Rat) + 1)) * ip (ramp n) (ramp n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := ramp_norm (m + 1)
  rw [ramp_energy]
  have hp : (0 : Rat) < ((m + 1 : Nat) : Rat) := cast_pos (Nat.succ_pos m)
  have hq := Rat.mul_pos hp (b := ((m + 1 : Nat) : Rat) + 1) (by grind)
  have e : 12 / (((m + 1 : Nat) : Rat) * (((m + 1 : Nat) : Rat) + 1))
      * (((m + 1 : Nat) : Rat) * (((m + 1 : Nat) : Rat) + 1)) = 12 := Rat.div_mul_cancel (by grind)
  have em : ((m + 1 : Nat) : Rat) - 1 = (m : Rat) := by
    rw [Rat.natCast_add]; have h1' : ((1 : Nat) : Rat) = 1 := rfl; rw [h1']; grind
  rw [em] at h1
  generalize ip (ramp (m + 1)) (ramp (m + 1)) = N at *
  generalize ((m + 1 : Nat) : Rat) = s at *
  generalize 12 / (s * (s + 1)) = r at *
  have h3 : 3 * (r * N) = 3 * (4 * (m : Rat)) := by
    rw [show 3 * (r * N) = r * (3 * N) by grind, h1,
      show r * (s * (m : Rat) * (s + 1)) = r * (s * (s + 1)) * (m : Rat) by grind, e]
    grind
  grind

/-- Quadratic latency on paths: `(1 - ε) n (n + 1) ≤ 24 t η` for every step size `η`. -/
theorem path_rounds {n : Nat} (hn : 2 ≤ n) {η ε : Rat} {t : Nat}
    (h : ReachedIn (path n).L η t ε) :
    (1 - ε) * ((n : Rat) * ((n : Rat) + 1)) ≤ 24 * ((t : Rat) * η) := by
  have h2 : (2 : Rat) ≤ (n : Rat) := cast_le hn
  have hq := Rat.mul_pos (a := (n : Rat)) (b := (n : Rat) + 1) (by grind) (by grind)
  have h0 : ramp n ≠ 0 := fun e => by
    have h1 := ramp_norm n
    rw [e, ip_zero_left] at h1
    have h3 := Rat.mul_pos (a := (n : Rat) * ((n : Rat) - 1)) (b := (n : Rat) + 1)
      (Rat.mul_pos (by grind) (by grind)) (by grind)
    grind
  have h1 := rounds_lower (symm_lapM (path n).symm_A) h0 (ramp_mean0 n) (ramp_rayleigh hn) h
  have e : 12 / ((n : Rat) * ((n : Rat) + 1)) * ((n : Rat) * ((n : Rat) + 1)) = 12 :=
    Rat.div_mul_cancel (by grind)
  generalize 12 / ((n : Rat) * ((n : Rat) + 1)) = r at *
  generalize (n : Rat) * ((n : Rat) + 1) = s at *
  have h3 := mul_le_left (a := s) (by grind) h1
  have h4 : s * (2 * ((t : Rat) * (η * r))) = 2 * ((t : Rat) * η) * (r * s) := by grind
  rw [h4, e] at h3
  grind

/-- With step size at most `1/2` a path needs at least `(1 - ε) n (n + 1) / 12` rounds. -/
theorem path_rounds_half {n : Nat} (hn : 2 ≤ n) {η ε : Rat} (hη : η ≤ 1 / 2) {t : Nat}
    (h : ReachedIn (path n).L η t ε) : (1 - ε) * ((n : Rat) * ((n : Rat) + 1)) ≤ 12 * (t : Rat) := by
  have h1 := path_rounds hn h
  have h2 := mul_le_left (Rat.natCast_nonneg (a := t)) hη
  grind

/-! ## Petersen graph against the two-bridge graph -/

/-- On the Petersen graph with step size `2/7`, `t` rounds reach `ε` exactly when
`(9/49)ᵗ ≤ ε`. -/
theorem petersen_rounds_iff (t : Nat) (ε : Rat) :
    ReachedIn petersen.L (2 / 7) t ε ↔ (9 / 49) ^ t ≤ ε := by
  have h := reached_iff (symm_lapM petersen.symm_A) (preserves_lap petersen.symm_A) petersen_gap
    petersen_lap_upper (η := 2 / 7) (ε := ε) (by decide +kernel) (by decide +kernel)
    (x := vec [1, 1, 1, 1, 1, -1, -1, -1, -1, -1])
    (fun e => absurd (congrFun e 0) (by decide +kernel)) (by unfold Mean0; decide +kernel)
    (by decide +kernel) t
  have e : (1 - 2 / 7 * 2) * (1 - 2 / 7 * 2) = (9 / 49 : Rat) := by decide +kernel
  rwa [e] at h

/-- On the two-bridge graph every step size leaves at least the fraction
`(377/555)²ᵗ` of the squared disagreement in the worst case. -/
theorem twoBridge_rounds {η ε : Rat} {t : Nat} (h : ReachedIn twoBridge.L η t ε) :
    (377 / 555 * (377 / 555)) ^ t ≤ ε := by
  have h1 := condition_lower (symm_lapM twoBridge.symm_A) (a := 178 / 233) (b := 4)
    (by decide +kernel) (by decide +kernel)
    (x := vec [13, 13, 8, 8, -13, -13, -8, -8]) (y := vec [1, -1, 0, 0, 0, 0, 0, 0])
    (fun e => absurd (congrFun e 0) (by decide +kernel)) (by unfold Mean0; decide +kernel)
    (by decide +kernel)
    (fun e => absurd (congrFun e 0) (by decide +kernel)) (by unfold Mean0; decide +kernel)
    (by decide +kernel) h
  have e : (4 - 178 / 233) / (4 + 178 / 233) = (377 / 555 : Rat) := by decide +kernel
  rwa [e] at h1

/-- Factor `1/100`: three rounds suffice on the Petersen graph, and five rounds do not
suffice on the two-bridge graph for any step size. -/
theorem expander_beats_bottleneck :
    ReachedIn petersen.L (2 / 7) 3 (1 / 100) ∧ ∀ η, ¬ ReachedIn twoBridge.L η 5 (1 / 100) :=
  ⟨(petersen_rounds_iff _ _).mpr (by decide +kernel),
    fun _ h => absurd (twoBridge_rounds h) (by decide +kernel)⟩

end DiscreteHodgeExpanders
