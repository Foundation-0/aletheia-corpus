import DiscreteHodgeExpanders.Laplacian

/-!
# Quadratic form bounds without a spectral theorem

`Mean0 x` says that the coordinates of `x` sum to zero. Bounds on the quadratic
form of a symmetric matrix over these vectors play the role of eigenvalue bounds.
The main lemma `form_sandwich` replaces diagonalisation.
-/

namespace DiscreteHodgeExpanders

variable {n : Nat}

/-- Vectors orthogonal to the constants. -/
def Mean0 (x : Vec n) : Prop := ip one x = 0

/-- `a ‖x‖² ≤ ⟨x, S x⟩` for all mean-zero `x`. -/
def FormLower (S : Mat n n) (a : Rat) : Prop := ∀ x, Mean0 x → a * ip x x ≤ ip x (mv S x)

/-- `⟨x, S x⟩ ≤ b ‖x‖²` for all mean-zero `x`. -/
def FormUpper (S : Mat n n) (b : Rat) : Prop := ∀ x, Mean0 x → ip x (mv S x) ≤ b * ip x x

/-- `‖S x‖² ≤ q ‖x‖²` for all mean-zero `x`. The parameter `q` is the squared bound. -/
def NormBound (S : Mat n n) (q : Rat) : Prop :=
  ∀ x, Mean0 x → ip (mv S x) (mv S x) ≤ q * ip x x

/-- `S` maps mean-zero vectors to mean-zero vectors. -/
def Preserves (S : Mat n n) : Prop := ∀ x, Mean0 x → Mean0 (mv S x)

theorem mean0_add {x y : Vec n} (hx : Mean0 x) (hy : Mean0 y) : Mean0 (x + y) := by
  unfold Mean0 at *; rw [ip_add_right, hx, hy]; grind

theorem mean0_sub {x y : Vec n} (hx : Mean0 x) (hy : Mean0 y) : Mean0 (x - y) := by
  unfold Mean0 at *; rw [ip_sub_right, hx, hy]; grind

theorem mean0_smul (c : Rat) {x : Vec n} (hx : Mean0 x) : Mean0 (c * x) := by
  unfold Mean0 at *; rw [ip_smul_right, hx]; grind

/-- A symmetric matrix with constant row sums preserves mean-zero vectors. -/
theorem preserves_of_rowsum {S : Mat n n} (hs : Symm S) {d : Rat} (h : mv S one = d * one) :
    Preserves S := fun x hx => by
  unfold Mean0 at *; rw [bf_comm hs, h, ip_smul_right, ip_comm, hx]; grind

theorem preserves_lap {W : Mat n n} (hs : Symm W) : Preserves (lapM W) := fun x _ => by
  unfold Mean0; rw [ip_one, conservation hs]

/-- Cauchy-Schwarz for a form that is semidefinite on mean-zero vectors. -/
theorem cauchy_schwarz_mean0 {S : Mat n n} (hs : Symm S) (hp : FormLower S 0) {x y : Vec n}
    (hx : Mean0 x) (hy : Mean0 y) :
    ip x (mv S y) * ip x (mv S y) ≤ ip x (mv S x) * ip y (mv S y) := by
  have hc := bf_comm hs y x
  have h0 : ∀ z, Mean0 z → 0 ≤ ip z (mv S z) := fun z hz => by have := hp z hz; grind
  have hy0 := h0 y hy
  have hx0 := h0 x hx
  by_cases e : ip y (mv S y) = 0
  · by_cases e2 : ip x (mv S y) = 0
    · rw [e2, e]; grind
    · exfalso
      have hq := h0 (x + (-(ip x (mv S x) + 1) / (2 * ip x (mv S y))) * y)
        (mean0_add hx (mean0_smul _ hy))
      simp only [mv_add, mv_smul, ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, e, hc]
        at hq
      generalize ip x (mv S y) = b at *
      generalize ip x (mv S x) = a at *
      have hd : -(a + 1) / (2 * b) * (2 * b) = -(a + 1) := Rat.div_mul_cancel (by grind)
      generalize -(a + 1) / (2 * b) = t at *
      grind
  · have hq := h0 (ip y (mv S y) * x - ip x (mv S y) * y)
      (mean0_sub (mean0_smul _ hx) (mean0_smul _ hy))
    simp only [mv_sub, mv_smul, ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right, hc] at hq
    generalize ip x (mv S y) = b at *
    generalize ip x (mv S x) = a at *
    generalize ip y (mv S y) = c at *
    have h1 : 0 ≤ c * (a * c - b * b) := by grind
    have := nonneg_of_mul (by grind) h1
    grind

/-- The matrix `S - a I`. -/
def shift (S : Mat n n) (a : Rat) : Mat n n := fun i j => S i j - a * delta i j

theorem mv_shift (S : Mat n n) (a : Rat) (x : Vec n) : mv (shift S a) x = mv S x - a * x := by
  funext i
  simp only [mv, shift, vsub_apply, smul_apply]
  have h : fsum (fun j => (S i j - a * delta i j) * x j)
      = fsum (fun j => S i j * x j - a * (delta i j * x j)) := fsum_congr (fun j => by grind)
  rw [h, fsum_sub, fsum_mul_left, fsum_delta]

theorem symm_shift {S : Mat n n} (hs : Symm S) (a : Rat) : Symm (shift S a) := fun i j => by
  unfold shift; rw [hs i j, delta_comm i j]

/-- If `a ≤ S ≤ b` as forms on mean-zero vectors then `(S - a)(b - S)` is
semidefinite there, that is `‖S x‖² ≤ (a + b)⟨x, S x⟩ - a b ‖x‖²`. -/
theorem form_sandwich {S : Mat n n} (hs : Symm S) (hi : Preserves S) {a b : Rat}
    (ha : FormLower S a) (hb : FormUpper S b) {x : Vec n} (hx : Mean0 x) :
    ip (mv S x) (mv S x) ≤ (a + b) * ip x (mv S x) - a * b * ip x x := by
  have hM : FormLower (shift S a) 0 := fun z hz => by
    have := ha z hz
    rw [mv_shift, ip_sub_right, ip_smul_right]; grind
  have hy : Mean0 (mv (shift S a) x) := by
    rw [mv_shift]; exact mean0_sub (hi x hx) (mean0_smul _ hx)
  have hcs := cauchy_schwarz_mean0 (symm_shift hs a) hM hy hx
  have h1 : ip (mv (shift S a) x) (mv (shift S a) (mv (shift S a) x))
      ≤ (b - a) * ip (mv (shift S a) x) (mv (shift S a) x) := by
    have := hb _ hy
    rw [mv_shift S a (mv (shift S a) x), ip_sub_right, ip_smul_right]; grind
  have hyy := ip_self_nonneg (mv (shift S a) x)
  have hxMx : 0 ≤ ip x (mv (shift S a) x) := by have := hM x hx; grind
  have key : ip (mv (shift S a) x) (mv (shift S a) x) ≤ (b - a) * ip x (mv (shift S a) x) := by
    by_cases e : ip (mv (shift S a) x) (mv (shift S a) x) = 0
    · rw [e]
      by_cases hz : ip x x = 0
      · rw [eq_zero_of_ip_self hz, ip_zero_left]; grind
      · have h2 := ha x hx
        have h3 := hb x hx
        have h4 := ip_self_nonneg x
        have h5 : 0 ≤ ip x x * (b - a) := by grind
        exact Rat.mul_nonneg (nonneg_of_mul (by grind) h5) hxMx
    · generalize ip (mv (shift S a) x) (mv (shift S a) x) = Y at *
      generalize ip (mv (shift S a) x) (mv (shift S a) (mv (shift S a) x)) = Z at *
      generalize ip x (mv (shift S a) x) = X at *
      have h2 := mul_le_left hxMx h1
      exact le_of_mul (a := Y) (by grind) (by grind)
  have e1 : ip x (mv (shift S a) x) = ip x (mv S x) - a * ip x x := by
    rw [mv_shift, ip_sub_right, ip_smul_right]
  have e2 : ip (mv (shift S a) x) (mv (shift S a) x)
      = ip (mv S x) (mv S x) - 2 * (a * ip x (mv S x)) + a * (a * ip x x) := by
    rw [mv_shift]
    simp only [ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right, ip_comm (mv S x) x]
    grind
  rw [e1, e2] at key
  grind

/-- Two-sided form bounds `-b ≤ S ≤ b` give the squared norm bound `b²`. -/
theorem normBound_of_forms {S : Mat n n} (hs : Symm S) (hi : Preserves S) {b : Rat}
    (h1 : FormLower S (-b)) (h2 : FormUpper S b) : NormBound S (b * b) := fun x hx => by
  have := form_sandwich hs hi h1 h2 hx
  grind

/-- The norm bound is equivalent to the squared bilinear bound. -/
theorem normBound_iff_bilinear {S : Mat n n} (hi : Preserves S) {q : Rat} (hq : 0 ≤ q) :
    NormBound S q ↔ ∀ x y, Mean0 x → Mean0 y →
      ip x (mv S y) * ip x (mv S y) ≤ q * (ip x x * ip y y) := by
  constructor
  · intro h x y _ hy
    have h1 := cauchy_schwarz x (mv S y)
    have h2 := mul_le_left (ip_self_nonneg x) (h y hy)
    grind
  · intro h y hy
    have h1 := h (mv S y) y (hi y hy) hy
    have h2 := ip_self_nonneg (mv S y)
    by_cases e : ip (mv S y) (mv S y) = 0
    · rw [e]; exact Rat.mul_nonneg hq (ip_self_nonneg y)
    · exact le_of_mul (a := ip (mv S y) (mv S y)) (by grind) (by grind)

/-- Equivalently, `q I - S²` is semidefinite on mean-zero vectors. -/
theorem normBound_iff_square {S : Mat n n} (hs : Symm S) {q : Rat} :
    NormBound S q ↔ FormUpper (mm S S) q := by
  constructor
  · intro h x hx; have := h x hx; rw [mv_mm, ← ip_mv_symm hs]; exact this
  · intro h x hx; have := h x hx; rw [mv_mm, ← ip_mv_symm hs] at this; exact this

/-! ## Certificates for form bounds -/

/-- Weighted sum of squares `∑ k, D k (N k · x)²` written as a matrix. -/
def sosMat {k : Nat} (D : Fin k → Rat) (N : Mat k n) : Mat n n :=
  fun i j => fsum (fun t => D t * (N t i * N t j))

theorem sosMat_psd {k : Nat} {D : Fin k → Rat} (hD : ∀ t, 0 ≤ D t) (N : Mat k n) :
    PSD (sosMat D N) := fun x => by
  have e : ip x (mv (sosMat D N) x) = fsum (fun t => D t * (mv N x t * mv N x t)) := by
    have h1 : mv (sosMat D N) x = mv (tr N) (fun t => D t * mv N x t) := by
      funext i
      simp only [mv, sosMat, tr]
      have h2 : fsum (fun j => fsum (fun t => D t * (N t i * N t j)) * x j)
          = fsum (fun j => fsum (fun t => N t i * (D t * (N t j * x j)))) :=
        fsum_congr (fun j => by
          rw [Rat.mul_comm, ← fsum_mul_left]; exact fsum_congr (fun t => by grind))
      rw [h2, fsum_swap]
      exact fsum_congr (fun t => by rw [fsum_mul_left, fsum_mul_left])
    rw [h1, ← ip_mv]
    exact fsum_congr (fun t => by grind)
  rw [e]
  exact fsum_nonneg (fun t => Rat.mul_nonneg (hD t) (sq_nonneg _))

/-- If `σ S = a σ I + M - c J` with `M` a sum of squares and `J` the all-ones matrix,
then `S ≥ a` on mean-zero vectors. `σ = -1` gives an upper bound. -/
def SosCert {k : Nat} (S : Mat n n) (σ a c : Rat) (D : Fin k → Rat) (N : Mat k n) : Prop :=
  (∀ t, 0 ≤ D t) ∧ ∀ i j, sosMat D N i j = σ * S i j - σ * a * delta i j + c

instance {k : Nat} (S : Mat n n) (σ a c : Rat) (D : Fin k → Rat) (N : Mat k n) :
    Decidable (SosCert S σ a c D N) := by unfold SosCert; infer_instance

theorem SosCert.form {k : Nat} {S : Mat n n} {σ a c : Rat} {D : Fin k → Rat} {N : Mat k n}
    (h : SosCert S σ a c D N) {x : Vec n} (hx : Mean0 x) :
    0 ≤ σ * ip x (mv S x) - σ * a * ip x x := by
  have h1 := sosMat_psd h.1 N x
  have e : mv (sosMat D N) x = σ * mv S x - (σ * a) * x + (c * ip one x) * one := by
    funext i
    simp only [mv, vadd_apply, vsub_apply, smul_apply, one, ip]
    have h2 : fsum (fun j => sosMat D N i j * x j)
        = fsum (fun j => (σ * (S i j * x j) - (σ * a) * (delta i j * x j)) + c * (1 * x j)) :=
      fsum_congr (fun j => by rw [h.2 i j]; grind)
    rw [h2, fsum_add, fsum_sub, fsum_mul_left, fsum_mul_left, fsum_mul_left, fsum_delta]
    grind
  unfold Mean0 at hx
  rw [e, ip_add_right, ip_sub_right, ip_smul_right, ip_smul_right, ip_smul_right, hx] at h1
  grind

theorem SosCert.lower {k : Nat} {S : Mat n n} {a c : Rat} {D : Fin k → Rat} {N : Mat k n}
    (h : SosCert S 1 a c D N) : FormLower S a := fun x hx => by
  have := h.form hx; grind

theorem SosCert.upper {k : Nat} {S : Mat n n} {a c : Rat} {D : Fin k → Rat} {N : Mat k n}
    (h : SosCert S (-1) a c D N) : FormUpper S a := fun x hx => by
  have := h.form hx; grind

end DiscreteHodgeExpanders
