/-!
# Rational vectors and matrices

Finite sums over `Fin n`, the standard inner product, matrices as functions,
and the Cauchy-Schwarz inequality for positive semidefinite forms.
Only the Lean prelude (`Init`) is used.
-/

namespace DiscreteHodgeExpanders

/-- Rational vectors, or cochains, indexed by `Fin n`. -/
abbrev Vec (n : Nat) := Fin n → Rat

/-- Rational matrices with `m` rows and `n` columns. -/
abbrev Mat (m n : Nat) := Fin m → Fin n → Rat

instance {n : Nat} : Add (Vec n) := ⟨fun x y i => x i + y i⟩
instance {n : Nat} : Sub (Vec n) := ⟨fun x y i => x i - y i⟩
instance {n : Nat} : Zero (Vec n) := ⟨fun _ => 0⟩
instance {n : Nat} : HMul Rat (Vec n) (Vec n) := ⟨fun c x i => c * x i⟩

@[simp] theorem vadd_apply {n : Nat} (x y : Vec n) (i : Fin n) : (x + y) i = x i + y i := rfl
@[simp] theorem vsub_apply {n : Nat} (x y : Vec n) (i : Fin n) : (x - y) i = x i - y i := rfl
@[simp] theorem vzero_apply {n : Nat} (i : Fin n) : (0 : Vec n) i = 0 := rfl
@[simp] theorem smul_apply {n : Nat} (c : Rat) (x : Vec n) (i : Fin n) : (c * x) i = c * x i := rfl

/-! ## Order helpers on the rationals -/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -a) (b := -a) (by grind) (by grind)
    grind

theorem eq_zero_of_sq {a : Rat} (h : a * a = 0) : a = 0 := by
  rcases Rat.mul_eq_zero.mp h with h | h <;> exact h

theorem sq_pos {a : Rat} (h : a ≠ 0) : 0 < a * a := by
  have h1 := sq_nonneg a
  have h2 : a * a ≠ 0 := fun e => h (eq_zero_of_sq e)
  grind

theorem nonneg_of_mul {a b : Rat} (ha : 0 < a) (h : 0 ≤ a * b) : 0 ≤ b := by
  rcases Rat.le_total (a := 0) (b := b) with hb | hb
  · exact hb
  · by_cases e : b = 0
    · grind
    · have := Rat.mul_pos ha (b := -b) (by grind)
      grind

theorem le_of_mul {a b c : Rat} (ha : 0 < a) (h : a * b ≤ a * c) : b ≤ c := by
  have := nonneg_of_mul (b := c - b) ha (by grind)
  grind

theorem mul_le_left {a b c : Rat} (ha : 0 ≤ a) (h : b ≤ c) : a * b ≤ a * c := by
  have := Rat.mul_nonneg ha (b := c - b) (by grind)
  grind

theorem mul_cancel {a b c : Rat} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : a * (b - c) = 0 := by grind
  rcases Rat.mul_eq_zero.mp h1 with h | h
  · exact absurd h ha
  · grind

theorem cast_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := Rat.natCast_lt_natCast.mpr h

theorem cast_le {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr h

/-! ## Finite sums -/

/-- Sum of `f` over `Fin n`. -/
def fsum : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | _ + 1, f => f 0 + fsum (fun i => f i.succ)

theorem fsum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) : fsum f = fsum g :=
  congrArg fsum (funext h)

theorem fsum_add : {n : Nat} → (f g : Fin n → Rat) →
    fsum (fun i => f i + g i) = fsum f + fsum g
  | 0, _, _ => by simp only [fsum]; grind
  | n + 1, f, g => by
    have h := fsum_add (n := n) (fun i => f i.succ) (fun i => g i.succ)
    simp only [fsum, h]; grind

theorem fsum_mul_left : {n : Nat} → (c : Rat) → (f : Fin n → Rat) →
    fsum (fun i => c * f i) = c * fsum f
  | 0, _, _ => by simp only [fsum]; grind
  | n + 1, c, f => by
    have h := fsum_mul_left (n := n) c (fun i => f i.succ)
    simp only [fsum, h]; grind

theorem fsum_sub {n : Nat} (f g : Fin n → Rat) :
    fsum (fun i => f i - g i) = fsum f - fsum g := by
  have h1 := fsum_add f (fun i => (-1) * g i)
  rw [fsum_mul_left] at h1
  rw [fsum_congr (g := fun i => f i + (-1) * g i) (fun i => by grind), h1]
  grind

theorem fsum_zero : {n : Nat} → fsum (fun _ : Fin n => (0 : Rat)) = 0
  | 0 => rfl
  | n + 1 => by
    have h := fsum_zero (n := n)
    simp only [fsum, h]; grind

theorem fsum_const : {n : Nat} → (c : Rat) → fsum (fun _ : Fin n => c) = (n : Rat) * c
  | 0, c => by simp only [fsum]; grind
  | n + 1, c => by
    have h := fsum_const (n := n) c
    simp only [fsum, h, Rat.natCast_add]; grind

theorem fsum_swap : {m n : Nat} → (f : Fin m → Fin n → Rat) →
    fsum (fun i => fsum (fun j => f i j)) = fsum (fun j => fsum (fun i => f i j))
  | 0, n, f => by simp only [fsum]; exact fsum_zero.symm
  | m + 1, n, f => by
    have h := fsum_swap (m := m) (fun i j => f i.succ j)
    simp only [fsum, h, fsum_add]

theorem fsum_nonneg : {n : Nat} → {f : Fin n → Rat} → (∀ i, 0 ≤ f i) → 0 ≤ fsum f
  | 0, _, _ => by simp only [fsum]; exact Rat.le_refl
  | n + 1, f, h => by
    have h1 := fsum_nonneg (n := n) (f := fun i => f i.succ) (fun i => h i.succ)
    have h2 := h 0
    simp only [fsum]; grind

theorem fsum_le {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) : fsum f ≤ fsum g := by
  have h1 := fsum_nonneg (f := fun i => g i - f i) (fun i => by have := h i; grind)
  rw [fsum_sub] at h1
  grind

theorem fsum_eq_zero : {n : Nat} → {f : Fin n → Rat} → (∀ i, 0 ≤ f i) → fsum f = 0 → ∀ i, f i = 0
  | 0, _, _, _, i => i.elim0
  | n + 1, f, h, e, i => by
    have h1 := fsum_nonneg (n := n) (f := fun i => f i.succ) (fun i => h i.succ)
    have h2 := h 0
    simp only [fsum] at e
    have h0 : f 0 = 0 := by grind
    have hs : fsum (fun i => f i.succ) = 0 := by grind
    have ih := fsum_eq_zero (n := n) (f := fun i => f i.succ) (fun i => h i.succ) hs
    exact Fin.cases h0 ih i

/-- The Kronecker symbol. -/
def delta {n : Nat} (i j : Fin n) : Rat := if i = j then 1 else 0

@[simp] theorem delta_self {n : Nat} (i : Fin n) : delta i i = 1 := by simp [delta]

theorem delta_ne {n : Nat} {i j : Fin n} (h : i ≠ j) : delta i j = 0 := by simp [delta, h]

theorem delta_comm {n : Nat} (i j : Fin n) : delta i j = delta j i := by
  unfold delta; by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem delta_succ {n : Nat} (i j : Fin n) : delta i.succ j.succ = delta i j := by
  simp [delta, Fin.succ_inj]

theorem fsum_delta : {n : Nat} → (a : Fin n) → (f : Fin n → Rat) →
    fsum (fun i => delta a i * f i) = f a
  | 0, a, _ => a.elim0
  | n + 1, a, f => by
    refine Fin.cases ?_ (fun b => ?_) a
    · have h : fsum (fun i : Fin n => delta (0 : Fin (n + 1)) i.succ * f i.succ) = 0 := by
        rw [fsum_congr (g := fun _ => 0), fsum_zero]
        intro i
        rw [delta_ne (Ne.symm (Fin.succ_ne_zero i))]; grind
      simp only [fsum, h, delta_self]; grind
    · have h := fsum_delta b (fun i => f i.succ)
      simp only [fsum, delta_succ, h]
      rw [delta_ne (Fin.succ_ne_zero b)]; grind

theorem fsum_delta_right {n : Nat} (a : Fin n) (f : Fin n → Rat) :
    fsum (fun i => f i * delta a i) = f a := by
  rw [← fsum_delta a f]; exact fsum_congr (fun i => by grind)

/-! ## Inner product -/

/-- Standard inner product. -/
def ip {n : Nat} (x y : Vec n) : Rat := fsum (fun i => x i * y i)

/-- The constant vector of ones. -/
def one {n : Nat} : Vec n := fun _ => 1

theorem ip_comm {n : Nat} (x y : Vec n) : ip x y = ip y x :=
  fsum_congr (fun i => by grind)

theorem ip_add_left {n : Nat} (x y z : Vec n) : ip (x + y) z = ip x z + ip y z := by
  unfold ip; rw [← fsum_add]; exact fsum_congr (fun i => by simp only [vadd_apply]; grind)

theorem ip_sub_left {n : Nat} (x y z : Vec n) : ip (x - y) z = ip x z - ip y z := by
  unfold ip; rw [← fsum_sub]; exact fsum_congr (fun i => by simp only [vsub_apply]; grind)

theorem ip_smul_left {n : Nat} (c : Rat) (x z : Vec n) : ip (c * x) z = c * ip x z := by
  unfold ip; rw [← fsum_mul_left]; exact fsum_congr (fun i => by simp only [smul_apply]; grind)

theorem ip_add_right {n : Nat} (x y z : Vec n) : ip x (y + z) = ip x y + ip x z := by
  rw [ip_comm, ip_add_left, ip_comm y, ip_comm z]

theorem ip_sub_right {n : Nat} (x y z : Vec n) : ip x (y - z) = ip x y - ip x z := by
  rw [ip_comm, ip_sub_left, ip_comm y, ip_comm z]

theorem ip_smul_right {n : Nat} (c : Rat) (x z : Vec n) : ip x (c * z) = c * ip x z := by
  rw [ip_comm, ip_smul_left, ip_comm z]

theorem ip_zero_left {n : Nat} (x : Vec n) : ip 0 x = 0 := by
  unfold ip; rw [fsum_congr (g := fun _ => 0), fsum_zero]; intro i; simp only [vzero_apply]; grind

theorem ip_zero_right {n : Nat} (x : Vec n) : ip x 0 = 0 := by rw [ip_comm, ip_zero_left]

theorem ip_self_nonneg {n : Nat} (x : Vec n) : 0 ≤ ip x x := fsum_nonneg (fun i => sq_nonneg (x i))

theorem eq_zero_of_ip_self {n : Nat} {x : Vec n} (h : ip x x = 0) : x = 0 :=
  funext (fun i => eq_zero_of_sq (fsum_eq_zero (fun i => sq_nonneg (x i)) h i))

theorem ip_self_pos {n : Nat} {x : Vec n} (h : x ≠ 0) : 0 < ip x x := by
  have h1 := ip_self_nonneg x
  have h2 : ip x x ≠ 0 := fun e => h (eq_zero_of_ip_self e)
  grind

theorem ip_delta {n : Nat} (a : Fin n) (x : Vec n) : ip (delta a) x = x a := fsum_delta a x

theorem ip_one_one {n : Nat} : ip (one : Vec n) one = (n : Rat) := by
  unfold ip one; rw [fsum_const]; grind

theorem ip_one {n : Nat} (x : Vec n) : ip one x = fsum x :=
  fsum_congr (fun i => by unfold one; grind)

theorem vec_eq_of_sub {n : Nat} {x y : Vec n} (h : x - y = 0) : x = y := by
  funext i
  have := congrFun h i
  simp only [vsub_apply, vzero_apply] at this
  grind

/-! ## Matrices -/

/-- Matrix times vector. -/
def mv {m n : Nat} (A : Mat m n) (x : Vec n) : Vec m := fun i => fsum (fun j => A i j * x j)

/-- Transpose. -/
def tr {m n : Nat} (A : Mat m n) : Mat n m := fun j i => A i j

/-- Matrix product. -/
def mm {m n p : Nat} (A : Mat m n) (B : Mat n p) : Mat m p :=
  fun i k => fsum (fun j => A i j * B j k)

/-- Entrywise sum. -/
def madd {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => A i j + B i j

/-- Symmetric matrices. -/
def Symm {n : Nat} (S : Mat n n) : Prop := ∀ i j, S i j = S j i

/-- Positive semidefinite quadratic form. -/
def PSD {n : Nat} (S : Mat n n) : Prop := ∀ x : Vec n, 0 ≤ ip x (mv S x)

theorem mv_add {m n : Nat} (A : Mat m n) (x y : Vec n) : mv A (x + y) = mv A x + mv A y := by
  funext i; simp only [mv, vadd_apply]; rw [← fsum_add]; exact fsum_congr (fun j => by grind)

theorem mv_sub {m n : Nat} (A : Mat m n) (x y : Vec n) : mv A (x - y) = mv A x - mv A y := by
  funext i; simp only [mv, vsub_apply]; rw [← fsum_sub]; exact fsum_congr (fun j => by grind)

theorem mv_smul {m n : Nat} (A : Mat m n) (c : Rat) (x : Vec n) : mv A (c * x) = c * mv A x := by
  funext i; simp only [mv, smul_apply]; rw [← fsum_mul_left]; exact fsum_congr (fun j => by grind)

theorem mv_zero {m n : Nat} (A : Mat m n) : mv A (0 : Vec n) = 0 := by
  funext i; simp only [mv, vzero_apply]
  rw [fsum_congr (g := fun _ => 0), fsum_zero]; intro j; grind

theorem mv_madd {m n : Nat} (A B : Mat m n) (x : Vec n) : mv (madd A B) x = mv A x + mv B x := by
  funext i; simp only [mv, madd, vadd_apply]; rw [← fsum_add]; exact fsum_congr (fun j => by grind)

theorem mv_delta {n : Nat} (x : Vec n) : mv delta x = x := funext (fun i => fsum_delta i x)

theorem mv_mm {m n p : Nat} (A : Mat m n) (B : Mat n p) (x : Vec p) :
    mv (mm A B) x = mv A (mv B x) := by
  funext i
  simp only [mv, mm]
  rw [fsum_congr (g := fun k => fsum (fun j => A i j * B j k * x k)), fsum_swap]
  · refine fsum_congr (fun j => ?_)
    rw [← fsum_mul_left]; exact fsum_congr (fun k => by grind)
  · intro k
    rw [Rat.mul_comm, ← fsum_mul_left]; exact fsum_congr (fun j => by grind)

/-- The transpose is the adjoint for the standard inner products. -/
theorem ip_mv {m n : Nat} (A : Mat m n) (x : Vec n) (y : Vec m) :
    ip (mv A x) y = ip x (mv (tr A) y) := by
  simp only [ip, mv, tr]
  rw [fsum_congr (g := fun i => fsum (fun j => A i j * x j * y i)), fsum_swap]
  · refine fsum_congr (fun j => ?_)
    rw [← fsum_mul_left]; exact fsum_congr (fun i => by grind)
  · intro i
    rw [Rat.mul_comm, ← fsum_mul_left]; exact fsum_congr (fun j => by grind)

theorem ip_mv_symm {n : Nat} {S : Mat n n} (h : Symm S) (x y : Vec n) :
    ip (mv S x) y = ip x (mv S y) := by
  have e : tr S = S := funext (fun i => funext (fun j => h j i))
  rw [ip_mv, e]

theorem symm_delta {n : Nat} : Symm (delta : Mat n n) := delta_comm

theorem psd_delta {n : Nat} : PSD (delta : Mat n n) := fun x => by
  rw [mv_delta]; exact ip_self_nonneg x

/-! ## Cauchy-Schwarz for semidefinite forms -/

theorem bf_comm {n : Nat} {S : Mat n n} (h : Symm S) (x y : Vec n) :
    ip x (mv S y) = ip y (mv S x) := by rw [← ip_mv_symm h, ip_comm]

/-- If a semidefinite form vanishes on `y`, it pairs to zero with `y`. -/
theorem psd_null {n : Nat} {S : Mat n n} (hs : Symm S) (hp : PSD S) {y : Vec n}
    (h : ip y (mv S y) = 0) (x : Vec n) : ip x (mv S y) = 0 := by
  by_cases e : ip x (mv S y) = 0
  · exact e
  · exfalso
    have hq := hp (x + (-(ip x (mv S x) + 1) / (2 * ip x (mv S y))) * y)
    have hc := bf_comm hs y x
    simp only [mv_add, mv_smul, ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, h, hc] at hq
    generalize ip x (mv S y) = b at *
    generalize ip x (mv S x) = a at *
    have hd : -(a + 1) / (2 * b) * (2 * b) = -(a + 1) := Rat.div_mul_cancel (by grind)
    generalize -(a + 1) / (2 * b) = t at *
    grind

/-- Cauchy-Schwarz for a symmetric positive semidefinite form. -/
theorem cauchy_schwarz_form {n : Nat} {S : Mat n n} (hs : Symm S) (hp : PSD S) (x y : Vec n) :
    ip x (mv S y) * ip x (mv S y) ≤ ip x (mv S x) * ip y (mv S y) := by
  have hy := hp y
  by_cases e : ip y (mv S y) = 0
  · rw [psd_null hs hp e x, e]; grind
  · have hq := hp (ip y (mv S y) * x - ip x (mv S y) * y)
    have hc := bf_comm hs y x
    simp only [mv_sub, mv_smul, ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right, hc] at hq
    generalize ip x (mv S y) = b at *
    generalize ip x (mv S x) = a at *
    generalize ip y (mv S y) = c at *
    have h1 : 0 ≤ c * (a * c - b * b) := by grind
    have := nonneg_of_mul (by grind) h1
    grind

/-- Cauchy-Schwarz for the standard inner product. -/
theorem cauchy_schwarz {n : Nat} (x y : Vec n) : ip x y * ip x y ≤ ip x x * ip y y := by
  have h := cauchy_schwarz_form symm_delta psd_delta x y
  simpa only [mv_delta] using h

/-- A semidefinite form that vanishes on `y` sends `y` to zero. -/
theorem psd_kernel {n : Nat} {S : Mat n n} (hs : Symm S) (hp : PSD S) {y : Vec n}
    (h : ip y (mv S y) = 0) : mv S y = 0 :=
  eq_zero_of_ip_self (psd_null hs hp h (mv S y))

end DiscreteHodgeExpanders
