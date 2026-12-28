/-!
# Core exact arithmetic

Binary vectors with parity and weight, exhaustive quantification over the
Boolean cube, finite rational sums, Gaussian integers and Eisenstein rationals.
Only the Lean prelude (`Init`) is used.
-/

namespace ContextualityWignerMagic

/-! ## Finite sums over a commutative ring -/

/-- Sum of `f` over `Fin n`. -/
def fsum {R : Type} [Lean.Grind.CommRing R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => 0
  | _ + 1, f => f 0 + fsum (fun i => f i.succ)

section fsum
variable {R : Type} [Lean.Grind.CommRing R]

theorem fsum_add : {n : Nat} → (f g : Fin n → R) →
    fsum (fun i => f i + g i) = fsum f + fsum g
  | 0, _, _ => by simp only [fsum]; grind
  | n + 1, f, g => by
    have h := fsum_add (n := n) (fun i => f i.succ) (fun i => g i.succ)
    simp only [fsum, h]; grind

theorem fsum_mul_left : {n : Nat} → (c : R) → (f : Fin n → R) →
    fsum (fun i => c * f i) = c * fsum f
  | 0, _, _ => by simp only [fsum]; grind
  | n + 1, c, f => by
    have h := fsum_mul_left (n := n) c (fun i => f i.succ)
    simp only [fsum, h]; grind

theorem fsum_zero : {n : Nat} → fsum (fun _ : Fin n => (0 : R)) = 0
  | 0 => rfl
  | n + 1 => by
    have h := fsum_zero (n := n)
    simp only [fsum, h]; grind

theorem fsum_swap : {m n : Nat} → (f : Fin m → Fin n → R) →
    fsum (fun i => fsum (fun j => f i j)) = fsum (fun j => fsum (fun i => f i j))
  | 0, n, f => by simp only [fsum]; exact fsum_zero.symm
  | m + 1, n, f => by
    have h := fsum_swap (m := m) (fun i j => f i.succ j)
    simp only [fsum, h, fsum_add]

end fsum

theorem fsum_nonneg : {n : Nat} → (f : Fin n → Rat) → (∀ i, 0 ≤ f i) → 0 ≤ fsum f
  | 0, _, _ => by simp only [fsum]; exact Rat.le_refl
  | n + 1, f, h => by
    have h1 := fsum_nonneg (n := n) (fun i => f i.succ) (fun i => h i.succ)
    have h2 := h 0
    simp only [fsum]; grind

theorem fsum_eq_zero : {n : Nat} → (f : Fin n → Rat) → (∀ i, 0 ≤ f i) → fsum f = 0 → ∀ i, f i = 0
  | 0, _, _, _, i => i.elim0
  | n + 1, f, h, e, i => by
    have h1 := fsum_nonneg (n := n) (fun i => f i.succ) (fun i => h i.succ)
    have h2 := h 0
    simp only [fsum] at e
    have h0 : f 0 = 0 := by grind
    have hs : fsum (fun i => f i.succ) = 0 := by grind
    have ih := fsum_eq_zero (n := n) (fun i => f i.succ) (fun i => h i.succ) hs
    exact Fin.cases h0 ih i

/-! ## Rational order helpers -/

theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -a) (b := -a) (by grind) (by grind)
    grind

theorem rat_mul_self_eq_zero {a : Rat} (h : a * a = 0) : a = 0 := by
  rcases Rat.mul_eq_zero.mp h with h | h <;> exact h

theorem rat_mul_den (q : Rat) : q * (q.den : Rat) = (q.num : Rat) := by
  have hd : (q.den : Rat) ≠ 0 := by
    have := q.den_nz
    simpa using this
  have h : q = (q.num : Rat) / ((q.den : Int) : Rat) := by
    rw [← Rat.divInt_eq_div, Rat.num_divInt_den]
  have h2 : q * (q.den : Rat) = (q.num : Rat) / ((q.den : Int) : Rat) * (q.den : Rat) :=
    congrArg (· * (q.den : Rat)) h
  rw [h2, Rat.intCast_natCast]
  exact Rat.div_mul_cancel hd

/-- Absolute value on the rationals. -/
def rabs (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem rabs_of_nonneg {x : Rat} (h : 0 ≤ x) : rabs x = x := by simp [rabs, h]

theorem le_rabs (x : Rat) : x ≤ rabs x := by unfold rabs; split <;> grind

/-! ## Binary vectors -/

/-- Binary vectors of length `n`. -/
abbrev Bits (n : Nat) := Fin n → Bool

/-- Prepend a bit. -/
def bcons {n : Nat} (b : Bool) (x : Bits n) : Bits (n + 1)
  | ⟨0, _⟩ => b
  | ⟨k + 1, h⟩ => x ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Bit `i` of `k`. -/
def bitAt (k i : Nat) : Bool := k / 2 ^ i % 2 == 1

/-- Row `i` of a list of lists, empty when out of range. -/
def rowAt {α : Type} : List (List α) → Nat → List α
  | [], _ => []
  | l :: _, 0 => l
  | _ :: ls, i + 1 => rowAt ls i

@[simp] theorem bcons_zero {n : Nat} (b : Bool) (x : Bits n) : bcons b x 0 = b := rfl
@[simp] theorem bcons_succ {n : Nat} (b : Bool) (x : Bits n) (i : Fin n) :
    bcons b x i.succ = x i := rfl

theorem bcons_eta {n : Nat} (x : Bits (n + 1)) : bcons (x 0) (fun i => x i.succ) = x := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Parity of a binary vector. -/
def xsum : {n : Nat} → Bits n → Bool
  | 0, _ => false
  | _ + 1, f => f 0 ^^ xsum (fun i => f i.succ)

/-- Hamming weight. -/
def wt : {n : Nat} → Bits n → Nat
  | 0, _ => 0
  | _ + 1, f => (f 0).toNat + wt (fun i => f i.succ)

/-- Coordinatewise sum over the two-element field. -/
def xadd {n : Nat} (x y : Bits n) : Bits n := fun i => x i ^^ y i
/-- Coordinatewise product. -/
def band {n : Nat} (x y : Bits n) : Bits n := fun i => x i && y i
/-- The zero vector. -/
def zeros (n : Nat) : Bits n := fun _ => false
/-- The all-ones vector. -/
def ones (n : Nat) : Bits n := fun _ => true
/-- The unit vector at `r`. -/
def single {n : Nat} (r : Fin n) : Bits n := fun i => decide (i = r)

/-- Bilinear parity pairing. -/
def dot {n : Nat} (x y : Bits n) : Bool := xsum (fun i => x i && y i)

/-- Binary matrices. -/
abbrev BMat (m n : Nat) := Fin m → Fin n → Bool

/-- `A x` over the two-element field. -/
def mulVec {m n : Nat} (A : BMat m n) (x : Bits n) : Bits m := fun i => dot (A i) x
/-- `yᵀ A` over the two-element field. -/
def vecMul {m n : Nat} (y : Bits m) (A : BMat m n) : Bits n :=
  fun j => xsum (fun i => y i && A i j)
/-- Transpose. -/
def transpose {m n : Nat} (A : BMat m n) : BMat n m := fun j i => A i j
/-- Row-space membership. -/
def InRow {m n : Nat} (G : BMat m n) (v : Bits n) : Prop := ∃ c, vecMul c G = v

theorem xsum_zeros : {n : Nat} → xsum (fun _ : Fin n => false) = false
  | 0 => rfl
  | n + 1 => by simp [xsum, xsum_zeros (n := n)]

theorem xsum_xor : {n : Nat} → (f g : Bits n) →
    xsum (fun i => f i ^^ g i) = (xsum f ^^ xsum g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    have h := xsum_xor (n := n) (fun i => f i.succ) (fun i => g i.succ)
    simp only [xsum, h]
    cases f 0 <;> cases g 0 <;> cases xsum (fun i => f i.succ) <;>
      cases xsum (fun i => g i.succ) <;> rfl

theorem xsum_and_left (c : Bool) {n : Nat} (f : Bits n) :
    xsum (fun i => c && f i) = (c && xsum f) := by
  cases c
  · simpa using xsum_zeros
  · simp

theorem xsum_and_right (c : Bool) {n : Nat} (f : Bits n) :
    xsum (fun i => f i && c) = (xsum f && c) := by
  cases c
  · simpa using xsum_zeros
  · simp

theorem xsum_swap : {m n : Nat} → (f : Fin m → Fin n → Bool) →
    xsum (fun i => xsum (fun j => f i j)) = xsum (fun j => xsum (fun i => f i j))
  | 0, n, f => by simp only [xsum]; exact xsum_zeros.symm
  | m + 1, n, f => by
    have h := xsum_swap (m := m) (fun i j => f i.succ j)
    simp only [xsum, h]
    exact (xsum_xor _ _).symm

/-- Unit-vector pairing selects a coordinate. -/
theorem xsum_single : {n : Nat} → (r : Fin n) → (f : Bits n) →
    xsum (fun i => single r i && f i) = f r
  | 0, r, _ => r.elim0
  | n + 1, r, f => by
    refine Fin.cases ?_ (fun r => ?_) r
    · have : (fun i : Fin n => single (0 : Fin (n + 1)) i.succ && f i.succ) = fun _ => false := by
        funext i; simp [single, Fin.succ_ne_zero]
      simp only [xsum, this, xsum_zeros]; simp [single]
    · have h := xsum_single r (fun i => f i.succ)
      have e : (fun i : Fin n => single r.succ i.succ && f i.succ)
          = fun i => single r i && f i.succ := by
        funext i; simp [single]
      simp only [xsum, e, h]
      have : single r.succ (0 : Fin (n + 1)) = false := by
        simp [single, Ne.symm (Fin.succ_ne_zero r)]
      simp [this]

/-- Adjunction `y · (A x) = (yᵀ A) · x`. -/
theorem dot_mulVec {m n : Nat} (y : Bits m) (A : BMat m n) (x : Bits n) :
    dot y (mulVec A x) = dot (vecMul y A) x := by
  have h1 : dot y (mulVec A x) = xsum (fun i => xsum (fun j => y i && (A i j && x j))) := by
    unfold dot mulVec dot
    congr 1; funext i; exact (xsum_and_left _ _).symm
  have h2 : dot (vecMul y A) x = xsum (fun j => xsum (fun i => y i && (A i j && x j))) := by
    unfold dot vecMul
    congr 1; funext j
    rw [← xsum_and_right]
    congr 1; funext i; exact Bool.and_assoc _ _ _
  rw [h1, h2, xsum_swap]

theorem dot_comm {n : Nat} (x y : Bits n) : dot x y = dot y x := by
  unfold dot; congr 1; funext i; exact Bool.and_comm _ _

theorem dot_xadd_left {n : Nat} (x y z : Bits n) : dot (xadd x y) z = (dot x z ^^ dot y z) := by
  unfold dot xadd
  rw [← xsum_xor]; congr 1; funext i
  cases x i <;> cases y i <;> cases z i <;> rfl

theorem dot_zeros_left {n : Nat} (x : Bits n) : dot (zeros n) x = false := by
  unfold dot zeros; simpa using xsum_zeros

theorem parity_step (b : Bool) (k : Nat) :
    (b ^^ decide (k % 2 = 1)) = decide ((b.toNat + k) % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one k with e | e <;> cases b <;> simp [e, Nat.add_mod]

theorem xsum_eq_wt : {n : Nat} → (x : Bits n) → xsum x = decide (wt x % 2 = 1)
  | 0, _ => rfl
  | n + 1, x => by
    have h := xsum_eq_wt (n := n) (fun i => x i.succ)
    simp only [xsum, wt, h]
    exact parity_step (x 0) _

theorem dot_ones {n : Nat} (x : Bits n) : dot (ones n) x = decide (wt x % 2 = 1) := by
  rw [← xsum_eq_wt]; unfold dot ones; simp

theorem vecMul_transpose {m n : Nat} (A : BMat m n) (x : Bits n) :
    vecMul x (transpose A) = mulVec A x := by
  funext i
  exact dot_comm x (A i)

/-! ## Exhaustive quantification over the Boolean cube -/

/-- Boolean test over every binary vector of length `n`. -/
def allBits : (n : Nat) → (Bits n → Bool) → Bool
  | 0, p => p (fun i => i.elim0)
  | n + 1, p => allBits n (fun x => p (bcons false x)) && allBits n (fun x => p (bcons true x))

theorem allBits_sound : {n : Nat} → {p : Bits n → Bool} → allBits n p = true → ∀ x, p x = true
  | 0, p, h, x => by
    have : x = fun i => i.elim0 := by funext i; exact i.elim0
    rw [this]; exact h
  | n + 1, p, h, x => by
    simp only [allBits, Bool.and_eq_true] at h
    rw [← bcons_eta x]
    cases x 0
    · exact allBits_sound h.1 _
    · exact allBits_sound h.2 _

/-! ## Gaussian integers -/

/-- Exact Gaussian integers `re + im i`. -/
structure GInt where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace GInt
instance : Add GInt := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg GInt := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Mul GInt := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : OfNat GInt 0 := ⟨⟨0, 0⟩⟩
instance : OfNat GInt 1 := ⟨⟨1, 0⟩⟩
/-- Complex conjugation. -/
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩
/-- Powers of `i`, by residue modulo four. -/
def ipow (k : Nat) : GInt :=
  match k % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩
end GInt

/-! ## Eisenstein rationals -/

/-- Exact elements `a + b ω` with `ω² + ω + 1 = 0`. -/
@[ext] structure Eis where
  a : Rat
  b : Rat
deriving DecidableEq, Repr

namespace Eis
instance : Add Eis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg Eis := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub Eis := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul Eis := ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩
instance (n : Nat) : OfNat Eis n := ⟨⟨(n : Rat), 0⟩⟩
instance : NatCast Eis := ⟨fun n => ⟨(n : Rat), 0⟩⟩
instance : IntCast Eis := ⟨fun n => ⟨(n : Rat), 0⟩⟩
instance : SMul Nat Eis := ⟨fun n x => ⟨(n : Rat) * x.a, (n : Rat) * x.b⟩⟩
instance : SMul Int Eis := ⟨fun n x => ⟨(n : Rat) * x.a, (n : Rat) * x.b⟩⟩
/-- Iterated product. -/
def npow (x : Eis) : Nat → Eis
  | 0 => 1
  | n + 1 => npow x n * x
instance : Pow Eis Nat := ⟨npow⟩

@[simp] theorem add_a (x y : Eis) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : Eis) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : Eis) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : Eis) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : Eis) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : Eis) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : Eis) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] theorem mul_b (x y : Eis) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl
@[simp] theorem ofNat_a (n : Nat) : (OfNat.ofNat n : Eis).a = (n : Rat) := rfl
@[simp] theorem ofNat_b (n : Nat) : (OfNat.ofNat n : Eis).b = 0 := rfl
@[simp] theorem zero_a : (0 : Eis).a = 0 := rfl
@[simp] theorem zero_b : (0 : Eis).b = 0 := rfl
@[simp] theorem one_a : (1 : Eis).a = 1 := rfl
@[simp] theorem one_b : (1 : Eis).b = 0 := rfl
@[simp] theorem natCast_a (n : Nat) : (n : Eis).a = (n : Rat) := rfl
@[simp] theorem natCast_b (n : Nat) : (n : Eis).b = 0 := rfl
@[simp] theorem intCast_a (n : Int) : (n : Eis).a = (n : Rat) := rfl
@[simp] theorem intCast_b (n : Int) : (n : Eis).b = 0 := rfl
@[simp] theorem nsmul_a (n : Nat) (x : Eis) : (n • x).a = (n : Rat) * x.a := rfl
@[simp] theorem nsmul_b (n : Nat) (x : Eis) : (n • x).b = (n : Rat) * x.b := rfl
@[simp] theorem zsmul_a (n : Int) (x : Eis) : (n • x).a = (n : Rat) * x.a := rfl
@[simp] theorem zsmul_b (n : Int) (x : Eis) : (n • x).b = (n : Rat) * x.b := rfl

instance : Lean.Grind.CommRing Eis where
  add_zero x := by ext <;> simp <;> grind
  add_comm x y := by ext <;> simp <;> grind
  add_assoc x y z := by ext <;> simp <;> grind
  mul_assoc x y z := by ext <;> simp <;> grind
  mul_comm x y := by ext <;> simp <;> grind
  mul_one x := by ext <;> simp <;> grind
  one_mul x := by ext <;> simp <;> grind
  left_distrib x y z := by ext <;> simp <;> grind
  right_distrib x y z := by ext <;> simp <;> grind
  zero_mul x := by ext <;> simp <;> grind
  mul_zero x := by ext <;> simp <;> grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  neg_add_cancel x := by ext <;> simp <;> grind
  sub_eq_add_neg x y := by ext <;> simp <;> grind
  ofNat_succ n := by ext <;> simp <;> grind
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul n x := by ext <;> simp <;> grind
  neg_zsmul n x := by ext <;> simp <;> grind
  zsmul_natCast_eq_nsmul n x := by ext <;> simp [Rat.intCast_natCast]
  intCast_ofNat _ := rfl
  intCast_neg n := by ext <;> simp

/-- The primitive cube root of unity. -/
def omega : Eis := ⟨0, 1⟩
/-- Embedding of the rationals. -/
def ofRat (r : Rat) : Eis := ⟨r, 0⟩
/-- Conjugation `a + b ω ↦ (a - b) - b ω`. -/
def conj (x : Eis) : Eis := ⟨x.a - x.b, -x.b⟩
/-- Powers of `ω`, by residue modulo three. -/
def wpow (k : Nat) : Eis :=
  match k % 3 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | _ => ⟨-1, -1⟩

@[simp] theorem ofRat_a (r : Rat) : (ofRat r).a = r := rfl
@[simp] theorem ofRat_b (r : Rat) : (ofRat r).b = 0 := rfl
@[simp] theorem conj_a (x : Eis) : (conj x).a = x.a - x.b := rfl
@[simp] theorem conj_b (x : Eis) : (conj x).b = -x.b := rfl

theorem omega_minpoly : omega * omega + omega + 1 = 0 := by decide +kernel
theorem conj_add (x y : Eis) : conj (x + y) = conj x + conj y := by ext <;> simp <;> grind
theorem conj_mul (x y : Eis) : conj (x * y) = conj x * conj y := by ext <;> simp <;> grind
theorem conj_conj (x : Eis) : conj (conj x) = x := by ext <;> simp <;> grind

/-- Self-conjugate elements are rational. -/
theorem b_eq_zero_of_conj {x : Eis} (h : conj x = x) : x.b = 0 := by
  have := congrArg Eis.b h
  simp at this; grind
end Eis

end ContextualityWignerMagic
