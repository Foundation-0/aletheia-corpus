import Init

/- Homogeneous identities. All displayed fractions use common denominators in
   the accompanying interpretation. No division at a singular point. -/
namespace Inverse

theorem circle (a d : Int) :
    (d*d-a*a)^2 + (2*a*d)^2 = (d*d+a*a)^2 := by grind

theorem recover (a d : Int) (hd : d ≠ 0) :
    let x := d*d-a*a
    let y := 2*a*d
    let z := d*d+a*a
    0 < z ∧ 0 < z+x ∧ y*d = a*(z+x) := by
  have hn : d*d ≠ 0 := by simp [Int.mul_eq_zero, hd]
  have h : 0 ≤ d*d := by have hh := Int.sq_nonneg d; grind
  have ha : 0 ≤ a*a := by have hh := Int.sq_nonneg a; grind
  dsimp
  exact ⟨by omega, by omega, by grind⟩

theorem reproject (x y z : Int) (h : x*x + y*y = z*z) :
    let d := z+x
    (d*d-y*y)*z = x*(d*d+y*y) ∧ (2*y*d)*z = y*(d*d+y*y) := by
  dsimp
  grind

theorem pole (x y z : Int) (h : x*x + y*y = z*z) :
    z+x = 0 ↔ x = -z ∧ y = 0 := by
  constructor
  · intro hz
    have hy : y*y = 0 := by grind
    exact ⟨by omega, (Int.mul_eq_zero.mp hy).elim id id⟩
  · intro hxy; omega

theorem spin (a b c d : Int) :
    let s := a*a + b*b + c*c
    (d*d-s)^2 + (2*a*d)^2 + (2*b*d)^2 + (2*c*d)^2 = (d*d+s)^2 ∧
    (d*d+s) + (d*d-s) = 2*d*d := by dsimp; grind

def det3 (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

/-- det(N I + rotQ) for the unscaled Euler-Rodrigues numerator. -/
theorem spinDet (a b c d : Int) :
    let n := a*a+b*b+c*c+d*d
    det3 (2*(a*a+b*b)) (2*(b*c-a*d)) (2*(b*d+a*c))
         (2*(b*c+a*d)) (2*(a*a+c*c)) (2*(c*d-a*b))
         (2*(b*d-a*c)) (2*(c*d+a*b)) (2*(a*a+d*d)) = 8*a*a*n*n := by
  unfold det3
  dsimp
  grind

theorem spinPole (a n : Int) (hn : n ≠ 0) : 8*a*a*n*n = 0 ↔ a = 0 := by
  simp [Int.mul_eq_zero, hn]

/-- First row of R(q)(a I - [v]) = N(a I + [v]), other rows by cyclic permutation. -/
theorem rotationRow (a b c d : Int) :
    let n := a*a+b*b+c*c+d*d
    let x := a*a+b*b-c*c-d*d
    let y := 2*(b*c-a*d)
    let z := 2*(b*d+a*c)
    x*a-y*d+z*c = n*a ∧ x*d+y*a-z*b = -n*d ∧ -x*c+y*b+z*a = n*c := by
  dsimp
  grind

theorem passive (x y d : Int) (hd : 0 < d) :
    ((x-d)^2 + y^2 ≤ (x+d)^2 + y^2) ↔ 0 ≤ x := by
  have h : (x+d)^2 + y^2 - ((x-d)^2 + y^2) = 4*d*x := by grind
  have hpos : 0 < 4*d := by omega
  rw [← Int.sub_nonneg, h]
  rw [Int.mul_comm (4*d)]
  exact Int.mul_nonneg_iff_of_pos_right hpos

/-- (D-Re S,-Im S) times Z equals (D+Re S,Im S) times d, for Z=(x+iy)/d.
    Here S denotes the numerator of scattering. -/
theorem port (x y d : Int) :
    let D := (x+d)^2 + y^2
    let a := x*x+y*y-d*d
    let b := 2*d*y
    (D-a)*x + b*y = (D+a)*d ∧ (D-a)*y - b*x = b*d ∧
    (D+a)^2+b^2 = 4*(x*x+y*y)*D ∧ (D-a)^2+b^2 = 4*d*d*D := by
  dsimp
  grind

/-- The square graph in arbitrary dimension, with its exact image as codomain. -/
def sq (x : List Int) := x.map (fun a => a*a)

theorem mass (x : List Int) : (sq x).sum = x.foldr (fun a s => a*a+s) 0 := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [sq] at ih ⊢; exact ih

theorem sqInjective (x y : List Int) (hx : ∀ a ∈ x, 0 ≤ a) (hy : ∀ b ∈ y, 0 ≤ b)
    (h : sq x = sq y) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [sq] at *
  | cons a x ih =>
    cases y with
    | nil => simp [sq] at h
    | cons b y =>
      simp [sq] at h
      simp at hx hy
      have eq : a = b := by
        have hz : (a-b)*(a+b) = 0 := by grind
        rcases Int.mul_eq_zero.mp hz with h' | h' <;> omega
      rw [eq, ih y hx.2 hy.2 h.2]

theorem affineMass (x y n a b : Int) (hx : x = n) (hy : y = n) :
    a*x+b*y = (a+b)*n := by grind

theorem oblique (x y : Int) :
    0 ≤ 2*x-y ∧ 0 ≤ y ↔ ∃ a b : Int, 0 ≤ a ∧ 0 ≤ b ∧ 2*x = a+b ∧ 2*y = 2*b := by
  constructor
  · intro h; exact ⟨2*x-y, y, by omega⟩
  · rintro ⟨a,b,ha,hb,h1,h2⟩; omega

theorem diagonal (n : Nat) (f : Fin n → Fin n → Bool) :
    ∀ i, (fun j => !(f j j)) ≠ f i := by
  intro i heq
  have h : (!(f i i)) = f i i := congrFun heq i
  cases h' : f i i <;> simp [h'] at h

/-- Common denominator form of ultrametricity at every divisibility threshold. -/
theorem valuation (p x y : Int) (k : Nat) (hx : p^k ∣ x) (hy : p^k ∣ y) :
    p^k ∣ x+y := Int.dvd_add hx hy

theorem parallelogram (x y : Int) :
    (x+y)^2 + (x-y)^2 = 2*(x*x+y*y) := by grind

theorem variance (a b x y : Int) :
    (a+b)*(a*x*x+b*y*y) - (a*x+b*y)^2 = a*b*(x-y)^2 := by grind


section
open Lean.Grind
variable {R : Type} [Ring R]

def UnitPair (u v : R) := u*v = 1 ∧ v*u = 1

def Graph (x y : R) := y*(1+x) = 1-x ∧ (1+x)*y = 1-x

theorem flip (x y : R) (h : Graph x y) : Graph y x := by
  obtain ⟨a,b⟩ := h
  rw [Semiring.left_distrib, Semiring.mul_one] at a
  rw [Semiring.right_distrib, Semiring.one_mul] at b
  constructor
  · rw [Semiring.left_distrib, Semiring.mul_one]; grind
  · rw [Semiring.right_distrib, Semiring.one_mul]; grind

theorem eval (x b y : R) (hb : UnitPair (1+x) b) (h : Graph x y) :
    (1-x)*b = y := by
  rw [← h.1, Semiring.mul_assoc, hb.1, Semiring.mul_one]

theorem onChart (x b : R) (hb : UnitPair (1+x) b) :
    Graph x ((1-x)*b) := by
  constructor
  · rw [Semiring.mul_assoc, hb.2, Semiring.mul_one]
  · have comm : (1+x)*(1-x) = (1-x)*(1+x) := by
      rw [Semiring.right_distrib, Semiring.one_mul, Semiring.left_distrib (1-x),
        Semiring.mul_one, Ring.sub_eq_add_neg, Semiring.left_distrib,
        Semiring.right_distrib, Semiring.mul_one, Semiring.one_mul]
      grind
    rw [← Semiring.mul_assoc, comm, Semiring.mul_assoc, hb.1, Semiring.mul_one]

theorem denom (x y : R) (h : Graph x y) : (1+y)*(1+x) = 1+1 := by
  rw [Semiring.right_distrib, Semiring.one_mul, h.1]
  grind

theorem domain (x half : R) (hh : UnitPair (1+1) half) :
    (∃ y, Graph x y) ↔ ∃ b, UnitPair (1+x) b := by
  constructor
  · rintro ⟨y,h⟩
    have hr : (1+x)*((1+y)*half) = 1 := by
      rw [← Semiring.mul_assoc, denom y x (flip x y h), hh.1]
    have hl : (half*(1+y))*(1+x) = 1 := by
      rw [Semiring.mul_assoc, denom x y h, hh.2]
    have eq : (1+y)*half = half*(1+y) := by
      calc
        _ = ((half*(1+y))*(1+x))*((1+y)*half) := by rw [hl, Semiring.one_mul]
        _ = _ := by rw [Semiring.mul_assoc (half*(1+y)), hr, Semiring.mul_one]
    exact ⟨(1+y)*half, hr, by rw [eq, hl]⟩
  · rintro ⟨b,hb⟩; exact ⟨_, onChart x b hb⟩

theorem roundTrip (x b c : R) (hb : UnitPair (1+x) b)
    (hc : UnitPair (1+(1-x)*b) c) : (1-(1-x)*b)*c = x :=
  eval _ _ _ hc (flip _ _ (onChart x b hb))

end

end Inverse
