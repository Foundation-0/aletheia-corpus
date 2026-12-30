import Door29.Coxeter
import Door29.Torus
import Door29.Frobenius

/-!
# Convolution operators on the finite torus

We realize the monomials as translations on coefficient functions.
The ambient commutative ring is the center of the algebra of linear
operators commuting with all translations. Applying such an operator to
the point mass at zero recovers the constant coefficient at zero.
-/

namespace Door21.Torus

open Lean.Grind Semiring CommSemiring Ring
open AddCommMonoid (zero_add add_left_comm)
open AddCommGroup (neg_add neg_neg neg_zero add_neg_cancel)

attribute [local instance] Ring.intCast Semiring.natCast

namespace Conv

abbrev Position (n : Nat) (F : Type) := Fin n → F
abbrev Coeff (n : Nat) (F : Type) := Position n F → F
abbrev Op (n : Nat) (F : Type) := Coeff n F → Coeff n F

variable {F : Type} [CommRing F] {n : Nat}

def addF (x y : Coeff n F) : Coeff n F := fun i => x i + y i
def scale (c : F) (x : Coeff n F) : Coeff n F := fun i => c * x i
def offset (v : V n) (i : Position n F) : Position n F := fun k => i k + Int.cast (v k)
def shift (v : V n) (x : Coeff n F) : Coeff n F := fun i => x (offset v i)

structure Linear (T : Op n F) : Prop where
  add : ∀ x y, T (addF x y) = addF (T x) (T y)
  scalar : ∀ c x, T (scale c x) = scale c (T x)
  equiv : ∀ v x, T (shift v x) = shift v (T x)

structure Central (n : Nat) (F : Type) [CommRing F] where
  act : Op n F
  lin : Linear act
  center : ∀ T : Op n F, Linear T → ∀ x, act (T x) = T (act x)

theorem ext {A B : Central n F} (e : ∀ x i, A.act x i = B.act x i) : A = B := by
  have eq : A.act = B.act := funext (fun x => funext (e x))
  cases A
  cases B
  cases eq
  rfl

def translation (v : V n) : Central n F where
  act := shift v
  lin := {
    add := fun _ _ => rfl
    scalar := fun _ _ => rfl
    equiv := by
      intro w x
      funext i
      apply congrArg x
      funext k
      simp only [offset, add_assoc]
      rw [add_comm (Int.cast (v k))]
  }
  center := fun _ h x => (h.equiv v x).symm

def scalarOp (c : F) : Central n F where
  act := scale c
  lin := {
    add := by
      intro x y
      funext i
      exact left_distrib c (x i) (y i)
    scalar := by
      intro d x
      funext i
      exact mul_left_comm c d (x i)
    equiv := fun _ _ => rfl
  }
  center := fun _ h x => (h.scalar c x).symm

def addOp (A B : Central n F) : Central n F where
  act := fun x => addF (A.act x) (B.act x)
  lin := {
    add := by
      intro x y
      rw [A.lin.add, B.lin.add]
      funext i
      simp only [addF, add_assoc, add_left_comm]
    scalar := by
      intro c x
      rw [A.lin.scalar, B.lin.scalar]
      funext i
      exact (left_distrib c _ _).symm
    equiv := by
      intro v x
      rw [A.lin.equiv, B.lin.equiv]
      rfl
  }
  center := by
    intro T h x
    rw [A.center T h, B.center T h, h.add]

def mulOp (A B : Central n F) : Central n F where
  act := fun x => A.act (B.act x)
  lin := {
    add := by intro x y; rw [B.lin.add, A.lin.add]
    scalar := by intro c x; rw [B.lin.scalar, A.lin.scalar]
    equiv := by intro v x; rw [B.lin.equiv, A.lin.equiv]
  }
  center := by intro T h x; rw [B.center T h, A.center T h]

instance : Add (Central n F) := ⟨addOp⟩
instance : Mul (Central n F) := ⟨mulOp⟩
instance : Neg (Central n F) := ⟨fun A => scalarOp (-1) * A⟩
instance : Sub (Central n F) := ⟨fun A B => A + -B⟩
instance (k : Nat) : OfNat (Central n F) k := ⟨scalarOp (OfNat.ofNat k)⟩
instance : NatCast (Central n F) := ⟨fun k => scalarOp (OfNat.ofNat k)⟩
instance : IntCast (Central n F) := ⟨fun k => scalarOp (Int.cast k)⟩
instance : SMul Nat (Central n F) := ⟨fun k A => OfNat.ofNat k * A⟩
instance : SMul Int (Central n F) := ⟨fun k A => scalarOp (Int.cast k) * A⟩

def power (A : Central n F) : Nat → Central n F
  | 0 => 1
  | k+1 => power A k * A

instance : HPow (Central n F) Nat (Central n F) := ⟨power⟩

theorem act_add (A B : Central n F) (x : Coeff n F) (i : Position n F) :
    (A + B).act x i = A.act x i + B.act x i := rfl

theorem act_mul (A B : Central n F) (x : Coeff n F) :
    (A * B).act x = A.act (B.act x) := rfl

theorem act_neg (A : Central n F) (x : Coeff n F) (i : Position n F) :
    (-A).act x i = -A.act x i := by
  change (-1 : F) * A.act x i = _
  rw [neg_mul, one_mul]

theorem act_zero (x : Coeff n F) (i : Position n F) :
    (0 : Central n F).act x i = 0 := zero_mul _

theorem act_one (x : Coeff n F) (i : Position n F) :
    (1 : Central n F).act x i = x i := one_mul _

theorem central_comm (A B : Central n F) : A * B = B * A := by
  apply ext
  intro x i
  exact congrFun (A.center B.act B.lin x) i

instance : CommSemiring (Central n F) where
  add_zero := by
    intro A; apply ext; intro x i
    rw [act_add, act_zero, add_zero]
  add_comm := by
    intro A B; apply ext; intro x i
    exact add_comm (A.act x i) (B.act x i)
  add_assoc := by
    intro A B C; apply ext; intro x i
    exact add_assoc (A.act x i) (B.act x i) (C.act x i)
  mul_assoc := by
    intro A B C; apply ext; intro x i; rfl
  mul_comm := central_comm
  mul_one := by
    intro A; apply ext; intro x i
    rw [act_mul, funext (act_one x)]
  left_distrib := by
    intro A B C; apply ext; intro x i
    exact congrFun (A.lin.add (B.act x) (C.act x)) i
  zero_mul := by
    intro A; apply ext; intro x i
    rw [act_mul, act_zero, act_zero]
  one_mul := by
    intro A; apply ext; intro x i
    exact act_one (A.act x) i
  right_distrib := by
    intro A B C; apply ext; intro x i; rfl
  mul_zero := by
    intro A; rw [central_comm]; apply ext; intro x i
    rw [act_mul, act_zero, act_zero]
  pow_zero := by intro _; rfl
  pow_succ := by intro _ _; rfl
  ofNat_succ := by
    intro k; apply ext; intro x i
    change OfNat.ofNat (k+1) * x i = OfNat.ofNat k * x i + 1 * x i
    rw [ofNat_succ, right_distrib]

instance : CommRing (Central n F) where
  neg_add_cancel := by
    intro A; apply ext; intro x i
    rw [act_add, act_neg, act_zero, neg_add_cancel]
  sub_eq_add_neg := by intro _ _; rfl
  neg_zsmul := by
    intro k A; apply ext; intro x i
    rw [act_neg]
    change Int.cast (-k) * A.act x i = -(Int.cast k * A.act x i)
    rw [intCast_neg, neg_mul]
  zsmul_natCast_eq_nsmul := by
    intro k A; apply ext; intro x i
    change Int.cast (k : Int) * A.act x i = OfNat.ofNat k * A.act x i
    rw [intCast_natCast, ← ofNat_eq_natCast]
  intCast_ofNat := by
    intro k
    exact congrArg scalarOp (Ring.intCast_ofNat k)
  intCast_neg := by
    intro k; apply ext; intro x i
    rw [act_neg]
    change Int.cast (-k) * x i = -(Int.cast k * x i)
    rw [intCast_neg, neg_mul]

theorem scalar_injective (a b : F) (h : (scalarOp a : Central n F) = scalarOp b) :
    a = b := by
  have e := congrArg (fun A : Central n F => A.act (fun _ => 1) (fun _ => 0)) h
  change a * 1 = b * 1 at e
  rw [mul_one, mul_one] at e
  exact e

instance {q : Nat} [IsCharP F q] : IsCharP (Central n F) q :=
  IsCharP.mk' _ _ fun k => by
    change scalarOp (OfNat.ofNat k : F) = (scalarOp 0 : Central n F) ↔ _
    rw [← IsCharP.ofNat_eq_zero_iff (α := F) q k]
    exact ⟨scalar_injective _ _, congrArg scalarOp⟩

theorem translation_zero : translation (zeroV n) = (1 : Central n F) := by
  apply ext
  intro x i
  rw [act_one]
  change x (offset (zeroV n) i) = x i
  apply congrArg x
  funext k
  rw [offset, zeroV, intCast_zero, add_zero]

theorem translation_add (v w : V n) :
    translation (plus v w) = (translation v : Central n F) * translation w := by
  apply ext
  intro x i
  change x (offset (plus v w) i) = x (offset w (offset v i))
  apply congrArg x
  funext k
  simp only [offset, plus, intCast_add, add_assoc]

def origin (n : Nat) (F : Type) [CommRing F] : Position n F := fun _ => 0

noncomputable def pointMass (i : Position n F) : F := by
  classical
  exact if ∀ k, i k = 0 then 1 else 0

noncomputable def constant (A : Central n F) : Central n F :=
  scalarOp (A.act pointMass (origin n F))

theorem constant_add (A B : Central n F) : constant (A+B) = constant A + constant B := by
  apply ext
  intro x i
  change (A.act pointMass (origin n F) + B.act pointMass (origin n F)) * x i = _
  rw [right_distrib]
  rfl

theorem constant_zero : constant (0 : Central n F) = 0 := by
  unfold constant
  rw [act_zero]
  rfl

variable {q : Nat} [IsCharP F q]

theorem translation_period (v : V n) : translation (smul q v) = (1 : Central n F) := by
  have hq : Int.cast (q : Int) = (0 : F) := by
    rw [Ring.intCast_natCast, IsCharP.natCast_eq_zero_iff q, Nat.mod_self]
  apply ext
  intro x i
  rw [act_one]
  change x (offset (smul q v) i) = x i
  apply congrArg x
  funext k
  rw [offset, smul, intCast_mul, hq, zero_mul, add_zero]

theorem offset_origin (v : V n) :
    (∀ i, offset v (origin n F) i = 0) ↔ cong q v (zeroV n) := by
  simp only [offset, origin, zero_add, cong, zeroV, Int.sub_zero, Int.dvd_iff_emod_eq_zero,
    IsCharP.intCast_eq_zero_iff q]

theorem constant_translation (v : V n) (h : cong q v (zeroV n)) :
    constant (translation v : Central n F) = 1 := by
  classical
  change scalarOp (pointMass (offset v (origin n F))) = _
  rw [pointMass, ite_eq_left ((offset_origin (F := F) v).mpr h)]
  rfl

theorem constant_translation_ne (v : V n) (h : ¬ cong q v (zeroV n)) :
    constant (translation v : Central n F) = 0 := by
  classical
  change scalarOp (pointMass (offset v (origin n F))) = _
  rw [pointMass, ite_eq_right (fun he => h ((offset_origin (F := F) v).mp he))]
  rfl

noncomputable def model (n : Nat) (F : Type) [CommRing F] [IsCharP F q] (hp : Prime q) :
    Algebra n q (Central n F) where
  X := translation
  unit := translation_zero
  add := translation_add
  period := translation_period
  ct := constant
  ct_add := constant_add
  ct_zero := constant_zero
  ct_hit := constant_translation
  ct_miss := constant_translation_ne
  frob := frobenius hp

end Conv

theorem exists_algebra (n : Nat) {q : Nat} (hp : Prime q) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsCharP R q), Nonempty (Algebra n q R) := by
  have pos := hp.1
  letI : NeZero q := ⟨by omega⟩
  exact ⟨Conv.Central n (Fin q), inferInstance, inferInstance, ⟨Conv.model n (Fin q) hp⟩⟩

end Door21.Torus
