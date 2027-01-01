import Std

/-!
The algebraic endpoint step of the even-insertion proof.

Any ordered commutative ring satisfies these standard order and arithmetic
laws. No model-specific result or analytic input is assumed here.
With nonnegative leading coefficient, a quadratic can be followed
monotonically to at least one end of any interval containing the point.
-/
namespace Insertion

variable {R : Type} [OfNat R 0] [Add R] [Mul R] [Sub R] [LE R]

structure Laws (R : Type) [OfNat R 0] [Add R] [Mul R] [Sub R] [LE R] : Prop where
  total : ∀ x y : R, x ≤ y ∨ y ≤ x
  trans : ∀ {x y z : R}, x ≤ y → y ≤ z → x ≤ z
  difference : ∀ x y : R, 0 ≤ x-y ↔ y ≤ x
  nonpos : ∀ {x y : R}, x ≤ y → x-y ≤ 0
  add : ∀ {x y a b : R}, x ≤ y → a ≤ b → x+a ≤ y+b
  mul : ∀ {x y a : R}, 0 ≤ a → x ≤ y → a*x ≤ a*y
  posProd : ∀ {x y : R}, 0 ≤ x → 0 ≤ y → 0 ≤ x*y
  negProd : ∀ {x y : R}, x ≤ 0 → y ≤ 0 → 0 ≤ x*y
  sumSub : ∀ a b c d : R, (a+b)-(c+d) = (a-c)+(b-d)
  plusComm : ∀ a b : R, a+b = b+a
  selfSub : ∀ a : R, a-a = 0
  addZero : ∀ a : R, a+0 = a
  comm : ∀ a b : R, a*b = b*a
  assoc : ∀ a b c : R, a*b*c = a*(b*c)
  mulAdd : ∀ a b c : R, a*(b+c) = a*b+a*c
  mulSub : ∀ a b c : R, a*(b-c) = a*b-a*c

def value (a b c x : R) := a*(x*x) + b*x + c

def slope (a b x y : R) := a*(x+y) + b

theorem squareDiff (h : Laws R) (x y : R) :
    x*x-y*y = (x+y)*(x-y) := by
  rw [h.mulSub, h.comm (x+y) x, h.comm (x+y) y, h.mulAdd, h.mulAdd,
      h.comm y x, h.plusComm (x*y) (y*y), h.sumSub,
      h.selfSub, h.addZero]

theorem factor (h : Laws R) (a b c x y : R) :
    value a b c x - value a b c y = slope a b x y * (x-y) := by
  unfold value slope
  rw [h.sumSub, h.selfSub, h.addZero, h.sumSub, ← h.mulSub,
      ← h.mulSub, squareDiff h x y, ← h.assoc, h.comm _ (x-y),
      h.comm (a * (x+y) + b) (x-y), h.mulAdd (x-y) (a*(x+y)) b, h.comm (x-y) b]

theorem endpoint (h : Laws R) (a b c p : R) (ha : 0 ≤ a) :
    (∀ x y : R, p ≤ x → x ≤ y → value a b c x ≤ value a b c y) ∨
    (∀ x y : R, x ≤ y → y ≤ p → value a b c y ≤ value a b c x) := by
  have hb : b ≤ b := (h.total b b).elim id id
  rcases h.total 0 (slope a b p p) with hp | hp
  · left
    intro x y hpx hxy
    rw [← h.difference, factor h]
    exact h.posProd (h.trans hp (h.add (h.mul ha (h.add (h.trans hpx hxy) hpx)) hb))
      ((h.difference y x).mpr hxy)
  · right
    intro x y hxy hyp
    rw [← h.difference, factor h]
    exact h.negProd (h.trans (h.add (h.mul ha (h.add (h.trans hxy hyp) hyp)) hb) hp)
      (h.nonpos hxy)

end Insertion

#print axioms Insertion.squareDiff
#print axioms Insertion.factor
#print axioms Insertion.endpoint
