prelude
import Init.Grind
import Init.GrindInstances.Ring.Rat
import Init.Data.List.Lemmas
import Init.Data.List.Nat.Sum

/- Algebra over the rationals. Angled brackets in the derivation are
   real inner products. The matrix tests are performed separately. -/
namespace GFM

theorem square (x : Rat) : 0 ≤ x*x := by
  rcases Rat.nonneg_total x with h|h
  · exact Rat.mul_nonneg h h
  · have h' := Rat.mul_nonneg h h
    have : (-x)*(-x)=x*x := by grind
    rwa [this] at h'

/-- At positive outward drive on the circle the radial velocity vanishes.
    For nonpositive drive the correction is zero. -/
theorem currentBall (x y u v : Rat) (hn : x*x+y*y ≠ 0) :
    let r := if 0 < x*u+y*v then (x*u+y*v)/(x*x+y*y) else 0
    x*(u-r*x)+y*(v-r*y) ≤ 0 := by
  have := Rat.div_mul_cancel (a := x*u+y*v) hn
  split <;> grind

/-- Cauchy bound without square roots. -/
theorem dotBound (x y u v R S : Rat) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hx : x*x+y*y ≤ R*R) (hu : u*u+v*v ≤ S*S) :
    x*u+y*v ≤ R*S := by
  have h₁ := Rat.mul_le_mul_of_nonneg_right hx (Rat.add_nonneg (square u) (square v))
  have h₂ := Rat.mul_le_mul_of_nonneg_left hu (square R)
  have h₃ := square (x*v-y*u)
  have h₄ : (x*u+y*v)*(x*u+y*v) ≤ R*S*(R*S) := by grind
  have h₅ := Rat.mul_nonneg hR hS
  by_cases h : x*u+y*v ≤ R*S
  · exact h
  · have hp : 0 < x*u+y*v - R*S := by grind
    have hq : 0 < x*u+y*v + R*S := by grind
    have := Rat.mul_pos hp hq
    grind

/-- Normal supply at a saturated terminal relative to an interior target. -/
theorem normalGap (x y u v I r b : Rat) (hI : 0 < I) (hr : 0 ≤ r)
    (hx : x*x+y*y = I*I) (hu : u*u+v*v ≤ r*r) (hb : 0 ≤ b) :
    b*I*(I-r) ≤ (x-u)*(b*x)+(y-v)*(b*y) := by
  have hd := dotBound x y u v I r (by grind) hr (by grind) hu
  have h := Rat.mul_le_mul_of_nonneg_left hd hb
  have := congrArg (fun a => b*a) hx
  grind

/-- Squared sector denominator with a² = gamma n₀ and n = n₀+u.
    Multiplying both sides by gamma avoids irrational square roots. -/
theorem sector (g n₀ u a : Rat) (ha : a*a = g*n₀) :
    g*u*(1+a)*(1+a) ≤ g*(n₀+u)*(1+g*u) := by
  have := square (g*u-a)
  have h := congrArg (fun z => g*u*z) ha
  grind

/-- Eight times the exact amplitude supply in relative coordinates. -/
theorem amplitude (x y : Rat) :
    let s := x*x+y*y
    8 * (x*(-(2*x+s)*(1+x)) + y*(-(2*x+s)*y)) ≤ s*s := by
  have := square (4*x+3*(x*x+y*y))
  grind

/-- Completion used in the regional quadratic test, multiplied by 8 eps. -/
theorem cubic (x s eps : Rat) :
    16*eps*(1-eps)*x*x - (9-8*eps)*s*s ≤
      8*eps*(2*x*x+3*x*s+s*s) := by
  have := square (4*eps*x+3*s)
  grind

/-- Schur test on a two-coordinate storage block. -/
theorem coercive (a b c x y : Rat) (ha : 0 < a) (hd : 0 < a*c-b*b)
    (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < a*x*x - 2*b*x*y + c*y*y := by
  have h : 0 < a*(a*x*x - 2*b*x*y + c*y*y) := by
    have hs := square (a*x-b*y)
    by_cases hy : y = 0
    · have hx : 0 < x*x := by
        have hh := square x
        have hm := Rat.mul_eq_zero (a:=x) (b:=x)
        grind
      have := Rat.mul_pos (Rat.mul_pos ha ha) hx
      grind
    · have hh : 0 < y*y := by
        have := square y
        have hm := Rat.mul_eq_zero (a:=y) (b:=y)
        grind
      have := Rat.mul_pos hd hh
      grind
  exact Rat.lt_of_mul_lt_mul_left (by simpa using h) (by grind : 0 ≤ a)

/-- Scalar pairings of the product rule. p = <e,d>, f = <d,Dd>,
    z = <e,Ye>, defect = <e,(YD-Id)d>, cross = <E',YTd>,
    nd = <d,nu>, nv = <e,Ynu>. The two mixed terms cancel. -/
theorem storageIdentity (k supply p f z defect cross nd nv : Rat) :
    (supply-p)+(1-k)*(p-f-nd)-k*cross-k*(z-p-defect-nv) =
    supply-(1-k)*f-k*z+k*defect-k*cross-(1-k)*nd+k*nv := by grind

/-- Given the quadratic lower bound on the phase slice and the sector
    budget, the multiplier retains its favourable sign at any magnitude. -/
theorem saturatedDecay (V rate Q loss leak n Vdot : Rat)
    (hv : 0 < V) (hr : 0 < rate) (hq : rate*V ≤ Q)
    (hs : leak ≤ loss) (hn : 0 ≤ n)
    (hd : Vdot ≤ -Q - loss*n + leak*n) :
    Vdot ≤ -(rate*V) ∧ Vdot < 0 := by
  have := Rat.mul_le_mul_of_nonneg_right hs hn
  have := Rat.mul_pos hr hv
  grind

/-- Add any number of line and generator budgets over a cut. -/
theorem cutSum (xs : List (Rat × Rat)) (h : ∀ p ∈ xs, p.1 ≤ p.2) :
    (xs.map Prod.fst).sum ≤ (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun p hp => h p (by simp [hp]))
    simp only [List.map_cons,List.sum_cons]
    grind

theorem lineBound (V b u G : Rat) :
    4*G*(V*b*u - G*u*u) ≤ V*b*(V*b) := by
  have := square (V*b-2*G*u)
  grind

/-- A common virtual current 6/5 + j 8/5 has magnitude 2.
    Radial clipping at 6/5 multiplies both components by 3/5.
    At v=1 the droop measurement derivative crosses out of pf ≥ 1.
    For dVOC with E=1 and rotation j the angle derivative changes sign. -/
def clipRe : Rat := (3/5:Rat)*(6/5)
def clipIm : Rat := (3/5:Rat)*(8/5)
def droopFilter (i : Rat) := (157/5:Rat)*(i-1)
def dvocAngle (i : Rat) := (377/100:Rat)*(650/701-i)

theorem clippedWitness :
    (6/5:Rat)^2+(8/5:Rat)^2 = 2^2 ∧ clipRe^2+clipIm^2 = (6/5:Rat)^2 ∧
    0 < droopFilter (6/5) ∧ droopFilter clipRe < 0 ∧
    dvocAngle (6/5) < 0 ∧ 0 < dvocAngle clipRe := by decide +kernel

end GFM

#print axioms GFM.currentBall
#print axioms GFM.normalGap
#print axioms GFM.sector
#print axioms GFM.amplitude
#print axioms GFM.cubic
#print axioms GFM.coercive
#print axioms GFM.storageIdentity
#print axioms GFM.saturatedDecay
#print axioms GFM.cutSum
#print axioms GFM.lineBound
#print axioms GFM.clippedWitness
