prelude
import Init.Grind
import Init.GrindInstances.Ring.Rat

/- Exact arithmetic. Products clear positive denominators. G includes the
   area charge βA in the lift lemmas. Square roots use explicit witnesses. -/
namespace Desalination

theorem square (x : Rat) : 0 ≤ x*x := by
  rcases Rat.nonneg_total x with h|h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg h h
    grind

/-- Active water and salt, feed film, support, sweep film in that order. -/
theorem layers (J Js P V f w i x s uf uw ui ux us r : Rat)
    (law : P - w + i = r*J) :
    J*(P-f+s) + Js*(V*P+uf-us) =
      r*J*J + Js*(V*P+uw-ui) + (J*(w-f)-Js*(uw-uf)) +
      (J*(x-i)-Js*(ux-ui)) + (J*(s-x)-Js*(us-ux)) := by
  have := congrArg (fun z => J*z) law
  grind

theorem salt_transport (J B q cf cs E D : Rat) :
    J*q = B*((q+(cf-q)*E)-(q+(cs-q)*D)) ↔
      q*(J+B*(E-D)) = B*(cf*E-cs*D) := by grind

theorem ledger (W H X G L p e : Rat) (motor : p*W = H-e*X)
    (energy : H-X = G+L) :
    W-G = (1-p)*W + (1-e)*X + L := by grind

theorem second_law (W H X G L p e : Rat) (motor : p*W = H-e*X)
    (energy : H-X = G+L) (hp : p ≤ 1) (he : e ≤ 1)
    (hw : 0 ≤ W) (hx : 0 ≤ X) (hl : 0 ≤ L) : G ≤ W := by
  have := ledger W H X G L p e motor energy
  have := Rat.mul_le_mul_of_nonneg_right hp hw
  have := Rat.mul_le_mul_of_nonneg_right he hx
  grind

/-- A network with integrated flux X and loss at least R X²/A + βA. -/
theorem lift_feasible (P R A G X : Rat) (hr : 0 < R) (ha : 0 < A)
    (h : G*A + R*X*X ≤ P*X*A) : 4*R*G ≤ P*P*A := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ R by grind)
  have h2 := square (2*R*X-P*A)
  by_cases ok : 4*R*G ≤ P*P*A
  · exact ok
  · have := Rat.mul_pos (show 0 < 4*R*G-P*P*A by grind) ha
    grind

private theorem upper_of_square (x y : Rat) (hy : 0 ≤ y)
    (h : x*x ≤ y*y) : x ≤ y := by
  by_cases ok : x ≤ y
  · exact ok
  · have := Rat.mul_pos (show 0 < x-y by grind) (show 0 < x+y by grind)
    grind

private theorem efficiency (U R G W s : Rat) (hu : 0 < U) (hg : 0 ≤ G)
    (hw : 0 ≤ W) (hs : 0 ≤ s) (disc : U*(1-s*s) = 4*R*G)
    (h : R*W*W ≤ U*(W-G)) : 2*G ≤ W*(1+s) := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h hg
  have h2 := congrArg (fun z => z*W*W) disc
  have h3 : (2*G-W)*(2*G-W) ≤ s*W*(s*W) := by
    by_cases ok : (2*G-W)*(2*G-W) ≤ s*W*(s*W)
    · exact ok
    · have := Rat.mul_pos hu (show 0 < (2*G-W)*(2*G-W)-s*W*(s*W) by grind)
      grind
  have := upper_of_square _ _ (Rat.mul_nonneg hs hw) h3
  grind

theorem work_floor (P R A G X W s : Rat) (hp : 0 < P) (hr : 0 < R)
    (ha : 0 < A) (hg : 0 ≤ G) (hs : 0 ≤ s)
    (disc : P*P*A*(1-s*s) = 4*R*G) (cap : W ≤ P*X)
    (loss : G*A + R*X*X ≤ W*A) : 2*G ≤ W*(1+s) := by
  have hw : 0 ≤ W := by
    have := Rat.mul_nonneg hg (show 0 ≤ A by grind)
    have := Rat.mul_nonneg (show 0 ≤ R by grind) (square X)
    by_cases h : 0 ≤ W
    · exact h
    · have := Rat.mul_pos (show 0 < -W by grind) ha
      grind
  have h1 := Rat.mul_le_mul_of_nonneg_right cap hw
  have h2 := Rat.mul_le_mul_of_nonneg_right cap (show 0 ≤ P*X by grind)
  have h3 := Rat.mul_le_mul_of_nonneg_left (show W*W ≤ P*X*(P*X) by grind)
    (show 0 ≤ R by grind)
  have h4 := Rat.mul_le_mul_of_nonneg_left loss (square P)
  exact efficiency _ _ _ _ _ (Rat.mul_pos (Rat.mul_pos hp hp) ha) hg hw hs disc (by grind)

/-- Lifts multiplied by area A. N may be any rational stage count. -/
theorem stage_iff (N P A R Q : Rat) :
    N*P*A-N*N*R*Q < (N+1)*P*A-(N+1)*(N+1)*R*Q ↔
    (2*N+1)*R*Q < P*A := by grind

theorem salt_support_floor (R b J t : Rat) (hr : 0 < R) (ht : t*t = R*b) :
    2*t*J ≤ R*J*J+b := by
  have := square (R*J-t)
  by_cases ok : 2*t*J ≤ R*J*J+b
  · exact ok
  · have := Rat.mul_pos hr (show 0 < 2*t*J-(R*J*J+b) by grind)
    grind

/-- t is the nonnegative square root of 1-Φ. -/
theorem inversion (t e phi : Rat) (ht : 0 ≤ t) (he : 1 ≤ 2*e)
    (disc : t*t = 1-phi) : 1+t < 2*e ↔ 4*e*(1-e) < phi := by
  constructor
  · intro h
    have := Rat.mul_pos (show 0 < 2*e-1-t by grind) (show 0 < 2*e-1+t by grind)
    grind
  · intro h
    by_cases ok : 1+t < 2*e
    · exact ok
    · have := Rat.mul_nonneg (show 0 ≤ t-(2*e-1) by grind) (show 0 ≤ t+2*e-1 by grind)
      grind

/-- F and D are the sweep film and support attenuation factors.
    cost includes active water and feed film losses. -/
theorem icp_threshold (cost ps F D e P : Rat) :
    (1-e)*P < cost + ps*(1-F*D) ↔
      ps*F*D < cost + ps - (1-e)*P := by grind

theorem mvr_threshold (eps critical pump comp circ pi offset : Rat)
    (hp : 0 < pump) (hd : 0 < pi+offset)
    (hc : critical*(pump*(pi+offset)) = (1+circ)*comp*pi) :
    eps*(pump*(pi+offset)) < (1+circ)*comp*pi ↔ eps < critical := by
  rw [← hc]
  have pos := Rat.mul_pos hp hd
  constructor
  · intro h
    exact Rat.lt_of_mul_lt_mul_right h (by grind)
  · intro h
    have := Rat.mul_pos (show 0 < critical-eps by grind) pos
    grind

/-- Equality at the smaller root when the applied pressure reaches its cap. -/
theorem at_floor (P R A G X s : Rat) (hr : 0 < R)
    (disc : P*P*A*(1-s*s) = 4*R*G) (small : 2*R*X = P*A*(1-s)) :
    P*X*(1+s) = 2*G := by
  have := congrArg (fun z => z*P*(1+s)) small
  have h : R*(P*X*(1+s)-2*G) = 0 := by grind
  have := Rat.mul_eq_zero (a := R) (b := P*X*(1+s)-2*G)
  grind

/-- Pressure budget at the MVR break-even lift. D is the attenuation
    through the support and k the critical attenuation. -/
theorem icp_crossing (C E P e D k : Rat) (h : 0 < E)
    (threshold : E*k = C-(1-e)*P) :
    (1-e)*P < C-E*D ↔ D < k := by
  have eq : (1-e)*P < C-E*D ↔ E*D < E*k := by grind
  rw [eq]
  constructor
  · intro a
    exact Rat.lt_of_mul_lt_mul_left a (by grind)
  · intro a
    have := Rat.mul_pos h (show 0 < k-D by grind)
    grind

/-- Pointwise floor for the conditional dimensionless salt/support model.
    The right hand side is multiplied by the positive flux j. -/
theorem linearized (b K j t : Rat) (hb : 0 ≤ b) (hk : 0 ≤ K)
    (ht : t*t = (1+K+b)*b) :
    2*(t-b)*j ≤ (1+K+b)*j*j + b - 2*b*j := by
  have := salt_support_floor (1+K+b) b j t (by grind) ht
  grind

end Desalination

#print axioms Desalination.layers
#print axioms Desalination.salt_transport
#print axioms Desalination.ledger
#print axioms Desalination.second_law
#print axioms Desalination.lift_feasible
#print axioms Desalination.work_floor
#print axioms Desalination.stage_iff
#print axioms Desalination.salt_support_floor
#print axioms Desalination.inversion
#print axioms Desalination.icp_threshold
#print axioms Desalination.mvr_threshold
#print axioms Desalination.at_floor
#print axioms Desalination.icp_crossing
#print axioms Desalination.linearized
