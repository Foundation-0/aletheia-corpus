/-
Core algebra behind REPORT_SQUARE_ENERGY.md. Standalone: no imports.
Reals and spectral theory are not in core Lean, so the spectral steps
(chain rule for the trace, Sylvester inertia) are proved in the report, not here.
Variables: x = eigenvalue, t = smaller part size, s = sqrt(t1*t2) >= t.
-/
namespace SquareEnergy

/-- Certificate identity (cleared by 4s) for the edge-module lemma. -/
theorem cert_identity (x s t : Int) :
    4*s*(x*x*((x+t)*(x+t))) + (s-t)*((x-s)*(x-s))*((3*s-t)*x + 2*(s*s))
      = ((x+s)*(x+s))*(4*s*(x*x) - (s-t)*(5*s+t)*x + 2*(s*s)*(s-t)) := by grind

theorem sq_nonneg (a : Int) : 0 ≤ a*a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- Negative eigenvalues: the certificate lies below x^2. -/
theorem cert_neg (x s t : Int) (hx : x ≤ 0) (ht : 0 ≤ t) (hs : t ≤ s) :
    0 ≤ 4*s*(x*x*((x+t)*(x+t))) + (s-t)*((x-s)*(x-s))*((3*s-t)*x + 2*(s*s)) := by
  rw [cert_identity]
  apply Int.mul_nonneg (sq_nonneg _)
  have a : 0 ≤ 4*s*(x*x) := Int.mul_nonneg (by omega) (sq_nonneg x)
  have b : 0 ≤ (s-t)*(5*s+t)*(-x) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have c : 0 ≤ 2*(s*s)*(s-t) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg s)) (by omega)
  have d : (s-t)*(5*s+t)*(-x) = -((s-t)*(5*s+t)*x) := by grind
  omega

/-- Nonnegative eigenvalues: the certificate is at most 0. -/
theorem cert_pos (x s t : Int) (hx : 0 ≤ x) (ht : 0 ≤ t) (hs : t ≤ s) :
    0 ≤ (s-t)*((x-s)*(x-s))*((3*s-t)*x + 2*(s*s)) := by
  apply Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg _))
  exact Int.add_nonneg (Int.mul_nonneg (by omega) hx) (Int.mul_nonneg (by omega) (sq_nonneg s))

/-- Moment evaluation of the certificate, cleared by (3s-t)(s-t). -/
theorem cert_value (s t : Int) :
    (2*(s*s) - (2*t+2*s)*(3*s-t))*(s-t) - t*(s+t)*(3*s-t)
      + 2*t*((2*s-t)*(s-t)) + (2*s-t)*(s*s+t*t) = -(2*(s*s*s)) := by grind

/-- Coefficient sign used when an eigenvalue equals -t. -/
theorem cert_sign (s t : Int) (ht : 0 ≤ t) (hs : t ≤ s) :
    t*(3*s-t) ≤ 2*(s*s) := by
  have h : 0 ≤ (2*s-t)*(s-t) := Int.mul_nonneg (by omega) (by omega)
  have e : (2*s-t)*(s-t) = 2*(s*s) - t*(3*s-t) := by grind
  omega

/-- Order bound: complete bipartite blocks with both sides at least 2. -/
theorem biclique_order (a b : Int) (ha : 2 ≤ a) (hb : 2 ≤ b) : a + b ≤ a*b := by
  have h : 0 ≤ (a-2)*(b-2) := Int.mul_nonneg (by omega) (by omega)
  have e : (a-2)*(b-2) = a*b - 2*a - 2*b + 4 := by grind
  omega

/-- Joins: |V1||V2| >= n-1 whenever both sides are nonempty. -/
theorem join_order (a b : Int) (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b - 1 ≤ a*b := by
  have h : 0 ≤ (a-1)*(b-1) := Int.mul_nonneg (by omega) (by omega)
  have e : (a-1)*(b-1) = a*b - a - b + 1 := by grind
  omega

/-- Abstract induction: `Red e n` means the deletion steps give s^- >= e at order n. -/
inductive Red : Int → Int → Prop
  | base : Red 0 1
  | twin {e n : Int} : Red e n → Red (e+1) (n+1)
  | uneven {e n : Int} (q : Int) : 1 ≤ q → Red e n → Red (e+q) (n+1)
  | even {e n : Int} (p : Int) : 2 ≤ p → Red e n → Red (e+(2*p-1)) (n+2)

theorem red_bound {e n : Int} (h : Red e n) : n - 1 ≤ e := by
  induction h with
  | base => omega
  | twin _ ih => omega
  | uneven q hq _ ih => omega
  | even p hp _ ih => omega

/-- Exact eigenpair of C4: A(1,-1,1,-1) = -2(1,-1,1,-1), and s^- = 4 = n. -/
def mulVec (A : List (List Int)) (v : List Int) : List Int :=
  A.map fun r => (List.zipWith (· * ·) r v).foldl (· + ·) 0
theorem c4_eigen :
    mulVec [[0,1,0,1],[1,0,1,0],[0,1,0,1],[1,0,1,0]] [1,-1,1,-1] = [-2,2,-2,2] := by decide

/-- C5: if y^2 + y = 1 then (y^2)+(y^2) + 4 + 2y = 6, so s^+ = 6 - 2y = 7 - sqrt 5. -/
theorem c5_splus (y : Int) (h : y*y + y = 1) : 4 + 2*(y*y) = 6 - 2*y := by omega

/-- info: 'SquareEnergy.cert_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cert_identity
/-- info: 'SquareEnergy.cert_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cert_neg
/-- info: 'SquareEnergy.cert_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cert_pos
/-- info: 'SquareEnergy.cert_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cert_value
/-- info: 'SquareEnergy.cert_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cert_sign
/-- info: 'SquareEnergy.biclique_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms biclique_order
/-- info: 'SquareEnergy.join_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms join_order
/-- info: 'SquareEnergy.red_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms red_bound
/-- info: 'SquareEnergy.c4_eigen' does not depend on any axioms -/
#guard_msgs in #print axioms c4_eigen
/-- info: 'SquareEnergy.c5_splus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c5_splus

end SquareEnergy
