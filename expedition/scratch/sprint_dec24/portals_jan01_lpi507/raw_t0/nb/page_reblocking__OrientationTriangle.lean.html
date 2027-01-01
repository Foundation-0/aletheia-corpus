import ShtukaMultiplicity.NestedBlockRestriction_candidate
import ShtukaMultiplicity.GaussianSieveSwitch

/-!
# Three samples of a nested prime tensor

The two entries inside one prime block form a linear functional on a
depth pair. Sampling its parent and both children gives a ring-linear
decoder exactly when the two depths generate the unit ideal. All
contractions here are chosen probes of the existing exponent index.
-/
namespace ShtukaMultiplicity.OrientationTriangle
open F1.ThetaLinkModel LayerGeometry.GaussianDirections
noncomputable section
variable {R : Type*} [CommRing R]

abbrev Block (R : Type*) := Fin 4 → Fin 2 → Fin 2 → R

def additiveRows (T : Block R) : Prop :=
  ∀ p z, T 0 p z + T 3 p z = T 1 p z + T 2 p z

theorem nested_additive (u v : R) : additiveRows (nestedPrimeTensor u v) := by
  intro p z
  simpa only [nestedPrimeMatrixFlat_eq_tensor] using
    nestedPrimeMatrixFlat_row_dep u v (nestedColEquiv (p,z))

def readPair (a b x y : R) := a*x + b*y

/-- Keep three of the four squarefree rows and both prime labels. -/
def view (T : Block R) (a b : R) : Matrix (Fin 2) (Fin 3) R :=
  Matrix.of fun p i => readPair a b (T i.castSucc p 0) (T i.castSucc p 1)

theorem fourth (T : Block R) (h : additiveRows T) (a b : R) (p : Fin 2) :
    readPair a b (T 3 p 0) (T 3 p 1) =
    view T a b p 1 + view T a b p 2 - view T a b p 0 := by
  change a * T 3 p 0 + b * T 3 p 1 =
    (a * T 1 p 0 + b * T 1 p 1) + (a * T 2 p 0 + b * T 2 p 1) -
      (a * T 0 p 0 + b * T 0 p 1)
  linear_combination a * h p 0 + b * h p 1

/-- A swap is a single common change of the inner index in both blocks. -/
theorem inner_action (T : Block R) (B : Matrix (Fin 2) (Fin 2) R) (a b : R) :
    view (blockRestrictAct 1 1 B T) a b =
      view T (B 0 0*a+B 0 1*b) (B 1 0*a+B 1 1*b) := by
  ext p i
  simp [view, readPair, blockRestrictAct, Matrix.one_apply, Fin.sum_univ_two]
  ring

theorem swap (T : Block R) (a b : R) :
    view (blockRestrictAct 1 1 !![0,1;1,0] T) a b = view T b a := by
  rw [inner_action]
  simp

/-- The spiral must be decoded and the new held depth supplied. -/
theorem spiral_swap (T : Block ℝ) {c : ℂ} (hc : 0 < c.re) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    view T (shearRead c (shearSwitch c (shearCode c (a/b))) * a) a =
      view (blockRestrictAct 1 1 !![0,1;1,0] T) a b := by
  rw [shear_flip hc, shear_read hc, div_mul_cancel₀ _ ha, swap]

def had (a b : R) := (a+b, a-b)

theorem had_twice (a b : R) :
    had (had a b).1 (had a b).2 = (2*a,2*b) := by
  simp only [had, Prod.mk.injEq]
  constructor <;> ring

theorem had_swap (a b : R) : had b a = ((had a b).1, -(had a b).2) := by
  simp [had, add_comm]

theorem oriented_difference (a b x y : R) :
    readPair a b x y - readPair b a x y = (a-b)*(x-y) := by
  unfold readPair
  ring

theorem oriented_sum (a b x y : R) :
    readPair a b x y + readPair b a x y = (a+b)*(x+y) := by
  unfold readPair
  ring

theorem triangle_area (a b : R) :
    (!![(a+b)-a, a-a; b-b, (a+b)-b] : Matrix (Fin 2) (Fin 2) R).det = a*b := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- A universal linear decoder uses the same coefficients in every cell.
It may not divide in the coefficient ring. -/
def decodes (a b : R) : Prop :=
  ∃ c d e f g h : R, ∀ x y : R,
    let p := readPair a b x y
    let l := readPair (a+b) b x y
    let r := readPair a (a+b) x y
    c*p + d*l + e*r = x ∧ f*p + g*l + h*r = y

theorem decodes_iff (a b : R) : decodes a b ↔ IsCoprime a b := by
  constructor
  · rintro ⟨c,d,e,f,g,h,H⟩
    refine ⟨c+d+e,d,?_⟩
    have hx := (H 1 0).1
    simp only [readPair, mul_one, mul_zero, add_zero] at hx
    linear_combination hx
  · rintro ⟨s,t,hst⟩
    -- The two local differences give b*x and a*y. The parent adds the
    -- missing information needed for a division-free Bézout decoder.
    refine ⟨s^2*(a+b) - (2*s*t*a+t^2*b), 2*s*t*a+t^2*b, -s^2*b,
      t^2*(a+b) - (2*s*t*b+s^2*a), -t^2*a, 2*s*t*b+s^2*a, ?_⟩
    intro x y
    dsimp only [readPair]
    constructor
    · linear_combination (s*a+t*b+1)*x * hst
    · linear_combination (s*a+t*b+1)*y * hst

theorem triangle_injective {a b : R} (hab : IsCoprime a b) {T U : Block R}
    (ht : additiveRows T) (hu : additiveRows U)
    (hp : view T a b = view U a b)
    (hl : view T (a+b) b = view U (a+b) b)
    (hr : view T a (a+b) = view U a (a+b)) : T = U := by
  obtain ⟨c,d,e,f,g,h,H⟩ := (decodes_iff a b).mpr hab
  have small (i : Fin 3) (p z : Fin 2) : T i.castSucc p z = U i.castSucc p z := by
    have eq (V : Block R) :
        c * view V a b p i + d * view V (a+b) b p i + e * view V a (a+b) p i = V i.castSucc p 0 ∧
        f * view V a b p i + g * view V (a+b) b p i + h * view V a (a+b) p i = V i.castSucc p 1 :=
      H (V i.castSucc p 0) (V i.castSucc p 1)
    have ht' := eq T
    rw [hp,hl,hr] at ht'
    fin_cases z
    · exact ht'.1.symm.trans (eq U).1
    · exact ht'.2.symm.trans (eq U).2
  funext i p z
  have h0 : T 0 p z = U 0 p z := small 0 p z
  have h1 : T 1 p z = U 1 p z := small 1 p z
  have h2 : T 2 p z = U 2 p z := small 2 p z
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · change T 3 p z = U 3 p z
    linear_combination ht p z - hu p z - h0 + h1 + h2

/-- A three-leg diagonal tensor with a common binary label, evaluated on
three covectors. Inserting the all-ones covector twice gives one sample. -/
def shared (x y : R) (u v w : R × R) :=
  x*u.1*v.1*w.1 + y*u.2*v.2*w.2

theorem marginal (x y a b : R) :
    shared x y (a,b) (1,1) (1,1) = readPair a b x y := by
  simp [shared, readPair, mul_comm]

/-- A simultaneous contraction can lose information even on a primitive
triangle. These two different positive inputs give the same scalar. -/
theorem joint_collision :
    shared (1:ℤ) 10 (3,2) (5,2) (3,5) = shared (5:ℤ) 1 (3,2) (5,2) (3,5) ∧
    readPair (3:ℤ) 2 1 10 ≠ readPair (3:ℤ) 2 5 1 := by
  norm_num [shared, readPair]

/-- Direct connection to the original normalized prime template.
Only in this restricted family can the two visible entries be read as weights. -/
theorem template_read (u v : R) :
    (view (nestedPrimeTensor u v) 1 1 0 1, view (nestedPrimeTensor u v) 1 1 1 2) = (u,v) := by
  change (1*0 + 1*u, 1*0 + 1*v) = (u,v)
  simp

def growL (v : R × R) := (v.1+v.2, v.2)
def growR (v : R × R) := (v.1, v.1+v.2)

/-- Subtract the prediction from independent changes. Each order restores
exactly one coordinate missing from that prediction. -/
theorem ordered_residuals (v : R × R) :
    growL (growR v) - (growL v + growR v - v) = (v.1,0) ∧
    growR (growL v) - (growL v + growR v - v) = (0,v.2) := by
  constructor <;> ext <;> simp [growL, growR]

end
end ShtukaMultiplicity.OrientationTriangle
