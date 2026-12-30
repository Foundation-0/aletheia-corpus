import Init

/-! Squared distance and one-digit tests over the rationals. -/
set_option autoImplicit false

namespace Door13.Cone

def distSq (xx yy xy : Rat) := xx+yy-2*xy

/-- Algebraic part of the signed curvature formula, before any identification
    of the distance with a profile distance. -/
theorem signed (xx yy zz xy xz yz ww xw : Rat)
    (sum : ww = yy+zz+2*yz) (super : xy+xz ≤ xw) :
    0 ≤ xw-(xy+xz) ∧
    distSq xx ww xw + 2*(xw-(xy+xz)) = distSq xx yy xy + zz - 2*(xz-yz) := by
  unfold distSq
  grind

/-- P is profile energy, T is the energy of the limit, R the energy of the
    nearest point. Its pairing with the limit is R. -/
theorem two_losses (P T R : Rat) (hT : T ≤ P) (hd : 0 ≤ distSq T R R) :
    R ≤ T ∧ R ≤ P ∧ P-R = (P-T)+distSq T R R ∧
    (P = R ↔ T = P ∧ distSq T R R = 0) := by
  unfold distSq at *
  grind

theorem range_criterion (P T R : Rat) (hT : T ≤ P) (hd : 0 ≤ distSq T R R)
    (lift : T = P → distSq T R R = 0) : R = P ↔ T = P := by
  have := two_losses P T R hT hd
  grind

/-- Tripod in polar coordinates. All tags at radius zero denote the same apex. -/
structure Ray where
  tag : Fin 3
  r : Rat
  pos : 0 ≤ r

def pair (x y : Ray) := if x.tag = y.tag then x.r*y.r else -(x.r*y.r)
def energy (x : Ray) := x.r*x.r
def sq (x y : Ray) := distSq (energy x) (energy y) (pair x y)
def unit (i : Fin 3) : Ray := ⟨i,1,by decide +kernel⟩

def join (x y : Ray) : Ray :=
  if x.tag = y.tag then ⟨x.tag,x.r+y.r,Rat.add_nonneg x.pos y.pos⟩
  else if h : y.r ≤ x.r then ⟨x.tag,x.r-y.r,by grind⟩
  else ⟨y.tag,y.r-x.r,by grind⟩

theorem join_energy (y z : Ray) :
    energy (join y z) = energy y+energy z+2*pair y z := by
  unfold energy join pair
  split
  · simp only; grind
  · split <;> simp only <;> grind

theorem support (x y z : Ray) : pair x y + pair x z ≤ pair x (join y z) := by
  have hx := x.pos
  have hy := y.pos
  have hz := z.pos
  have hxy := Rat.mul_nonneg hx hy
  have hxz := Rat.mul_nonneg hx hz
  unfold join
  split
  · simp only [pair]; grind
  · split
    · simp only [pair]; grind
    · simp only [pair]; grind

theorem tripod_law (x y z : Ray) :
    let δ := pair x (join y z) - (pair x y + pair x z)
    0 ≤ δ ∧ sq x (join y z) + 2*δ = sq x y + energy z - 2*(pair x z-pair y z) :=
  signed _ _ _ _ _ _ _ _ (join_energy ..) (support ..)

def gramRow (x : Ray) := pair x (unit 0)+pair x (unit 1)+pair x (unit 2)
theorem gram_control :
    gramRow (unit 0)+gramRow (unit 1)+gramRow (unit 2) = -3 ∧
    pair (unit 0) (join (unit 1) (unit 2)) -
      (pair (unit 0) (unit 1)+pair (unit 0) (unit 2)) = 2 := by decide +kernel

/-- Nearest point in the closed subcone consisting of ray zero. -/
def project (x : Ray) : Ray :=
  if x.tag = 0 then x else ⟨0,0,by decide +kernel⟩

theorem nearest (x y : Ray) (hy : y.tag = 0) :
    (project x).tag = 0 ∧ sq x (project x) ≤ sq x y ∧
    pair x (project x) = energy (project x) := by
  have := Rat.mul_nonneg x.pos y.pos
  have := Rat.mul_nonneg y.pos y.pos
  have h : 0 ≤ (x.r-y.r)*(x.r-y.r) := by
    rcases Rat.le_total (a := 0) (b := x.r-y.r) with w|w
    · exact Rat.mul_nonneg w w
    · have : 0 ≤ y.r-x.r := by grind
      have := Rat.mul_nonneg this this
      grind
  unfold project
  split <;> simp only [sq,distSq,energy,pair] <;> grind

theorem projection_loss (x : Ray) :
    energy x = energy (project x) + sq x (project x) ∧ energy (project x) ≤ energy x := by
  have := Rat.mul_nonneg x.pos x.pos
  unfold project
  split <;> simp only [sq,distSq,energy,pair] <;> grind

theorem nonexpansive (x y : Ray) : sq (project x) (project y) ≤ sq x y := by
  have := Rat.mul_nonneg x.pos y.pos
  have := Rat.mul_nonneg x.pos x.pos
  have := Rat.mul_nonneg y.pos y.pos
  have diff : 0 ≤ (x.r-y.r)*(x.r-y.r) := by
    rcases Rat.le_total (a := x.r) (b := y.r) with w|w
    · have h : 0 ≤ y.r-x.r := by grind
      have := Rat.mul_nonneg h h
      grind
    · have h : 0 ≤ x.r-y.r := by grind
      exact Rat.mul_nonneg h h
  unfold project
  split <;> split <;> simp only [sq,distSq,energy,pair] <;> grind

theorem tripod_extremes :
    energy (unit 1) = 1 ∧ energy (project (unit 1)) = 0 ∧
    energy (project (unit 0)) = 1 := by decide +kernel

theorem tripod_best (c : Rat) :
    (∀ x : Ray, energy (project x) ≤ c*energy x) ↔ 1 ≤ c := by
  constructor
  · intro h
    have hh := h (unit 0)
    rw [tripod_extremes.2.2, show energy (unit 0) = 1 by decide +kernel, Rat.mul_one] at hh
    exact hh
  · intro h x
    have hw := Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg x.pos x.pos)
    rw [Rat.one_mul] at hw
    exact Rat.le_trans (projection_loss x).2 hw

end Door13.Cone

namespace Door13.Digit

/-- A normalized single digit has squared energy one. A constant source is
    independent of itself, so any centered point on it is self-orthogonal.
    This record separates the independence and pairing laws from existence. -/
structure DigitLaw (ι : Type) where
  inner : ι → ι → Rat
  indep : ι → ι → Prop
  orthogonal : ∀ i j, indep i j → inner i j = 0
  short : ∀ i, inner i i ≤ 1
  nonneg : ∀ i, 0 ≤ inner i i

theorem constant_drop {ι : Type} (a : DigitLaw ι) (v : ι) (h : a.indep v v) :
    a.inner v v = 0 ∧ a.inner v v < 1 := by
  have := a.orthogonal v v h
  grind

/-- The two values encode a constant observation and the full fair bit.
    The centered outputs at outcomes false and true are (0,0) and (-1,1)
    respectively, with normalized counting measure. -/
def bit (observes outcome : Bool) : Rat :=
  if observes then (if outcome then 1 else -1) else 0

def bitPair (u v : Bool) :=
  (bit u false*bit v false + bit u true*bit v true)/2

def law : DigitLaw Bool where
  inner := bitPair
  indep u v := u = false ∨ v = false
  orthogonal := by intro i j; cases i <;> cases j <;> decide +kernel
  short := by intro i; cases i <;> decide +kernel
  nonneg := by intro i; cases i <;> decide +kernel

theorem bit_centered (u : Bool) : bit u false + bit u true = 0 := by
  cases u <;> decide +kernel

theorem minimal_drop :
    law.inner false false = 0 ∧ law.inner false false < 1 ∧ law.inner true true = 1 :=
  ⟨(constant_drop law false (.inl rfl)).1, (constant_drop law false (.inl rfl)).2,
    by decide +kernel⟩

theorem least_digit_count (n : Nat) (loss : ∃ e : Rat, 0 ≤ e ∧ e < (n : Rat)) : 1 ≤ n := by
  cases n with
  | zero => obtain ⟨e,h,z⟩ := loss; simp at z; grind
  | succ => omega

theorem sharp_contraction (c : Rat) :
    (∀ (ι : Type) (a : DigitLaw ι) (i : ι), a.inner i i ≤ c) ↔ 1 ≤ c := by
  constructor
  · intro h; rw [← minimal_drop.2.2]; exact h Bool law true
  · intro h ι a i; exact Rat.le_trans (a.short i) h

/-- On the equiprobable two-point space every observation either separates
    the points or identifies them. The latter averages the two entries. -/
def observe (separates : Bool) (x y : Rat) : Rat × Rat :=
  if separates then (x,y) else ((x+y)/2,(x+y)/2)
def energy (u : Rat × Rat) := (u.1*u.1+u.2*u.2)/2

theorem observation_loss (s : Bool) (x y : Rat) :
    energy (x,y) - energy (observe s x y) = (if s then 0 else (x-y)*(x-y)/4) ∧
    energy (observe s x y) ≤ energy (x,y) := by
  have h : 0 ≤ (x-y)*(x-y) := by
    rcases Rat.le_total (a := x) (b := y) with w|w
    · have h : 0 ≤ y-x := by grind
      have := Rat.mul_nonneg h h
      grind
    · have h : 0 ≤ x-y := by grind
      exact Rat.mul_nonneg h h
  cases s <;> simp only [energy,observe,Bool.false_eq_true,↓reduceIte] <;> grind

theorem bit_is_observation (s : Bool) :
    observe s (-1) 1 = (bit s false,bit s true) ∧
    energy (observe s (-1) 1) = law.inner s s := by
  cases s <;> decide +kernel

theorem observation_extremes (lo hi : Rat) :
    (∀ s x y, lo * energy (x,y) ≤ energy (observe s x y) ∧
       energy (observe s x y) ≤ hi * energy (x,y)) ↔ lo ≤ 0 ∧ 1 ≤ hi := by
  constructor
  · intro h
    have h1 := (h false (-1) 1).1
    have h2 := (h true (-1) 1).2
    rw [show energy ((-1),1) = 1 by decide +kernel,
      show energy (observe false (-1) 1) = 0 by decide +kernel, Rat.mul_one] at h1
    rw [show energy ((-1),1) = 1 by decide +kernel,
      show energy (observe true (-1) 1) = 1 by decide +kernel, Rat.mul_one] at h2
    exact ⟨h1,h2⟩
  · rintro ⟨hl,hu⟩ s x y
    have pos (u : Rat × Rat) : 0 ≤ energy u := by
      have sq (z : Rat) : 0 ≤ z*z := by
        rcases Rat.le_total (a := 0) (b := z) with w|w
        · exact Rat.mul_nonneg w w
        · have hz : 0 ≤ -z := by grind
          have := Rat.mul_nonneg hz hz
          grind
      have := sq u.1
      have := sq u.2
      unfold energy
      grind
    have h1 := Rat.mul_le_mul_of_nonneg_right hl (pos (x,y))
    have h2 := Rat.mul_le_mul_of_nonneg_right hu (pos (x,y))
    rw [Rat.zero_mul] at h1
    rw [Rat.one_mul] at h2
    exact ⟨Rat.le_trans h1 (pos _),Rat.le_trans (observation_loss s x y).2 h2⟩

end Door13.Digit

#print axioms Door13.Cone.signed
#print axioms Door13.Cone.two_losses
#print axioms Door13.Cone.range_criterion
#print axioms Door13.Cone.join_energy
#print axioms Door13.Cone.support
#print axioms Door13.Cone.tripod_law
#print axioms Door13.Cone.gram_control
#print axioms Door13.Cone.nearest
#print axioms Door13.Cone.projection_loss
#print axioms Door13.Cone.nonexpansive
#print axioms Door13.Cone.tripod_extremes
#print axioms Door13.Cone.tripod_best
#print axioms Door13.Digit.constant_drop
#print axioms Door13.Digit.bit_centered
#print axioms Door13.Digit.minimal_drop
#print axioms Door13.Digit.least_digit_count
#print axioms Door13.Digit.sharp_contraction
#print axioms Door13.Digit.observation_loss
#print axioms Door13.Digit.bit_is_observation
#print axioms Door13.Digit.observation_extremes
