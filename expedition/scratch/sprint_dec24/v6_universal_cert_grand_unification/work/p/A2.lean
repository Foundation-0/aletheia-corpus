
/-! ## 2. Domain instances -/

section Domains
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Select one of three entries. -/
def pick3 (a b c : K) : Nat → K
  | 0 => a | 1 => b | _ => c
theorem forall_lt_two {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ j, j < 2 → P j
  | 0, _ => h0 | 1, _ => h1 | _ + 2, h => absurd h (by omega)
theorem forall_lt_three {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ j, j < 3 → P j
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | _ + 3, h => absurd h (by omega)
theorem sum_three (f : Nat → K) : sum 3 f = f 0 + f 1 + f 2 := by
  show (((0 : K) + f 0) + f 1) + f 2 = _; grind
theorem sum_two (f : Nat → K) : sum 2 f = f 0 + f 1 := by show ((0 : K) + f 0) + f 1 = _; grind
theorem sum_one (f : Nat → K) : sum 1 f = f 0 := by show (0 : K) + f 0 = _; grind

/-! ### Parent framework: interpolation of a residual along one time segment -/

/-- One segment of the reward ceiling: `r + p = (1-t) a + t b` with `a, b ≤ 0 ≤ p`. -/
structure Segment (K : Type) where
  (t a b r p : K)

def segmentCert : UniversalCert K (Segment K) where
  dom x := 0 ≤ x.t ∧ x.t ≤ 1 ∧ x.a ≤ 0 ∧ x.b ≤ 0 ∧ 0 ≤ x.p ∧ x.r + x.p = (1 - x.t) * x.a + x.t * x.b
  margin x := -x.r
  reserve := 0
  terms := 3
  scale _ := 1
  price j x := pick3 (1 - x.t) x.t 1 j
  slack j x := pick3 (-x.a) (-x.b) x.p j
  scale_pos _ _ := by grind
  price_nonneg x h := forall_lt_three (by simp only [pick3]; grind) (by simp only [pick3]; grind)
    (by simp only [pick3]; grind)
  slack_nonneg x h := forall_lt_three (by simp only [pick3]; grind) (by simp only [pick3]; grind)
    (by simp only [pick3]; grind)
  identity x h := by rw [sum_three]; simp only [pick3]; grind

/-! ### Grid-forming inverters: storage decay under current saturation -/

structure GridState (K : Type) where
  (V rate Q loss leak n Vdot : K)

/-- `Vdot ≤ -Q - loss n + leak n`, `rate V ≤ Q` and `leak ≤ loss` give `Vdot ≤ -rate V`.
The saturation multiplier `n` is the price of the sector budget. -/
def gridCert : UniversalCert K (GridState K) where
  dom x := x.rate * x.V ≤ x.Q ∧ x.leak ≤ x.loss ∧ 0 ≤ x.n ∧ x.Vdot ≤ -x.Q - x.loss * x.n + x.leak * x.n
  margin x := -(x.rate * x.V) - x.Vdot
  reserve := 0
  terms := 3
  scale _ := 1
  price j x := pick3 1 1 x.n j
  slack j x := pick3 (-x.Q - x.loss * x.n + x.leak * x.n - x.Vdot) (x.Q - x.rate * x.V)
    (x.loss - x.leak) j
  scale_pos _ _ := by grind
  price_nonneg x h := forall_lt_three (by simp only [pick3]; grind) (by simp only [pick3]; grind)
    (by simp only [pick3]; grind)
  slack_nonneg x h := forall_lt_three (by simp only [pick3]; grind) (by simp only [pick3]; grind)
    (by simp only [pick3]; grind)
  identity x h := by rw [sum_three]; simp only [pick3]; grind

theorem gridCert_sharp : (gridCert (K := K)).Sharp :=
  ⟨⟨1, 1, 1, 1, 1, 1, -1⟩, by refine ⟨?_, ?_, ?_, ?_⟩ <;> grind, by show -((1 : K) * 1) - -1 = 0; grind⟩

/-- Storage decays strictly at any magnitude of the saturation multiplier. -/
theorem grid_decay {x : GridState K} (h : gridCert.dom x) (hV : 0 < x.V) (hr : 0 < x.rate) :
    x.Vdot ≤ -(x.rate * x.V) ∧ x.Vdot < 0 := by
  have a : (0 : K) ≤ -(x.rate * x.V) - x.Vdot := gridCert.sound h
  have := mul_pos hr hV
  grind

/-! ### Lattice metamaterials: isotropic pin trusses cannot exceed one third of the Voigt bound -/

/-- Squared bar strain for the trial with unit axial and `-1/3` transverse strain,
as a function of the cosine between bar and load. -/
def trial (z : K) : K := (4 * (z * z) - 1) / 3 * ((4 * (z * z) - 1) / 3)

/-- Six rational loading directions. -/
def dirA : Nat → K
  | 0 => 1 | 1 => 0 | 2 => 3 / 5 | 3 => 3 / 5 | 4 => 4 / 5 | _ => 4 / 5
def dirB : Nat → K
  | 0 => 0 | 1 => 1 | 2 => 4 / 5 | 3 => -(4 / 5) | 4 => 3 / 5 | _ => -(3 / 5)
/-- Their positive rational weights. -/
def dirW : Nat → K
  | 0 => 527 / 2304 | 1 => 527 / 2304 | _ => 625 / 4608

theorem sum_six (f : Nat → K) : sum 6 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  show ((((((0 : K) + f 0) + f 1) + f 2) + f 3) + f 4) + f 5 = _; grind
theorem forall_lt_six {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) : ∀ j, j < 6 → P j
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4 | 5, _ => h5
  | _ + 6, h => absurd h (by omega)

/-- Averaging the trial energy of any bar over the six directions gives exactly one third.
The original argument used three directions 60 degrees apart and a square root of three. -/
theorem rational_cubature (x y : K) (h : x * x + y * y = 1) :
    sum 6 (fun k => dirW k * trial (dirA k * x + dirB k * y)) = 1 / 3 := by
  rw [sum_six]; simp only [dirW, dirA, dirB, trial]; grind

theorem dir_unit : ∀ k, k < 6 → dirA k * dirA k + dirB k * dirB k = (1 : K) := by
  apply forall_lt_six <;> simp only [dirA, dirB] <;> grind

structure LatticeState (K : Type) where
  bars : Nat
  (v x y : Nat → K)
  E : K

/-- Energy of the affine trial for loading along `(a, b)`. -/
def trialEnergy (s : LatticeState K) (a b : K) : K :=
  sum s.bars fun i => s.v i * trial (a * s.x i + b * s.y i)

/-- `E` is the relaxed modulus. Loading along the six directions already bounds it; an isotropic lattice
passes every direction, hence these six. -/
def latticeCert : UniversalCert K (LatticeState K) where
  dom s := (∀ i, i < s.bars → s.x i * s.x i + s.y i * s.y i = 1) ∧
    ∀ k, k < 6 → s.E ≤ trialEnergy s (dirA k) (dirB k)
  margin s := sum s.bars s.v / 3 - s.E
  reserve := 0
  terms := 6
  scale _ := 1
  price k _ := dirW k
  slack k s := trialEnergy s (dirA k) (dirB k) - s.E
  scale_pos _ _ := by grind
  price_nonneg _ _ := by apply forall_lt_six <;> simp only [dirW] <;> grind
  slack_nonneg s h k hk := by have := h.2 k hk; grind
  identity s h := by
    have a : sum 6 (fun k => dirW k * trialEnergy s (dirA k) (dirB k)) = 1 / 3 * sum s.bars s.v := by
      rw [← sum_mul, show (fun k => dirW k * trialEnergy s (dirA k) (dirB k)) = fun k =>
        sum s.bars fun i => dirW k * (s.v i * trial (dirA k * s.x i + dirB k * s.y i)) from
          funext fun k => (sum_mul _ _ _).symm, sum_comm]
      refine sum_congr fun i hi => ?_
      have c := rational_cubature _ _ (h.1 i hi)
      have d : sum 6 (fun k => dirW k * (s.v i * trial (dirA k * s.x i + dirB k * s.y i))) =
          s.v i * sum 6 (fun k => dirW k * trial (dirA k * s.x i + dirB k * s.y i)) := by
        rw [← sum_mul]; exact sum_congr fun k _ => by grind
      rw [d, c]; grind
    have b : sum 6 (dirW (K := K)) = 1 := by rw [sum_six]; simp only [dirW]; grind
    have e : sum 6 (fun k => dirW k * (trialEnergy s (dirA k) (dirB k) - s.E)) =
        sum 6 (fun k => dirW k * trialEnergy s (dirA k) (dirB k)) + -s.E * sum 6 (dirW (K := K)) := by
      rw [← sum_mul, ← sum_add]; exact sum_congr fun k _ => by grind
    rw [e, a, b]; grind

/-- An isotropic pin lattice of any number of bars has at most one third of the Voigt modulus. -/
theorem isotropic_third (s : LatticeState K) (unit : ∀ i, i < s.bars → s.x i * s.x i + s.y i * s.y i = 1)
    (iso : ∀ a b : K, a * a + b * b = 1 → s.E ≤ trialEnergy s a b) : s.E ≤ sum s.bars s.v / 3 := by
  have h : (0 : K) ≤ sum s.bars s.v / 3 - s.E := latticeCert.sound ⟨unit, fun k hk => iso _ _ (dir_unit k hk)⟩
  grind

/-- A six-family truss with rational directions attains the bound, so one third is best possible. -/
theorem latticeCert_sharp : (latticeCert (K := K)).Sharp := by
  refine ⟨⟨6, dirW, dirA, dirB, 1 / 3⟩, ⟨dir_unit, fun k hk => ?_⟩, ?_⟩
  · have c := rational_cubature (dirA (K := K) k) (dirB k) (dir_unit k hk)
    have : trialEnergy (⟨6, dirW, dirA, dirB, 1 / 3⟩ : LatticeState K) (dirA k) (dirB k) = 1 / 3 := by
      rw [← c]; exact sum_congr fun k _ => by simp only [trial]; grind
    show (1 / 3 : K) ≤ _
    rw [this]; exact Std.le_refl _
  · show sum 6 (dirW (K := K)) / 3 - 1 / 3 = 0
    rw [sum_six]; simp only [dirW]; grind

/-! ### Desalination: work ledger and membrane area floor -/

/-- Electric work, hydraulic work, recovered work, reversible gain, losses, two efficiencies. -/
structure PlantState (K : Type) where
  (W H X G L p e : K)

def ledgerCert : UniversalCert K (PlantState K) where
  dom x := x.p * x.W = x.H - x.e * x.X ∧ x.H - x.X = x.G + x.L ∧ x.p ≤ 1 ∧ x.e ≤ 1 ∧
    0 ≤ x.W ∧ 0 ≤ x.X ∧ 0 ≤ x.L
  margin x := x.W - x.G
  reserve := 0
  terms := 3
  scale _ := 1
  price j x := pick3 (1 - x.p) (1 - x.e) 1 j
  slack j x := pick3 x.W x.X x.L j
  scale_pos _ _ := by grind
  price_nonneg x h := forall_lt_three (by simp only [pick3]; grind) (by simp only [pick3]; grind)
    (by simp only [pick3]; grind)
  slack_nonneg x h := forall_lt_three (by simp only [pick3]; grind) (by simp only [pick3]; grind)
    (by simp only [pick3]; grind)
  identity x h := by rw [sum_three]; simp only [pick3]; grind

theorem ledgerCert_sharp : (ledgerCert (K := K)).Sharp :=
  ⟨⟨1, 1, 0, 1, 0, 1, 1⟩, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind, by show (1 : K) - 1 = 0; grind⟩

/-- Pressure, resistance, area, reversible work, integrated flux. -/
structure MembraneState (K : Type) where
  (P R A G X : K)

/-- A target `G` needs area at least `4 R G / P²`. One square and one feasibility slack. -/
def areaCert : UniversalCert K (MembraneState K) where
  dom x := 0 < x.R ∧ 0 < x.A ∧ x.G * x.A + x.R * x.X * x.X ≤ x.P * x.X * x.A
  margin x := x.P * x.P * x.A - 4 * x.R * x.G
  reserve := 0
  terms := 2
  scale x := x.A
  price j x := pick3 1 (4 * x.R) 0 j
  slack j x := pick3 ((2 * x.R * x.X - x.P * x.A) * (2 * x.R * x.X - x.P * x.A))
    (x.P * x.X * x.A - (x.G * x.A + x.R * x.X * x.X)) 0 j
  scale_pos x h := h.2.1
  price_nonneg x h := forall_lt_two (by simp only [pick3]; grind) (by simp only [pick3]; grind)
  slack_nonneg x h := forall_lt_two (by simp only [pick3]; exact sq_nonneg _) (by simp only [pick3]; grind)
  identity x h := by rw [sum_two]; simp only [pick3]; grind

theorem areaCert_sharp : (areaCert (K := K)).Sharp :=
  ⟨⟨2, 1, 1, 1, 1⟩, by refine ⟨?_, ?_, ?_⟩ <;> grind, by show (2 : K) * 2 * 1 - 4 * 1 * 1 = 0; grind⟩

/-! ### Solid-state battery: force balance caps what compressed skins can shield -/

/-- Weights `μ` and loads on the crack depths, compression `c` at the nodes, shielding kernel `h`,
admissible intensity `lim`, supremum `S` and force budget `B`. -/
structure PlateState (K : Type) where
  (μ load c : Nat → K)
  h : Nat → Nat → K
  (lim S B : K)

/-- Room left below the admissible intensity at depth `a`. -/
def crackRoom (nodes : Nat) (x : PlateState K) (a : Nat) : K :=
  x.lim - (x.load a - sum nodes fun k => x.h a k * x.c k)
/-- Room left below the kernel supremum at node `k`. -/
def kernelRoom (depths : Nat) (x : PlateState K) (k : Nat) : K :=
  x.S - sum depths fun a => x.μ a * x.h a k

/-- Weak duality: depth weights price the crack condition, compressions price the kernel supremum. -/
def plateCert (depths nodes : Nat) : UniversalCert K (PlateState K) where
  dom x := (∀ a, a < depths → 0 ≤ x.μ a) ∧ (∀ k, k < nodes → 0 ≤ x.c k) ∧
    (∀ k, k < nodes → 0 ≤ kernelRoom depths x k) ∧ sum nodes x.c = x.B ∧
    ∀ a, a < depths → 0 ≤ crackRoom nodes x a
  margin x := x.lim * sum depths x.μ + x.S * x.B - sum depths fun a => x.μ a * x.load a
  reserve := 0
  terms := depths + nodes
  scale _ := 1
  price j x := if j < depths then x.μ j else x.c (j - depths)
  slack j x := if j < depths then crackRoom nodes x j else kernelRoom depths x (j - depths)
  scale_pos _ _ := by grind
  price_nonneg x h j hj := by
    by_cases k : j < depths
    · simp only [k, ite_true]; exact h.1 j k
    · simp only [k, ite_false]; exact h.2.1 _ (by omega)
  slack_nonneg x h j hj := by
    by_cases k : j < depths
    · simp only [k, ite_true]; exact h.2.2.2.2 j k
    · simp only [k, ite_false]; exact h.2.2.1 _ (by omega)
  identity x h := by
    rw [sum_append]
    have a : sum depths (fun j => (if j < depths then x.μ j else x.c (j - depths)) *
          (if j < depths then crackRoom nodes x j else kernelRoom depths x (j - depths))) =
        x.lim * sum depths x.μ + -1 * sum depths (fun a => x.μ a * x.load a) +
          sum depths (fun a => sum nodes fun k => x.μ a * (x.h a k * x.c k)) := by
      rw [← sum_mul, ← sum_mul, ← sum_add, ← sum_add]
      exact sum_congr fun j hj => by simp only [hj, ite_true, sum_mul, crackRoom]; grind
    have b : sum nodes (fun j => (if depths + j < depths then x.μ (depths + j) else
          x.c (depths + j - depths)) * (if depths + j < depths then crackRoom nodes x (depths + j)
          else kernelRoom depths x (depths + j - depths))) =
        x.S * sum nodes x.c + -1 * sum nodes (fun k => sum depths fun a => x.μ a * (x.h a k * x.c k)) := by
      rw [← sum_mul, ← sum_mul, ← sum_add]
      refine sum_congr fun j _ => ?_
      have q : ¬ depths + j < depths := by omega
      have r : sum depths (fun a => x.μ a * (x.h a j * x.c j)) =
          x.c j * sum depths fun a => x.μ a * x.h a j := by
        rw [← sum_mul]; exact sum_congr fun a _ => by grind
      simp only [q, ite_false, Nat.add_sub_cancel_left, r, kernelRoom]; grind
    rw [a, b, sum_comm, h.2.2.2.1]; grind

/-- One depth, one node, unit data: the budget is spent exactly. -/
theorem plateCert_sharp : (plateCert (K := K) 1 1).Sharp := by
  refine ⟨⟨fun _ => 1, fun _ => 2, fun _ => 1, fun _ _ => 1, 1, 1, 1⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro _ _; grind
  · intro _ _; grind
  · intro _ _; show (0 : K) ≤ 1 - (0 + 1 * 1); grind
  · show (0 : K) + 1 = 1; grind
  · intro _ _; show (0 : K) ≤ 1 - (2 - (0 + 1 * 1)); grind
  · show (1 : K) * (0 + 1) + 1 * 1 - (0 + 1 * 2) = 0; grind

/-- Overspending the budget forces some depth past its limit. -/
theorem some_depth_fails (depths nodes : Nat) (x : PlateState K) (hμ : ∀ a, a < depths → 0 ≤ x.μ a)
    (hc : ∀ k, k < nodes → 0 ≤ x.c k) (hS : ∀ k, k < nodes → 0 ≤ kernelRoom depths x k)
    (hB : sum nodes x.c = x.B)
    (over : x.lim * sum depths x.μ + x.S * x.B < sum depths fun a => x.μ a * x.load a) :
    ∃ a, a < depths ∧ crackRoom nodes x a < 0 := by
  refine Classical.byContradiction fun k => ?_
  have q : (0 : K) ≤ x.lim * sum depths x.μ + x.S * x.B - sum depths fun a => x.μ a * x.load a :=
    (plateCert depths nodes).sound ⟨hμ, hc, hS, hB, fun a ha => Classical.byContradiction fun r =>
      k ⟨a, ha, by grind⟩⟩
  grind

/-- Duty, off-to-mean ratio, ohmic-to-kinetic ratio of a two-level current wave. -/
structure PulseState (K : Type) where
  (D r z : K)

/-- Third-moment growth against curvature: a fast wave lowers peak intensity iff this is below 3. -/
def pulseRule (x : PulseState K) : K :=
  ((1 + x.z) * (1 + x.z) * (1 + x.z) - 1) * ((1 - x.r) * (1 - 2 * x.D) / x.D)

/-- At half duty or more the rule keeps its full reserve of 3. -/
def longDutyCert : UniversalCert K (PulseState K) where
  dom x := 1 / 2 ≤ x.D ∧ x.r ≤ 1 ∧ 0 ≤ x.z
  margin x := 3 - pulseRule x
  reserve := 3
  terms := 1
  scale x := x.D
  price _ x := x.z * (3 + 3 * x.z + x.z * x.z) * (1 - x.r)
  slack _ x := 2 * x.D - 1
  scale_pos x h := by grind
  price_nonneg x h _ _ := mul_nonneg (mul_nonneg h.2.2 (by have := sq_nonneg x.z; grind)) (by grind)
  slack_nonneg x h _ _ := by grind
  identity x h := by
    have : x.D ≠ 0 := by grind
    rw [sum_one]; simp only [pulseRule]; grind

theorem longDutyCert_sharp : (longDutyCert (K := K)).Sharp :=
  ⟨⟨1 / 2, 0, 1⟩, by refine ⟨?_, ?_, ?_⟩ <;> grind, by
    show (3 : K) - ((1 + 1) * (1 + 1) * (1 + 1) - 1) * ((1 - 0) * (1 - 2 * (1 / 2)) / (1 / 2)) = 3; grind⟩

/-- The two studied electrolytes at duty 1/10 and reverse ratio -1/2 sit on opposite sides. -/
def argyroditePulse : PulseState K := ⟨1 / 10, -(1 / 2), 487096 / 10000000⟩
def garnetPulse : PulseState K := ⟨1 / 10, -(1 / 2), 60887 / 100000⟩

theorem pulse_sides : pulseRule (argyroditePulse (K := K)) < 3 ∧ 3 < pulseRule (garnetPulse (K := K)) := by
  simp only [pulseRule, argyroditePulse, garnetPulse]; constructor <;> grind

/-- So no certificate of this margin with nonnegative reserve covers both waves. -/
theorem no_pulse_cert_covers_garnet (C : UniversalCert K (PulseState K))
    (m : C.margin = fun x => 3 - pulseRule x) (r : 0 ≤ C.reserve) : ¬ C.dom garnetPulse := fun h => by
  have a := C.sound h
  have b := (pulse_sides (K := K)).2
  rw [m] at a; grind

/-! ### Dynamic catalysis: the static volcano, its convex hull, and the way past it -/

structure RateState (K : Type) where
  (a b c d k : K)

/-- Net flux of the reversible two-state cycle. -/
def flux (a b c d : K) : K := (a * b - c * d) / (a + b + c + d)

/-- With `a b = k²` fixed the flux is largest at `a = b`. The only slack is a square. -/
def volcanoCert : UniversalCert K (RateState K) where
  dom x := 0 < x.a ∧ 0 < x.b ∧ 0 ≤ x.c ∧ 0 ≤ x.d ∧ 0 < x.k ∧ x.a * x.b = x.k * x.k ∧ x.c * x.d ≤ x.k * x.k
  margin x := flux x.k x.k x.c x.d - flux x.a x.b x.c x.d
  reserve := 0
  terms := 1
  scale x := (x.k + x.k + x.c + x.d) * (x.a + x.b + x.c + x.d) * (x.a + x.b + 2 * x.k)
  price _ x := x.k * x.k - x.c * x.d
  slack _ x := (x.a - x.b) * (x.a - x.b)
  scale_pos x h := mul_pos (mul_pos (by grind) (by grind)) (by grind)
  price_nonneg x h _ _ := by grind
  slack_nonneg x _ _ _ := sq_nonneg _
  identity x h := by
    have p : x.k + x.k + x.c + x.d ≠ 0 := by grind
    have q : x.a + x.b + x.c + x.d ≠ 0 := by grind
    rw [sum_one]; simp only [flux]; grind

theorem volcanoCert_sharp : (volcanoCert (K := K)).Sharp :=
  ⟨⟨1, 1, 0, 0, 1⟩, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind, by
    show flux (1 : K) 1 0 0 - flux 1 1 0 0 = 0; grind⟩

/-- Time shares and phase rates. -/
structure MixState (K : Type) where
  (w j : Nat → K)
  cap : K

/-- Averaging steady rates cannot leave the cap: the shares are the prices. -/
def quasistaticCert (phases : Nat) : UniversalCert K (MixState K) where
  dom x := (∀ i, i < phases → 0 ≤ x.w i) ∧ sum phases x.w = 1 ∧ ∀ i, i < phases → x.j i ≤ x.cap
  margin x := x.cap - sum phases fun i => x.w i * x.j i
  reserve := 0
  terms := phases
  scale _ := 1
  price i x := x.w i
  slack i x := x.cap - x.j i
  scale_pos _ _ := by grind
  price_nonneg x h := h.1
  slack_nonneg x h i hi := by have := h.2.2 i hi; grind
  identity x h := by
    have : sum phases (fun i => x.w i * (x.cap - x.j i)) =
        x.cap * sum phases x.w + -1 * sum phases (fun i => x.w i * x.j i) := by
      rw [← sum_mul, ← sum_mul, ← sum_add]; exact sum_congr fun i _ => by grind
    rw [this, h.2.1]; grind

theorem quasistaticCert_sharp : (quasistaticCert (K := K) 1).Sharp :=
  ⟨⟨fun _ => 1, fun _ => 1, 1⟩, ⟨fun _ _ => by grind, by show (0 : K) + 1 = 1; grind,
    fun _ _ => Std.le_refl _⟩, by show (1 : K) - (0 + 1 * 1) = 0; grind⟩

/-- Fast switching averages the generator, not the flux. Its state leaves `a b = k²`, so the static
cap does not apply and is strictly beaten whenever the two phases differ. -/
theorem fast_switching_leaves_envelope {a b k : K} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hab : a * b = k * k) (hne : a ≠ b) :
    (∀ c d, ¬ volcanoCert.dom ⟨(a + b) / 2, (b + a) / 2, c, d, k⟩) ∧
      flux k k 0 0 < flux ((a + b) / 2) ((b + a) / 2) 0 0 := by
  have s := sq_nonneg (a - b)
  have s' : (a - b) * (a - b) ≠ 0 := fun h => by rcases mul_eq_zero h with h | h <;> grind
  have q : 4 * (k * k) < (a + b) * (a + b) := by grind
  refine ⟨fun c d h => ?_, ?_⟩
  · have := h.2.2.2.2.2.1
    simp only at this; grind
  · have r : 2 * k < a + b := by
      rcases Std.le_total (a := a + b) (b := 2 * k) with t | t
      · have := mul_nonneg (a := 2 * k - (a + b)) (b := 2 * k + (a + b)) (by grind) (by grind); grind
      · by_cases e : a + b = 2 * k
        · rw [e] at q; grind
        · grind
    have e1 : flux k k 0 0 = k / 2 := by
      have : k + k + 0 + 0 ≠ 0 := by grind
      simp only [flux]; grind
    have e2 : flux ((a + b) / 2) ((b + a) / 2) 0 0 = (a + b) / 4 := by
      have : (a + b) / 2 + (b + a) / 2 + 0 + 0 ≠ 0 := by grind
      simp only [flux]; grind
    rw [e1, e2]; grind

/-! ### Fusion divertor: a two-species blend stays in the hull of its parents -/

/-- Share, capacity of each species at the target threshold and at the X-point, claimed ratio. -/
structure BlendState (K : Type) where
  (w A B A' B' ρ : K)

def blendRatio (x : BlendState K) : K :=
  (x.w * x.A + (1 - x.w) * x.B) / (x.w * x.A' + (1 - x.w) * x.B')

/-- If neither parent exceeds `ρ`, no blend does. The shares are the prices. -/
def blendCert : UniversalCert K (BlendState K) where
  dom x := 0 ≤ x.w ∧ x.w ≤ 1 ∧ 0 < x.A' ∧ 0 < x.B' ∧ x.A ≤ x.ρ * x.A' ∧ x.B ≤ x.ρ * x.B'
  margin x := x.ρ - blendRatio x
  reserve := 0
  terms := 2
  scale x := x.w * x.A' + (1 - x.w) * x.B'
  price j x := pick3 x.w (1 - x.w) 0 j
  slack j x := pick3 (x.ρ * x.A' - x.A) (x.ρ * x.B' - x.B) 0 j
  scale_pos x h := by
    have a := mul_nonneg h.1 (show 0 ≤ x.A' by grind)
    have b := mul_nonneg (show 0 ≤ 1 - x.w by grind) (show 0 ≤ x.B' by grind)
    by_cases e : x.w = 0
    · rw [e]; grind
    · have := mul_pos (show 0 < x.w by grind) h.2.2.1; grind
  price_nonneg x h := forall_lt_two (by simp only [pick3]; grind) (by simp only [pick3]; grind)
  slack_nonneg x h := forall_lt_two (by simp only [pick3]; grind) (by simp only [pick3]; grind)
  identity x h := by
    have a := mul_nonneg h.1 (show 0 ≤ x.A' by grind)
    have b := mul_nonneg (show 0 ≤ 1 - x.w by grind) (show 0 ≤ x.B' by grind)
    have q : x.w * x.A' + (1 - x.w) * x.B' ≠ 0 := by
      by_cases e : x.w = 0
      · rw [e]; grind
      · have := mul_pos (show 0 < x.w by grind) h.2.2.1; grind
    rw [sum_two]; simp only [pick3, blendRatio]; grind

theorem blendCert_sharp : (blendCert (K := K)).Sharp :=
  ⟨⟨1 / 2, 1, 1, 1, 1, 1⟩, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind, by
    show (1 : K) - (1 / 2 * 1 + (1 - 1 / 2) * 1) / (1 / 2 * 1 + (1 - 1 / 2) * 1) = 0; grind⟩

/-- Seventh power of the front requirement, X-point value 1, for leg-to-main ratio 1/4 and total flux
expansion 2: `z` runs from the target (0) to the X-point (1). -/
def legRequirement7 (z : K) : K :=
  let b := 1 / 2 + 1 / 2 * z
  b * b * b * b * b * b * b * b * b * b * b * b * b * b /
    ((1 + 1 / 4 * ((1 - z) * (1 + b))) * (1 + 1 / 4 * ((1 - z) * (1 + b))) *
     (1 + 1 / 4 * ((1 - z) * (1 + b))) * (1 + 1 / 4 * ((1 - z) * (1 + b))))
/-- The same above the X-point at height `y`: `(1 - y)^6`. -/
def upperRequirement7 (y : K) : K := (1 - y) * (1 - y) * (1 - y) * (1 - y) * (1 - y) * (1 - y)

/-- The requirement rises along the leg and falls above the X-point. -/
theorem requirement_turns : legRequirement7 (0 : K) < legRequirement7 1 ∧
    legRequirement7 (1 : K) = upperRequirement7 0 ∧ upperRequirement7 (1 / 2 : K) < upperRequirement7 0 := by
  simp only [legRequirement7, upperRequirement7]; refine ⟨?_, ?_, ?_⟩ <;> grind
end Domains
