import DiscreteHodgeExpanders.Equilibrium

/-!
# The Wheatstone bridge and a congestion counterexample

The first part computes the effective conductance of an unbalanced bridge for
every bridge conductance `c ≥ 0`. The second part shows on the same graph shape
that congestion games with constant latency terms are not monotone.
-/

namespace DiscreteHodgeExpanders

theorem fsum4 (f : Fin 4 → Rat) : fsum f = f 0 + f 1 + f 2 + f 3 := by
  show f 0 + (f 1 + (f 2 + (f 3 + 0))) = _
  grind

theorem forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

/-- Bridge network with terminals `0`, `3`, inner nodes `1`, `2`, arm conductances
`1, 2, 2, 1` and bridge conductance `c` between the inner nodes. -/
def bridgeW (c : Rat) : Mat 4 4
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 1
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 2
  | 1, 2 | 2, 1 => c
  | _, _ => 0

/-- Balanced bridge: every arm has conductance one. -/
def balancedW (c : Rat) : Mat 4 4
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 1
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 1
  | 1, 2 | 2, 1 => c
  | _, _ => 0

/-- The two terminals. -/
def terminals : Fin 4 → Bool
  | 0 | 3 => true
  | _ => false

/-- Potential with values `1`, `p`, `q`, `0`. -/
def pot (p q : Rat) : Vec 4
  | 0 => 1
  | 1 => p
  | 2 => q
  | 3 => 0

theorem symm_bridgeW (c : Rat) : Symm (bridgeW c) :=
  forall_fin4 (forall_fin4 rfl rfl rfl rfl) (forall_fin4 rfl rfl rfl rfl)
    (forall_fin4 rfl rfl rfl rfl) (forall_fin4 rfl rfl rfl rfl)

theorem symm_balancedW (c : Rat) : Symm (balancedW c) :=
  forall_fin4 (forall_fin4 rfl rfl rfl rfl) (forall_fin4 rfl rfl rfl rfl)
    (forall_fin4 rfl rfl rfl rfl) (forall_fin4 rfl rfl rfl rfl)

theorem bridgeW_nonneg {c : Rat} (hc : 0 ≤ c) : ∀ u v, 0 ≤ bridgeW c u v := by
  have z : (0 : Rat) ≤ 0 := by decide +kernel
  have o : (0 : Rat) ≤ 1 := by decide +kernel
  have t : (0 : Rat) ≤ 2 := by decide +kernel
  exact forall_fin4 (forall_fin4 z o t z) (forall_fin4 o z hc t) (forall_fin4 t hc z o)
    (forall_fin4 z t o z)

/-- Kirchhoff balance of the bridge in coordinates. -/
theorem bridge_balance (c p q : Rat) :
    Equilibrium (bridgeW c) terminals (pot p q) ↔
      1 * (p - 1) + c * (p - q) + 2 * (p - 0) = 0 ∧ 2 * (q - 1) + c * (q - p) + 1 * (q - 0) = 0 := by
  have e1 : mv (lapM (bridgeW c)) (pot p q) 1
      = 1 * (p - 1) + 0 * (p - p) + c * (p - q) + 2 * (p - 0) := by rw [lap_apply, fsum4]; rfl
  have e2 : mv (lapM (bridgeW c)) (pot p q) 2
      = 2 * (q - 1) + c * (q - p) + 0 * (q - q) + 1 * (q - 0) := by rw [lap_apply, fsum4]; rfl
  constructor
  · intro h
    have h1 := h 1 rfl
    have h2 := h 2 rfl
    rw [e1] at h1; rw [e2] at h2
    exact ⟨by grind, by grind⟩
  · rintro ⟨h1, h2⟩
    refine forall_fin4 (fun h => by cases h) (fun _ => ?_) (fun _ => ?_) (fun h => by cases h)
    · rw [e1]; grind
    · rw [e2]; grind

theorem bridge_energy (c p q : Rat) :
    energy (bridgeW c) (pot p q)
      = (1 - p) * (1 - p) + 2 * (p * p) + 2 * ((1 - q) * (1 - q)) + q * q
        + c * ((p - q) * (p - q)) := by
  have h := energy_eq (symm_bridgeW c) (pot p q)
  rw [fsum4, fsum4, fsum4, fsum4, fsum4] at h
  have e : 2 * energy (bridgeW c) (pot p q) =
      (0 * ((1 - 1) * (1 - 1)) + 1 * ((1 - p) * (1 - p)) + 2 * ((1 - q) * (1 - q)) + 0 * ((1 - 0) * (1 - 0)))
      + (1 * ((p - 1) * (p - 1)) + 0 * ((p - p) * (p - p)) + c * ((p - q) * (p - q)) + 2 * ((p - 0) * (p - 0)))
      + (2 * ((q - 1) * (q - 1)) + c * ((q - p) * (q - p)) + 0 * ((q - q) * (q - q)) + 1 * ((q - 0) * (q - 0)))
      + (0 * ((0 - 1) * (0 - 1)) + 2 * ((0 - p) * (0 - p)) + 1 * ((0 - q) * (0 - q)) + 0 * ((0 - 0) * (0 - 0))) := h
  grind

/-- Closed form of the bridge equilibrium for every bridge conductance `c ≥ 0`. -/
theorem bridge_equilibrium {c : Rat} (hc : 0 ≤ c) :
    Equilibrium (bridgeW c) terminals (pot ((1 + c) / (3 + 2 * c)) ((2 + c) / (3 + 2 * c))) := by
  rw [bridge_balance]
  have h1 : (1 + c) / (3 + 2 * c) * (3 + 2 * c) = 1 + c := Rat.div_mul_cancel (by grind)
  have h2 : (2 + c) / (3 + 2 * c) * (3 + 2 * c) = 2 + c := Rat.div_mul_cancel (by grind)
  generalize (1 + c) / (3 + 2 * c) = p at *
  generalize (2 + c) / (3 + 2 * c) = q at *
  have hd : (3 + 2 * c) ≠ 0 := by grind
  constructor
  · exact mul_cancel hd (by grind)
  · exact mul_cancel hd (by grind)

/-- Effective conductance `(4 + 3c) / (3 + 2c)`, valid for every equilibrium with unit
terminal voltage. -/
theorem bridge_conductance {c : Rat} (hc : 0 ≤ c) {h : Vec 4}
    (he : Equilibrium (bridgeW c) terminals h) (h0 : h 0 = 1) (h3 : h 3 = 0) :
    energy (bridgeW c) h = (4 + 3 * c) / (3 + 2 * c) := by
  have hr : ∀ v, ∃ b, terminals b = true ∧ Reach (bridgeW c) b v :=
    forall_fin4 ⟨0, rfl, .refl⟩
      ⟨0, rfl, .step .refl (show (1 : Rat) ≠ 0 by decide +kernel)⟩
      ⟨0, rfl, .step .refl (show (2 : Rat) ≠ 0 by decide +kernel)⟩ ⟨3, rfl, .refl⟩
  have e := equilibrium_unique_of_reach (symm_bridgeW c) (bridgeW_nonneg hc) hr he
    (bridge_equilibrium hc)
    (forall_fin4 (fun _ => h0) (fun h => by cases h) (fun h => by cases h) (fun _ => h3))
  rw [e, bridge_energy]
  have hd : (3 + 2 * c) ≠ 0 := by grind
  have h1 : (1 + c) / (3 + 2 * c) * (3 + 2 * c) = 1 + c := Rat.div_mul_cancel hd
  have h2 : (2 + c) / (3 + 2 * c) * (3 + 2 * c) = 2 + c := Rat.div_mul_cancel hd
  have h3 : (4 + 3 * c) / (3 + 2 * c) * (3 + 2 * c) = 4 + 3 * c := Rat.div_mul_cancel hd
  generalize (1 + c) / (3 + 2 * c) = p at *
  generalize (2 + c) / (3 + 2 * c) = q at *
  generalize (4 + 3 * c) / (3 + 2 * c) = r at *
  apply mul_cancel hd
  apply mul_cancel hd
  have hq : q = 1 - p := by apply mul_cancel hd; grind
  subst hq
  grind

/-- Strict monotonicity of the unbalanced bridge in the bridge conductance. -/
theorem bridge_strict {c c' : Rat} (hc : 0 ≤ c) (h : c < c') :
    (4 + 3 * c) / (3 + 2 * c) < (4 + 3 * c') / (3 + 2 * c') := by
  have h1 : (4 + 3 * c) / (3 + 2 * c) * (3 + 2 * c) = 4 + 3 * c := Rat.div_mul_cancel (by grind)
  have h2 : (4 + 3 * c') / (3 + 2 * c') * (3 + 2 * c') = 4 + 3 * c' :=
    Rat.div_mul_cancel (by grind)
  generalize (4 + 3 * c) / (3 + 2 * c) = r at *
  generalize (4 + 3 * c') / (3 + 2 * c') = s at *
  have p1 : 0 < (3 + 2 * c) * (3 + 2 * c') := Rat.mul_pos (by grind) (by grind)
  have p2 : (3 + 2 * c) * (3 + 2 * c') * (s - r) = c' - c := by grind
  have p3 := nonneg_of_mul p1 (b := s - r) (by grind)
  by_cases e : s - r = 0
  · rw [e] at p2; grind
  · grind

/-- The conductance never reaches the short-circuit value `3/2`. -/
theorem bridge_ceiling {c : Rat} (hc : 0 ≤ c) : (4 + 3 * c) / (3 + 2 * c) < 3 / 2 := by
  have h1 : (4 + 3 * c) / (3 + 2 * c) * (3 + 2 * c) = 4 + 3 * c := Rat.div_mul_cancel (by grind)
  generalize (4 + 3 * c) / (3 + 2 * c) = r at *
  have h2 : (3 + 2 * c) * (3 / 2 - r) = 1 / 2 := by grind
  have h3 := nonneg_of_mul (a := 3 + 2 * c) (b := 3 / 2 - r) (by grind) (by rw [h2]; decide +kernel)
  by_cases e : (3 : Rat) / 2 - r = 0
  · rw [e] at h2; grind
  · grind

/-- In the balanced bridge the inner nodes share one potential, so the bridge
carries no current and the conductance is `1` for every `c`. -/
theorem balanced_bridge (c : Rat) :
    Equilibrium (balancedW c) terminals (pot (1 / 2) (1 / 2)) ∧
      energy (balancedW c) (pot (1 / 2) (1 / 2)) = 1 := by
  constructor
  · refine forall_fin4 (fun h => by cases h) (fun _ => ?_) (fun _ => ?_) (fun h => by cases h)
    · rw [lap_apply, fsum4]
      show 1 * ((1 : Rat) / 2 - 1) + 0 * ((1 : Rat) / 2 - 1 / 2) + c * ((1 : Rat) / 2 - 1 / 2)
        + 1 * ((1 : Rat) / 2 - 0) = 0
      grind
    · rw [lap_apply, fsum4]
      show 1 * ((1 : Rat) / 2 - 1) + c * ((1 : Rat) / 2 - 1 / 2) + 0 * ((1 : Rat) / 2 - 1 / 2)
        + 1 * ((1 : Rat) / 2 - 0) = 0
      grind
  · have h := energy_eq (symm_balancedW c) (pot (1 / 2) (1 / 2))
    rw [fsum4, fsum4, fsum4, fsum4, fsum4] at h
    generalize energy (balancedW c) (pot (1 / 2) (1 / 2)) = E at h
    have e : 2 * E =
      (0 * ((1 - 1) * (1 - 1)) + 1 * ((1 - 1/2) * (1 - 1/2)) + 1 * ((1 - 1/2) * (1 - 1/2))
        + 0 * ((1 - 0) * (1 - 0)))
      + (1 * ((1/2 - 1) * (1/2 - 1)) + 0 * ((1/2 - 1/2) * (1/2 - 1/2))
        + c * ((1/2 - 1/2) * (1/2 - 1/2)) + 1 * ((1/2 - 0) * (1/2 - 0)))
      + (1 * ((1/2 - 1) * (1/2 - 1)) + c * ((1/2 - 1/2) * (1/2 - 1/2))
        + 0 * ((1/2 - 1/2) * (1/2 - 1/2)) + 1 * ((1/2 - 0) * (1/2 - 0)))
      + (0 * ((0 - 1) * (0 - 1)) + 1 * ((0 - 1/2) * (0 - 1/2)) + 1 * ((0 - 1/2) * (0 - 1/2))
        + 0 * ((0 - 0) * (0 - 0))) := h
    grind

/-! ## Selfish routing with constant latency terms

Routes: `x` uses `s-a-t`, `y` uses `s-b-t`, `z` uses `s-a-b-t`. Latencies are
`10 f` on `sa` and `bt`, `f + k` on `at` and `sb`, `f + j` on the shortcut `ab`.
-/

/-- Latency of route `s-a-t`. -/
def costX (k x _y z : Rat) : Rat := 10 * (x + z) + (x + k)
/-- Latency of route `s-b-t`. -/
def costY (k _x y z : Rat) : Rat := (y + k) + 10 * (y + z)
/-- Latency of route `s-a-b-t`. -/
def costZ (j x y z : Rat) : Rat := 10 * (x + z) + (z + j) + 10 * (y + z)

/-- Wardrop equilibrium without the shortcut: every used route is fastest. -/
def Wardrop2 (k D x y : Rat) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x + y = D ∧ (0 < x → costX k x y 0 ≤ costY k x y 0) ∧
    (0 < y → costY k x y 0 ≤ costX k x y 0)

/-- Wardrop equilibrium with the shortcut. -/
def Wardrop3 (k j D x y z : Rat) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = D ∧
    (0 < x → costX k x y z ≤ costY k x y z ∧ costX k x y z ≤ costZ j x y z) ∧
    (0 < y → costY k x y z ≤ costX k x y z ∧ costY k x y z ≤ costZ j x y z) ∧
    (0 < z → costZ j x y z ≤ costX k x y z ∧ costZ j x y z ≤ costY k x y z)

theorem wardrop2_iff (x y : Rat) : Wardrop2 50 6 x y ↔ x = 3 ∧ y = 3 := by
  unfold Wardrop2 costX costY; constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> simp only [hx, hy, true_implies] at h4 h5 <;>
      constructor <;> grind
  · rintro ⟨rfl, rfl⟩; decide +kernel

theorem wardrop3_iff (x y z : Rat) : Wardrop3 50 10 6 x y z ↔ x = 2 ∧ y = 2 ∧ z = 2 := by
  unfold Wardrop3 costX costY costZ; constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> by_cases hz : 0 < z <;>
      simp only [hx, hy, hz, true_implies] at h5 h6 h7 <;>
      refine ⟨?_, ?_, ?_⟩ <;> grind
  · rintro ⟨rfl, rfl, rfl⟩; decide +kernel

/-- Adding the shortcut raises the latency of every traveller from `83` to `92`. -/
theorem braess_paradox :
    (∀ x y, Wardrop2 50 6 x y → costX 50 x y 0 = 83 ∧ costY 50 x y 0 = 83) ∧
    ∀ x y z, Wardrop3 50 10 6 x y z →
      costX 50 x y z = 92 ∧ costY 50 x y z = 92 ∧ costZ 10 x y z = 92 := by
  constructor
  · intro x y h; obtain ⟨rfl, rfl⟩ := (wardrop2_iff x y).mp h; decide +kernel
  · intro x y z h; obtain ⟨rfl, rfl, rfl⟩ := (wardrop3_iff x y z).mp h; decide +kernel

/-- With the constant terms removed the shortcut stays unused and the latency is
unchanged. -/
theorem no_paradox_homogeneous :
    (∀ x y, Wardrop2 0 6 x y → costX 0 x y 0 = 33 ∧ costY 0 x y 0 = 33) ∧
    ∀ x y z, Wardrop3 0 0 6 x y z → z = 0 ∧ costX 0 x y z = 33 ∧ costY 0 x y z = 33 := by
  unfold Wardrop2 Wardrop3 costX costY costZ
  constructor
  · rintro x y ⟨h1, h2, h3, h4, h5⟩
    by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> simp only [hx, hy, true_implies] at h4 h5 <;>
      constructor <;> grind
  · rintro x y z ⟨h1, h2, h3, h4, h5, h6, h7⟩
    by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> by_cases hz : 0 < z <;>
      simp only [hx, hy, hz, true_implies] at h5 h6 h7 <;>
      refine ⟨?_, ?_, ?_⟩ <;> grind

end DiscreteHodgeExpanders
