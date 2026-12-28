import ContextualityWignerMagic.Planar

/-!
# A dense rational family of strategies
-/

namespace ContextualityWignerMagic

/-! ## A dense rational family -/

/-- Normalised expectation of the planar strategy from the Pythagorean triple
`(a² - b², 2ab, a² + b²)`. -/
def tripleValue (a b : Int) : Rat :=
  2 * (((a * a - b * b + 2 * (a * b) : Int) : Rat) / ((a * a + b * b : Int) : Rat))

private theorem triple_unit (a b : Int) (h : 0 < a * a + b * b) :
    (((a * a - b * b : Int) : Rat) / ((a * a + b * b : Int) : Rat))
        * (((a * a - b * b : Int) : Rat) / ((a * a + b * b : Int) : Rat))
      + (((2 * (a * b) : Int) : Rat) / ((a * a + b * b : Int) : Rat))
        * (((2 * (a * b) : Int) : Rat) / ((a * a + b * b : Int) : Rat)) = 1 := by
  have hn : ((a * a + b * b : Int) : Rat) ≠ 0 := by
    intro e; have := Rat.intCast_eq_zero_iff.mp e; omega
  have hi := Rat.mul_inv_cancel _ hn
  have key : ((a * a - b * b : Int) : Rat) * ((a * a - b * b : Int) : Rat)
      + ((2 * (a * b) : Int) : Rat) * ((2 * (a * b) : Int) : Rat)
      = ((a * a + b * b : Int) : Rat) * ((a * a + b * b : Int) : Rat) := by
    rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_add]
    congr 1; grind
  simp only [Rat.div_def]
  generalize ((a * a + b * b : Int) : Rat) = N at hn hi key ⊢
  generalize ((a * a - b * b : Int) : Rat) = C at key ⊢
  generalize ((2 * (a * b) : Int) : Rat) = D at key ⊢
  have : C * N⁻¹ * (C * N⁻¹) + D * N⁻¹ * (D * N⁻¹) = (C * C + D * D) * (N⁻¹ * N⁻¹) := by grind
  rw [this, key]
  have : N * N * (N⁻¹ * N⁻¹) = (N * N⁻¹) * (N * N⁻¹) := by grind
  rw [this, hi]; grind

/-- `tripleValue` is the exact normalised expectation of a two-qubit strategy. -/
theorem tripleValue_realised (a b : Int) (h : 0 < a * a + b * b) :
    (qvec 4).ip phiPlus ((planarRep _ _ (triple_unit a b h)).S phiPlus)
      = tripleValue a b * (qvec 4).ip phiPlus phiPlus := by
  rw [planar_expectation]
  congr 1
  unfold tripleValue
  rw [Rat.intCast_add (a * a - b * b)]
  simp only [Rat.div_def]
  grind

/-- Consecutive Pell numbers: `(1,0), (2,1), (5,2), (12,5), …`. -/
def pell : Nat → Nat × Nat
  | 0 => (1, 0)
  | n + 1 => (2 * (pell n).1 + (pell n).2, (pell n).1)

/-- `(a² - 2ab - b²)² = 1` along the Pell sequence. -/
theorem pell_unit : ∀ n : Nat,
    (((pell n).1 : Int) * (pell n).1 - 2 * ((pell n).1 * (pell n).2) - (pell n).2 * (pell n).2)
      * (((pell n).1 : Int) * (pell n).1 - 2 * ((pell n).1 * (pell n).2)
          - (pell n).2 * (pell n).2) = 1
  | 0 => by decide
  | n + 1 => by
    have h := pell_unit n
    simp only [pell]
    generalize (pell n).1 = a at h ⊢
    generalize (pell n).2 = b at h ⊢
    rw [← h]
    simp only [Int.natCast_add, Int.natCast_mul]
    grind

theorem pell_grows : ∀ n : Nat, n + 1 ≤ (pell n).1
  | 0 => by decide
  | n + 1 => by have := pell_grows n; simp only [pell]; omega

/-- `value² = 8 - 4 / h²` with `h = a² + b²`, stated without division. -/
theorem pell_value_sq (n : Nat) :
    let a : Int := (pell n).1
    let b : Int := (pell n).2
    tripleValue a b * tripleValue a b * (((a * a + b * b : Int) : Rat) * ((a * a + b * b : Int) : Rat))
      = 8 * (((a * a + b * b : Int) : Rat) * ((a * a + b * b : Int) : Rat)) - 4 := by
  intro a b
  have hpos : 0 < a * a + b * b := by
    have h1 := pell_grows n
    have h2 : 0 < a := by show 0 < ((pell n).1 : Int); omega
    have h3 := Int.mul_pos h2 h2
    have h4 : 0 ≤ b * b := by
      show 0 ≤ ((pell n).2 : Int) * (pell n).2
      exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  have hn : ((a * a + b * b : Int) : Rat) ≠ 0 := by
    intro e; have := Rat.intCast_eq_zero_iff.mp e; omega
  have hi := Rat.mul_inv_cancel _ hn
  have key : 4 * (((a * a - b * b + 2 * (a * b) : Int) : Rat) * ((a * a - b * b + 2 * (a * b) : Int) : Rat))
      = 8 * (((a * a + b * b : Int) : Rat) * ((a * a + b * b : Int) : Rat)) - 4 := by
    have hu := pell_unit n
    have hz : 4 * ((a * a - b * b + 2 * (a * b)) * (a * a - b * b + 2 * (a * b)))
        = 8 * ((a * a + b * b) * (a * a + b * b)) - 4 := by
      show _ = _
      have hu' : (a * a - 2 * (a * b) - b * b) * (a * a - 2 * (a * b) - b * b) = 1 := hu
      grind
    have := congrArg (fun z : Int => (z : Rat)) hz
    simpa only [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_ofNat] using this
  unfold tripleValue
  rw [Rat.div_def]
  generalize ((a * a + b * b : Int) : Rat) = N at hn hi key ⊢
  generalize ((a * a - b * b + 2 * (a * b) : Int) : Rat) = C at key ⊢
  have : 2 * (C * N⁻¹) * (2 * (C * N⁻¹)) * (N * N) = 4 * (C * C) * ((N * N⁻¹) * (N * N⁻¹)) := by
    grind
  rw [this, hi, key]; grind

private theorem rat_gap (q : Rat) (h : q * q < 8) :
    1 ≤ (8 - q * q) * ((q.den : Rat) * (q.den : Rat)) := by
  have hq : q * (q.den : Rat) = (q.num : Rat) := rat_mul_den q
  have hd : (0 : Rat) < (q.den : Rat) := by
    have := q.den_pos
    have h1 : ((0 : Nat) : Rat) < (q.den : Rat) := Rat.natCast_lt_natCast.mpr this
    simpa using h1
  have e : (8 - q * q) * ((q.den : Rat) * (q.den : Rat))
      = ((8 * ((q.den : Int) * (q.den : Int)) - q.num * q.num : Int) : Rat) := by
    simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_ofNat]
    rw [← hq]; grind
  have hp : 0 < (8 - q * q) * ((q.den : Rat) * (q.den : Rat)) :=
    Rat.mul_pos (by grind) (Rat.mul_pos hd hd)
  rw [e] at hp ⊢
  have := Rat.intCast_pos.mp hp
  have h1 : (1 : Int) ≤ 8 * ((q.den : Int) * (q.den : Int)) - q.num * q.num := by omega
  have := Rat.intCast_le_intCast.mpr h1
  simpa using this

/-- Density: every rational `q` with `q² < 8` is exceeded by a rational two-qubit strategy. -/
theorem pell_family_dense (q : Rat) (h : q * q < 8) :
    ∃ n, q < tripleValue (pell n).1 (pell n).2 := by
  refine ⟨2 * q.den, ?_⟩
  have hv := pell_value_sq (2 * q.den)
  have hg := pell_grows (2 * q.den)
  have hgap := rat_gap q h
  simp only at hv
  generalize hA : ((pell (2 * q.den)).1 : Int) = a at hv ⊢
  generalize hB : ((pell (2 * q.den)).2 : Int) = b at hv ⊢
  have ha : 2 * (q.den : Int) + 1 ≤ a := by omega
  have hb : 0 ≤ b := by omega
  have hN : 2 * (q.den : Int) + 1 ≤ a * a + b * b := by
    have h1 : a * 1 ≤ a * a := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2 := Int.mul_nonneg hb hb
    omega
  have hvpos : 0 ≤ tripleValue a b := by
    by_cases hz : b ≤ a
    · unfold tripleValue
      have h1 : 0 ≤ a * a - b * b + 2 * (a * b) := by
        have h2 : b * b ≤ a * a := Int.mul_le_mul hz hz hb (by omega)
        have h3 := Int.mul_nonneg (show 0 ≤ a by omega) hb
        omega
      have h2 : (0 : Rat) ≤ ((a * a - b * b + 2 * (a * b) : Int) : Rat) := Rat.intCast_nonneg.mpr h1
      have h3 : (0 : Rat) < ((a * a + b * b : Int) : Rat) := Rat.intCast_pos.mpr (by omega)
      rw [Rat.div_def]
      have h4 := Rat.mul_nonneg h2 (Rat.le_of_lt (Rat.inv_pos.mpr h3))
      grind
    · exfalso
      have : (pell (2 * q.den)).2 ≤ (pell (2 * q.den)).1 := by
        have : ∀ n, (pell n).2 ≤ (pell n).1 := by
          intro n; cases n with
          | zero => decide
          | succ n => simp only [pell]; omega
        exact this _
      omega
  have hNr : (2 * (q.den : Rat) + 1) ≤ ((a * a + b * b : Int) : Rat) := by
    have := Rat.intCast_le_intCast.mpr hN
    simpa [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast] using this
  generalize ((a * a + b * b : Int) : Rat) = N at hv hNr
  generalize tripleValue a b = t at hv hvpos ⊢
  have hd : (0 : Rat) ≤ (q.den : Rat) := by
    have : ((0 : Nat) : Rat) ≤ (q.den : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    simpa using this
  generalize (q.den : Rat) = d at hNr hgap hd
  by_cases h1' : q < t
  · exact h1'
  · exfalso
    have h1 : t ≤ q := Rat.not_lt.mp h1'
    -- `t ≤ q` gives `t² ≤ q²`, hence `8 - q² ≤ 4/N² < 1/d²`.
    have s1 : t * t ≤ q * q := by
      have a1 := Rat.mul_le_mul_of_nonneg_left h1 hvpos
      have a2 := Rat.mul_le_mul_of_nonneg_right h1 (show 0 ≤ q by grind)
      grind
    have hNN : 0 ≤ N * N := rat_sq_nonneg N
    have s2 : (8 - q * q) * (N * N) ≤ 4 := by
      have := Rat.mul_le_mul_of_nonneg_right s1 hNN
      grind
    have s3 : 4 * (d * d) + 4 * d + 1 ≤ N * N := by
      have a1 := Rat.mul_le_mul_of_nonneg_left hNr (show 0 ≤ 2 * d + 1 by grind)
      have a2 := Rat.mul_le_mul_of_nonneg_right hNr (show 0 ≤ N by grind)
      grind
    have s4 := Rat.mul_le_mul_of_nonneg_left s3 (show 0 ≤ 8 - q * q by grind)
    have s5 := Rat.mul_nonneg (show 0 ≤ 8 - q * q by grind) hd
    grind

end ContextualityWignerMagic
