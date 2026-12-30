import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.Statement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open NumberField
open AbcNumberFields.UniformInequality (lh)
open AbcNumberFields.E.Homog (homogenizationDegree homogenisationEta scH kap homogenisingTowerWeight iQ)

private theorem homogenisationWeight_pos {n k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < homogenizationDegree n k := by
  unfold homogenizationDegree
  have : 0 < 4 * (n + 1) * k ^ 2 := by positivity
  exact_mod_cast this

private theorem homogenisingWeight_mul_scale {n k : ℕ} (hk : 1 ≤ k) (J : ℝ) :
    homogenisingTowerWeight n k * (scH k * J) = (1 / (homogenizationDegree n k : ℝ) + homogenisationEta k) * J := by
  have hs : (scH k : ℝ) ≠ 0 := by
    unfold scH
    have : 0 < 4 * k := by omega
    exact_mod_cast this.ne'
  unfold homogenisingTowerWeight
  field_simp

private theorem div_le_ceilExponent_mul_log {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (J : ℝ) :
    J / (homogenizationDegree n k : ℝ) ≤ iQ n k q J * Real.log q := by
  have hr := homogenisationWeight_pos (n := n) hk
  have h := Nat.le_ceil (J / ((homogenizationDegree n k : ℝ) * Real.log q))
  unfold iQ
  rw [div_le_iff₀ hr]
  rw [div_le_iff₀ (mul_pos hr hL)] at h
  nlinarith

private theorem ceilExponent_mul_log_le {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) {J : ℝ} (hJ : 0 < J)
    (hq : Real.log q ≤ homogenisationEta k * J) : iQ n k q J * Real.log q ≤ (1 / (homogenizationDegree n k : ℝ) + homogenisationEta k) * J := by
  have hr := homogenisationWeight_pos (n := n) hk
  have h := Nat.ceil_lt_add_one (div_nonneg hJ.le (mul_pos hr hL).le)
  unfold iQ
  have e : J / ((homogenizationDegree n k : ℝ) * Real.log q) * Real.log q = 1 / (homogenizationDegree n k : ℝ) * J := by
    field_simp
  nlinarith

private theorem logHouse_one₄ {F : Type} [Field F] [NumberField F] : lh (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  simp [lh, h]

theorem valOld : OriginalTowerValuesSmall := by
  intro F _ _ ι n s k hn hnk Q' J z u τ q c hJ hqp hq hz
  have hk : 1 ≤ k := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hqp.one_lt)
  have hr := homogenisationWeight_pos (n := n) hk
  have hup := ceilExponent_mul_log_le (n := n) hk hL hJ hq
  have hlow := div_le_ceilExponent_mul_log (n := n) hk hL J
  have hsc : (0 : ℝ) ≤ scH k * J := by positivity
  have hT := homogenisingWeight_mul_scale (n := n) hk J
  refine ⟨fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · show (iQ n k q J * kap n k τ l : ℕ) * Real.log q ≤ (kap n k τ l * homogenisingTowerWeight n k) * (scH k * J)
    push_cast
    rw [mul_assoc (kap n k τ l : ℝ) (homogenisingTowerWeight n k), hT]
    have : (0 : ℝ) ≤ kap n k τ l := Nat.cast_nonneg _
    nlinarith
  · show (Q' : ℝ) * (lh (z l) - ((iQ n k q J * kap n k τ l : ℕ) : ℝ) * Real.log q) ≤ scH k * J
    have hkap : (homogenizationDegree n k : ℝ) * τ l ≤ kap n k τ l := Nat.le_ceil _
    have h1 : τ l * J ≤ kap n k τ l * (J / (homogenizationDegree n k : ℝ)) := by
      rw [mul_div_assoc']
      rw [le_div_iff₀ hr]
      nlinarith
    have h2 : (kap n k τ l : ℝ) * (J / (homogenizationDegree n k : ℝ)) ≤ kap n k τ l * (iQ n k q J * Real.log q) :=
      mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg _)
    have hneg : lh (z l) - ((iQ n k q J * kap n k τ l : ℕ) : ℝ) * Real.log q ≤ 0 := by
      push_cast
      nlinarith [(hz l).1]
    have : (Q' : ℝ) * (lh (z l) - ((iQ n k q J * kap n k τ l : ℕ) : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
    linarith
  · show (iQ n k q J : ℝ) * Real.log q ≤ homogenisingTowerWeight n k * (scH k * J)
    rw [hT]
    exact hup
  · show (Q' : ℝ) * (lh (1 : 𝓞 F) - (iQ n k q J : ℝ) * Real.log q) ≤ scH k * J
    rw [logHouse_one₄]
    have : 0 ≤ (iQ n k q J : ℝ) * Real.log q := by positivity
    have : (Q' : ℝ) * (0 - (iQ n k q J : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith

end AbcNumberFields.DegreeFree.Homog
