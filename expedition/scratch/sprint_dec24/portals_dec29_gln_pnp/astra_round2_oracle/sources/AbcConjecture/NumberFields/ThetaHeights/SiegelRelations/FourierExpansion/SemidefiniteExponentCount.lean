module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.SiegelBound

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Finset

variable {g : ℕ}

private def exponentForm (T : SiegelIndex g → ℤ) (x : Fin g → ℝ) : ℝ :=
  ∑ p : SiegelIndex g, (T p : ℝ) * x p.1.1 * x p.1.2

private def diagIndex (j : Fin g) : SiegelIndex g := ⟨(j, j), le_rfl⟩

private lemma diag_nonneg {T : SiegelIndex g → ℤ} (hT : IsPosSemidefExponent T) (j : Fin g) :
    0 ≤ T (diagIndex j) := by
  have h : 0 ≤ exponentForm T (Pi.single j 1) := hT _
  unfold exponentForm at h
  rw [Finset.sum_eq_single (diagIndex j)] at h
  · simpa [diagIndex] using h
  · intro p _ hp
    by_cases h1 : p.1.1 = j
    · by_cases h2 : p.1.2 = j
      · exact absurd (Subtype.ext (Prod.ext h1 h2)) hp
      · simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

private lemma exponentForm_pair (T : SiegelIndex g → ℤ) (p : SiegelIndex g) (hp : p.1.1 < p.1.2)
    (s : ℝ) : exponentForm T (Pi.single p.1.1 1 + Pi.single p.1.2 s) =
      T (diagIndex p.1.1) + T (diagIndex p.1.2) * s ^ 2 + T p * s := by
  classical
  have hne : p.1.1 ≠ p.1.2 := hp.ne
  have h12 : diagIndex p.1.1 ≠ diagIndex p.1.2 := by
    intro h; exact hne (congrArg (fun q : SiegelIndex g => q.1.1) h)
  have h1p : diagIndex p.1.1 ≠ p := by
    intro h; exact hne (congrArg (fun q : SiegelIndex g => q.1.2) h)
  have h2p : diagIndex p.1.2 ≠ p := by
    intro h; exact hne (congrArg (fun q : SiegelIndex g => q.1.1) h).symm
  unfold exponentForm
  rw [← Finset.sum_subset (Finset.subset_univ {diagIndex p.1.1, diagIndex p.1.2, p})]
  · rw [Finset.sum_insert (by simp [h12, h1p]), Finset.sum_insert (by simp [h2p]),
      Finset.sum_singleton]
    simp [diagIndex, hne, hne.symm]
    ring
  · intro q _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨hq1, hq2, hq3⟩ := hq
    have key : (Pi.single p.1.1 1 + Pi.single p.1.2 s : Fin g → ℝ) q.1.1 = 0 ∨
        (Pi.single p.1.1 1 + Pi.single p.1.2 s : Fin g → ℝ) q.1.2 = 0 := by
      by_cases a1 : q.1.1 = p.1.1
      · by_cases b1 : q.1.2 = p.1.1
        · exact absurd (Subtype.ext (Prod.ext a1 b1 : q.1 = (diagIndex p.1.1).1)) hq1
        · by_cases b2 : q.1.2 = p.1.2
          · exact absurd (Subtype.ext (Prod.ext a1 b2 : q.1 = p.1)) hq3
          · right; simp [b1, b2]
      · by_cases a2 : q.1.1 = p.1.2
        · by_cases b2 : q.1.2 = p.1.2
          · exact absurd (Subtype.ext (Prod.ext a2 b2 : q.1 = (diagIndex p.1.2).1)) hq2
          · by_cases b1 : q.1.2 = p.1.1
            · exfalso
              have := q.2
              rw [a2, b1] at this
              exact absurd this (not_le.mpr hp)
            · right; simp [b1, b2]
        · left; simp [a1, a2]
    rcases key with h | h <;> simp [h]

private lemma abs_le_diag {T : SiegelIndex g → ℤ}
    (hT : IsPosSemidefExponent T) (p : SiegelIndex g) (hp : p.1.1 < p.1.2) :
    |T p| ≤ T (diagIndex p.1.1) + T (diagIndex p.1.2) := by
  have h1 : 0 ≤ exponentForm T (Pi.single p.1.1 1 + Pi.single p.1.2 1) := hT _
  have h2 : 0 ≤ exponentForm T (Pi.single p.1.1 1 + Pi.single p.1.2 (-1)) := hT _
  rw [exponentForm_pair T p hp] at h1 h2
  have h1' : (0 : ℝ) ≤ T (diagIndex p.1.1) + T (diagIndex p.1.2) + T p := by nlinarith
  have h2' : (0 : ℝ) ≤ T (diagIndex p.1.1) + T (diagIndex p.1.2) - T p := by nlinarith
  have i1 : 0 ≤ T (diagIndex p.1.1) + T (diagIndex p.1.2) + T p := by exact_mod_cast h1'
  have i2 : 0 ≤ T (diagIndex p.1.1) + T (diagIndex p.1.2) - T p := by exact_mod_cast h2'
  rw [abs_le]
  constructor <;> linarith

private lemma abs_le_trace {T : SiegelIndex g → ℤ} (hT : IsPosSemidefExponent T) (p : SiegelIndex g) :
    |T p| ≤ siegelExponentTrace T := by
  classical
  have hnn := diag_nonneg hT
  have htr : siegelExponentTrace T = ∑ j, T (diagIndex j) := rfl
  rw [htr]
  rcases lt_or_eq_of_le p.2 with hp | hp
  · have hne : p.1.1 ≠ p.1.2 := hp.ne
    calc |T p| ≤ T (diagIndex p.1.1) + T (diagIndex p.1.2) := abs_le_diag hT p hp
      _ = ∑ j ∈ {p.1.1, p.1.2}, T (diagIndex j) := by rw [Finset.sum_pair hne]
      _ ≤ ∑ j, T (diagIndex j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hnn j)
  · have hpd : p = diagIndex p.1.1 := Subtype.ext (Prod.ext rfl hp.symm)
    rw [hpd, abs_of_nonneg (hnn _)]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ _)

private lemma mem_box {T : SiegelIndex g → ℤ} (hT : IsPosSemidefExponent T) {X : ℤ}
    (hX : siegelExponentTrace T ≤ X) :
    T ∈ Fintype.piFinset fun _ : SiegelIndex g => Finset.Icc (-X) X := by
  rw [Fintype.mem_piFinset]
  intro p
  rw [Finset.mem_Icc]
  exact abs_le.mp ((abs_le_trace hT p).trans hX)

private lemma card_siegelIndex (g : ℕ) : Fintype.card (SiegelIndex g) = g * (g + 1) / 2 := by
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (n - i) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : ∑ i ∈ Finset.range n, (n + 1 - i) = ∑ i ∈ Finset.range n, ((n - i) + 1) :=
        Finset.sum_congr rfl fun i hi => by have := Finset.mem_range.mp hi; omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        show n + 1 - n = 1 by omega]
      nlinarith [ih]
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [← Finset.card_filter]
  simp only [Finset.filter_le_eq_Ici, Fin.card_Ici]
  rw [Fin.sum_univ_eq_sum_range (fun i => g - i)]
  have := hsum g
  omega

public theorem posSemidefExponentCount : PosSemidefExponentCountBound := by
  intro g
  refine ⟨2, fun X hX => ⟨Fintype.piFinset fun _ : SiegelIndex g => Finset.Icc (-⌊X⌋) ⌊X⌋,
    fun T hT hTX => mem_box hT (Int.le_floor.mpr hTX), ?_⟩⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, card_siegelIndex, Int.card_Icc]
  have h0 : (0 : ℤ) ≤ ⌊X⌋ := Int.floor_nonneg.mpr hX
  have h1 : ((⌊X⌋ + 1 - -⌊X⌋).toNat : ℝ) ≤ 2 * X + 1 := by
    rw [show ⌊X⌋ + 1 - -⌊X⌋ = 2 * ⌊X⌋ + 1 by ring]
    have : ((2 * ⌊X⌋ + 1).toNat : ℤ) = 2 * ⌊X⌋ + 1 := Int.toNat_of_nonneg (by omega)
    have h2 : ((2 * ⌊X⌋ + 1).toNat : ℝ) = ((2 * ⌊X⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast this
    rw [h2]
    push_cast
    linarith [Int.floor_le X]
  push_cast
  exact pow_le_pow_left₀ (by positivity) h1 _

end AbcNumberFields.ThetaHeights
