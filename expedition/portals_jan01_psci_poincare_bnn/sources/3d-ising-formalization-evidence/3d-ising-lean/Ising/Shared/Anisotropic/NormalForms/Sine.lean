import Ising.Shared.Anisotropic.NormalForms.Tree
import Ising.Shared.Anisotropic.NormalForms.Residue

/-!
# The sine form of the tree amplitudes and the positive residue

Consequences of the tree-amplitude product formula (`CombAnisoAuxTree.lean`) at the principal
root `ζ_r = e^{2πi/r}`:

* `combA_sine_factor` (eq. `aniso:sine`): if `t₁ + t₂ + t₃ = r + 1` and `1 ≤ t_a ≤ r - 1`, then
  `-2(1 - ζ_r) / ∏_a (1 - ζ_r^{t_a}) = -sin(π/r) / (2 ∏_a sin(π t_a / r)) < 0`;
* `combA_treeAmp_sign`: the amplitude of an all-odd tree on `2r` sites with degrees `1` or `3` is
  real at `ζ_r`, with the uniform sign `(-1)^{r-1}` (it has `r - 1` trivalent sites);
* `combA_positive_residue` (eq. `aniso:positive-residue`):
  `lim_{q → ζ_r} (1 - q^r) T_{2r-1}(q) ≥ lim_{q → ζ_r} (1 - q^r) R_{r,r-1}(q) ≥ 4^{r-1} / r⁴`.
-/

open Finset

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-! ### The sine form -/

/-- `1 - E^{2t} = E^t (-2 i sin(α t))` for `E = e^{iα}`. -/
theorem combA_one_sub_exp_pow (α : ℝ) (t : ℕ) :
    1 - Complex.exp (α * Complex.I) ^ (2 * t) =
      Complex.exp (α * Complex.I) ^ t * (-2 * Complex.I * ((Real.sin (α * t) : ℝ) : ℂ)) := by
  rw [Complex.ofReal_sin]
  have h2 := Complex.two_sin ((α * t : ℝ) : ℂ)
  have hE : Complex.exp (((α * t : ℝ) : ℂ) * Complex.I) = Complex.exp (α * Complex.I) ^ t := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hE' : Complex.exp (-((α * t : ℝ) : ℂ) * Complex.I) =
      (Complex.exp (α * Complex.I) ^ t)⁻¹ := by
    rw [← hE, ← Complex.exp_neg]
    congr 1
    ring
  rw [hE, hE'] at h2
  have hne : Complex.exp (α * Complex.I) ^ t ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hs : -2 * Complex.I * Complex.sin ((α * t : ℝ) : ℂ) =
      (Complex.exp (α * Complex.I) ^ t)⁻¹ - Complex.exp (α * Complex.I) ^ t := by
    linear_combination (-Complex.I) * h2 -
      ((Complex.exp (α * Complex.I) ^ t)⁻¹ - Complex.exp (α * Complex.I) ^ t) * Complex.I_mul_I
  rw [hs, mul_sub, mul_inv_cancel₀ hne, pow_mul]
  ring

/-- The principal root `ζ_r = e^{2πi/r}` is the square of `e^{iπ/r}`. -/
theorem combA_zeta_eq_sq (r : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I / r) =
      Complex.exp (((Real.pi / r : ℝ) : ℂ) * Complex.I) ^ 2 := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- **The sine form of a local factor (eq. `aniso:sine`).** Let `r ≥ 2`, `T` a set of three
indices and `t_a` integers with `1 ≤ t_a ≤ r - 1` and `Σ_a t_a = r + 1`. At `ζ_r = e^{2πi/r}`,
`-2 (1 - ζ_r) / ∏_a (1 - ζ_r^{t_a}) = -sin(π/r) / (2 ∏_a sin(π t_a / r))`, a negative real
number. -/
theorem combA_sine_factor {r : ℕ} (hr : 2 ≤ r) {ι : Type*} (T : Finset ι) (t : ι → ℕ)
    (hT : T.card = 3) (hsum : ∑ b ∈ T, t b = r + 1) (ht : ∀ b ∈ T, 1 ≤ t b ∧ t b ≤ r - 1) :
    -2 * (1 - Complex.exp (2 * Real.pi * Complex.I / r)) /
        ∏ b ∈ T, (1 - Complex.exp (2 * Real.pi * Complex.I / r) ^ t b) =
      ((-Real.sin (Real.pi / r) / (2 * ∏ b ∈ T, Real.sin (Real.pi / r * t b)) : ℝ) : ℂ) ∧
      -Real.sin (Real.pi / r) / (2 * ∏ b ∈ T, Real.sin (Real.pi / r * t b)) < 0 := by
  set α : ℝ := Real.pi / r
  set E := Complex.exp (α * Complex.I)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hα : 0 < α := div_pos Real.pi_pos hr0
  have hsinpos : ∀ s : ℕ, 1 ≤ s → s ≤ r - 1 → 0 < Real.sin (α * s) := by
    intro s hs1 hs2
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos hα (by exact_mod_cast (by omega : 0 < s))
    · have : (s : ℝ) < r := by exact_mod_cast (by omega : s < r)
      calc α * s < α * r := mul_lt_mul_of_pos_left this hα
        _ = Real.pi := by simp only [α]; field_simp
  have hs0 : 0 < Real.sin α := by
    have := hsinpos 1 le_rfl (by omega)
    simpa using this
  have hP : 0 < ∏ b ∈ T, Real.sin (α * t b) :=
    Finset.prod_pos fun b hb ↦ hsinpos (t b) (ht b hb).1 (ht b hb).2
  have hζ : Complex.exp (2 * Real.pi * Complex.I / r) = E ^ 2 := combA_zeta_eq_sq r
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hEr : E ^ r = -1 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_pi_mul_I]
    congr 1
    simp only [α]
    push_cast
    field_simp
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hnum : 1 - Complex.exp (2 * Real.pi * Complex.I / r) =
      E * (-2 * Complex.I * ((Real.sin α : ℝ) : ℂ)) := by
    have := combA_one_sub_exp_pow α 1
    simp only [Nat.cast_one, mul_one, pow_one] at this
    rw [hζ, this]
  have hden : ∏ b ∈ T, (1 - Complex.exp (2 * Real.pi * Complex.I / r) ^ t b) =
      -E * (8 * Complex.I) * ((∏ b ∈ T, Real.sin (α * t b) : ℝ) : ℂ) := by
    have h1 : ∀ b ∈ T, (1 - Complex.exp (2 * Real.pi * Complex.I / r) ^ t b) =
        E ^ t b * (-2 * Complex.I * ((Real.sin (α * t b) : ℝ) : ℂ)) := by
      intro b _
      rw [hζ, ← pow_mul, combA_one_sub_exp_pow α (t b)]
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum,
      Finset.prod_mul_distrib, Finset.prod_const, hT, Complex.ofReal_prod, pow_succ, hEr]
    have hI3 : (-2 * Complex.I) ^ 3 = 8 * Complex.I := by
      rw [show (-2 * Complex.I) ^ 3 = -8 * (Complex.I * Complex.I) * Complex.I by ring,
        Complex.I_mul_I]
      ring
    rw [hI3]
    ring
  refine ⟨?_, ?_⟩
  · rw [hnum, hden]
    have hPc : ((∏ b ∈ T, Real.sin (α * t b) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hP.ne'
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp
    ring
  · have : 0 < 2 * ∏ b ∈ T, Real.sin (α * t b) := by positivity
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hs0) this

/-! ### Planar all-odd trees -/

/-- In a set of sites of the plane `x 0 = 0`, a bond set of the set has degree at most `4`. -/
theorem combA_bondDegree_le_four {S : Finset Site} (hS : ∀ x ∈ S, x 0 = 0) {J : Finset Bond}
    (hJ : J ⊆ bonds S) (v : Site) : bondDegree J v ≤ 4 := by
  classical
  have hsub : J.filter (fun b ↦ b.1 = v ∨ b.1 + unitVec b.2 = v) ⊆
      {(v, 1), (v, 2), (v - unitVec 1, 1), (v - unitVec 2, 2)} := by
    intro b hb
    obtain ⟨hbJ, hbv⟩ := Finset.mem_filter.1 hb
    have hbS := hJ hbJ
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hbS
    have h0 : b.2 ≠ 0 := by
      intro h
      have h1 := hS _ hbS.1
      have h2 := hS _ hbS.2
      rw [h] at h2
      simp [unitVec, h1] at h2
    obtain ⟨x, d⟩ := b
    simp only at hbv h0 ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    fin_cases d
    · exact absurd rfl h0
    · rcases hbv with rfl | h
      · tauto
      · right; right; left
        exact ⟨by rw [← h]; simp, rfl⟩
    · rcases hbv with rfl | h
      · tauto
      · right; right; right
        exact ⟨by rw [← h]; simp, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_le_four

/-- An all-odd spanning tree of a set of sites of the plane `x 0 = 0` has all degrees `1` or
`3`. -/
theorem combA_deg_of_plane {S : Finset Site} (hS : ∀ x ∈ S, x 0 = 0) {J : Finset Bond}
    (hJ : IsOddSpanTree J S) : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3 := by
  intro v hv
  have hodd : Odd (bondDegree J v) := (mem_oddSites J v).1 (hJ.2.2 ▸ hv)
  have h4 := combA_bondDegree_le_four hS (subset_bonds_of_isOddSpanTree hJ) v
  obtain ⟨k, hk⟩ := hodd
  omega

/-! ### The uniform sign -/

/-- An all-odd tree on `2r` sites with degrees `1` or `3` has `r - 1` trivalent sites. -/
theorem combA_card_trivalent {J : Finset Bond} {S : Finset Site} {r : ℕ}
    (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) :
    (S.filter fun v ↦ bondDegree J v = 3).card = r - 1 := by
  have hdeg3 : ∀ v ∈ S, bondDegree J v ≤ 3 := fun v hv ↦ by
    rcases hdeg v hv with h | h <;> omega
  have hLI := combA_card_leaves hJ hdeg3
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun v ↦ bondDegree J v = 1)
  have heq : S.filter (fun v ↦ ¬ bondDegree J v = 1) = S.filter (fun v ↦ bondDegree J v = 3) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, (hdeg x hx).resolve_left h⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, by omega⟩
  rw [heq] at hsplit
  omega

/-- **The uniform sign of the tree amplitudes.** For `r ≥ 2`, an all-odd spanning tree `J` of a
set of `2r` sites with all degrees `1` or `3` has a real amplitude at `ζ_r = e^{2πi/r}`, with the
sign `(-1)^{r-1}`. -/
theorem combA_treeAmp_sign {r : ℕ} (hr : 2 ≤ r) {J : Finset Bond} {S : Finset Site}
    (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) :
    ∃ ρ : ℝ, ratEval (Complex.exp (2 * Real.pi * Complex.I / r)) (bondAmp J) = ρ ∧
      0 < (-1) ^ (r - 1) * ρ := by
  have hζ := Complex.isPrimitiveRoot_exp r (by omega)
  have hdeg3 : ∀ v ∈ S, bondDegree J v ≤ 3 := fun v hv ↦ by
    rcases hdeg v hv with h | h <;> omega
  rw [combA_treeAmp_product hζ hJ hS hdeg]
  set I3 := S.filter fun v ↦ bondDegree J v = 3
  have hfac : ∀ v ∈ I3, ∃ g : ℝ, g < 0 ∧
      -2 * (1 - Complex.exp (2 * Real.pi * Complex.I / r)) /
        ∏ b ∈ combA_incident J v,
          (1 - Complex.exp (2 * Real.pi * Complex.I / r) ^ (((combA_branch J v b).card + 1) / 2))
        = (g : ℂ) := by
    intro v hv
    obtain ⟨h1, h2⟩ := combA_branch_t_bounds hJ hS hdeg3 hv
    have hT : (combA_incident J v).card = 3 := (Finset.mem_filter.1 hv).2
    obtain ⟨he, hneg⟩ := combA_sine_factor hr (combA_incident J v)
      (fun b ↦ ((combA_branch J v b).card + 1) / 2) hT h2
      (fun b hb ↦ ⟨(h1 b hb).2.1, (h1 b hb).2.2⟩)
    exact ⟨_, hneg, he⟩
  choose g hg using hfac
  refine ⟨∏ v ∈ I3.attach, g v.1 v.2, ?_, ?_⟩
  · rw [Complex.ofReal_prod, ← Finset.prod_attach]
    exact Finset.prod_congr rfl fun v _ ↦ (hg v.1 v.2).2
  · have hcard := combA_card_trivalent hJ hS hdeg
    have : (-1 : ℝ) ^ (r - 1) * ∏ v ∈ I3.attach, g v.1 v.2 =
        ∏ v ∈ I3.attach, (-g v.1 v.2) := by
      rw [Finset.prod_neg, Finset.card_attach, hcard]
    rw [this]
    exact Finset.prod_pos fun v _ ↦ neg_pos.mpr (hg v.1 v.2).1


/-! ### The positive residue -/

/-- The caterpillar `W_r` has `r - 1` bonds of direction `2` (its legs). -/
theorem combA_dirCount_catBonds (r : ℕ) (x₀ : Site) : dirCount (catBonds r x₀) 2 = r - 1 := by
  classical
  have hspine : ((Finset.range r).image (catSpine x₀)).filter (fun b ↦ b.2 = 2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro b hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hb
    simp [catSpine]
  have hleg : ((Finset.Ico 1 r).image (catLeg x₀)).filter (fun b ↦ b.2 = 2) =
      (Finset.Ico 1 r).image (catLeg x₀) := by
    rw [Finset.filter_eq_self]
    intro b hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hb
    unfold catLeg
    split_ifs <;> rfl
  rw [dirCount, catBonds, Finset.filter_union, hspine, hleg, Finset.empty_union,
    Finset.card_image_of_injective _ (catLeg_injective x₀), Nat.card_Ico]

/-- At `ζ_r`, the amplitude of an all-odd spanning tree of a planar set of `2r` sites is the real
number `ρ = Re a_J(ζ_r)`, and `(-1)^{r-1} ρ > 0`. -/
theorem combA_ratEval_eq_re {r : ℕ} (hr : 2 ≤ r) {J : Finset Bond} {S : Finset Site}
    (hplane : ∀ x ∈ S, x 0 = 0) (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r) :
    ratEval (Complex.exp (2 * Real.pi * Complex.I / r)) (bondAmp J) =
        (((ratEval (Complex.exp (2 * Real.pi * Complex.I / r)) (bondAmp J)).re : ℝ) : ℂ) ∧
      0 < (-1) ^ (r - 1) *
        (ratEval (Complex.exp (2 * Real.pi * Complex.I / r)) (bondAmp J)).re := by
  obtain ⟨ρ, h, hpos⟩ := combA_treeAmp_sign hr hJ hS (combA_deg_of_plane hplane hJ)
  rw [h, Complex.ofReal_re]
  exact ⟨rfl, hpos⟩

/-- The product of two amplitudes of planar all-odd trees on `2r` sites at `ζ_r` is positive. -/
theorem combA_re_mul_pos {r : ℕ} (hr : 2 ≤ r) {J J' : Finset Bond} {S : Finset Site}
    (hplane : ∀ x ∈ S, x 0 = 0) (hJ : IsOddSpanTree J S) (hJ' : IsOddSpanTree J' S)
    (hS : S.card = 2 * r) :
    0 < (ratEval (Complex.exp (2 * Real.pi * Complex.I / r)) (bondAmp J)).re *
      (ratEval (Complex.exp (2 * Real.pi * Complex.I / r)) (bondAmp J')).re := by
  have h1 := (combA_ratEval_eq_re hr hplane hJ hS).2
  have h2 := (combA_ratEval_eq_re hr hplane hJ' hS).2
  have hsq : ((-1 : ℝ) ^ (r - 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have := mul_pos h1 h2
  nlinarith

open Classical in
/-- **The positive first residue (eq. `aniso:positive-residue`).** For `r ≥ 2` and
`ζ_r = e^{2πi/r}`: `(1 - q^r) T_{2r-1}` and `(1 - q^r) R_{r,r-1}` are regular at `ζ_r`, their
values there (the limits `q → ζ_r`) are real numbers `ρ_T`, `ρ_R`, and
`ρ_T ≥ ρ_R ≥ 4^{r-1} / r⁴ > 0`. -/
theorem combA_positive_residue {r : ℕ} (hr : 2 ≤ r) (RT RR : RatFunc ℚ)
    (hT : (RT : ℚ⸨X⸩) = ((transverseCoeff (2 * r - 1) : ℚ⟦X⟧) : ℚ⸨X⸩))
    (hRR : (RR : ℚ⸨X⸩) = ((slice htFreeEnergy r (r - 1) : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * RT ∈ regAt (Complex.exp (2 * Real.pi * Complex.I / r)) ∧
      (1 - (RatFunc.X : RatFunc ℚ) ^ r) * RR ∈
        regAt (Complex.exp (2 * Real.pi * Complex.I / r)) ∧
      ∃ ρT ρR : ℝ,
        ratEval (Complex.exp (2 * Real.pi * Complex.I / r))
            ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * RT) = ρT ∧
          ratEval (Complex.exp (2 * Real.pi * Complex.I / r))
            ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * RR) = ρR ∧
          ρR ≤ ρT ∧ (4 : ℝ) ^ (r - 1) / (r : ℝ) ^ 4 ≤ ρR := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / r)
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r (by omega)
  set N := 2 * (2 * r - 1)
  have hn : 2 * r - 1 + 1 = 2 * r := by omega
  have hTres := transverseCoeff_residue hζ hn (le_refl N) RT hT
  have hRres := slice_htFreeEnergy_residue hζ (j := r) (k := r - 1) (N := N) (by omega)
    (by omega) (by omega) RR hRR
  set A := anchoredSets N (2 * r)
  set fS : Finset Site → Finset (Finset Bond) := fun S ↦
    (bonds S).powerset.filter (fun J ↦ IsOddSpanTree J S)
  set re : Finset Bond → ℝ := fun J ↦ (ratEval ζ (bondAmp J)).re
  have hplane : ∀ S ∈ A, ∀ x ∈ S, x 0 = 0 := by
    intro S hS x hx
    have hxc := (mem_anchoredSets.1 hS).1 hx
    rw [crossSection, mem_box] at hxc
    have := hxc 0
    simp at this
    omega
  have hcard : ∀ S ∈ A, S.card = 2 * r := fun S hS ↦ (mem_anchoredSets.1 hS).2.1
  have htree : ∀ S ∈ A, ∀ J ∈ fS S, IsOddSpanTree J S := fun S _ J hJ ↦
    (Finset.mem_filter.1 hJ).2
  have hreal : ∀ S ∈ A, ∀ J ∈ fS S, ratEval ζ (bondAmp J) = (re J : ℂ) := fun S hS J hJ ↦
    (combA_ratEval_eq_re hr (hplane S hS) (htree S hS J hJ) (hcard S hS)).1
  have hpos : ∀ S ∈ A, ∀ J ∈ fS S, ∀ J' ∈ fS S, 0 < re J * re J' := fun S hS J hJ J' hJ' ↦
    combA_re_mul_pos hr (hplane S hS) (htree S hS J hJ) (htree S hS J' hJ') (hcard S hS)
  set ρR : ℝ := ∑ S ∈ A, ∑ J ∈ fS S, ∑ J' ∈ fS S,
    if dirCount J 2 + dirCount J' 2 = 2 * (r - 1) then re J * re J' else 0
  set ρT : ℝ := ∑ S ∈ A, (∑ J ∈ fS S, re J) ^ 2
  refine ⟨hTres.1, hRres.1, ρT, ρR, ?_, ?_, ?_, ?_⟩
  · rw [hTres.2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [treeAmp, Complex.ofReal_pow, Complex.ofReal_sum]
    congr 1
    exact Finset.sum_congr rfl fun J hJ ↦ hreal S hS J hJ
  · rw [hRres.2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [treePairAmp, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun J' hJ' ↦ ?_
    split_ifs
    · rw [hreal S hS J hJ, hreal S hS J' hJ', Complex.ofReal_mul]
    · simp
  · refine Finset.sum_le_sum fun S hS ↦ ?_
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun J hJ ↦ Finset.sum_le_sum fun J' hJ' ↦ ?_
    split_ifs
    · exact le_rfl
    · exact (hpos S hS J hJ J' hJ').le
  · -- the caterpillar
    have hr1 : 1 ≤ r := by omega
    set x₀ : Site := ![0, (N : ℤ) - r, (N : ℤ) - 1]
    have hmem : catSites r x₀ ∈ A := combA_catSites_mem_anchoredSets hr (by omega)
    have hfS : fS (catSites r x₀) = {catBonds r x₀} := by
      ext J
      simp only [fS, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hJ⟩
        exact eq_catBonds_of_isOddSpanTree hJ
      · rintro rfl
        exact ⟨subset_bonds_of_isOddSpanTree (isOddSpanTree_catBonds hr1 x₀),
          isOddSpanTree_catBonds hr1 x₀⟩
    have hW : re (catBonds r x₀) = (-2 : ℝ) ^ (r - 1) / (r : ℝ) ^ 2 := by
      simp only [re, combA_catAmp_eq hr1 hζ x₀]
      rw [show ((-2 : ℂ) ^ (r - 1) / (r : ℂ) ^ 2) =
          (((-2 : ℝ) ^ (r - 1) / (r : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    have hnonneg : ∀ S ∈ A, 0 ≤ ∑ J ∈ fS S, ∑ J' ∈ fS S,
        (if dirCount J 2 + dirCount J' 2 = 2 * (r - 1) then re J * re J' else 0) :=
      fun S hS ↦ Finset.sum_nonneg fun J hJ ↦ Finset.sum_nonneg fun J' hJ' ↦ by
        split_ifs
        · exact (hpos S hS J hJ J' hJ').le
        · exact le_rfl
    have hle := Finset.single_le_sum hnonneg hmem
    refine le_trans (le_of_eq ?_) hle
    rw [hfS, Finset.sum_singleton, Finset.sum_singleton, combA_dirCount_catBonds,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), hW, div_mul_div_comm, ← pow_add,
      ← pow_add, show r - 1 + (r - 1) = 2 * (r - 1) by ring, pow_mul]
    norm_num

end Ising3D
