/- Reading edition
Combines Newton-polygon steps, domination counts and root-strip results by induction on
trailing degree and slope ceiling to establish the sector conclusion for every nonzero
polynomial and positive slope.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial
open scoped Polynomial

namespace SectorInduction

lemma sector_mono {lam : ℚ} {κ κ₁ c c₁ : ℝ} (hκ : κ ≤ κ₁) (hc : c₁ ≤ c) (hc₁ : 0 ≤ c₁) :
    powerSector lam κ c ⊆ powerSector lam κ₁ c₁ := by
  rintro z ⟨h1, h2, h3⟩
  have hWitness : 0 < (z.2 : ℝ) := by linarith
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg hWitness.le _)), by linarith⟩

lemma curveNbhd_mono {lam : ℚ} {a κ κ₁ c c₁ : ℝ} (hκ : κ ≤ κ₁) (hc : c₁ ≤ c) (hc₁ : 0 ≤ c₁) :
    curveNeighborhood lam a κ c ⊆ curveNeighborhood lam a κ₁ c₁ := by
  rintro z ⟨h1, h2⟩
  have hWitness : 0 < (z.2 : ℝ) := by linarith
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg hWitness.le _)), by linarith⟩

lemma sector_mono_exponent {lam lowerExp3 : ℚ} {κ c : ℝ} (hl : lowerExp3 ≤ lam) (hκ : 0 ≤ κ) (hc : 1 ≤ c) :
    powerSector lowerExp3 κ c ⊆ powerSector lam κ c := by
  rintro z ⟨h1, h2, h3⟩
  have hWitness : 1 ≤ (z.2 : ℝ) := by linarith
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hκ), h3⟩
  exact Real.rpow_le_rpow_of_exponent_le hWitness (by exact_mod_cast hl)

lemma sectorContains_of_le {lam lowerExp3 : ℚ} {S : Set (ℚ × ℚ)} (hl : lowerExp3 ≤ lam) (h : HoldsForPositiveParameters (powerSector lam) (· ⊆ S)) :
    HoldsForPositiveParameters (powerSector lowerExp3) (· ⊆ S) := by
  obtain ⟨κ, c, hκ, hc, hS⟩ := h
  refine ⟨κ, max c 1, hκ, lt_max_of_lt_left hc, ?_⟩
  exact (sector_mono_exponent hl hκ.le (le_max_right _ _)).trans
    ((sector_mono le_rfl (le_max_left _ _) hc.le).trans hS)

lemma exists_rpow_ge {d : ℝ} (hd : 0 < d) (X : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ v : ℝ, c ≤ v → X ≤ v ^ d := by
  refine ⟨max 1 (max X 0 ^ d⁻¹), le_max_left _ _, fun v hWitness => ?_⟩
  have h0 : 0 ≤ max X 0 ^ d⁻¹ := Real.rpow_nonneg (le_max_right _ _) _
  calc X ≤ max X 0 := le_max_left _ _
    _ = (max X 0 ^ d⁻¹) ^ d := (Real.rpow_inv_rpow (le_max_right _ _) hd.ne').symm
    _ ≤ v ^ d := Real.rpow_le_rpow h0 ((le_max_right _ _).trans hWitness) hd.le

lemma curveNbhd_in_sector {lam lowerExp3 : ℚ} {a : ℝ} {S : Set (ℚ × ℚ)} (hl : lowerExp3 < lam) (ha : 0 < a)
    (h : HoldsForPositiveParameters (powerSector lam) (· ⊆ S)) : HoldsForPositiveParameters (curveNeighborhood lowerExp3 a) (· ⊆ S) := by
  obtain ⟨sectorWidth, c₀, hSectorWidthPos, hc₀, hS⟩ := h
  obtain ⟨c₁, hc₁, hWitness⟩ := exists_rpow_ge (d := (lam : ℝ) - lowerExp3) (by
    have : (lowerExp3 : ℝ) < lam := by exact_mod_cast hl
    linarith) (3 * a / (2 * sectorWidth))
  refine ⟨a / 2, max c₀ c₁, by positivity, lt_max_of_lt_left hc₀, ?_⟩
  refine Set.Subset.trans ?_ hS
  rintro z ⟨h1, h2⟩
  have hc0LeMax := le_max_left c₀ c₁
  have hc1LeMax := le_max_right c₀ c₁
  have hz2Pos : 0 < (z.2 : ℝ) := by linarith
  have hp : 0 < (z.2 : ℝ) ^ (lowerExp3 : ℝ) := Real.rpow_pos_of_pos hz2Pos _
  have hsplit :
      (z.2 : ℝ) ^ (lam : ℝ) = (z.2 : ℝ) ^ (lowerExp3 : ℝ) * (z.2 : ℝ) ^ ((lam : ℝ) - lowerExp3) := by
    rw [← Real.rpow_add hz2Pos]
    congr 1
    ring
  have hX := hWitness (z.2 : ℝ) (by linarith)
  have hX' : 3 * a / 2 ≤ sectorWidth * (z.2 : ℝ) ^ ((lam : ℝ) - lowerExp3) := by
    have e : 3 * a / 2 = sectorWidth * (3 * a / (2 * sectorWidth)) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hX hSectorWidthPos.le
  obtain ⟨hLower, h2b⟩ := abs_le.mp h1
  refine ⟨?_, ?_, by linarith⟩
  · have : (0 : ℝ) < z.1 := by nlinarith
    exact_mod_cast this
  · rw [hsplit]
    nlinarith

abbrev swapCoords2 : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2 := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

lemma swapCoords_transport (z : ℚ × ℚ) : automorphismPointMap swapCoords2 z = (z.2, z.1) := by
  simp [automorphismPointMap, ev, swapCoords2, Equiv.swap_apply_left, Equiv.swap_apply_right]

lemma lineFamily_of_degreeOf_one_le {f : BinaryPolynomial2} {lam : ℚ} {S : Set (ℚ × ℚ)} (hLamPos20 : 0 < lam)
    (hS : HoldsForPositiveParameters (powerSector lam) (· ⊆ S)) (hd : f.degreeOf 1 ≤ 1) : HasLinearRayFamily f S := by
  obtain ⟨κ, c₀, hκ, hc₀, hsub⟩ := hS
  refine ⟨swapCoords2, 0, ?_, ?_, ?_⟩
  · rw [swapCoords_transport]
    rfl
  · have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
    rw [Equiv.swap_apply_right] at h
    simpa [swapCoords2, h] using hd
  · intro c hc
    obtain ⟨c₁, hc₁, hWitness⟩ := exists_rpow_ge (d := (lam : ℝ)) (by exact_mod_cast hLamPos20) (c / κ)
    refine ⟨(⌈max c₀ c₁⌉₊ : ℚ), fun t ht => hsub ?_⟩
    rw [swapCoords_transport]
    have ht' : max c₀ c₁ < (t : ℝ) := by
      have h1 : max c₀ c₁ ≤ (⌈max c₀ c₁⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈max c₀ c₁⌉₊ : ℚ) : ℝ) < (t : ℝ) := by exact_mod_cast ht
      push_cast at h2
      linarith
    have hX := hWitness (t : ℝ) (by linarith [le_max_right c₀ c₁])
    refine ⟨hc, ?_, by linarith [le_max_left c₀ c₁]⟩
    rw [div_le_iff₀ hκ] at hX
    linarith

lemma powerSaving_finite_union (hL : PowerSavingClosure) {f : BinaryPolynomial2} (R : Finset ℝ) (T : ℝ → Set (ℚ × ℚ))
    (h : ∀ a ∈ R, HasPowerSavingCount f (T a)) : HasPowerSavingCount f {z | ∃ a ∈ R, z ∈ T a} := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    refine (hL f).1 _ _ ?_ ((hL f).2.2 0).1
    rintro z ⟨a, ha, -⟩
    simp at ha
  | insert a R ha ih =>
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))
    rintro z ⟨b, hb, hz⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Or.inl hz
    · exact Or.inr ⟨b, hb, hz⟩

lemma uniform_strip_powerSaving (hL : PowerSavingClosure) {f : BinaryPolynomial2} {lam : ℚ} (R : Finset ℝ)
    (h : ∀ a ∈ R, HoldsForPositiveParameters (curveNeighborhood lam a) (HasPowerSavingCount f)) : ∃ leadCoeff2 c₀ : ℝ, 0 < leadCoeff2 ∧ 1 ≤ c₀ ∧
      ∀ κ c : ℝ, κ ≤ leadCoeff2 → c₀ ≤ c → ∀ a ∈ R, HasPowerSavingCount f (curveNeighborhood lam a κ c) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, le_rfl, fun _ _ _ _ a ha => by simp at ha⟩
  | insert a R ha ih =>
    obtain ⟨κ₁, c₁, hκ₁, hc₁, h₁⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨κ₂, c₂, hκ₂, hc₂, h₂⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨min κ₁ κ₂, max c₁ c₂, lt_min hκ₁ hκ₂, le_max_of_le_right hc₂, fun κ c hκ hc b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hL f).1 _ _ (curveNbhd_mono (hκ.trans (min_le_left _ _))
        ((le_max_left _ _).trans hc) hc₁.le) h₁
    · exact h₂ κ c (hκ.trans (min_le_right _ _)) ((le_max_right _ _).trans hc) b hb

lemma dominant_mono {f : BinaryPolynomial2} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hd : IsMonomialDominant f S') :
    IsMonomialDominant f S := by
  obtain ⟨c, hc, hd⟩ := hd
  exact ⟨c, hc, fun z hz => hd z (h hz)⟩

lemma powerSaving_of_dominant (hM : MonomialDominancePowerSaving) {f : BinaryPolynomial2} {lam : ℚ} {κ c : ℝ} {D : Set (ℚ × ℚ)}
    (h3 : 3 ≤ f.totalDegree) (h1 : 2 ≤ f.degreeOf 1) (hLamOrDeg : lam ≤ 1 ∨ 2 ≤ f.degreeOf 0)
    (hc : 1 ≤ c) (hD : D ⊆ powerSector lam κ c) (hdom : IsMonomialDominant f D) : HasPowerSavingCount f D := by
  refine hM f D hdom (fun z hz => ⟨(hD hz).1, ?_⟩) h3 h1 ?_
  · have := (hD hz).2.2
    have : (0 : ℝ) < z.2 := by linarith
    exact_mod_cast this
  · rcases hLamOrDeg with hl | h0
    · refine Or.inr ⟨(⌈max κ 0⌉₊ : ℚ), fun z hz => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hD hz
      have hWitness : 1 ≤ (z.2 : ℝ) := by linarith
      have hPowLeZ2 : (z.2 : ℝ) ^ (lam : ℝ) ≤ z.2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hWitness (show (lam : ℝ) ≤ 1 by exact_mod_cast hl)
      have hκ : max κ 0 ≤ (⌈max κ 0⌉₊ : ℝ) := Nat.le_ceil _
      have key : (z.1 : ℝ) ≤ (⌈max κ 0⌉₊ : ℝ) * z.2 := by
        calc (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) := h2
          _ ≤ max κ 0 * (z.2 : ℝ) ^ (lam : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
          _ ≤ max κ 0 * z.2 := mul_le_mul_of_nonneg_left hPowLeZ2 (le_max_right _ _)
          _ ≤ (⌈max κ 0⌉₊ : ℝ) * z.2 := mul_le_mul_of_nonneg_right hκ (by linarith)
      exact_mod_cast key
    · exact Or.inl h0

def positiveEdgeRoots (f : BinaryPolynomial2) (lam μ : ℚ) : Finset ℝ :=
  ((edgePolynomial f lam μ).map (algebraMap ℚ ℝ)).roots.toFinset.filter (fun a => 0 < a)

lemma mem_positiveRoots {f : BinaryPolynomial2} {lam μ : ℚ} {a : ℝ} (ha : 0 < a) (hm : 0 < edgeRootMultiplicity f lam μ a) :
    a ∈ positiveEdgeRoots f lam μ := by
  rw [edgeRootMultiplicity, Polynomial.rootMultiplicity_pos'] at hm
  simp only [positiveEdgeRoots, Finset.mem_filter, Multiset.mem_toFinset]
  exact ⟨Polynomial.mem_roots'.mpr hm, ha⟩

lemma of_mem_positiveRoots {f : BinaryPolynomial2} {lam μ : ℚ} {a : ℝ} (ha : a ∈ positiveEdgeRoots f lam μ) :
    0 < a ∧ 1 ≤ edgeRootMultiplicity f lam μ a := by
  simp only [positiveEdgeRoots, Finset.mem_filter, Multiset.mem_toFinset] at ha
  refine ⟨ha.2, ?_⟩
  rw [edgeRootMultiplicity, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Polynomial.rootMultiplicity_pos']
  exact Polynomial.mem_roots'.mp ha.1

lemma rootMult_le_natDegree (f : BinaryPolynomial2) (lam μ : ℚ) (a : ℝ) :
    edgeRootMultiplicity f lam μ a ≤ (edgePolynomial f lam μ).natDegree := by
  classical
  rw [edgeRootMultiplicity, ← Polynomial.count_roots, ← Polynomial.natDegree_map (algebraMap ℚ ℝ)]
  exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)

lemma sector_of_trailing_induction (hL : PowerSavingClosure) (hN : NewtonPolygonStep) (hM : MonomialDominancePowerSaving) (hT : RootStripInduction)
    {f : BinaryPolynomial2} {lam μ : ℚ} (htop : IsMaxWeight f lam μ) (hLamPos20 : 0 < lam)
    (ihTrailing : ∀ (g : BinaryPolynomial2) (l ν : ℚ), IsMaxWeight g l ν → 0 < l →
      (edgePolynomial g l ν).natTrailingDegree < (edgePolynomial f lam μ).natTrailingDegree → SectorConclusion g l)
    (ihSlope : ∀ (g : BinaryPolynomial2) (n : ℕ) (ν : ℚ), IsMaxWeight g n ν → 1 ≤ n →
      (edgePolynomial g n ν).natTrailingDegree = (edgePolynomial f lam μ).natTrailingDegree → (n : ℚ) < lam →
        SectorConclusion g n)
    {S : Set (ℚ × ℚ)} (hS : HoldsForPositiveParameters (powerSector lam) (· ⊆ S))
    (hsub : (3 ≤ f.totalDegree ∧ lam ≤ 1) ∨ ContainsVerticalConeTails S)
    (h3 : 3 ≤ f.totalDegree) (hDegY6 : 2 ≤ f.degreeOf 1) (hLamOrDeg : lam ≤ 1 ∨ 2 ≤ f.degreeOf 0) :
    HoldsForPositiveParameters (powerSector lam) (HasPowerSavingCount f) ∨ SectorExceptionalCase f S := by
  by_cases hCase21 : SectorExceptionalCase f S
  · exact Or.inr hCase21
  left
  rcases hN f lam μ htop hLamPos20 with
    ⟨A, κ, c, hκ, hc, hdom⟩ | ⟨lowerExp3, μ', hLowSlice, hl'l, hLtLam, hDegBound, hNearOpt, κ, hκ, hκ'⟩
  · refine ⟨κ, max c 1, hκ, lt_max_of_lt_left hc, ?_⟩
    have hD : HasPowerSavingCount f (powerSector lam κ (max c 1) ∩ {z | A < z.1}) :=
      powerSaving_of_dominant hM h3 hDegY6 hLamOrDeg (le_max_right _ _) Set.inter_subset_left
        (dominant_mono
          (Set.inter_subset_inter_left _ (sector_mono le_rfl (le_max_left _ _) hc.le)) hdom)
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ hD ((hL f).2.2 A).1)
    intro z hz
    by_cases hA : A < z.1
    · exact Or.inl ⟨hz, hA⟩
    · right
      change |z.1| ≤ A
      rw [abs_of_pos hz.1]
      exact le_of_not_gt hA
  ·
    have hAlphaOrDegree : lowerExp3 ≤ 1 ∨ 2 ≤ f.degreeOf 0 := hLamOrDeg.imp_left fun h => hl'l.le.trans h
    obtain ⟨κ₁, c₁, hκ₁, hc₁, hBound⟩ : HoldsForPositiveParameters (powerSector lowerExp3) (HasPowerSavingCount f) := by
      have hCases : (3 ≤ f.totalDegree ∧ lowerExp3 ≤ 1) ∨ ContainsVerticalConeTails S :=
        hsub.imp_left fun h => ⟨h.1, hl'l.le.trans h.2⟩
      rcases ihTrailing f lowerExp3 μ' hLtLam hLowSlice hNearOpt S (sectorContains_of_le hl'l.le hS) hCases with h | h | h
      · exact h
      · exact absurd h hCase21
      · exfalso
        rcases hLamOrDeg with h' | h'
        · exact h.1 ⟨h3, hl'l.le.trans h'⟩
        · omega
    have hR : ∀ a ∈ positiveEdgeRoots f lowerExp3 μ', HoldsForPositiveParameters (curveNeighborhood lowerExp3 a) (HasPowerSavingCount f) := by
      intro a ha
      obtain ⟨ha0, hk⟩ := of_mem_positiveRoots ha
      have hTrailLe : edgeRootMultiplicity f lowerExp3 μ' a ≤ (edgePolynomial f lam μ).natTrailingDegree :=
        hDegBound ▸ rootMult_le_natDegree f lowerExp3 μ' a
      refine (hT f lowerExp3 μ' a S hLtLam hLowSlice ha0 hk (curveNbhd_in_sector hl'l ha0 hS) h3 hDegY6 hAlphaOrDegree
        fun g n ν hSlice3 hn hDivisible hHomogeneous => ?_).resolve_right hCase21
      rcases lt_or_eq_of_le hTrailLe with hlt | heq
      · exact ihTrailing g n ν hSlice3 (by exact_mod_cast hn) (hDivisible ▸ hlt)
      · rcases hHomogeneous with hn' | hlt'
        · exact ihSlope g n ν hSlice3 hn (hDivisible.trans heq) (hn' ▸ hl'l)
        · exfalso
          rw [hDegBound] at hlt'
          omega
    obtain ⟨κ₂, c₂, hκ₂, hc₂, hSecondBound14⟩ := uniform_strip_powerSaving hL (positiveEdgeRoots f lowerExp3 μ') hR
    obtain ⟨c, hc, hdom⟩ := hκ' (min κ₁ κ₂) (lt_min hκ₁ hκ₂)
    set κ' := min κ₁ κ₂ with hKappaPrimeDef
    set c' := max (max c c₁) c₂ with hcPrimeEq
    have hcLe : c ≤ c' := (le_max_left _ _).trans (le_max_left _ _)
    have hcOneLe3 : c₁ ≤ c' := (le_max_right _ _).trans (le_max_left _ _)
    have hcTwoLe2 : c₂ ≤ c' := le_max_right _ _
    have hOneLeC : 1 ≤ c' := hc₂.trans hcTwoLe2
    refine ⟨κ, c', hκ, by linarith, ?_⟩
    have hDs :
        HasPowerSavingCount f ((powerSector lam κ c \ (powerSector lowerExp3 κ' c ∪ rootStrips f lowerExp3 μ' κ' c)) ∩ powerSector lam κ c') :=
      powerSaving_of_dominant hM h3 hDegY6 hLamOrDeg hOneLeC Set.inter_subset_right
        (dominant_mono Set.inter_subset_left hdom)
    have hTs : HasPowerSavingCount f {z | ∃ a ∈ positiveEdgeRoots f lowerExp3 μ', z ∈ curveNeighborhood lowerExp3 a κ' c'} :=
      powerSaving_finite_union hL _ _ fun a ha => hSecondBound14 κ' c' (min_le_right _ _) hcTwoLe2 a ha
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ hDs ((hL f).2.1 _ _ hBound hTs))
    intro z hz
    by_cases hH : z ∈ powerSector lowerExp3 κ' c
    · right; left
      obtain ⟨h1, h2, -⟩ := hH
      have hWitness : 0 < (z.2 : ℝ) := by linarith [hz.2.2]
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg hWitness.le _)), by linarith [hz.2.2]⟩
    by_cases hzRegion : z ∈ rootStrips f lowerExp3 μ' κ' c
    · right; right
      obtain ⟨a, ha, hm, ht⟩ := hzRegion
      exact ⟨a, mem_positiveRoots ha hm, ht.1, hz.2.2⟩
    · left
      exact ⟨⟨sector_mono le_rfl hcLe hc.le hz, fun h => h.elim hH hzRegion⟩, hz⟩

lemma sector_conclusion_induction_step (hL : PowerSavingClosure) (hN : NewtonPolygonStep) (hM : MonomialDominancePowerSaving) (hD : QuadraticCaseTrichotomy) (hT : RootStripInduction)
    {f : BinaryPolynomial2} {lam μ : ℚ} (htop : IsMaxWeight f lam μ) (hLamPos20 : 0 < lam)
    (hMuBound11 : ∀ (g : BinaryPolynomial2) (l ν : ℚ), IsMaxWeight g l ν → 0 < l →
      (edgePolynomial g l ν).natTrailingDegree < (edgePolynomial f lam μ).natTrailingDegree → SectorConclusion g l)
    (hNuBound7 : ∀ (g : BinaryPolynomial2) (n : ℕ) (ν : ℚ), IsMaxWeight g n ν → 1 ≤ n →
      (edgePolynomial g n ν).natTrailingDegree = (edgePolynomial f lam μ).natTrailingDegree → (n : ℚ) < lam →
        SectorConclusion g n) :
    SectorConclusion f lam := by
  intro S hS hsub
  by_cases hDegY6 : f.degreeOf 1 ≤ 1
  · exact Or.inr (Or.inl (Or.inl (lineFamily_of_degreeOf_one_le hLamPos20 hS hDegY6)))
  have hDegree1Ge : 2 ≤ f.degreeOf 1 := by omega
  by_cases hA : 3 ≤ f.totalDegree ∧ lam ≤ 1
  · rcases sector_of_trailing_induction hL hN hM hT htop hLamPos20 hMuBound11 hNuBound7 hS hsub hA.1 hDegree1Ge (Or.inl hA.2) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hW : ContainsVerticalConeTails S := hsub.resolve_left hA
  by_cases h0 : f.degreeOf 0 ≤ 1
  · exact Or.inr (Or.inr ⟨hA, h0⟩)
  by_cases h2 : f.totalDegree ≤ 2
  · rcases hD f S h2 hW with h | h | h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr ⟨hA, h⟩)
  rcases sector_of_trailing_induction hL hN hM hT htop hLamPos20 hMuBound11 hNuBound7 hS hsub (by omega) hDegree1Ge (Or.inr (by omega)) with
    h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

lemma exists_max_weight_of_ne_zero {f : BinaryPolynomial2} (hf : f ≠ 0) (lam : ℚ) : ∃ μ, IsMaxWeight f lam μ := by
  have hSupportNonempty : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hf)
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (wt lam) hSupportNonempty
  exact ⟨wt lam m, hmax, m, hm, rfl⟩

lemma sector_conclusion_by_induction (hL : PowerSavingClosure) (hN : NewtonPolygonStep) (hM : MonomialDominancePowerSaving) (hD : QuadraticCaseTrichotomy)
    (hT : RootStripInduction)
    (t : ℕ) : ∀ (n : ℕ) (f : BinaryPolynomial2) (lam μ : ℚ), IsMaxWeight f lam μ → 0 < lam →
      (edgePolynomial f lam μ).natTrailingDegree = t → ⌈lam⌉₊ = n → SectorConclusion f lam := by
  induction t using Nat.strong_induction_on with
  | _ t ih4 =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro f lam μ htop hLamPos20 ht hn
  refine sector_conclusion_induction_step hL hN hM hD hT htop hLamPos20 ?_ ?_
  · intro g l ν hSlice3 hl hlt
    exact ih4 _ (ht ▸ hlt) _ g l ν hSlice3 hl rfl rfl
  · intro g k ν hSlice3 hk heq hlt
    refine ihn k ?_ g k ν hSlice3 (by exact_mod_cast hk) (heq.trans ht) (Nat.ceil_natCast k)
    rw [← hn]
    exact Nat.lt_ceil.mpr hlt

end SectorInduction

open SectorInduction in
theorem all_sectors_conclusion : AllSectorsAssembly := by
  intro hL hN hM hD hT f lam hf hLamPos20
  obtain ⟨μ, htop⟩ := exists_max_weight_of_ne_zero hf lam
  exact sector_conclusion_by_induction hL hN hM hD hT _ _ f lam μ htop hLamPos20 rfl rfl
end ArithmeticCore.Deduction2.BinaryValues2
