/- Reading edition
Combines cusp budgets, weighted effectivity and coefficient constancy with coordinate
extensionality to establish marked mass effectivity and rigidity in dimension one.
-/

import P.GeometricBounds.C.CuspGrowthAndMarkedMassInterfaces

noncomputable section

namespace ArithmeticCore.MilnorWood2.StepBounds.Size2

open Set Filter Topology Metric
open Genus2 (small PowerConditionProperties)
open FiltrationDifferentials (columnMinor nthGap IsDifferentialGramMatrix)
open Genus2 (small PowerConditionProperties)
open FiltrationDifferentials (columnMinor nthGap IsDifferentialGramMatrix)

namespace assemble_marked_mass_and_rigidity

theorem model_of_eventually_eq_punctured {g n N : ℕ} {e : ℤ} {M M₁ D : ℂ → PointedFiltration ℂ g n} (h : importedIsModel M N e D)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), M₁ s = M s) : importedIsModel M₁ N e D := by
  obtain ⟨hN, r, hr, hd, hWitness, Φ, hcont, hiso⟩ := h
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  have hsub : ball (0 : ℂ) (min r (min δ 1)) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have key : ∀ s : ℂ, ‖s‖ < min r (min δ 1) → s ≠ 0 → M₁ (s ^ N) = M (s ^ N) := fun s hs h0 => by
    simp only [lt_min_iff] at hs
    refine hb ?_ (pow_ne_zero _ h0)
    rw [dist_zero_right, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) hs.2.2.le hN.ne').trans_lt hs.2.1
  refine ⟨hN, min r (min δ 1), by positivity, fun p => (hd p).mono hsub,
    fun s hs => hWitness s (hsub hs), Φ,
    fun j l => ((hcont j l).mono (sdiff_subset_sdiff_left hsub)).congr fun s hs => ?_,
    fun s hs => ?_⟩
  · simp only [key s (mem_ball_zero_iff.1 hs.1) hs.2]
  · rw [key s hs s.ne_zero]
    exact hiso s (hs.trans_le (min_le_left _ _))

theorem effective_form_congr_on_domain {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {β β' : X → ℝ}
    (h : U.Vojta β) (he : ∀ x ∈ U.Ω, β x = β' x) : U.Vojta β' := by
  obtain ⟨k, hk, f, ⟨h1, h2, c, h3⟩, h0⟩ := h
  exact ⟨k, hk, f, ⟨h1, h2, c, fun x hx => by
    simpa only [Pi.smul_apply, he x hx] using h3 x hx⟩, h0⟩

theorem effective_form_dim_zero {X : Type} [TopologicalSpace X] {U : BranchedDomain X 0} (hU : U.IsConnectedFiniteCover)
    (β : X → ℝ) : U.Vojta β := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hf : U.Ω.Finite := (hU.1.2.2.2 0).subset fun x hx => ⟨hx, Subsingleton.elim _ _⟩
  obtain ⟨c, hc⟩ := (hf.image fun x => Real.exp (-β x)).bddAbove
  refine ⟨1, one_pos, U.Ω.indicator 1,
    ⟨fun O σ _ => ?_, fun x hx => indicator_of_notMem hx _, c, fun x hx => ?_⟩, fun h => ?_⟩
  · exact (differentiableOn_const (U.Ω.indicator 1 (σ 0))).congr fun ξ _ => by
      rw [Subsingleton.elim ξ 0]; rfl
  · have := mul_le_mul_of_nonneg_right (hc (mem_image_of_mem _ hx)) (Real.exp_pos (β x)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    simpa [indicator_of_mem hx] using this
  · simpa [indicator_of_mem hx₀] using congrFun h x₀

theorem marked_ext_of_gaps_and_coordinates {g n : ℕ} {M M' : PointedFiltration ℂ g n} (hg : M.order_nonpos_and_gap_encard_eq = M'.order_nonpos_and_gap_encard_eq)
    (he : ∀ p, M.coordinate9 p = M'.coordinate9 p) : M = M' := by
  obtain ⟨⟨S, f⟩, v⟩ := M
  obtain ⟨⟨S', f'⟩, v'⟩ := M'
  simp only at hg
  subst hg
  have hf : f = f' := by
    funext j
    ext m
    have := he (Sum.inl (j, m + j))
    simpa [PointedFiltration.coordinate9, Genus2.SaturatedFiltration.c] using this
  have hWitness : v = v' := by
    funext i j
    exact he (Sum.inr (i, j))
  subst hf
  subst hWitness
  rfl

theorem positive_box_weight_dvd_small {g n : ℕ} (p : PointedFiltrationCoord n) (hp : p ∈ (coordinateBox g n).filter fun p => 0 < p.lossWeight) :
    p.lossWeight.toNat ∣ small g := by
  have hB : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : 4 * g + 1 ≤ (4 * g + 2) ^ 2 := by nlinarith
  rw [Finset.mem_filter] at hp
  obtain ⟨hp, hw⟩ := hp
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · rw [coordinateBox, Finset.inl_mem_disjSum, Genus2.coordinateBox, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [PointedFiltrationCoord.lossWeight, Sum.elim_inl] at hw ⊢
    have hwLe : w ≤ (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; exact hp.2.2
    have := Int.toNat_le.2 hwLe
    exact Nat.dvd_factorial (by omega) (by omega)
  · rw [coordinateBox, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [PointedFiltrationCoord.lossWeight, Sum.elim_inr, Int.toNat_natCast]
    exact Nat.dvd_factorial (by omega) (by omega)

end assemble_marked_mass_and_rigidity

theorem assemble_marked_mass_and_rigidity : MarkedMassConclusionFromCuspBounds := by
  intro hAddLaws hFieldArith hTowerExcess hHundredLe constant g n k S₀ X _ U M ψ hg hU hψ hMinHeight hCorrForm hImported
  classical
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  let M' : X → PointedFiltration ℂ g n := fun x => if x ∈ U.Ω then M x else M x₀
  have hM' : ∀ x ∈ U.Ω, M' x = M x := fun x hx => by simp [M', hx]
  have hIntClosed : ∀ x, (M' x).IsForm2 S₀ ∧ IsIntegrallyClosed (M' x).ring := fun x => by
    by_cases hx : x ∈ U.Ω
    · rw [hM' x hx]; exact hCorrForm x hx
    · have e : M' x = M x₀ := by simp [M', hx]
      rw [e]; exact hCorrForm x₀ hx₀
  have hRegular : ∀ p, U.IsRegularFunction fun x => (M' x).coordinate9 p := fun p =>
    (hAddLaws.hData27 k X U hU.1).2.2.1 _ _ (hMinHeight p) fun x hx => by simp only [hM' x hx]
  have hExistsN : ∀ σ, U.IsMeromorphicPuncturedDisk σ → ∃ N e D, importedIsModel (M' ∘ σ) N e D ∧ HasLogGrowth σ ψ (-e / N) := by
    intro σ hσ
    obtain ⟨N, e, D, hD, ho⟩ := hImported σ hσ
    exact ⟨N, e, D, assemble_marked_mass_and_rigidity.model_of_eventually_eq_punctured hD (hσ.1.mono fun s hs => hM' _ hs.2), ho⟩
  have hCompat : ∀ C : BranchedDomain X 1, C.IsFiniteCover → (∀ f, U.IsRegularFunction f → C.IsRegularFunction f) →
      (∀ σ, C.IsMeromorphicPuncturedDisk σ → U.IsMeromorphicPuncturedDisk σ) →
        HasWeightedCuspGrowthBudget C ψ (fun p x => (M' x).coordinate9 p) (fun p => p.lossWeight.toNat) (∑ i ∈ S₀, i) :=
    fun C hC hm ha => hTowerExcess g n S₀ X C M' ψ hg hC (fun p => hm _ (hRegular p)) hIntClosed
      fun σ hσ => hExistsN σ (ha σ hσ)
  refine ⟨fun ε hε => ?_, ?_⟩
  · obtain _ | k := k
    · exact assemble_marked_mass_and_rigidity.effective_form_dim_zero hU _
    have hnz : ∀ x ∈ U.Ω, ∃ p ∈ (coordinateBox g n).filter (fun p => 0 < p.lossWeight),
        (fun p x => (M' x).coordinate9 p) p x ≠ 0 := by
      intro x hx
      simp only [hM' x hx]
      obtain ⟨⟨⟨hWitness, -, hn, -⟩, -⟩, hi⟩ := hCorrForm x hx
      by_contra! h0
      obtain ⟨h1, h2, -⟩ := hFieldArith.hBoxAux4 ℂ g (M x).toSaturatedFiltration hg hWitness
      refine h1 (h2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hn fun p hp => ?_) hi
      simp only [Genus2.scalingBox, Finset.mem_product, Finset.mem_Icc] at hp
      have := h0 (Sum.inl p) (Finset.mem_filter.2 ⟨Finset.inl_mem_disjSum.2
        (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_Icc.2 ⟨by omega, hp.2.2⟩⟩),
        by simp only [PointedFiltrationCoord.lossWeight, Sum.elim_inl]; omega⟩)
      simpa [PointedFiltration.coordinate9] using this
    refine assemble_marked_mass_and_rigidity.effective_form_congr_on_domain (hHundredLe k (small g) (∑ i ∈ S₀, i) X (PointedFiltrationCoord n) U ψ
      (fun p x => (M' x).coordinate9 p) (fun p => p.lossWeight.toNat)
      ((coordinateBox g n).filter fun p => 0 < p.lossWeight) hU hψ hRegular (Nat.factorial_pos _)
      assemble_marked_mass_and_rigidity.positive_box_weight_dvd_small hnz hCompat ε hε) fun x hx => ?_
    simp only [Pi.add_apply, Pi.sub_apply, PointedFiltration.mass2, hM' x hx]
  · rintro rfl hle -
    have hc := constant (∑ i ∈ S₀, i) X (PointedFiltrationCoord n) U ψ (fun p x => (M' x).coordinate9 p)
      (fun p => p.lossWeight.toNat) hU hRegular (hTowerExcess g n S₀ X U M' ψ hg hU.1 hRegular hIntClosed hExistsN) hle
    refine ⟨M x₀, fun x hx => assemble_marked_mass_and_rigidity.marked_ext_of_gaps_and_coordinates ?_ fun p => ?_⟩
    · exact (hCorrForm x hx).1.1.2.2.2.trans (hCorrForm x₀ hx₀).1.1.2.2.2.symm
    · simpa only [hM' x hx, hM' x₀ hx₀] using hc p x hx x₀ hx₀

end ArithmeticCore.MilnorWood2.StepBounds.Size2
