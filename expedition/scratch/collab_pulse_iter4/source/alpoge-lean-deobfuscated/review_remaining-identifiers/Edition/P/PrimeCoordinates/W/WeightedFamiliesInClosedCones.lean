/- Reading edition
With IsAlgClosed K and mass 1, extends closed cones to B.realize γ, derives zero
indicator pairings from IsCellSplit, and descends ProfileRealization along embeddings.
-/

module

public import P.PrimeCoordinates.R.RoundedProfilesAndExtremalWitnesses
public import P.PrimeCoordinates.P.ProfileRoundingMeasureRegularity
import P.PrimeCoordinates.P.ProfileDifferencesAtProjectivePoints
import P.PrimeCoordinates.E.EquivariantPairEmbeddingDescent

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace ProjectiveComparison PairDescent

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
namespace ProfileRealization
open EquivariantFiltrationPair
variable [IsAlgClosed K] (hM : M.mass2 = 1) {X : EquivariantFiltrationPair a} (B : ProfileRealization X)
include hM
private theorem star_eq_twice_weighted_coordinate (l : ℝ≥0) (s) : X.star l (embed2 p s) =
    (2 : ℝ≥0) • (B.realize ((BoundedProfile.const l).roundingExcess.add (BoundedProfile.const l).roundingDeficit)).projectiveHalfBoxSum s := by
  rw [star_eq_smul_star_one hM, ← (B.realize_const_eqv_smul l).star hM, B.star_eq_rounding_error_coordinate hM, B.smul_projective_coordinate]
theorem pair_cone_extend {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {a : GroupAction2 (finitaryGL p) M}
    {b : GroupAction2 (finitaryGL p) N} (hN : N.mass2 = 1) {X : EquivariantFiltrationPair a} {X' : EquivariantFiltrationPair b} (B : ProfileRealization X) (B' : ProfileRealization X')
    (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.projectiveHalfBoxSum s, X'.projectiveHalfBoxSum s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (embed2 p s), X'.star l (embed2 p s)) ∈ 𝒦) (γ s) :
    ((B.realize γ).projectiveHalfBoxSum s, (B'.realize γ).projectiveHalfBoxSum s) ∈ 𝒦 := by
  have := B.fin
  have := B'.fin
  replace hs : ∀ (c : ℝ≥0) {x : M.F} {y : N.F}, (x, y) ∈ 𝒦 → (c • x, c • y) ∈ 𝒦 := fun c _ _ h => hs c _ h
  replace hb : ∀ {x x' : M.F} {y y' : N.F}, (x, y) ∈ 𝒦 → (x', y') ∈ 𝒦 → (x ⊞₂ x', y ⊞₂ y') ∈ 𝒦 :=
    fun h h' => by simpa only using hb _ h _ h'
  have hMemOfDoubleMem : ∀ {x : M.F} {y : N.F}, ((2 : ℝ≥0) • x, (2 : ℝ≥0) • y) ∈ 𝒦 → (x, y) ∈ 𝒦 := fun h => by
    simpa [← mul_smul] using hs 2⁻¹ h
  have mem : ∀ {x x' : M.F} {y y' : N.F}, x = x' → y = y' → (x', y') ∈ 𝒦 → (x, y) ∈ 𝒦 := fun e e' h => e ▸ e' ▸ h
  have supp : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
    (Measure.add_apply ..).trans (add_eq_zero.2 ⟨B.supp, B'.supp⟩)
  have all := profile_relation_universal_of_closed (B.m + B'.m) supp
    (fun γ γ' => ∀ s t, s ≠ t → (B.profilePair γ γ' s t, B'.profilePair γ γ' s t) ∈ 𝒦)
    (fun γ γ' δ δ' e h s t hst => mem (B.profile_pair_eq_of_cross_add_eq hst e).symm (B'.profile_pair_eq_of_cross_add_eq hst e).symm (h s t hst))
    (fun γ γ' δ δ' h h' s t hst =>
      mem (B.profile_pair_add hst ..) (B'.profile_pair_add hst ..) (hb (h s t hst) (h' s t hst)))
    (fun c γ γ' h s t hst => mem (B.profile_pair_smul ..) (B'.profile_pair_smul ..) (hs c (h s t hst)))
    (fun γ γ' h s t hst => mem (B.profile_pair_swap ..) (B'.profile_pair_swap ..) (h t s hst.symm))
    (fun γ γ' h s _ _ => mem (B.profile_pair_zero_right ..) (B'.profile_pair_zero_right ..) (hMemOfDoubleMem ?_)) (fun γ γ' h s t hst => ?_)
    (fun s t _ => mem ((B.profile_pair_zero_right ..).trans (B.one.projectiveHalfBoxSum s)) ((B'.profile_pair_zero_right ..).trans (B'.one.projectiveHalfBoxSum s)) (hl s))
    (fun l _ s t _ => mem (B.profile_pair_zero_right ..) (B'.profile_pair_zero_right ..)
      (hMemOfDoubleMem (mem (B.star_eq_twice_weighted_coordinate hM l s).symm (B'.star_eq_twice_weighted_coordinate hN l s).symm (hf l s)))) γ (.const 0)
  · obtain ⟨t, -, hst, -⟩ := exists_two_other_projective_points s
    exact mem (B.profile_pair_zero_right ..).symm (B'.profile_pair_zero_right ..).symm (all s t hst)
  · obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_two_other_projective_points s
    exact mem (B.profile_pair_add_distinct_seconds h₁ h₂ h₃ ..).symm (B'.profile_pair_add_distinct_seconds h₁ h₂ h₃ ..).symm
      (hb (h s t h₁) (h s u h₂))
  · refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨δ, δ', hδ, hDeltaPrime⟩ := h (ε ^ 2) (by positivity)
    exact ⟨_, hδ s t hst, max_lt_iff.2 ⟨B.dist_profile_pair_lt_of_integral_lt hst supp (Measure.le_add_right le_rfl) hε hDeltaPrime,
      B'.dist_profile_pair_lt_of_integral_lt hst supp (Measure.le_add_left le_rfl) hε hDeltaPrime⟩⟩
theorem cone2 (𝒦 : Set M.F) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.projectiveHalfBoxSum s ∈ 𝒦) (hf : ∀ l s, X.star l (embed2 p s) ∈ 𝒦) (γ s) :
    (B.realize γ).projectiveHalfBoxSum s ∈ 𝒦 :=
  B.pair_cone_extend hM hM B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x => hs c x.1)
    (fun x hx y hy => hb x.1 hx y.1 hy) hl hf γ s
private theorem gram_weighted_coordinate_nonneg {u : M.F} (h : ∀ s, 0 ≤ pairing2 (X.projectiveHalfBoxSum s) u) (γ s) : 0 ≤ pairing2 ((B.realize γ).projectiveHalfBoxSum s) u := by
  refine B.cone2 hM {z | 0 ≤ pairing2 z u} (inner_nonneg_closed_convex u).1 (nonneg_gram_smul_mem u) (nonneg_gram_box_mem u) h (fun l s => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (sum_gram_le_supportFiberLimit p _ _ _ u)
  exact nonneg_gram_smul_mem u l _ (h _)
theorem eval_pairing_cancels_of_initial_vanish (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, IsAdmissibleForm p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 → Filtration2.IsCellSplit (X.F d) (X.H φ) S) (γ d φ)
    (hφ : IsAdmissibleForm p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    pairing2 (Filtration2.indicator2 S) ((B.realize γ).F d) = 0 ∧ pairing2 (Filtration2.indicator2 S) ((B.realize γ).H φ) = 0 := by
  obtain ⟨g, hg, hg'⟩ := exists_finitaryGL_map_coordForm hφ hd
  obtain ⟨N, hN⟩ := exists_swap_projectiveForm_zero g (hg' ▸ hn)
  have move : ∀ g z, pairing2 z (a.toFiltration3 g⁻¹ (Filtration2.indicator2 S)) = pairing2 (Filtration2.indicator2 S) (a.toFiltration3 g z) := fun g z => by
    rw [← gram_to_filtration_action (a := a) g, ← GroupAction2.act_mul, mul_inv_cancel, GroupAction2.act_one, inner_comm]
  have hSwapPairingNonneg : ∀ l > N, ∀ s, 0 ≤ pairing2 (a.toFiltration3 (swapCoords p 1 l) ((B.realize γ).projectiveHalfBoxSum s)) (a.toFiltration3 g⁻¹ (Filtration2.indicator2 S)) := by
    intro l hl s
    rw [move, ← GroupAction2.act_mul, ← move]
    refine B.gram_weighted_coordinate_nonneg hM (fun s => ?_) γ s
    rw [move, gram_coordinate_eq_zero X _ fun s t hst => h _ _ ((admissible_projectiveForm t).dualAction _) (hN l hl t) ?_]
    rw [dualAction, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact projectiveForm_vector_eq_zero_iff.not.2 hst.symm
  obtain ⟨h₁, h₂⟩ := f_zero_and_h_zero_mem_of_cone (B.realize γ) (inner_nonneg_closed_convex _).1 (nonneg_gram_smul_mem _) (nonneg_gram_box_mem _) N hSwapPairingNonneg
  rw [Set.mem_ofPred_eq, move, (B.realize γ).F_equivariant _ _ (e_ne_zero2 0), hg, (B.realize γ).F_smul_invariant _ _ (inv_ne_zero hd)] at h₁
  rw [Set.mem_ofPred_eq, move, (B.realize γ).G_equivariant _ _ (admissible_coordForm 0), show _ ∘ₗ _ = φ from hg'] at h₂
  have := ((B.realize γ).isOpposite_F_H hφ hd).inner_add_inner_nonpos (Filtration2.indicator2 S)
  constructor <;> linarith
theorem eval_pairing_cancels (S : M.Sub Unit) (h : ∀ d φ, IsAdmissibleForm p φ → φ d ≠ 0 → Filtration2.IsCellSplit (X.F d) (X.H φ) S) (γ d φ)
    (hφ : IsAdmissibleForm p φ) (hd : φ d ≠ 0) :
    pairing2 (Filtration2.indicator2 S) ((B.realize γ).F d) = 0 ∧ pairing2 (Filtration2.indicator2 S) ((B.realize γ).H φ) = 0 :=
  B.eval_pairing_cancels_of_initial_vanish hM 0 S (fun d φ h₁ _ h₂ => h d φ h₁ h₂) γ d φ hφ (by simp) hd
end ProfileRealization
theorem ProfileRealization.nonempty_of_embedding [IsAlgClosed K] (hM : M.mass2 = 1) (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a)
    (B : ProfileRealization (X.transfer3 i)) : Nonempty (ProfileRealization X) := by
  have hMemRange := B.cone2 ((mass_eq_of_dimensionMap i.pushforward2.toDimensionPreservingMap).trans hM) _ (isClosed_range_toFiltration i) (smul_mem_range_toFiltration i)
    (box_mem_range_toFiltration i) (fun s => ⟨_, (EquivariantFiltrationPair.transfer_projective_coordinate i X s).symm⟩) fun l s => ⟨_, (EquivariantFiltrationPair.transfer_star hM i X l _).symm⟩
  choose Z hDataZ using fun γ => exists_pullback_of_range_mem i (hMemRange γ)
  have hf : ∀ γ, i.toFiltration3 ((Z γ).f 0) = (B.realize γ).f 0 := fun γ => (hDataZ γ).1
  have hh : ∀ γ, i.toFiltration3 ((Z γ).h 0) = (B.realize γ).h 0 := fun γ => (hDataZ γ).2
  have back : ∀ γ, (B.realize γ).Eqv ((Z γ).transfer3 i) := fun γ => ⟨(hf γ).symm, (hh γ).symm⟩
  have box : ∀ x y, i.toFiltration3 (x ⊞₂ y) = i.toFiltration3 x ⊞₂ i.toFiltration3 y := isoTransfer_add _ _
  have smul : ∀ (c : ℝ≥0) x, i.toFiltration3 (c • x) = c • i.toFiltration3 x := isoTransfer_smul _ _
  have inj := toFiltration_injective i
  refine ⟨⟨B.m, B.fin, B.supp, Z, fun γ γ' hGammaRel e => ?_, fun c γ γ' e => ?_, fun γ γ' => ?_,
    ⟨inj ((hf _).trans B.one.1), inj ((hh _).trans B.one.2)⟩, fun I γ e => ?_⟩⟩
  · obtain ⟨h₀, h₁, h₂⟩ := B.add γ γ' hGammaRel e
    exact ⟨(EquivariantFiltrationPair.transfer_compatible_iff i).1 (h₀.congr (back γ) (back γ')), inj (by rw [box, hf, hf, hf, h₁]),
      inj (by rw [box, hh, hh, hh, h₂])⟩
  · obtain ⟨h₁, h₂⟩ := B.smul c γ γ' e
    exact ⟨inj ((hf _).trans (h₁.trans (by rw [EquivariantFiltrationPair.f, EquivariantFiltrationPair.smul_F, EquivariantFiltrationPair.f, EquivariantFiltrationPair.smul_F, smul, hf]))),
      inj ((hh _).trans (h₂.trans (by rw [EquivariantFiltrationPair.h, EquivariantFiltrationPair.smul_H, EquivariantFiltrationPair.h, EquivariantFiltrationPair.smul_H, smul, hh])))⟩
  · rw [← B.inner_eq_integral_mul, EquivariantFiltrationPair.pairing4, EquivariantFiltrationPair.pairing4, ← hf, ← hf]
    exact (gram_mapFiltration _ _ _ _).symm
  · exact (EquivariantFiltrationPair.extremal_transfer_iff hM i).1
      ((B.indicator_profile I γ e).congr ((mass_eq_of_dimensionMap i.pushforward2.toDimensionPreservingMap).trans hM) (back γ))

end AuxiliaryTheory.PrimeCoordinates
