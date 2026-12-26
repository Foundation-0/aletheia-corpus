/- Reading edition
Uses transformed theta characteristics, finite representatives and bounded Fourier
expansions to establish monic relations for scaled higher-level theta constants over
lower-level coordinates.
-/

import P.AdditionalResults.I.IntegralityOfScaledFourierForms
import P.Periods.C.ComputableThetaHeightComparisonLevels

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2 NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

open HeightConstants Filter Topology

private theorem exists_finite_biTotal_representatives {ι : Type} [Finite ι] {L : ℕ} (hL : L ≠ 0) (h₂ : Even L) {p : ι → V (Fin g)}
    (hp : ∀ x, CongruentModLattice L (p x) 0) : ∃ (S : Type) (_ : Fintype S) (δ : S → ThetaCharTransformation (Fin g)), (∀ s, (δ s).IsBiTotal) ∧
      ∀ γ : ThetaCharTransformation (Fin g), γ.IsBiTotal → ∃ s, ∀ Ω, CellAssignment Ω → ∀ x, γ.transformedJets Ω (p x) none = (δ s).transformedJets Ω (p x) none := by
  let Φ (γ : ThetaCharTransformation (Fin g)) (x : ι) (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // CellAssignment Ω}) : ℂ := γ.transformedJets Ω (p x) none
  have fin : (Φ '' {γ | γ.IsBiTotal}).Finite := by
    refine (Set.Finite.pi' fun _ : ι => Set.finite_range
      fun (q : LayeredIndex (Fin g) L × Polynomial.nthRootsFinset (4 * L) (1 : ℂ))
        (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // CellAssignment Ω}) => q.2 * jets Ω.1 (point2 q.1) none).subset ?_
    rintro _ ⟨γ, -, rfl⟩ x
    obtain ⟨b, η, hη, h⟩ := γ.transformedJets_eq_rootOfUnity_mul theta_first_jet_translation_law hL h₂ (hp x)
    exact ⟨(b, ⟨η, (Polynomial.mem_nthRootsFinset (by omega) 1).2 hη⟩), funext fun Ω => (h Ω Ω.2 none).symm⟩
  refine ⟨_, fin.fintype, fun s => s.2.choose, fun s => s.2.choose_spec.1, fun γ hγ => ⟨⟨Φ γ, γ, hγ, rfl⟩, ?_⟩⟩
  intro Ω hPos22 x
  exact (congrFun (congrFun (Exists.choose_spec (⟨γ, hγ, rfl⟩ : Φ γ ∈ Φ '' {γ | γ.IsBiTotal})).2 x) ⟨Ω, hPos22⟩).symm

private theorem ThetaCharTransformation.AffineCompatible.theta_char_eq_scaled_transform {γ : ThetaCharTransformation (Fin g)} {W : Matrix (Fin g) (Fin g) ℂ} (h : γ.AffineCompatible Ω W)
    (hW : CellAssignment W) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a, thetaChar Ω a = c * γ.transformedJets W a none := by
  obtain ⟨c, hc, h, -⟩ := h
  exact ⟨c, hc, fun a => by rw [h, ThetaCharTransformation.transformedJets, (theta_first_jet_translation_law g W hW _).1, mul_assoc]⟩

private theorem compatible_transforms_proportional {γ δ : ThetaCharTransformation (Fin g)} {W Z : Matrix (Fin g) (Fin g) ℂ} (h : γ.AffineCompatible Ω W)
    (hW : CellAssignment W) (h' : δ.AffineCompatible Ω Z) (hDataZ : CellAssignment Z) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a, γ.transformedJets W a none = c * δ.transformedJets Z a none := by
  obtain ⟨c, hc, e⟩ := h.theta_char_eq_scaled_transform hW
  obtain ⟨d, hd, e'⟩ := h'.theta_char_eq_scaled_transform hDataZ
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, fun a => by rw [mul_assoc, ← e', e, inv_mul_cancel_left₀ hc]⟩

private theorem ThetaCharTransformation.exists_preimage_theta_up_to_phase (γ : ThetaCharTransformation (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (b : LayeredIndex (Fin g) M) :
    ∃ (a : LayeredIndex (Fin g) M) (η : ℂ), ‖η‖ = 1 ∧ ∀ Ω, CellAssignment Ω → γ.transformedJets Ω (point2 a) none = η * thetaChar Ω (point2 b) := by
  obtain ⟨a, ha⟩ := γ.exists_torsion_preimage_mod_lattice hM h₂ (layered_point_reduces_to_zero_of_dvd hM dvd_rfl b)
  obtain ⟨η, hη, -, h⟩ := ha.exists_unit_phase_mul_jets theta_first_jet_translation_law
  exact ⟨a, γ.phase (point2 a) * η, by rw [norm_mul, γ.norm_phase, hη, one_mul], fun Ω hPos22 => by
    rw [ThetaCharTransformation.transformedJets, h Ω hPos22, (theta_first_jet_translation_law g Ω hPos22 _).1, mul_assoc]⟩

private theorem ThetaCharTransformation.exists_bounded_fourier_expansion (γ : ThetaCharTransformation (Fin g)) {L : ℕ} (hL : L ≠ 0) (h₂ : Even L) {a : V (Fin g)}
    (ha : CongruentModLattice L a 0) : ∃ B, HasBoundedFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords L ξ)} B fun ξ => γ.transformedJets (periodMatrixOfCoords L ξ) a none := by
  obtain ⟨b, η, hη, h⟩ := γ.transformedJets_eq_rootOfUnity_mul theta_first_jet_translation_law hL h₂ ha
  refine ⟨_, ((bounded_theta_coordinate_expansion g L b none).root_of_unity_mul (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * L, by omega, hη⟩)).congr
    fun ξ hξ => ?_⟩
  rw [h _ hξ, Option.elim, one_mul]

private theorem ThetaCharTransformation.exists_mapped_quarter_representative (γ : ThetaCharTransformation (Fin g)) {χ : LayeredIndex (Fin g) 2 → LayeredIndex (Fin g) M} (hχ : IsCharacteristicCover2 χ) :
    ∃ c, CongruentModLattice 2 (γ.map (point2 (χ c))) (scaledShiftPoint 4 (1, 0)) := by
  obtain ⟨c, hc⟩ := hχ (γ.map.symm (scaledShiftPoint 4 (1, 0))) <| (γ.reducesTo_map _ _ _).1 <| by
    rw [Equiv.apply_symm_apply]
    exact (reduces_to_zero_iff.2 ⟨_, rfl⟩).trans (γ.map_zero.of_dvd3 four_ne_zero (by norm_num)).symm
  exact ⟨c, by simpa only [Equiv.apply_symm_apply] using (γ.reducesTo_map _ _ _).2 hc⟩

theorem higher_level_theta_integral (hL : reductionConstant g ≤ M) (h₄ : 4 ∣ M) (hk : k ≠ 0) (r : LayeredIndex (Fin g) (M * k)) :
    IsIntegralOverCoordinates {d : Matrix (Fin g) (Fin g) ℂ × ℂˣ | CellAssignment d.1} (fun d a => d.2 * thetaNullValue M d.1 a)
      fun d => d.2 * thetaNullValue (M * k) d.1 r := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  have hMkNe : M * k ≠ 0 := mul_ne_zero hM hk
  have l₂ : Even (M * k) := h₂.mul_right k
  have p₁ (a : LayeredIndex (Fin g) M) : CongruentModLattice (M * k) (point2 a) 0 := layered_point_reduces_to_zero_of_dvd hMkNe (dvd_mul_right M k) a
  have p₂ (b : LayeredIndex (Fin g) (M * k)) : CongruentModLattice (M * k) (point2 b) 0 := layered_point_reduces_to_zero_of_dvd hMkNe dvd_rfl b
  obtain ⟨S, _, δ, mod, all⟩ := exists_finite_biTotal_representatives (p := Sum.elim point2 point2) hMkNe l₂ (Sum.rec p₁ p₂)
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (g + 1).factorial := ⟨_, rfl⟩
  have hRNe : R ≠ 0 := by rw [hR]; positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, IsSiegelReduced3 Ω → ImaginaryPartLowerBound (2 / R) Ω := hR ▸ (theta_reduction_domain_explicit g).hReduced17
  let X : WeightedSystem2 (Sym2 (Fin g)) (LayeredIndex (Fin g) M) (LayeredIndex (Fin g) (M * k)) S 1 :=
    { domain := {ξ | CellAssignment (periodMatrixOfCoords (M * k) ξ)}
      reduced := {ξ | IsSiegelReduced3 (periodMatrixOfCoords (M * k) ξ)}
      null := fun s ξ a => (δ s).transformedJets (periodMatrixOfCoords (M * k) ξ) (point2 a) none
      form := fun s ξ b => (δ s).transformedJets (periodMatrixOfCoords (M * k) ξ) (point2 b) none
      size := fun ξ => imaginaryTrace2 (periodMatrixOfCoords (M * k) ξ)
      isOpen := isOpen_siegel_coords2
      isPreconnected := isPreconnected_siegel_coords
      hSiegel4 := fun ξ hξ => IsSiegelReduced3.siegelProof hξ
      hPeriodShift := fun ξ hξ t ht => siegel_add_const hξ ht
      hasBoundedFourierExpansion_null := fun s a => (δ s).exists_bounded_fourier_expansion hMkNe l₂ (p₁ a)
      hasBoundedFourierExpansion_frame := fun s b => (δ s).exists_bounded_fourier_expansion hMkNe l₂ (p₂ b)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := (mod s').1 Ω h₁
        obtain ⟨compositeMap, rfl⟩ := exists_period_coords_of_is_symm hMkNe k₁.1
        obtain ⟨c, hc, e⟩ := compatible_transforms_proportional h₃ hξ k₃ k₁
        exact ⟨compositeMap, k₁, c, hc, funext fun a => e _, funext fun b => by rw [pow_one]; exact e _⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := exists_reduced_reachable h₁
        obtain ⟨γ, k₃, k₄⟩ := exists_change_of_forward_steps g Ω W h₁ k₂
        obtain ⟨t, ht⟩ := all γ k₃
        obtain ⟨compositeMap, rfl⟩ := exists_period_coords_of_is_symm hMkNe k₁.symm
        obtain ⟨c, hc, e⟩ := compatible_transforms_proportional h₃ hξ k₄ k₁.siegelProof
        refine ⟨t, compositeMap, k₁, c, hc, funext fun a => (e _).trans (congrArg (c * ·) (ht _ k₁.siegelProof (.inl a))),
          funext fun b => ?_⟩
        rw [pow_one]
        exact (e _).trans (congrArg (c * ·) (ht _ k₁.siegelProof (.inr b)))
      upper := by
        refine ⟨(M * k) ^ 2 * (2 * g + 2) * R, (10 * R) ^ (g + 1), {ξ | ImaginaryPartLowerBound (1 / R) (periodMatrixOfCoords (M * k) ξ)},
          fun ξ hξ x => le_trans ?_ (im _ hξ x), fun ξ hξ => ImaginaryPartLowerBound.isSiegel_of_lowerBound (by positivity) hξ,
          fun ξ hξ B hB t ht => (im _ hξ).shift hRNe hB ht, fun s ξ hξ => ?_⟩
        · exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        have hEntryBound (a) : ‖(δ s).transformedJets (periodMatrixOfCoords (M * k) ξ) a none‖ ≤ (10 * R) ^ (g + 1) := by
          rw [ThetaCharTransformation.transformedJets, norm_mul, (δ s).norm_phase, one_mul]
          exact jet_norm_le_of_reduced g R _ hRNe hξ _ _
        exact ⟨fun a => hEntryBound _, fun b => hEntryBound _⟩
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := IsSiegelReduced3.exists_char_theta_norm_ge_half hξ hL
        obtain ⟨a, η, hη, e⟩ := (δ s).exists_preimage_theta_up_to_phase hM h₂ b
        exact ⟨a, by rwa [e _ (IsSiegelReduced3.siegelProof hξ), norm_mul, hη, one_mul]⟩
      compact := fun t => ⟨_, is_compact_period_preimage hMkNe (isCompact_reduced_bounded_trace g t), fun ξ hξ => hξ.1.siegelProof,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      phaseBound := fun s ξ hξ u v hd => by
        refine eq_zero_of_period_matrix_eq_zero hMkNe (IsSiegelReduced3.eq_zero_of_product_deriv_proportional hξ hL (period_matrix_is_symm v) (c := u) fun b => ?_)
        obtain ⟨a, η, hη, e⟩ := (δ s).exists_preimage_theta_up_to_phase hM h₂ b
        have hEtaNe : η ≠ 0 := norm_ne_zero_iff.1 (hη.trans_ne one_ne_zero)
        have line : ContinuousAt (fun t : ℂ => ξ + t • v) 0 := by fun_prop
        have hEventually : ∀ᶠ t : ℂ in 𝓝 0, CellAssignment (periodMatrixOfCoords (M * k) (ξ + t • v)) :=
          line.eventually (isOpen_siegel_coords2.mem_nhds (by simpa using IsSiegelReduced3.siegelProof hξ))
        have k := (hd a).const_mul η⁻¹
        rw [e _ (IsSiegelReduced3.siegelProof hξ), mul_left_comm u, inv_mul_cancel_left₀ hEtaNe] at k
        refine k.congr_of_eventuallyEq (hEventually.mono fun t ht => ?_)
        simp only [e _ ht, inv_mul_cancel_left₀ hEtaNe, ← period_matrix_add_smul] }
  by_cases hPos22 : ∃ Ω : Matrix (Fin g) (Fin g) ℂ, CellAssignment Ω
  swap
  · exact ⟨1, Polynomial.monic_one, fun d hd => (hPos22 ⟨_, hd⟩).elim⟩
  obtain ⟨Ω, hPos22⟩ := hPos22
  obtain ⟨γ, hγ, -⟩ := exists_change_of_forward_steps g Ω Ω hPos22 .refl
  obtain ⟨s, -⟩ := all γ hγ
  have back (Ω) (hPos22 : CellAssignment Ω) : ∃ ξ, CellAssignment (periodMatrixOfCoords (M * k) ξ) ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ a, thetaChar Ω a = c * (δ s).transformedJets (periodMatrixOfCoords (M * k) ξ) a none := by
    obtain ⟨W, hW, h⟩ := (mod s).1 Ω hPos22
    obtain ⟨ξ, rfl⟩ := exists_period_coords_of_is_symm hMkNe hW.1
    exact ⟨ξ, hW, h.theta_char_eq_scaled_transform hW⟩
  obtain ⟨χ, hχ, hChiSpec⟩ := exists_nonvanishing_quarter_cover theta_first_jet_translation_law exists_nonzero_theta_level_two hM h₄ hPos22
  have decay : X.HasBaseDecay χ (Real.pi / (32 * (g + 1).factorial)) := by
    refine ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩
    obtain ⟨c, hc⟩ := (δ t).exists_mapped_quarter_representative hχ
    refine ⟨c, le_trans (le_of_eq ?_) (IsSiegelReduced3.theta_norm_le_of_quarter_class hξ hc)⟩
    change ‖(δ t).transformedJets _ _ none‖ = _
    rw [ThetaCharTransformation.transformedJets, norm_mul, (δ t).norm_phase, one_mul, (theta_first_jet_translation_law g _ (IsSiegelReduced3.siegelProof hξ) _).1]
  refine (X.scaled_form_is_integral one_ne_zero decay (by positivity) s ?_ r).transfer MvPolynomial.X fun d hd => ?_
  · obtain ⟨ξ, hξ, c, -, e⟩ := back Ω hPos22
    exact ⟨ξ, hξ, fun a => right_ne_zero_of_mul (e _ ▸ hChiSpec a)⟩
  · obtain ⟨ξ, hξ, c, hc, e⟩ := back d.1 hd
    refine ⟨(ξ, d.2 * Units.mk0 c hc), hξ, ?_, fun a => ?_⟩
    · simp only [X, thetaNullValue, e, pow_one, Units.val_mul, Units.val_mk0, mul_assoc]
    · simp only [X, thetaNullValue, e, aeval_X, Units.val_mul, Units.val_mk0, mul_assoc]

end PeriodLatticeRealization
