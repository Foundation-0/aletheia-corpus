/- Reading edition
Bounds multiplicity times the volume of parameters admitting regular preimages when
selected target coordinates vary continuously and the remaining coordinates are fixed.
-/

import Mathlib
import P.AdditionalResults.R.RegularFibresUnderCoordinateReplacement
import P.AdditionalResults.F.FixedSliceMultiplicityVolumeBound

set_option autoImplicit false

namespace GrowthBounds.RegularZeroBounds

open EffectiveZilberPink.K EffectiveZilberPink.K.ChartCalculus EffectiveZilberPink.K.AdjointBasics EffectiveZilberPink.K.FrameStability Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ BaseIndex2 μ ι : Type} [Fintype κ] [Fintype BaseIndex2] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

variable [FiniteDimensional ℝ X]

variable [Fintype ι] [Nonempty ι] {C : LocalAlgebraicChart X} {M K : ℕ} {ξ : X → X →L[ℝ] X} {l : X → μ → ℝ} {B : Set (μ → ℝ)} {ψ : ι → X → ℝ}

theorem regular_fiber_multiplicity_bound [DecidableEq BaseIndex2] (hB : IsOpen B) (hd : finrank ℝ X = finrank ℝ (BaseIndex2 ⊕ μ → ℝ)) {g : (μ → ℝ) → BaseIndex2 → ℝ}
    (hg : Continuous g) (S : Finset BaseIndex2) {b : ℕ → ℕ} (hMono21 : Monotone b) (hC : AdmissibleFrame C M ξ) (hb : HasZeroCountBound C b)
    (h : ChartDerivativeBounds C M ξ l B ψ K) (h2 : 2 ≤ M) (hM : finrank ℝ X ≤ M) {H : X → BaseIndex2 → ℝ} (hH : ∀ i, ArithmeticCompatibleForms C M fun x => H x i)
    (s : BaseIndex2 → ℝ) :
    N * volume {n | n ∈ B ∧ Sum.elim (S.piecewise (g n) s) n ∈ valuesWithManyRegularPreimages C.U (fun x => Sum.elim (H x) (l x)) N} ≤
      ((Fintype.card ι * K * (2 * K)) ^ Fintype.card μ * b ((4 * finrank ℝ X + 4) ^ S.card * M) : ℕ) := by
  classical
  induction S using Finset.induction_on generalizing C M b H s with
  | empty =>
    simpa only [Finset.piecewise_empty, Finset.card_empty, pow_zero, one_mul] using
      fixed_slice_mul_volume_le hC.smooth (subring_counting_of_zero_count_bound hC.smooth hb M hM) h hB hd hH s
  | insert a S ha ih =>
  obtain ⟨m, m1, hmSpec⟩ := h.exists_injective_frame
  have cH := cont_diff_on_of_poly_map hC.smooth (degree_bound_of_coord_bounds hH)
  have c1 := contDiffOn_sum_elim cH h.cd
  have hd' : finrank ℝ X = finrank ℝ ((BaseIndex2 → ℝ) × (μ → ℝ)) := by simp [hd]
  obtain ⟨J, hJSpec, hJSum⟩ := ((adjoint_pairs_proof X C).2.2.1 _ (M + M) (fun x => ((fderiv ℝ H x).prod
    ((m x).comp (fderiv ℝ l x))).comp (ξ x)) fun e => poly_map_prod (poly_map_fderiv_frame adjoint_pairs_proof hC (degree_bound_of_coord_bounds hH) e)
      (poly_map_mono_degree (hmSpec e) (M.le_add_right M))).1 hd'.symm
  have hDomainEq : (C.localize J).U = weightedSimplex C.U fun x => Sum.elim (H x) (l x) := Set.ext fun x => and_congr_right fun hx => by
    have e := fderiv_sum_elim ((cH.differentiableOn one_ne_zero).differentiableAt (hC.smooth.1.mem_nhds hx))
      ((h.cd.differentiableOn one_ne_zero).differentiableAt (hC.smooth.1.mem_nhds hx))
    rw [hJSum, ContinuousLinearMap.coe_comp', Bijective.of_comp_iff _ (hC.bij x hx)]
    refine ⟨fun u ζ η v => u.1 ?_, fun u => bijective_of_injective_finrank_eq hd' fun ζ η v => u ?_⟩
    · rw [e, e, Sum.elim_eq_iff] at v
      exact Prod.ext v.1 (congrArg (m x) v.2)
    · rw [e, e]
      exact congrArg₂ Sum.elim (congrArg Prod.fst v) (m1 x hx (congrArg Prod.snd v))
  have hN := mass_normalized_level_invert hC hJSpec
  have le : M ≤ M + finrank ℝ X * (M + M) + 2 := by omega
  obtain ⟨ρ, p1, -, p2⟩ := hN.boundedCoannihilator
  have hLocalSpec5 := cont_diff_on_of_chart_fn hN.smooth p1
  have hL := hDomainEq ▸ local_diffeomorph_on_regular_locus hd hC.smooth.1 c1
  have hSmoothUpdate : ∀ i, ArithmeticCompatibleForms (C.localize J) (M + finrank ℝ X * (M + M) + 2) fun x => update (H x) a (ρ x) i := fun i => by
    by_cases e : i = a
    · simpa only [e, update_self] using p1
    · simpa only [update_of_ne e] using (chart_fn_of_invert J (hH i)).mono le
  have cl := h.cd.mono (show (C.localize J).U ⊆ C.U from fun _ h => h.1)
  have hContinuous : Continuous fun n => Sum.elim ((insert a S).piecewise (g n) s) n := continuous_pi (by
    rintro (i | i)
    · simp only [Sum.elim_inl, Finset.piecewise]
      split_ifs <;> fun_prop
    · exact continuous_apply i)
  let G : ℕ → Set (μ → ℝ) := fun k => B ∩ (fun n => Sum.elim ((insert a S).piecewise (g n) s) n) ⁻¹'
    valuesWithManyRegularPreimages ((C.localize J).U ∩ ρ ⁻¹' Iio k) (fun x => Sum.elim (H x) (l x)) N
  have mG : Monotone G := fun k k' u n ⟨v, Z, hOneLeZ2, dvd_of_hat_eq_zero⟩ => ⟨v, Z, hOneLeZ2, fun x hx => ⟨⟨⟨(dvd_of_hat_eq_zero x hx).1.1.1,
    preimage_mono (Iio_subset_Iio (Nat.cast_le.2 u)) (dvd_of_hat_eq_zero x hx).1.1.2⟩, (dvd_of_hat_eq_zero x hx).1.2⟩, (dvd_of_hat_eq_zero x hx).2⟩⟩
  refine (mul_le_mul_right (measure_mono (t := ⋃ k, G k) fun n hn => ?_) _).trans ?_
  · obtain ⟨v, Z, hOneLeZ2, dvd_of_hat_eq_zero⟩ := hn
    obtain ⟨c, hc⟩ := (Z.finite_toSet.image ρ).bddAbove
    obtain ⟨k, hk⟩ := exists_nat_gt c
    exact mem_iUnion.2 ⟨k, v, Z, hOneLeZ2, fun x hx => ⟨⟨⟨hDomainEq.ge (dvd_of_hat_eq_zero x hx).1, (hc ⟨x, hx, rfl⟩).trans_lt hk⟩, (dvd_of_hat_eq_zero x hx).1.2⟩,
      (dvd_of_hat_eq_zero x hx).2⟩⟩
  rw [mG.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun k => ?_
  have hGOpen : IsOpen (G k) := hB.inter ((isOpen_regular_multiplicity_set hd (hLocalSpec5.continuousOn.isOpen_inter_preimage hL.1 isOpen_Iio)
    (hL.2.1.mono inter_subset_left)).preimage hContinuous)
  obtain ⟨R, r1, r2⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (s := Ioo (k : ℝ) (k + 1)) (by simp)
    (ae_restrict_of_ae ((Measure.ae_ae_comm (μ := volume) (ν := volume) (p := fun n R => n ∈ G k → R ∈ Ioo (k : ℝ) (k + 1) →
      update (Sum.elim ((insert a S).piecewise (g n) s) n) (.inl a) R ∈ valuesWithManyRegularPreimages (C.localize J).U
        (fun x => Sum.elim (update (H x) a (ρ x)) (l x)) N)
      ((hGOpen.preimage continuous_fst).measurableSet.imp ((isOpen_Ioo.preimage continuous_snd).measurableSet.imp
        ((isOpen_regular_multiplicity_set hd hL.1 (contDiffOn_sum_elim (cont_diff_on_of_poly_map hN.smooth (degree_bound_of_coord_bounds hSmoothUpdate)) cl)).preimage
          ((hContinuous.comp continuous_fst).update _ continuous_snd)).measurableSet))).1
      (Eventually.of_forall fun n => eventually_imp_distrib_left.2 fun hn => by
        simpa only [Sum.update_elim_inl] using ae_regular_fibre_update_of_sublevel hL hLocalSpec5 p2 (.inl a) hn.2)))
  refine le_trans (mul_le_mul_right (measure_mono_ae (r2.mono fun n u hn => ?_)) _)
    ((ih (b := fun M' => b (M' + finrank ℝ X * (M + M) + 3)) (fun _ _ u => hMono21 (by omega)) hN (zero_count_bound_invert hC.smooth hJSpec hb)
      ⟨cl, ⟨m, fun x hx => m1 x hx.1, fun e φ => (chart_fn_of_invert J (hmSpec e φ)).mono le⟩, fun j => (chart_fn_of_invert J (h.right_base_of_compatible_forms j)).mono le,
        fun x hx => h.hLocalBound26 x hx.1⟩ (h2.trans le) (hM.trans le) hSmoothUpdate (update s a R)).trans
      (Nat.cast_le.2 (Nat.mul_le_mul_left _ (hMono21 ?_))))
  · have := u hn r1
    refine ⟨hn.1, ?_⟩
    rwa [Sum.update_elim_inl, Finset.piecewise_insert, update_idem, Finset.update_piecewise_of_notMem _ _ _ ha] at this
  · rw [Finset.card_insert_of_notMem ha, pow_succ, mul_assoc]
    have : 1 ≤ (4 * finrank ℝ X + 4) ^ S.card := Nat.one_le_pow _ _ (by omega)
    generalize (4 * finrank ℝ X + 4) ^ S.card = w at *
    calc _ ≤ w * (M + finrank ℝ X * (M + M) + 2) + w * (finrank ℝ X * (M + M) + 3) :=
          (add_assoc _ _ _).le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ this) _)
      _ ≤ _ := (mul_add _ _ _).ge.trans (Nat.mul_le_mul_left _ (by nlinarith))

end GrowthBounds.RegularZeroBounds
