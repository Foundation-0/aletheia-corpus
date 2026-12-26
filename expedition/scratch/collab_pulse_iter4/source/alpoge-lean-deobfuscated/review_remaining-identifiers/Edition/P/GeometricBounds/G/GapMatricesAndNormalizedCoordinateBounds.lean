/- Reading edition
Uses gap indices, invertible coefficient matrices, and bounded determinants and adjugates
to control normalized filtration coordinates near a puncture.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs

noncomputable section

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)

namespace normalized_coordinate_bounds

def boundedStepPoints (P : Type) : Subalgebra ℂ (P → ℂ) where
  carrier := {f | ∃ M, ∀ p, ‖f p‖ ≤ M}
  mul_mem' := by
    rintro f h ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M * N, fun p => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hM p) (hN p) (norm_nonneg _) ((norm_nonneg _).trans (hM p))
  add_mem' := by
    rintro f h ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, fun p => (norm_add_le _ _).trans (add_le_add (hM p) (hN p))⟩
  algebraMap_mem' := fun c => ⟨‖c‖, fun p => by simp⟩

def coeffDefect {g : ℕ} (C : SaturatedFiltration ℂ g) (q l : ℕ) : ℂ := (if l = q then 1 else 0) - (C.f l).coeff (-(q : ℤ))

theorem eta_coeff_eq_gap_pairing {g : ℕ} (C : SaturatedFiltration ℂ g) (a : Fin g) (l : ℕ) (hl : 1 ≤ l) :
    (gapDifferential C a).coeff ((l : ℤ) - 1) = coeffDefect C (nthGap C a) l := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  rw [this, gapDifferential, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  rfl

theorem sum_coeff_mul_defect_eq_zero (hFiltrationSpan : StandardFiltrationSpan) {g : ℕ} (C : SaturatedFiltration ℂ g) (hC : C.IsStandard) (y : ℂ⸨X⸩) (hy : y ∈ C.ring)
    (k : ℕ) (hk : ∀ n < -(k : ℤ), y.coeff n = 0) (q : ℕ) :
    ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * coeffDefect C q l = 0 := by
  have h := (hFiltrationSpan g ℂ C hC).2.1 y hy k hk
  have hq : y.coeff (-(q : ℤ)) =
      ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * (C.f l).coeff (-(q : ℤ)) := by
    conv_lhs => rw [h]
    rw [HahnSeries.coeff_sum]
    simp [HahnSeries.coeff_smul]
  simp only [coeffDefect, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ← hq]
  split_ifs with hq'
  · ring
  · rw [hk (-(q : ℤ)) (by simp at hq'; omega)]
    ring

theorem basis_change_trans (hEmbeddings4 : Genus2.ScaledAutoGroupoidProperties) {g : ℕ} {C C' C'' : SaturatedFiltration ℂ g} {μ ν : ℂˣ}
    {Φ Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h1 : C.EquivariantBasisChanges C' μ Φ) (h2 : C'.EquivariantBasisChanges C'' ν Ψ) :
    C.EquivariantBasisChanges C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((hEmbeddings4 ℂ).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

theorem basis_change_symm (hEmbeddings4 : Genus2.ScaledAutoGroupoidProperties) {g : ℕ} {C C' : SaturatedFiltration ℂ g} {μ : ℂˣ}
    {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h1 : C.EquivariantBasisChanges C' μ Φ) : C'.EquivariantBasisChanges C μ⁻¹ Φ.symm := by
  refine ⟨(((hEmbeddings4 ℂ).2 μ).2 Φ h1.1).1, ?_⟩
  rw [← h1.2, Subalgebra.map_map]
  have : ((Φ.symm : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩).comp (Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩)) = AlgHom.id ℂ ℂ⸨X⸩ :=
    AlgHom.ext fun x => Φ.symm_apply_apply x
  rw [this, Subalgebra.map_id]

theorem coeff_at_gap_eq_zero (hFiltrationSpan : StandardFiltrationSpan) {g : ℕ} (C : SaturatedFiltration ℂ g) (hC : C.IsStandard) (hE : C.IsAdmissibleZeta)
    (z : ℂ⸨X⸩) (hz : z ∈ C.ring) (k : ℕ) (hk : ∀ n < -(k : ℤ), z.coeff n = 0) (hkMem13 : k ∈ C.order_nonpos_and_gap_encard_eq) :
    z.coeff (-(k : ℤ)) = 0 := by
  have h := (hFiltrationSpan g ℂ C hC).2.1 z hz k hk
  rw [h, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [HahnSeries.coeff_smul]
  rcases eq_or_ne j k with rfl | hjk
  · rw [hC.zero j hkMem13]; simp
  · have hj' : j < k := by simp at hj; omega
    have : (C.f j).coeff (-(k : ℤ)) = C.c j (-(k : ℤ) + j) := by simp [SaturatedFiltration.c]
    rw [this, hE j _ (by omega)]; simp

end normalized_coordinate_bounds

namespace normalized_coordinate_bounds

theorem gap_indices_image_and_injective (hWeightNorm3 : FormRepresentationInput) {g : ℕ} (C : SaturatedFiltration ℂ g) (hC : C.IsStandard) :
    C.order_nonpos_and_gap_encard_eq = Finset.univ.image (nthGap C) ∧ Function.Injective (nthGap C) := by
  obtain ⟨-, hmono, hrange⟩ := (hWeightNorm3 g C hC).2.2.1
  refine ⟨?_, hmono.injective⟩
  ext l
  have := congrArg (l ∈ ·) hrange
  simp only [Set.mem_range, Finset.mem_coe] at this
  simp [this]

theorem gaps_eq_of_basis_change_and_ring_eq (hFiltrationSpan : StandardFiltrationSpan) (hEmbeddings4 : Genus2.ScaledAutoGroupoidProperties) {g : ℕ} {C C' E : SaturatedFiltration ℂ g} {μ : ℂˣ}
    {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hStandard16 : C.IsStandard) (hCe : C.IsAdmissibleZeta) (hiso : C.EquivariantBasisChanges C' μ Φ)
    (hStandard17 : E.IsStandard) (hAdmissible76 : E.IsAdmissibleZeta) (hRingEq4 : E.ring = C'.ring) : E.order_nonpos_and_gap_encard_eq = C.order_nonpos_and_gap_encard_eq := by
  have hsub : C.order_nonpos_and_gap_encard_eq ⊆ E.order_nonpos_and_gap_encard_eq := by
    intro k hk
    by_contra hk'
    have hy : E.f k ∈ C'.ring := hRingEq4 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hiso.2] at hy
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hy
    have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
      have := hAdmissible76 k (n + k) (by omega)
      simpa [SaturatedFiltration.c] using this
    have hch := (((hEmbeddings4 ℂ).2 μ).2 Φ hiso.1).1 (-(k : ℤ)) (E.f k) hyk
    have hzs : Φ.symm (E.f k) = z := by
      rw [← hzy]; exact Φ.symm_apply_apply z
    rw [hzs] at hch
    have h1 : (E.f k).coeff (-(k : ℤ)) = 1 := by
      rw [hStandard17.coeffSingle k hk' k hk']; simp
    have h0 := coeff_at_gap_eq_zero hFiltrationSpan C hStandard16 hCe z hz k hch.1 hk
    rw [hch.2, h1, mul_one] at h0
    exact Units.ne_zero _ h0
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hStandard17.card, hStandard16.card])).symm

theorem nongap_coeff_sum_eq_gap_sum_add {g : ℕ} (E : SaturatedFiltration ℂ g) (hStandard17 : E.IsStandard) (hAdmissible76 : E.IsAdmissibleZeta) (weights19 : Fin g → ℕ)
    (hG : E.order_nonpos_and_gap_encard_eq = Finset.univ.image weights19) (hinj : Function.Injective weights19) (k : ℕ) (hk : k ∉ E.order_nonpos_and_gap_encard_eq)
    (F : ℕ → ℂ) : ∑ l ∈ Finset.range (k + 1), (E.f k).coeff (-(l : ℤ)) * F l =
      F k + ∑ b, (E.f k).coeff (-(weights19 b : ℤ)) * F (weights19 b) := by
  have h1 : ∀ l ∈ Finset.range (k + 1), (E.f k).coeff (-(l : ℤ)) * F l =
      (if l = k then F l else 0) + (if l ∈ E.order_nonpos_and_gap_encard_eq then (E.f k).coeff (-(l : ℤ)) * F l else 0) := by
    intro l _
    by_cases hl : l ∈ E.order_nonpos_and_gap_encard_eq
    · have : l ≠ k := by rintro rfl; exact hk hl
      simp [hl, this]
    · rw [hStandard17.coeffSingle k hk l hl]
      by_cases hlk : l = k
      · subst hlk; simp [hl]
      · simp [hl, hlk]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range (k + 1)) k F,
    if_pos (by simp), ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_subset (s₂ := E.order_nonpos_and_gap_encard_eq) (fun l hl => (Finset.mem_filter.1 hl).2)]
  · rw [hG, Finset.sum_image (fun a _ b _ h => hinj h)]
  · intro l hl hl'
    have hlk : k < l := by
      by_contra h
      exact hl' (Finset.mem_filter.2 ⟨by simp; omega, hl⟩)
    have := hAdmissible76 k (-(l : ℤ) + k) (by omega)
    simp only [SaturatedFiltration.c] at this
    rw [show -(l : ℤ) + k - k = -(l : ℤ) by ring] at this
    rw [this, zero_mul]

theorem nongap_coeff_change_of_basis (hFiltrationSpan : StandardFiltrationSpan) {g : ℕ} (E C' : SaturatedFiltration ℂ g) (hStandard17 : E.IsStandard) (hAdmissible76 : E.IsAdmissibleZeta)
    (hC' : C'.IsStandard) (hRingEq4 : E.ring = C'.ring) (weights19 : Fin g → ℕ)
    (hG : E.order_nonpos_and_gap_encard_eq = Finset.univ.image weights19) (hinj : Function.Injective weights19) (k : ℕ) (hk : k ∉ E.order_nonpos_and_gap_encard_eq)
    (n : ℤ) : (E.f k).coeff n =
      (C'.f k).coeff n + ∑ b, (E.f k).coeff (-(weights19 b : ℤ)) * (C'.f (weights19 b)).coeff n := by
  have hy : E.f k ∈ C'.ring := hRingEq4 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
  have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
    have := hAdmissible76 k (n + k) (by omega)
    simpa [SaturatedFiltration.c] using this
  have h := (hFiltrationSpan g ℂ C' hC').2.1 _ hy k hyk
  conv_lhs => rw [h]
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  exact nongap_coeff_sum_eq_gap_sum_add E hStandard17 hAdmissible76 weights19 hG hinj k hk _

theorem gap_pairing_relation_of_nongap (hFiltrationSpan : StandardFiltrationSpan) {g : ℕ} (E C' : SaturatedFiltration ℂ g) (hStandard17 : E.IsStandard) (hAdmissible76 : E.IsAdmissibleZeta)
    (hC' : C'.IsStandard) (hRingEq4 : E.ring = C'.ring) (weights19 : Fin g → ℕ)
    (hG : E.order_nonpos_and_gap_encard_eq = Finset.univ.image weights19) (hinj : Function.Injective weights19) (k : ℕ) (hk : k ∉ E.order_nonpos_and_gap_encard_eq)
    (q : ℕ) : coeffDefect C' q k + ∑ b, (E.f k).coeff (-(weights19 b : ℤ)) * coeffDefect C' q (weights19 b) = 0 := by
  have hy : E.f k ∈ C'.ring := hRingEq4 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
  have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
    have := hAdmissible76 k (n + k) (by omega)
    simpa [SaturatedFiltration.c] using this
  rw [← nongap_coeff_sum_eq_gap_sum_add E hStandard17 hAdmissible76 weights19 hG hinj k hk]
  exact sum_coeff_mul_defect_eq_zero hFiltrationSpan C' hC' _ hy k hyk q

theorem gap_coeff_defect_det_ne_zero (hFiltrationSpan : StandardFiltrationSpan) (hWeightNorm3 : FormRepresentationInput) {g : ℕ} (E C' : SaturatedFiltration ℂ g) (hStandard17 : E.IsStandard)
    (hAdmissible76 : E.IsAdmissibleZeta) (hC' : C'.IsStandard) (hRingEq4 : E.ring = C'.ring) (weights19 : Fin g → ℕ)
    (hG : E.order_nonpos_and_gap_encard_eq = Finset.univ.image weights19) (hinj : Function.Injective weights19) :
    (Matrix.of fun a b : Fin g => coeffDefect C' (nthGap C' a) (weights19 b)).det ≠ 0 := by
  intro hSumEq54
  obtain ⟨c, hc0, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hSumEq54
  set ω : ℕ → ℂ := fun l => ∑ a, c a * coeffDefect C' (nthGap C' a) l with hω
  have hOmegaZero : ∀ b, ω (weights19 b) = 0 := fun b => by
    have := congrFun hcM b
    simpa [Matrix.vecMul, dotProduct, hω] using this
  have hOmegaAll : ∀ l, ω l = 0 := by
    intro l
    by_cases hl : l ∈ E.order_nonpos_and_gap_encard_eq
    · rw [hG] at hl
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hl
      exact hOmegaZero b
    · have h := fun a => gap_pairing_relation_of_nongap hFiltrationSpan E C' hStandard17 hAdmissible76 hC' hRingEq4 weights19 hG hinj l hl (nthGap C' a)
      have hsum : ∑ a, c a * (coeffDefect C' (nthGap C' a) l +
          ∑ b, (E.f l).coeff (-(weights19 b : ℤ)) * coeffDefect C' (nthGap C' a) (weights19 b)) = 0 := by
        simp [h]
      rw [show (∑ a, c a * (coeffDefect C' (nthGap C' a) l +
          ∑ b, (E.f l).coeff (-(weights19 b : ℤ)) * coeffDefect C' (nthGap C' a) (weights19 b))) =
          ω l + ∑ b, (E.f l).coeff (-(weights19 b : ℤ)) * ω (weights19 b) by
        simp only [hω, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring] at hsum
      simpa [hOmegaZero] using hsum
  apply hc0
  funext a'
  have hMemCorner : nthGap C' a' ∈ C'.order_nonpos_and_gap_encard_eq := by
    rw [(gap_indices_image_and_injective hWeightNorm3 C' hC').1]; simp
  have := hOmegaAll (nthGap C' a')
  simp only [hω, coeffDefect, hC'.zero _ hMemCorner, HahnSeries.coeff_zero, sub_zero] at this
  have hInj := (gap_indices_image_and_injective hWeightNorm3 C' hC').2
  simpa [hInj.eq_iff, eq_comm] using this

end normalized_coordinate_bounds

namespace normalized_coordinate_bounds

open scoped Matrix

theorem coeff_eq_adjugate_sum_of_basis_change (hFiltrationSpan : StandardFiltrationSpan) (hWeightNorm3 : FormRepresentationInput) (hEmbeddings4 : Genus2.ScaledAutoGroupoidProperties) (hEnvInput : FieldBasisChangeAndExtension)
    (hNormalForm4 : BasisReduction) {g : ℕ} {C C' : SaturatedFiltration ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (hStandard16 : C.IsStandard) (hCe : C.IsAdmissibleZeta) (hiso : C.EquivariantBasisChanges C' μ Φ) (hStandard15 : C'.IsStandard)
    (q weights19 : Fin g → ℕ) (G : Finset ℕ) (hq : nthGap C' = q) (hp : nthGap C = weights19) (hGapsEq : C.order_nonpos_and_gap_encard_eq = G) :
    ∃ hSumEq54 : (Matrix.of fun a b : Fin g => coeffDefect C' (q a) (weights19 b)).det ≠ 0,
      ∃ (E : SaturatedFiltration ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩), E.IsStandard ∧ E.IsAdmissibleZeta ∧ E.order_nonpos_and_gap_encard_eq = G ∧
        C.EquivariantBasisChanges E (μ * Units.mk0 _ hSumEq54) Ψ ∧ (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        ∀ k (n : ℕ), k ∉ G → E.c k ((n + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => coeffDefect C' (q a) (weights19 b)).det ^ (n + 1) *
            C'.c k ((n + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => coeffDefect C' (q a) (weights19 b)).det ^ n *
            ∑ b, ((Matrix.of fun a b : Fin g => coeffDefect C' (q a) (weights19 b)).adjugate *ᵥ
              fun a => coeffDefect C' (q a) k) b * (C'.f (weights19 b)).coeff (((n + 1 : ℕ) : ℤ) - k) := by
  subst hq hp hGapsEq
  obtain ⟨standardEnv, hEnvSpec, hEnvMem, hFrame⟩ := (hEnvInput ℂ g C' 1 hStandard15).2.1 AlgEquiv.refl (hEmbeddings4 ℂ).1
  have hRingEq4 : standardEnv.ring = C'.ring := by
    rw [← hFrame.2]
    have : ((AlgEquiv.refl : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩) = AlgHom.id ℂ _ :=
      AlgHom.ext fun _ => rfl
    rw [this, Subalgebra.map_id]
  have hNormal := gaps_eq_of_basis_change_and_ring_eq hFiltrationSpan hEmbeddings4 hStandard16 hCe hiso hEnvSpec hEnvMem hRingEq4
  obtain ⟨hImage, hinj⟩ := gap_indices_image_and_injective hWeightNorm3 C hStandard16
  have hG : standardEnv.order_nonpos_and_gap_encard_eq = Finset.univ.image (nthGap C) := hNormal.trans hImage
  have hSumEq54 := gap_coeff_defect_det_ne_zero hFiltrationSpan hWeightNorm3 standardEnv C' hEnvSpec hEnvMem hStandard15 hRingEq4 (nthGap C) hG hinj
  set M := Matrix.of fun a b : Fin g => coeffDefect C' (nthGap C' a) (nthGap C b) with hMDef
  obtain ⟨E, hESpec, hStandard17, hECoeff, hEExpand, -, -, -, hex⟩ := (hNormalForm4 ℂ g standardEnv hEnvSpec).2.2.2.2.1 (Units.mk0 _ hSumEq54)
  have hIsoComp := basis_change_trans hEmbeddings4 (basis_change_trans hEmbeddings4 hiso hFrame) hEExpand
  rw [mul_one] at hIsoComp
  refine ⟨hSumEq54, E, _, hStandard17, hex hEnvMem, hECoeff.1.trans hNormal, hIsoComp, ?_, ?_, ?_, ?_⟩
  · intro k w hk
    rw [hECoeff.2, SaturatedFiltration.c, hEnvSpec.zero k (hNormal ▸ hk)]
    simp
  · intro k w hw
    rw [hECoeff.2, hEnvMem k w hw, mul_zero]
  · intro k hk
    rw [hECoeff.2, SaturatedFiltration.c]
    have := hEnvSpec.coeffSingle k (hNormal ▸ hk) k (hNormal ▸ hk)
    simp only [zero_sub, zpow_zero, Units.val_one, one_mul]
    rw [this, if_pos rfl]
  · intro k n hk
    have hkNotMem : k ∉ standardEnv.order_nonpos_and_gap_encard_eq := hNormal ▸ hk
    set x : Fin g → ℂ := fun b => (standardEnv.f k).coeff (-(nthGap C b : ℤ)) with hx
    set u : Fin g → ℂ := fun a => coeffDefect C' (nthGap C' a) k with hu
    have hSolve : M *ᵥ x = -u := by
      funext a
      have := gap_pairing_relation_of_nongap hFiltrationSpan standardEnv C' hEnvSpec hEnvMem hStandard15 hRingEq4 (nthGap C) hG hinj k hkNotMem (nthGap C' a)
      simp only [Matrix.mulVec, dotProduct, hMDef, Matrix.of_apply, Pi.neg_apply, hx, hu]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      rw [← this]
      congr 1
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hdx : M.det • x = -(M.adjugate *ᵥ u) := by
      rw [← Matrix.mulVec_neg, ← hSolve, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hECoeff.2, SaturatedFiltration.c, nongap_coeff_change_of_basis hFiltrationSpan standardEnv C' hEnvSpec hEnvMem hStandard15 hRingEq4 (nthGap C) hG hinj k hkNotMem]
    rw [Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_mk0]
    have hb : ∀ b, M.det * x b = -(M.adjugate *ᵥ u) b := fun b => by
      have := congrFun hdx b
      simpa using this
    rw [mul_add, pow_succ, Finset.mul_sum]
    have hsum : ∀ b ∈ Finset.univ, M.det ^ n * M.det * ((standardEnv.f k).coeff (-(nthGap C b : ℤ)) *
        (C'.f (nthGap C b)).coeff (((n + 1 : ℕ) : ℤ) - k)) =
        -(M.det ^ n * ((M.adjugate *ᵥ u) b * (C'.f (nthGap C b)).coeff (((n + 1 : ℕ) : ℤ) - k))) :=
      fun b _ => by
        have := hb b
        simp only [hx] at this
        linear_combination (M.det ^ n * (C'.f (nthGap C b)).coeff (((n + 1 : ℕ) : ℤ) - k)) * this
    rw [Finset.sum_congr rfl hsum, Finset.sum_neg_distrib, SaturatedFiltration.c, Finset.mul_sum]
    ring

end normalized_coordinate_bounds

namespace normalized_coordinate_bounds

open scoped Matrix

theorem gap_indices_eq_of_gaps_eq {g : ℕ} {C D : SaturatedFiltration ℂ g} (h : C.order_nonpos_and_gap_encard_eq = D.order_nonpos_and_gap_encard_eq) : nthGap C = nthGap D := by
  funext a
  simp only [nthGap, h]

theorem gap_det_eq_det_coeff_defect {g : ℕ} (C' C0 : SaturatedFiltration ℂ g) (h : ∀ b, 1 ≤ nthGap C0 b) :
    columnMinor C' C0 = (Matrix.of fun a b : Fin g => coeffDefect C' (nthGap C' a) (nthGap C0 b)).det := by
  unfold columnMinor
  congr 1
  ext a b
  simp only [Matrix.of_apply]
  exact eta_coeff_eq_gap_pairing C' a _ (h b)

theorem const_mem_bounded {P : Type} (c : ℂ) : (fun _ : P => c) ∈ boundedStepPoints P := ⟨‖c‖, fun _ => le_rfl⟩

theorem bounded_finset_sum4 {P ι : Type} (s : Finset ι) (f : ι → P → ℂ) (h : ∀ i ∈ s, f i ∈ boundedStepPoints P) :
    (fun p => ∑ i ∈ s, f i p) ∈ boundedStepPoints P := by
  rw [← Finset.sum_fn]
  exact Subalgebra.sum_mem _ h

theorem finset_prod_mem_bounded {P ι : Type} (s : Finset ι) (f : ι → P → ℂ) (h : ∀ i ∈ s, f i ∈ boundedStepPoints P) :
    (fun p => ∏ i ∈ s, f i p) ∈ boundedStepPoints P := by
  rw [← Finset.prod_fn]
  exact Subalgebra.prod_mem _ h

theorem bounded_det_of_bounded_entries {P n : Type} [Fintype n] [DecidableEq n] (M : P → Matrix n n ℂ)
    (h : ∀ a b, (fun p => M p a b) ∈ boundedStepPoints P) : (fun p => (M p).det) ∈ boundedStepPoints P := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact bounded_finset_sum4 _ (fun σ p => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M p (σ i) i) fun σ _ =>
    (boundedStepPoints P).mul_mem (const_mem_bounded _) (finset_prod_mem_bounded _ (fun i p => M p (σ i) i) fun i _ => h _ _)

theorem adjugate_entry_mem_bounded {P n : Type} [Fintype n] [DecidableEq n] (M : P → Matrix n n ℂ)
    (h : ∀ a b, (fun p => M p a b) ∈ boundedStepPoints P) (i j : n) : (fun p => (M p).adjugate i j) ∈ boundedStepPoints P := by
  simp only [Matrix.adjugate_apply]
  apply bounded_det_of_bounded_entries
  intro a b
  by_cases hab : a = j
  · simp only [Matrix.updateRow_apply, hab, if_true]
    exact const_mem_bounded _
  · simp only [Matrix.updateRow_apply, hab, if_false]
    exact h a b

abbrev CoordinateFamily (ε : ℝ) : Type := {s : ℂ // s ∈ ball (0 : ℂ) ε ∧ s ≠ 0}

end normalized_coordinate_bounds

theorem normalized_coordinate_bounds : ScaledCoefficientBoundFromArithmetic := by
  intro e hWeightNorm3 g C C' μ j w hg hdisc hNhdsMem
  have hFiltrationSpan := e.coordinateData3
  have hEmbeddings4 := e.base2
  obtain ⟨r, hr, hdiff, hDisc⟩ := hdisc
  obtain ⟨ε₁, hε₁, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hNhdsMem
  set ε := min ε₁ (r / 2) with hEpsDef
  have hε : 0 < ε := lt_min hε₁ (by linarith)
  have hGoodPunct : ∀ s : ℂ, s ∈ ball (0 : ℂ) ε → s ≠ 0 → (C s).IsStandard ∧ (C s).IsAdmissibleZeta ∧ (C s).MatchedGenerated ∧
      (C s).order_nonpos_and_gap_encard_eq = (C 0).order_nonpos_and_gap_encard_eq ∧ ∃ Φ, (C s).EquivariantBasisChanges (C' s) (μ s) Φ :=
    fun s hs hs0 => hsub ⟨ball_subset_ball (min_le_left _ _) hs, hs0⟩
  have hBallSub : ∀ s ∈ ball (0 : ℂ) ε, s ∈ ball (0 : ℂ) r := fun s hs =>
    ball_subset_ball ((min_le_right _ _).trans (by linarith)) hs
  have hClosedBall : ∀ s ∈ ball (0 : ℂ) ε, s ∈ closedBall (0 : ℂ) (r / 2) := fun s hs =>
    ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hs)
  have hs0 : ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε ∧ ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
    constructor
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · exact_mod_cast (show (ε / 2 : ℝ) ≠ 0 by positivity)
  set G := (C 0).order_nonpos_and_gap_encard_eq with hGEq2
  set q := nthGap (C' 0) with hqDef2
  set weights19 := nthGap (C 0) with hPointwiseDef
  have hWeightPos : ∀ b, 1 ≤ weights19 b := by
    obtain ⟨hv, -, -, hg0, -⟩ := hGoodPunct _ hs0.1 hs0.2
    intro b
    have hmem : nthGap (C ((ε / 2 : ℝ) : ℂ)) b ∈ (C ((ε / 2 : ℝ) : ℂ)).order_nonpos_and_gap_encard_eq := by
      rw [(normalized_coordinate_bounds.gap_indices_image_and_injective hWeightNorm3 _ hv).1]; simp
    rw [normalized_coordinate_bounds.gap_indices_eq_of_gaps_eq hg0] at hmem
    exact (hv.range _ hmem).1
  have hDetEq : ∀ s ∈ ball (0 : ℂ) r,
      columnMinor (C' s) (C 0) =
        (Matrix.of fun a b : Fin g => normalized_coordinate_bounds.coeffDefect (C' s) (q a) (weights19 b)).det := by
    intro s hs
    rw [normalized_coordinate_bounds.gap_det_eq_det_coeff_defect _ _ hWeightPos, normalized_coordinate_bounds.gap_indices_eq_of_gaps_eq (hDisc s hs).1]
  have hAnalytic19 : ∀ a b, AnalyticAt ℂ (fun s => normalized_coordinate_bounds.coeffDefect (C' s) (q a) (weights19 b)) 0 := by
    intro a b
    have : (fun s => normalized_coordinate_bounds.coeffDefect (C' s) (q a) (weights19 b)) = fun s =>
        (if weights19 b = q a then (1 : ℂ) else 0) - (C' s).c (weights19 b) (-(q a : ℤ) + weights19 b) := by
      funext s; simp [normalized_coordinate_bounds.coeffDefect, SaturatedFiltration.c]
    rw [this]
    exact analyticAt_const.sub ((hdiff _ _).analyticAt (ball_mem_nhds 0 hr))
  have hAnalytic : AnalyticAt ℂ
      (fun s =>
        (Matrix.of fun a b : Fin g => normalized_coordinate_bounds.coeffDefect (C' s) (q a) (weights19 b)).det) 0 := by
    simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    apply Finset.analyticAt_fun_sum
    intro σ _
    exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hAnalytic19 _ _)
  refine ⟨hAnalytic.congr (Filter.eventually_of_mem (ball_mem_nhds 0 hr)
    fun s hs => (hDetEq s hs).symm), ?_⟩
  have hcb : ∀ (l : ℕ) (n : ℤ), (fun p : normalized_coordinate_bounds.CoordinateFamily ε => (C' p.1).c l n) ∈
      normalized_coordinate_bounds.boundedStepPoints (normalized_coordinate_bounds.CoordinateFamily ε) := by
    intro l n
    have hcont : ContinuousOn (fun s => (C' s).c l n) (closedBall (0 : ℂ) (r / 2)) :=
      (hdiff l n).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun p => hB p.1 (hClosedBall _ p.2.1)⟩
  have hcf : ∀ (l : ℕ) (n : ℤ), (fun p : normalized_coordinate_bounds.CoordinateFamily ε => ((C' p.1).f l).coeff n) ∈
      normalized_coordinate_bounds.boundedStepPoints (normalized_coordinate_bounds.CoordinateFamily ε) := by
    intro l n
    have : (fun p : normalized_coordinate_bounds.CoordinateFamily ε => ((C' p.1).f l).coeff n) =
        fun p => (C' p.1).c l (n + l) := by
      funext p; simp [SaturatedFiltration.c]
    rw [this]
    exact hcb _ _
  have hCoeffMem : ∀ (q' l : ℕ),
      (fun p : normalized_coordinate_bounds.CoordinateFamily ε => normalized_coordinate_bounds.coeffDefect (C' p.1) q' l) ∈
      normalized_coordinate_bounds.boundedStepPoints (normalized_coordinate_bounds.CoordinateFamily ε) := fun q' l =>
    (normalized_coordinate_bounds.boundedStepPoints _).sub_mem (normalized_coordinate_bounds.const_mem_bounded _) (hcf _ _)
  have : Nonempty (normalized_coordinate_bounds.CoordinateFamily ε) := ⟨⟨_, hs0⟩⟩
  have hP : ∀ p : normalized_coordinate_bounds.CoordinateFamily ε,
      ∃ hSumEq54 : (Matrix.of fun a b : Fin g => normalized_coordinate_bounds.coeffDefect (C' p.1) (q a) (weights19 b)).det ≠ 0,
      ∃ (E : SaturatedFiltration ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩), E.IsStandard ∧ E.IsAdmissibleZeta ∧ E.order_nonpos_and_gap_encard_eq = G ∧
        (C p.1).EquivariantBasisChanges E (μ p.1 * Units.mk0 _ hSumEq54) Ψ ∧ (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        ∀ k (n : ℕ), k ∉ G → E.c k ((n + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => normalized_coordinate_bounds.coeffDefect (C' p.1) (q a) (weights19 b)).det ^ (n + 1) *
            (C' p.1).c k ((n + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => normalized_coordinate_bounds.coeffDefect (C' p.1) (q a) (weights19 b)).det ^ n *
            ∑ b, ((Matrix.of fun a b : Fin g =>
              normalized_coordinate_bounds.coeffDefect (C' p.1) (q a) (weights19 b)).adjugate.mulVec
              fun a => normalized_coordinate_bounds.coeffDefect (C' p.1) (q a) k) b *
                ((C' p.1).f (weights19 b)).coeff (((n + 1 : ℕ) : ℤ) - k) := fun p => by
    obtain ⟨hStandard16, hCe, -, hIso3, Φ, hΦ⟩ := hGoodPunct p.1 p.2.1 p.2.2
    exact normalized_coordinate_bounds.coeff_eq_adjugate_sum_of_basis_change hFiltrationSpan hWeightNorm3 hEmbeddings4 e.hNormalFormData e.hReduce hStandard16 hCe hΦ
      (hDisc p.1 (hBallSub _ p.2.1)).2 q weights19 G (normalized_coordinate_bounds.gap_indices_eq_of_gaps_eq (hDisc _ (hBallSub _ p.2.1)).1)
      (normalized_coordinate_bounds.gap_indices_eq_of_gaps_eq hIso3) hIso3
  choose hSumEq54 E Ψ hE using hP
  have hEntryMem : ∀ a b, (fun p : normalized_coordinate_bounds.CoordinateFamily ε =>
      (Matrix.of fun a b : Fin g => normalized_coordinate_bounds.coeffDefect (C' p.1) (q a) (weights19 b)) a b) ∈
      normalized_coordinate_bounds.boundedStepPoints (normalized_coordinate_bounds.CoordinateFamily ε) := fun a b => hCoeffMem _ _
  have hdm := normalized_coordinate_bounds.bounded_det_of_bounded_entries _ hEntryMem
  have hcMem : ∀ k (w : ℤ),
      (fun p => (E p).c k w) ∈ normalized_coordinate_bounds.boundedStepPoints (normalized_coordinate_bounds.CoordinateFamily ε) := by
    intro k w
    by_cases hk : k ∈ G
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.1 k w hk
      rw [this]; exact normalized_coordinate_bounds.const_mem_bounded 0
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.2.1 k w hw
      rw [this]; exact normalized_coordinate_bounds.const_mem_bounded 0
    · have : (fun p => (E p).c k 0) = fun _ => 1 := funext fun p => (hE p).2.2.2.2.2.2.1 k hk
      rw [this]; exact normalized_coordinate_bounds.const_mem_bounded 1
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, w = ((n + 1 : ℕ) : ℤ) := ⟨w.toNat - 1, by omega⟩
      have := funext fun p => (hE p).2.2.2.2.2.2.2 k n hk
      rw [this]
      refine (normalized_coordinate_bounds.boundedStepPoints _).sub_mem ((normalized_coordinate_bounds.boundedStepPoints _).mul_mem
        ((normalized_coordinate_bounds.boundedStepPoints _).pow_mem hdm _) (hcb _ _)) ((normalized_coordinate_bounds.boundedStepPoints _).mul_mem
        ((normalized_coordinate_bounds.boundedStepPoints _).pow_mem hdm _) (normalized_coordinate_bounds.bounded_finset_sum4 _ _ fun b _ =>
          (normalized_coordinate_bounds.boundedStepPoints _).mul_mem ?_ (hcf _ _)))
      simp only [Matrix.mulVec, dotProduct]
      exact normalized_coordinate_bounds.bounded_finset_sum4 _ _ fun a _ => (normalized_coordinate_bounds.boundedStepPoints _).mul_mem
        (normalized_coordinate_bounds.adjugate_entry_mem_bounded _ hEntryMem _ _) (hCoeffMem _ _)
  obtain ⟨C₀, hFamily, hHeight⟩ := e.family g (normalized_coordinate_bounds.CoordinateFamily ε) (normalized_coordinate_bounds.boundedStepPoints _) G E
    (fun p => ⟨(hE p).1, (hE p).2.2.1⟩) hcMem
  have hReduce2 : ∀ (D : SaturatedFiltration (normalized_coordinate_bounds.boundedStepPoints (normalized_coordinate_bounds.CoordinateFamily ε)) g) p k w,
      (D.map ((Pi.evalRingHom (fun _ => ℂ) p).comp (normalized_coordinate_bounds.boundedStepPoints _).val.toRingHom)).c k w =
        (D.c k w : normalized_coordinate_bounds.CoordinateFamily ε → ℂ) p := fun _ _ _ _ => rfl
  have hCZeroProp : C₀.IsAdmissibleZeta := fun k w hw => by
    apply Subtype.ext
    funext p
    have := (hE p).2.1 k w hw
    rw [← hHeight p, hReduce2] at this
    simpa using this
  have hSmallNe : (small g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hSmallUnit : IsUnit (small g : normalized_coordinate_bounds.boundedStepPoints (normalized_coordinate_bounds.CoordinateFamily ε)) := by
    rw [← map_natCast (algebraMap ℂ (normalized_coordinate_bounds.boundedStepPoints (normalized_coordinate_bounds.CoordinateFamily ε)))]
    exact (IsUnit.mk0 _ hSmallNe).map _
  obtain ⟨-, ⟨b, N, ⟨⟨-, hAbsNLe, hNLe, hNPos, hNData, -⟩, hNatCast, -⟩, -⟩, -⟩ :=
    e.normalForm (normalized_coordinate_bounds.boundedStepPoints (normalized_coordinate_bounds.CoordinateFamily ε)) g C₀ hg hSmallUnit hFamily hCZeroProp
  obtain ⟨B, hB⟩ : ∃ B, ∀ p, ‖(N.c j w : normalized_coordinate_bounds.CoordinateFamily ε → ℂ) p‖ ≤ B := (N.c j w).2
  refine ⟨B, ?_⟩
  filter_upwards [Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, subset_rfl⟩] with s hs
  obtain ⟨hs, hsNe⟩ := hs
  have hs0 : s ≠ 0 := hsNe
  set p : normalized_coordinate_bounds.CoordinateFamily ε := ⟨s, hs, hs0⟩ with hpDef
  rw [hDetEq s (hBallSub s hs)]
  refine ⟨hSumEq54 p, ?_⟩
  set ρ := (Pi.evalRingHom (fun _ => ℂ) p).comp
    (normalized_coordinate_bounds.boundedStepPoints (normalized_coordinate_bounds.CoordinateFamily ε)).val.toRingHom
  obtain ⟨Φ', hPhiSpec, hPhiEq⟩ := (((hEmbeddings4 (normalized_coordinate_bounds.boundedStepPoints (normalized_coordinate_bounds.CoordinateFamily ε))).2 1).2 hNPos
    hNData.1).2.2.1 ℂ ρ
  have hI := ((e.hReduce _ g C₀ hFamily).2.2.2.2.2.1 ℂ ρ).2.2.2.2 N 1 hNPos Φ' hAbsNLe hNData hPhiSpec hPhiEq
  rw [map_one, hHeight p] at hI
  obtain ⟨hRhoHom, -, hRhoMap, -, -⟩ := (e.hReduce _ g N hAbsNLe).2.2.2.2.2.1 ℂ ρ
  obtain ⟨hStandard16, hCe, hSpec, hIso3, -⟩ := hGoodPunct s hs hs0
  have hchain := normalized_coordinate_bounds.basis_change_trans hEmbeddings4 (hE p).2.2.2.1 hI
  obtain ⟨D, rootMap, hDSpec, hDs, hNondeg, -, -, hSumBound, hScoreEq⟩ :=
    (e.hReduce ℂ g (C s) hStandard16).2.2.2.2.1 (μ s * Units.mk0 _ (hSumEq54 p) * 1)
  have h1 := normalized_coordinate_bounds.basis_change_trans hEmbeddings4 (normalized_coordinate_bounds.basis_change_symm hEmbeddings4 hNondeg) hchain
  rw [inv_mul_cancel] at h1
  have hTagEq : (N.map ρ).order_nonpos_and_gap_encard_eq = D.order_nonpos_and_gap_encard_eq := by
    show N.order_nonpos_and_gap_encard_eq = D.order_nonpos_and_gap_encard_eq
    rw [hNLe, hDs.1, hIso3]
    exact (congrArg SaturatedFiltration.order_nonpos_and_gap_encard_eq (hHeight p)).trans (hE p).2.2.1
  have hNormalForm := ((e.normalForm ℂ g D hg (IsUnit.mk0 _ hSmallNe) hDSpec (hScoreEq hCe)).2.2 (N.map ρ) _ (hSumBound hSpec)
    hRhoHom (hRhoMap hNatCast) hTagEq h1).1
  have hc := hDs.2 j (w : ℤ)
  rw [← hNormalForm, hReduce2] at hc
  have hBp := hB p
  rw [hc] at hBp
  have hPowEq : (((μ s * Units.mk0 _ (hSumEq54 p) * 1) ^ (w : ℤ) : ℂˣ) : ℂ) =
      ((μ s : ℂ) *
        (Matrix.of fun a b : Fin g => normalized_coordinate_bounds.coeffDefect (C' s) (q a) (weights19 b)).det) ^ w := by
    rw [Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_mul, Units.val_mul, Units.val_one,
      mul_one,
      Units.val_mk0]
  rw [← hPowEq]
  exact hBp

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
