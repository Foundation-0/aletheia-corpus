/- Reading edition
Uses gap coefficient matrices, bounded adjugates and transport of point evaluations to
bound marked coordinates after scaling by a change of basis determinant.
-/

import P.GeometricBounds.C.CuspGrowthAndMarkedMassInterfaces

noncomputable section

namespace ArithmeticCore.MilnorWood2.StepBounds.Size2

open Set Filter Topology Metric
open Genus2 (small PowerConditionProperties)
open FiltrationDifferentials (columnMinor nthGap IsDifferentialGramMatrix)
open Genus2 (small PowerConditionProperties)
open FiltrationDifferentials (columnMinor nthGap IsDifferentialGramMatrix)

namespace det_scaled_point_bound_of_inputs

open Genus2 (SaturatedFiltration FieldBasisChangeAndExtension BasisReduction)
open LaurentBasics (StandardFiltrationSpan)
open FiltrationDifferentials (FormRepresentationInput gapDifferential)
open scoped LaurentSeries Matrix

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

def partitionEntropy {g : ℕ} (C : SaturatedFiltration ℂ g) (q l : ℕ) : ℂ := (if l = q then 1 else 0) - (C.f l).coeff (-(q : ℤ))

theorem eta_coeff_eq_dual_coeff {g : ℕ} (C : SaturatedFiltration ℂ g) (a : Fin g) (l : ℕ) (hl : 1 ≤ l) :
    (gapDifferential C a).coeff ((l : ℤ) - 1) = partitionEntropy C (nthGap C a) l := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  rw [this, gapDifferential, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  rfl

theorem sum_coeff_mul_dual_coeff_eq_zero (hStdSpan2 : StandardFiltrationSpan) {g : ℕ} (C : SaturatedFiltration ℂ g) (hC : C.IsStandard) (y : ℂ⸨X⸩) (hy : y ∈ C.ring)
    (k : ℕ) (hk : ∀ n < -(k : ℤ), y.coeff n = 0) (q : ℕ) :
    ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * partitionEntropy C q l = 0 := by
  have h := (hStdSpan2 g ℂ C hC).2.1 y hy k hk
  have hq : y.coeff (-(q : ℤ)) =
      ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * (C.f l).coeff (-(q : ℤ)) := by
    conv_lhs => rw [h]
    rw [HahnSeries.coeff_sum]
    simp [HahnSeries.coeff_smul]
  simp only [partitionEntropy, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ← hq]
  split_ifs with hq'
  · ring
  · rw [hk (-(q : ℤ)) (by simp at hq'; omega)]
    ring

theorem equivariant_basis_changes_trans2 (hBlockStep : Genus2.ScaledAutoGroupoidProperties) {g : ℕ} {C C' C'' : SaturatedFiltration ℂ g} {μ ν : ℂˣ}
    {Φ Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h1 : C.EquivariantBasisChanges C' μ Φ) (h2 : C'.EquivariantBasisChanges C'' ν Ψ) :
    C.EquivariantBasisChanges C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((hBlockStep ℂ).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

theorem equivariant_basis_changes_symm (hBlockStep : Genus2.ScaledAutoGroupoidProperties) {g : ℕ} {C C' : SaturatedFiltration ℂ g} {μ : ℂˣ}
    {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h1 : C.EquivariantBasisChanges C' μ Φ) : C'.EquivariantBasisChanges C μ⁻¹ Φ.symm := by
  refine ⟨(((hBlockStep ℂ).2 μ).2 Φ h1.1).1, ?_⟩
  rw [← h1.2, Subalgebra.map_map]
  have : ((Φ.symm : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩).comp (Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩)) = AlgHom.id ℂ ℂ⸨X⸩ :=
    AlgHom.ext fun x => Φ.symm_apply_apply x
  rw [this, Subalgebra.map_id]

theorem coeff_neg_gap_eq_zero_of_pole_bound (hStdSpan2 : StandardFiltrationSpan) {g : ℕ} (C : SaturatedFiltration ℂ g) (hC : C.IsStandard) (hE : C.IsAdmissibleZeta)
    (z : ℂ⸨X⸩) (hz : z ∈ C.ring) (k : ℕ) (hk : ∀ n < -(k : ℤ), z.coeff n = 0) (hkMem13 : k ∈ C.order_nonpos_and_gap_encard_eq) :
    z.coeff (-(k : ℤ)) = 0 := by
  have h := (hStdSpan2 g ℂ C hC).2.1 z hz k hk
  rw [h, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [HahnSeries.coeff_smul]
  rcases eq_or_ne j k with rfl | hjk
  · rw [hC.zero j hkMem13]; simp
  · have hj' : j < k := by simp at hj; omega
    have : (C.f j).coeff (-(k : ℤ)) = C.c j (-(k : ℤ) + j) := by simp [SaturatedFiltration.c]
    rw [this, hE j _ (by omega)]; simp


theorem gaps_eq_image_and_injective (hPlacement2 : FormRepresentationInput) {g : ℕ} (C : SaturatedFiltration ℂ g) (hC : C.IsStandard) :
    C.order_nonpos_and_gap_encard_eq = Finset.univ.image (nthGap C) ∧ Function.Injective (nthGap C) := by
  obtain ⟨-, hmono, hrange⟩ := (hPlacement2 g C hC).2.2.1
  refine ⟨?_, hmono.injective⟩
  ext l
  have := congrArg (l ∈ ·) hrange
  simp only [Set.mem_range, Finset.mem_coe] at this
  simp [this]

theorem gaps_eq_of_equivariant_ring_eq (hStdSpan2 : StandardFiltrationSpan) (hBlockStep : Genus2.ScaledAutoGroupoidProperties) {g : ℕ} {C C' E : SaturatedFiltration ℂ g} {μ : ℂˣ}
    {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hStandard16 : C.IsStandard) (hCe : C.IsAdmissibleZeta) (hiso : C.EquivariantBasisChanges C' μ Φ)
    (hEStd : E.IsStandard) (hAdmissible76 : E.IsAdmissibleZeta) (hRingEq4 : E.ring = C'.ring) : E.order_nonpos_and_gap_encard_eq = C.order_nonpos_and_gap_encard_eq := by
  have hsub : C.order_nonpos_and_gap_encard_eq ⊆ E.order_nonpos_and_gap_encard_eq := by
    intro k hk
    by_contra hk'
    have hy : E.f k ∈ C'.ring := hRingEq4 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hiso.2] at hy
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hy
    have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
      have := hAdmissible76 k (n + k) (by omega)
      simpa [SaturatedFiltration.c] using this
    have hch := (((hBlockStep ℂ).2 μ).2 Φ hiso.1).1 (-(k : ℤ)) (E.f k) hyk
    have hzs : Φ.symm (E.f k) = z := by
      rw [← hzy]; exact Φ.symm_apply_apply z
    rw [hzs] at hch
    have h1 : (E.f k).coeff (-(k : ℤ)) = 1 := by
      rw [hEStd.coeffSingle k hk' k hk']; simp
    have h0 := coeff_neg_gap_eq_zero_of_pole_bound hStdSpan2 C hStandard16 hCe z hz k hch.1 hk
    rw [hch.2, h1, mul_one] at h0
    exact Units.ne_zero _ h0
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hEStd.card, hStandard16.card])).symm

theorem sum_coeff_mul_eq_add_sum_gaps {g : ℕ} (E : SaturatedFiltration ℂ g) (hEStd : E.IsStandard) (hAdmissible76 : E.IsAdmissibleZeta) (weights21 : Fin g → ℕ)
    (hG : E.order_nonpos_and_gap_encard_eq = Finset.univ.image weights21) (hinj : Function.Injective weights21) (k : ℕ) (hk : k ∉ E.order_nonpos_and_gap_encard_eq)
    (F : ℕ → ℂ) : ∑ l ∈ Finset.range (k + 1), (E.f k).coeff (-(l : ℤ)) * F l =
      F k + ∑ b, (E.f k).coeff (-(weights21 b : ℤ)) * F (weights21 b) := by
  have h1 : ∀ l ∈ Finset.range (k + 1), (E.f k).coeff (-(l : ℤ)) * F l =
      (if l = k then F l else 0) + (if l ∈ E.order_nonpos_and_gap_encard_eq then (E.f k).coeff (-(l : ℤ)) * F l else 0) := by
    intro l _
    by_cases hl : l ∈ E.order_nonpos_and_gap_encard_eq
    · have : l ≠ k := by rintro rfl; exact hk hl
      simp [hl, this]
    · rw [hEStd.coeffSingle k hk l hl]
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

theorem coeff_eq_add_sum_gaps_of_ring_eq (hStdSpan2 : StandardFiltrationSpan) {g : ℕ} (E C' : SaturatedFiltration ℂ g) (hEStd : E.IsStandard) (hAdmissible76 : E.IsAdmissibleZeta)
    (hC' : C'.IsStandard) (hRingEq4 : E.ring = C'.ring) (weights21 : Fin g → ℕ)
    (hG : E.order_nonpos_and_gap_encard_eq = Finset.univ.image weights21) (hinj : Function.Injective weights21) (k : ℕ) (hk : k ∉ E.order_nonpos_and_gap_encard_eq)
    (n : ℤ) : (E.f k).coeff n =
      (C'.f k).coeff n + ∑ b, (E.f k).coeff (-(weights21 b : ℤ)) * (C'.f (weights21 b)).coeff n := by
  have hy : E.f k ∈ C'.ring := hRingEq4 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
  have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
    have := hAdmissible76 k (n + k) (by omega)
    simpa [SaturatedFiltration.c] using this
  have h := (hStdSpan2 g ℂ C' hC').2.1 _ hy k hyk
  conv_lhs => rw [h]
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  exact sum_coeff_mul_eq_add_sum_gaps E hEStd hAdmissible76 weights21 hG hinj k hk _

theorem dual_coeff_add_sum_gaps_eq_zero (hStdSpan2 : StandardFiltrationSpan) {g : ℕ} (E C' : SaturatedFiltration ℂ g) (hEStd : E.IsStandard) (hAdmissible76 : E.IsAdmissibleZeta)
    (hC' : C'.IsStandard) (hRingEq4 : E.ring = C'.ring) (weights21 : Fin g → ℕ)
    (hG : E.order_nonpos_and_gap_encard_eq = Finset.univ.image weights21) (hinj : Function.Injective weights21) (k : ℕ) (hk : k ∉ E.order_nonpos_and_gap_encard_eq)
    (q : ℕ) : partitionEntropy C' q k + ∑ b, (E.f k).coeff (-(weights21 b : ℤ)) * partitionEntropy C' q (weights21 b) = 0 := by
  have hy : E.f k ∈ C'.ring := hRingEq4 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
  have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
    have := hAdmissible76 k (n + k) (by omega)
    simpa [SaturatedFiltration.c] using this
  rw [← sum_coeff_mul_eq_add_sum_gaps E hEStd hAdmissible76 weights21 hG hinj k hk]
  exact sum_coeff_mul_dual_coeff_eq_zero hStdSpan2 C' hC' _ hy k hyk q

theorem det_ne_zero2 (hStdSpan2 : StandardFiltrationSpan) (hPlacement2 : FormRepresentationInput) {g : ℕ} (E C' : SaturatedFiltration ℂ g) (hEStd : E.IsStandard)
    (hAdmissible76 : E.IsAdmissibleZeta) (hC' : C'.IsStandard) (hRingEq4 : E.ring = C'.ring) (weights21 : Fin g → ℕ)
    (hG : E.order_nonpos_and_gap_encard_eq = Finset.univ.image weights21) (hinj : Function.Injective weights21) :
    (Matrix.of fun a b : Fin g => partitionEntropy C' (nthGap C' a) (weights21 b)).det ≠ 0 := by
  intro hDetNe57
  obtain ⟨c, hc0, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hDetNe57
  set ω : ℕ → ℂ := fun l => ∑ a, c a * partitionEntropy C' (nthGap C' a) l with hω
  have hOmegaZero : ∀ b, ω (weights21 b) = 0 := fun b => by
    have := congrFun hcM b
    simpa [Matrix.vecMul, dotProduct, hω] using this
  have hOmegaAll : ∀ l, ω l = 0 := by
    intro l
    by_cases hl : l ∈ E.order_nonpos_and_gap_encard_eq
    · rw [hG] at hl
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hl
      exact hOmegaZero b
    · have h := fun a => dual_coeff_add_sum_gaps_eq_zero hStdSpan2 E C' hEStd hAdmissible76 hC' hRingEq4 weights21 hG hinj l hl (nthGap C' a)
      have hsum : ∑ a, c a * (partitionEntropy C' (nthGap C' a) l +
          ∑ b, (E.f l).coeff (-(weights21 b : ℤ)) * partitionEntropy C' (nthGap C' a) (weights21 b)) = 0 := by
        simp [h]
      rw [show (∑ a, c a * (partitionEntropy C' (nthGap C' a) l +
          ∑ b, (E.f l).coeff (-(weights21 b : ℤ)) * partitionEntropy C' (nthGap C' a) (weights21 b))) =
          ω l + ∑ b, (E.f l).coeff (-(weights21 b : ℤ)) * ω (weights21 b) by
        simp only [hω, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring] at hsum
      simpa [hOmegaZero] using hsum
  apply hc0
  funext a'
  have hMemCorner : nthGap C' a' ∈ C'.order_nonpos_and_gap_encard_eq := by
    rw [(gaps_eq_image_and_injective hPlacement2 C' hC').1]; simp
  have := hOmegaAll (nthGap C' a')
  simp only [hω, partitionEntropy, hC'.zero _ hMemCorner, HahnSeries.coeff_zero, sub_zero] at this
  have hInj := (gaps_eq_image_and_injective hPlacement2 C' hC').2
  simpa [hInj.eq_iff, eq_comm] using this


theorem trivialAbelianVariety (hStdSpan2 : StandardFiltrationSpan) (hPlacement2 : FormRepresentationInput) (hBlockStep : Genus2.ScaledAutoGroupoidProperties) (hEnvInput : FieldBasisChangeAndExtension)
    (hBasisRed3 : BasisReduction) {g : ℕ} {C C' : SaturatedFiltration ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (hStandard16 : C.IsStandard) (hCe : C.IsAdmissibleZeta) (hiso : C.EquivariantBasisChanges C' μ Φ) (hCStd : C'.IsStandard)
    (q weights21 : Fin g → ℕ) (G : Finset ℕ) (hq : nthGap C' = q) (hp : nthGap C = weights21) (hGapsEq : C.order_nonpos_and_gap_encard_eq = G) :
    ∃ hDetNe57 : (Matrix.of fun a b : Fin g => partitionEntropy C' (q a) (weights21 b)).det ≠ 0,
      ∃ (E : SaturatedFiltration ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩), E.IsStandard ∧ E.IsAdmissibleZeta ∧ E.order_nonpos_and_gap_encard_eq = G ∧
        C'.EquivariantBasisChanges E (Units.mk0 _ hDetNe57) Ψ ∧
        (∀ y n, (Ψ y).coeff n = ((Units.mk0 _ hDetNe57 ^ n : ℂˣ) : ℂ) * y.coeff n) ∧
        (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        ∀ k (n : ℕ), k ∉ G → E.c k ((n + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => partitionEntropy C' (q a) (weights21 b)).det ^ (n + 1) *
            C'.c k ((n + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => partitionEntropy C' (q a) (weights21 b)).det ^ n *
            ∑ b, ((Matrix.of fun a b : Fin g => partitionEntropy C' (q a) (weights21 b)).adjugate *ᵥ
              fun a => partitionEntropy C' (q a) k) b * (C'.f (weights21 b)).coeff (((n + 1 : ℕ) : ℤ) - k) := by
  subst hq hp hGapsEq
  obtain ⟨standardEnv, hEnvSpec, hEnvMem, hFrame⟩ := (hEnvInput ℂ g C' 1 hCStd).2.1 AlgEquiv.refl (hBlockStep ℂ).1
  have hRingEq4 : standardEnv.ring = C'.ring := by
    rw [← hFrame.2]
    have : ((AlgEquiv.refl : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩) = AlgHom.id ℂ _ :=
      AlgHom.ext fun _ => rfl
    rw [this, Subalgebra.map_id]
  have hNormal := gaps_eq_of_equivariant_ring_eq hStdSpan2 hBlockStep hStandard16 hCe hiso hEnvSpec hEnvMem hRingEq4
  obtain ⟨hImage, hinj⟩ := gaps_eq_image_and_injective hPlacement2 C hStandard16
  have hG : standardEnv.order_nonpos_and_gap_encard_eq = Finset.univ.image (nthGap C) := hNormal.trans hImage
  have hDetNe57 := det_ne_zero2 hStdSpan2 hPlacement2 standardEnv C' hEnvSpec hEnvMem hCStd hRingEq4 (nthGap C) hG hinj
  set M := Matrix.of fun a b : Fin g => partitionEntropy C' (nthGap C' a) (nthGap C b) with hMDef
  obtain ⟨E, hESpec, hEStd, hEvalScale, hIsIso, hIsoAux, -, -, hex⟩ := (hBasisRed3 ℂ g standardEnv hEnvSpec).2.2.2.2.1 (Units.mk0 _ hDetNe57)
  have hIsoComp := equivariant_basis_changes_trans2 hBlockStep hFrame hIsIso
  rw [one_mul] at hIsoComp
  refine ⟨hDetNe57, E, _, hEStd, hex hEnvMem, hEvalScale.1.trans hNormal, hIsoComp, fun y n => hIsoAux y n,
    ?_, ?_, ?_, ?_⟩
  · intro k w hk
    rw [hEvalScale.2, SaturatedFiltration.c, hEnvSpec.zero k (hNormal ▸ hk)]
    simp
  · intro k w hw
    rw [hEvalScale.2, hEnvMem k w hw, mul_zero]
  · intro k hk
    rw [hEvalScale.2, SaturatedFiltration.c]
    have := hEnvSpec.coeffSingle k (hNormal ▸ hk) k (hNormal ▸ hk)
    simp only [zero_sub, zpow_zero, Units.val_one, one_mul]
    rw [this, if_pos rfl]
  · intro k n hk
    have hkNotMem : k ∉ standardEnv.order_nonpos_and_gap_encard_eq := hNormal ▸ hk
    set x : Fin g → ℂ := fun b => (standardEnv.f k).coeff (-(nthGap C b : ℤ)) with hx
    set u : Fin g → ℂ := fun a => partitionEntropy C' (nthGap C' a) k with hu
    have hSolve : M *ᵥ x = -u := by
      funext a
      have := dual_coeff_add_sum_gaps_eq_zero hStdSpan2 standardEnv C' hEnvSpec hEnvMem hCStd hRingEq4 (nthGap C) hG hinj k hkNotMem (nthGap C' a)
      simp only [Matrix.mulVec, dotProduct, hMDef, Matrix.of_apply, Pi.neg_apply, hx, hu]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      rw [← this]
      congr 1
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hdx : M.det • x = -(M.adjugate *ᵥ u) := by
      rw [← Matrix.mulVec_neg, ← hSolve, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hEvalScale.2, SaturatedFiltration.c, coeff_eq_add_sum_gaps_of_ring_eq hStdSpan2 standardEnv C' hEnvSpec hEnvMem hCStd hRingEq4 (nthGap C) hG hinj k hkNotMem]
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


theorem gap_enum_eq_of_gaps_eq {g : ℕ} {C D : SaturatedFiltration ℂ g} (h : C.order_nonpos_and_gap_encard_eq = D.order_nonpos_and_gap_encard_eq) : nthGap C = nthGap D := by
  funext a
  simp only [nthGap, h]

theorem gap_det_eq_det_dual_coeff {g : ℕ} (C' C0 : SaturatedFiltration ℂ g) (h : ∀ b, 1 ≤ nthGap C0 b) :
    columnMinor C' C0 = (Matrix.of fun a b : Fin g => partitionEntropy C' (nthGap C' a) (nthGap C0 b)).det := by
  unfold columnMinor
  congr 1
  ext a b
  simp only [Matrix.of_apply]
  exact eta_coeff_eq_dual_coeff C' a _ (h b)

theorem const_mem_bounded_functions {P : Type} (c : ℂ) : (fun _ : P => c) ∈ boundedStepPoints P := ⟨‖c‖, fun _ => le_rfl⟩

theorem sum_mem_bounded_functions {P ι : Type} (s : Finset ι) (f : ι → P → ℂ) (h : ∀ i ∈ s, f i ∈ boundedStepPoints P) :
    (fun p => ∑ i ∈ s, f i p) ∈ boundedStepPoints P := by
  rw [← Finset.sum_fn]
  exact Subalgebra.sum_mem _ h

theorem prod_mem_bounded_functions {P ι : Type} (s : Finset ι) (f : ι → P → ℂ) (h : ∀ i ∈ s, f i ∈ boundedStepPoints P) :
    (fun p => ∏ i ∈ s, f i p) ∈ boundedStepPoints P := by
  rw [← Finset.prod_fn]
  exact Subalgebra.prod_mem _ h

theorem det_mem_bounded_functions {P n : Type} [Fintype n] [DecidableEq n] (M : P → Matrix n n ℂ)
    (h : ∀ a b, (fun p => M p a b) ∈ boundedStepPoints P) : (fun p => (M p).det) ∈ boundedStepPoints P := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact sum_mem_bounded_functions _ (fun σ p => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M p (σ i) i) fun σ _ =>
    (boundedStepPoints P).mul_mem (const_mem_bounded_functions _) (prod_mem_bounded_functions _ (fun i p => M p (σ i) i) fun i _ => h _ _)

theorem adjugate_entry_mem_bounded_functions {P n : Type} [Fintype n] [DecidableEq n] (M : P → Matrix n n ℂ)
    (h : ∀ a b, (fun p => M p a b) ∈ boundedStepPoints P) (i j : n) : (fun p => (M p).adjugate i j) ∈ boundedStepPoints P := by
  simp only [Matrix.adjugate_apply]
  apply det_mem_bounded_functions
  intro a b
  by_cases hab : a = j
  · simp only [Matrix.updateRow_apply, hab, if_true]
    exact const_mem_bounded_functions _
  · simp only [Matrix.updateRow_apply, hab, if_false]
    exact h a b

abbrev CoordinateFamily (ε : ℝ) : Type := {s : ℂ // s ∈ ball (0 : ℂ) ε ∧ s ≠ 0}

theorem value_eq_sum_of_coeff_vanish {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) (k : ℕ)
    (hk : ∀ n < -(k : ℤ), y.coeff n = 0) :
    nonpositiveCoeffPairing p y = ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * p l := by
  unfold nonpositiveCoeffPairing
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Function.mem_support] at hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (by rw [hk _ (by omega), zero_mul])

theorem exists_neg_bound_coeff_eq_zero {R : Type} [CommRing R] (y : R⸨X⸩) :
    ∃ k : ℕ, ∀ n < -(k : ℤ), y.coeff n = 0 :=
  ⟨(-y.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem map_value {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (p : ℕ → R)
    (y : R⸨X⸩) : ρ (nonpositiveCoeffPairing p y) = nonpositiveCoeffPairing (ρ ∘ p) (y.map ρ) := by
  obtain ⟨k, hk⟩ := exists_neg_bound_coeff_eq_zero y
  rw [value_eq_sum_of_coeff_vanish p y k hk, value_eq_sum_of_coeff_vanish _ _ k (fun n hn => by simp [hk n hn]), map_sum]
  simp [map_mul]

theorem map_mul' {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (x y : R⸨X⸩) :
    (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

theorem value_scaled_point_scaled_series {d : ℂˣ} {Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (y : ℂ⸨X⸩)
    (hΨ : ∀ n, (Ψ y).coeff n = ((d ^ n : ℂˣ) : ℂ) * y.coeff n) (p : ℕ → ℂ) :
    nonpositiveCoeffPairing (fun l => (d : ℂ) ^ l * p l) (Ψ y) = nonpositiveCoeffPairing p y := by
  unfold nonpositiveCoeffPairing
  refine finsum_congr fun l => ?_
  rw [hΨ, Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast]
  have h : (d : ℂ) ^ l ≠ 0 := pow_ne_zero _ d.ne_zero
  rw [show ((d : ℂ) ^ l)⁻¹ * y.coeff (-(l : ℤ)) * ((d : ℂ) ^ l * p l) =
    ((d : ℂ) ^ l)⁻¹ * (d : ℂ) ^ l * (y.coeff (-(l : ℤ)) * p l) by ring, inv_mul_cancel₀ h, one_mul]

theorem exists_point_after_scaled_change (hPL : PointEvaluationProperties2) {g : ℕ} {C C' E : SaturatedFiltration ℂ g} {μ d : ℂˣ}
    {Φ Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hCStd : C'.IsStandard) (hEStd : E.IsStandard) (hiso : C.EquivariantBasisChanges C' μ Φ)
    (hIsoComp : C'.EquivariantBasisChanges E d Ψ) (hΨ : ∀ y n, (Ψ y).coeff n = ((d ^ n : ℂˣ) : ℂ) * y.coeff n)
    (p p' : ℕ → ℂ) (hp' : IsPoint2 C' p') (hrel : ∀ j, p j = nonpositiveCoeffPairing p' (Φ (C.f j))) :
    ∃ q, IsPoint2 E q ∧ (∀ j, p j = nonpositiveCoeffPairing q ((Φ.trans Ψ) (C.f j))) ∧
      ∀ k, q k = nonpositiveCoeffPairing (fun l => (d : ℂ) ^ l * p' l) (E.f k) := by
  have hL := ((hPL ℂ g C' hCStd).2 p' hp').2.2.2.2.2 E d Ψ hEStd hIsoComp
  obtain ⟨q, ⟨hq, hqSpec8⟩, -⟩ := hL.1
  have imported_bound_spec := hL.2 q hq hqSpec8
  refine ⟨q, hq, fun j => ?_, fun k => ?_⟩
  · rw [hrel j, AlgEquiv.trans_apply]
    apply imported_bound_spec
    rw [← hiso.2]
    exact Subalgebra.mem_map.2 ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  · have hk : E.f k ∈ E.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hIsoComp.2] at hk
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hk
    have hPsiValue2 : Ψ y = E.f k := hyk
    have h1 : q k = nonpositiveCoeffPairing q (E.f k) := (((hPL ℂ g E hEStd).2 q hq).2.1 k).symm
    rw [h1, ← hPsiValue2, ← imported_bound_spec y hy, value_scaled_point_scaled_series y (hΨ y)]

theorem is_point_of_pointwise_evaluation {P : Type} {g : ℕ} (S : Subalgebra ℂ (P → ℂ)) (C₀ : SaturatedFiltration S g) (q : ℕ → S)
    (qp : P → ℕ → ℂ)
    (hp : ∀ x, IsPoint2 (C₀.map ((Pi.evalRingHom (fun _ => ℂ) x).comp S.val.toRingHom)) (qp x))
    (hq : ∀ x l, (q l : P → ℂ) x = qp x l) : IsPoint2 C₀ q := by
  refine ⟨?_, fun l hl => ?_, fun a b => ?_⟩
  · apply Subtype.ext; funext x
    rw [hq]; exact (hp x).1
  · apply Subtype.ext; funext x
    rw [hq]; exact (hp x).2.1 l hl
  · apply Subtype.ext; funext x
    have h := (hp x).2.2 a b
    set ρ := (Pi.evalRingHom (fun _ => ℂ) x).comp S.val.toRingHom with hρ
    have hRhoComp : (ρ ∘ q) = qp x := funext fun l => hq x l
    show (q a : P → ℂ) x * (q b : P → ℂ) x = ρ (nonpositiveCoeffPairing q (C₀.f a * C₀.f b))
    rw [map_value, hRhoComp, hq, hq, h, map_mul']
    rfl


theorem integer_point_bound_of_field_inputs (e : FieldArithmeticInputs) : IntegerPointBound := by
  intro g n M M' μ r i j hg hr hdiff hMSpec hMPrimeSpec
  have hStdSpan2 := e.blocks.coordinateData3
  have hBlockStep := e.blocks.base2
  have hPlacement2 := e.formNormalization2
  have hPL := e.points
  have hCoeffDiff : ∀ (l : ℕ) (w : ℤ),
      DifferentiableOn ℂ (fun s => (M' s).toSaturatedFiltration.c l w) (ball 0 r) :=
    fun l w => hdiff (Sum.inl (l, w))
  have hEntryDiff : ∀ l : ℕ, DifferentiableOn ℂ (fun s => (M' s).val i l) (ball 0 r) :=
    fun l => hdiff (Sum.inr (i, l))
  have hCornerConst : ∀ s ∈ ball (0 : ℂ) r,
      (M' s).toSaturatedFiltration.order_nonpos_and_gap_encard_eq = (M' 0).toSaturatedFiltration.order_nonpos_and_gap_encard_eq ∧ (M' s).toSaturatedFiltration.IsStandard :=
    fun s hs => ⟨(hMSpec s hs).1, (hMSpec s hs).2.1⟩
  obtain ⟨ε₁, hε₁, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hMPrimeSpec
  set ε := min ε₁ (r / 2) with hEpsEq3
  have hε : 0 < ε := lt_min hε₁ (by linarith)
  have hPuncturedSpec : ∀ s : ℂ, s ∈ ball (0 : ℂ) ε → s ≠ 0 → (M s).IsForm2 (M 0).order_nonpos_and_gap_encard_eq ∧
      ∃ Φ, (M s).EquivariantBasisChanges (M' s) (μ s) Φ :=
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
  set G := (M 0).toSaturatedFiltration.order_nonpos_and_gap_encard_eq with hGEq2
  set q := nthGap (M' 0).toSaturatedFiltration with hqDef2
  set weights21 := nthGap (M 0).toSaturatedFiltration with hPointwiseDef
  have hReindexGeOne : ∀ b, 1 ≤ weights21 b := by
    obtain ⟨⟨⟨hv, -, -, hg0⟩, -⟩, -⟩ := hPuncturedSpec _ hs0.1 hs0.2
    intro b
    have hmem : nthGap (M ((ε / 2 : ℝ) : ℂ)).toSaturatedFiltration b ∈ (M ((ε / 2 : ℝ) : ℂ)).toSaturatedFiltration.order_nonpos_and_gap_encard_eq := by
      rw [(gaps_eq_image_and_injective hPlacement2 _ hv).1]; simp
    rw [gap_enum_eq_of_gaps_eq hg0] at hmem
    exact (hv.range _ hmem).1
  have hFiltEq : ∀ s ∈ ball (0 : ℂ) r,
      columnMinor (M' s).toSaturatedFiltration (M 0).toSaturatedFiltration =
        (Matrix.of fun a b : Fin g => partitionEntropy (M' s).toSaturatedFiltration (q a) (weights21 b)).det := by
    intro s hs
    rw [gap_det_eq_det_dual_coeff _ _ hReindexGeOne, gap_enum_eq_of_gaps_eq (hCornerConst s hs).1]
  have hcb : ∀ (l : ℕ) (w : ℤ), (fun p : CoordinateFamily ε => (M' p.1).toSaturatedFiltration.c l w) ∈ boundedStepPoints (CoordinateFamily ε) := by
    intro l w
    have hcont : ContinuousOn (fun s => (M' s).toSaturatedFiltration.c l w) (closedBall (0 : ℂ) (r / 2)) :=
      (hCoeffDiff l w).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun p => hB p.1 (hClosedBall _ p.2.1)⟩
  have hvb : ∀ l : ℕ, (fun p : CoordinateFamily ε => (M' p.1).val i l) ∈ boundedStepPoints (CoordinateFamily ε) := by
    intro l
    have hcont : ContinuousOn (fun s => (M' s).val i l) (closedBall (0 : ℂ) (r / 2)) :=
      (hEntryDiff l).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun p => hB p.1 (hClosedBall _ p.2.1)⟩
  have hcf : ∀ (l : ℕ) (w : ℤ), (fun p : CoordinateFamily ε => ((M' p.1).toSaturatedFiltration.f l).coeff w) ∈ boundedStepPoints (CoordinateFamily ε) := by
    intro l w
    have : (fun p : CoordinateFamily ε => ((M' p.1).toSaturatedFiltration.f l).coeff w) =
        fun p => (M' p.1).toSaturatedFiltration.c l (w + l) := by
      funext p; simp [SaturatedFiltration.c]
    rw [this]
    exact hcb _ _
  have hEntropyMem : ∀ (q' l : ℕ), (fun p : CoordinateFamily ε => partitionEntropy (M' p.1).toSaturatedFiltration q' l) ∈ boundedStepPoints (CoordinateFamily ε) :=
    fun q' l => (boundedStepPoints _).sub_mem (const_mem_bounded_functions _) (hcf _ _)
  have : Nonempty (CoordinateFamily ε) := ⟨⟨_, hs0⟩⟩
  have hP : ∀ p : CoordinateFamily ε,
      ∃ hDetNe57 : (Matrix.of fun a b : Fin g => partitionEntropy (M' p.1).toSaturatedFiltration (q a) (weights21 b)).det ≠ 0,
      ∃ (E : SaturatedFiltration ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (chartData10 : ℕ → ℂ), E.IsStandard ∧ E.IsAdmissibleZeta ∧ E.order_nonpos_and_gap_encard_eq = G ∧
        (M p.1).toSaturatedFiltration.EquivariantBasisChanges E (μ p.1 * Units.mk0 _ hDetNe57) Ψ ∧ (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        (∀ k (m : ℕ), k ∉ G → E.c k ((m + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => partitionEntropy (M' p.1).toSaturatedFiltration (q a) (weights21 b)).det ^ (m + 1) *
            (M' p.1).toSaturatedFiltration.c k ((m + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => partitionEntropy (M' p.1).toSaturatedFiltration (q a) (weights21 b)).det ^ m *
            ∑ b, ((Matrix.of fun a b : Fin g => partitionEntropy (M' p.1).toSaturatedFiltration (q a) (weights21 b)).adjugate *ᵥ
              fun a => partitionEntropy (M' p.1).toSaturatedFiltration (q a) k) b *
                ((M' p.1).toSaturatedFiltration.f (weights21 b)).coeff (((m + 1 : ℕ) : ℤ) - k)) ∧
        IsPoint2 E chartData10 ∧ (∀ j, (M p.1).val i j = nonpositiveCoeffPairing chartData10 (Ψ ((M p.1).toSaturatedFiltration.f j))) ∧
        ∀ k, chartData10 k = nonpositiveCoeffPairing (fun l =>
          ((Matrix.of fun a b : Fin g => partitionEntropy (M' p.1).toSaturatedFiltration (q a) (weights21 b)).det) ^ l *
          (M' p.1).val i l) (E.f k) := fun p => by
    obtain ⟨⟨⟨hStandard16, hCe, -, hEquivariant15⟩, -⟩, Φ, hΦ⟩ := hPuncturedSpec p.1 p.2.1 p.2.2
    have hM' := hMSpec p.1 (hBallSub _ p.2.1)
    obtain ⟨hDetNe57, E, auxMap, hEStd, hAdmissible76, hTowerLe, hEquivBasis, hPsiSpec, h1, h2, h3, h4⟩ :=
      trivialAbelianVariety hStdSpan2 hPlacement2 hBlockStep e.blocks.hNormalFormData e.blocks.hReduce hStandard16 hCe hΦ.1 hM'.2.1 q weights21 G
        (gap_enum_eq_of_gaps_eq hM'.1) (gap_enum_eq_of_gaps_eq hEquivariant15) hEquivariant15
    obtain ⟨chartData10, hqv, hrel, hVecProp⟩ := exists_point_after_scaled_change hPL hM'.2.1 hEStd hΦ.1 hEquivBasis hPsiSpec _ _
      (hM'.2.2 i) (fun j => hΦ.2 i j)
    exact ⟨hDetNe57, E, Φ.trans auxMap, chartData10, hEStd, hAdmissible76, hTowerLe, equivariant_basis_changes_trans2 hBlockStep hΦ.1 hEquivBasis, h1, h2, h3, h4, hqv,
      hrel, hVecProp⟩
  choose hDetNe57 E Ψ chartData10 hE using hP
  have hMatrixEntryMem : ∀ a b, (fun p : CoordinateFamily ε =>
      (Matrix.of fun a b : Fin g => partitionEntropy (M' p.1).toSaturatedFiltration (q a) (weights21 b)) a b) ∈ boundedStepPoints (CoordinateFamily ε) :=
    fun a b => hEntropyMem _ _
  have hdm := det_mem_bounded_functions _ hMatrixEntryMem
  have hCoeffMem : ∀ k (w : ℤ), (fun p => (E p).c k w) ∈ boundedStepPoints (CoordinateFamily ε) := by
    intro k w
    by_cases hk : k ∈ G
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.1 k w hk
      rw [this]; exact const_mem_bounded_functions 0
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.2.1 k w hw
      rw [this]; exact const_mem_bounded_functions 0
    · have : (fun p => (E p).c k 0) = fun _ => 1 := funext fun p => (hE p).2.2.2.2.2.2.1 k hk
      rw [this]; exact const_mem_bounded_functions 1
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, w = ((m + 1 : ℕ) : ℤ) := ⟨w.toNat - 1, by omega⟩
      have := funext fun p => (hE p).2.2.2.2.2.2.2.1 k m hk
      rw [this]
      refine (boundedStepPoints _).sub_mem ((boundedStepPoints _).mul_mem ((boundedStepPoints _).pow_mem hdm _) (hcb _ _))
        ((boundedStepPoints _).mul_mem ((boundedStepPoints _).pow_mem hdm _) (sum_mem_bounded_functions _ _ fun b _ =>
          (boundedStepPoints _).mul_mem ?_ (hcf _ _)))
      simp only [Matrix.mulVec, dotProduct]
      exact sum_mem_bounded_functions _ _ fun a _ => (boundedStepPoints _).mul_mem (adjugate_entry_mem_bounded_functions _ hMatrixEntryMem _ _) (hEntropyMem _ _)
  have hSumMem : ∀ k, (fun p : CoordinateFamily ε => ∑ l ∈ Finset.range (k + 1), (E p).c k (-(l : ℤ) + k) *
      ((Matrix.of fun a b : Fin g => partitionEntropy (M' p.1).toSaturatedFiltration (q a) (weights21 b)).det ^ l *
        (M' p.1).val i l)) ∈ boundedStepPoints (CoordinateFamily ε) :=
    fun k => sum_mem_bounded_functions _ _ fun l _ =>
      (boundedStepPoints _).mul_mem (hCoeffMem _ _) ((boundedStepPoints _).mul_mem ((boundedStepPoints _).pow_mem hdm _) (hvb l))
  let boundedCoeff : ℕ → boundedStepPoints (CoordinateFamily ε) := fun k => ⟨_, hSumMem k⟩
  have hRatMatrixApply : ∀ p k, (boundedCoeff k : CoordinateFamily ε → ℂ) p = chartData10 p k := by
    intro p k
    rw [(hE p).2.2.2.2.2.2.2.2.2.2 k, value_eq_sum_of_coeff_vanish _ _ k]
    · show (∑ l ∈ Finset.range (k + 1), (E p).c k (-(l : ℤ) + k) *
          ((Matrix.of fun a b : Fin g => partitionEntropy (M' p.1).toSaturatedFiltration (q a) (weights21 b)).det ^ l *
            (M' p.1).val i l)) = _
      simp only [SaturatedFiltration.c, add_sub_cancel_right]
    · intro m hm
      have := (hE p).2.1 k (m + k) (by omega)
      simpa [SaturatedFiltration.c] using this
  obtain ⟨C₀, hCZeroStandard, hCZeroSpec⟩ := e.blocks.family g (CoordinateFamily ε) (boundedStepPoints _) G E
    (fun p => ⟨(hE p).1, (hE p).2.2.1⟩) hCoeffMem
  have hFiltCoeff : ∀ (D : SaturatedFiltration (boundedStepPoints (CoordinateFamily ε)) g) p k w,
      (D.map ((Pi.evalRingHom (fun _ => ℂ) p).comp (boundedStepPoints _).val.toRingHom)).c k w =
        (D.c k w : CoordinateFamily ε → ℂ) p := fun _ _ _ _ => rfl
  have hCZeroProp : C₀.IsAdmissibleZeta := fun k w hw => by
    apply Subtype.ext
    funext p
    have := (hE p).2.1 k w hw
    rw [← hCZeroSpec p, hFiltCoeff] at this
    simpa using this
  have hSmallNe : (small g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hSmallUnit : IsUnit (small g : boundedStepPoints (CoordinateFamily ε)) := by
    rw [← map_natCast (algebraMap ℂ (boundedStepPoints (CoordinateFamily ε)))]
    exact (IsUnit.mk0 _ hSmallNe).map _
  have hMatrixSpec7 : IsPoint2 C₀ boundedCoeff := is_point_of_pointwise_evaluation _ C₀ boundedCoeff chartData10
    (fun p => by rw [hCZeroSpec p]; exact (hE p).2.2.2.2.2.2.2.2.1) hRatMatrixApply
  obtain ⟨-, ⟨b, N, ⟨⟨-, hAbsNLe, hNLe, hNPos, hNData, -⟩, hNatCast, -⟩, -⟩, -⟩ :=
    e.blocks.normalForm (boundedStepPoints (CoordinateFamily ε)) g C₀ hg hSmallUnit hCZeroStandard hCZeroProp
  obtain ⟨rotatedValues, ⟨hRotatedSpec, hShiftSpec9⟩, -⟩ := (((hPL _ g C₀ hCZeroStandard).2 boundedCoeff hMatrixSpec7).2.2.2.2.2 N 1 hNPos hAbsNLe hNData).1
  set z : boundedStepPoints (CoordinateFamily ε) := ∑ l ∈ Finset.range (j + 1), (N.f j).coeff (-(l : ℤ)) * rotatedValues l with hz
  obtain ⟨B, hB⟩ : ∃ B, ∀ p, ‖(z : CoordinateFamily ε → ℂ) p‖ ≤ B := z.2
  refine ⟨B, ?_⟩
  filter_upwards [Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, subset_rfl⟩] with s hs
  obtain ⟨hs, hsNe⟩ := hs
  have hs0 : s ≠ 0 := hsNe
  set p : CoordinateFamily ε := ⟨s, hs, hs0⟩ with hpDef
  set ρ := (Pi.evalRingHom (fun _ => ℂ) p).comp (boundedStepPoints (CoordinateFamily ε)).val.toRingHom with hρ
  obtain ⟨Φ', hPhiPrimeSpec, hPhiPrimeEq⟩ := (((hBlockStep (boundedStepPoints (CoordinateFamily ε))).2 1).2 hNPos hNData.1).2.2.1 ℂ ρ
  have hI := ((e.blocks.hReduce _ g C₀ hCZeroStandard).2.2.2.2.2.1 ℂ ρ).2.2.2.2 N 1 hNPos Φ' hAbsNLe hNData
    hPhiPrimeSpec hPhiPrimeEq
  rw [map_one, hCZeroSpec p] at hI
  obtain ⟨hReduceFst, -, hReduceSnd, -, -⟩ := (e.blocks.hReduce _ g N hAbsNLe).2.2.2.2.2.1 ℂ ρ
  obtain ⟨⟨⟨hStandard16, hCe, hEigenSpec, hEquivariant15⟩, -⟩, -⟩ := hPuncturedSpec s hs hs0
  have hEStd : (E p).IsStandard := (hE p).1
  have hFiltRel : (M s).toSaturatedFiltration.EquivariantBasisChanges (E p) (μ s * Units.mk0 _ (hDetNe57 p)) (Ψ p) := (hE p).2.2.2.1
  have hPadicRel : IsPoint2 (E p) (chartData10 p) := (hE p).2.2.2.2.2.2.2.2.1
  have hMValEq : ∀ j, (M s).val i j = nonpositiveCoeffPairing (chartData10 p) (Ψ p ((M s).toSaturatedFiltration.f j)) :=
    (hE p).2.2.2.2.2.2.2.2.2.1
  obtain ⟨specializedPoint2, hSpecialization8⟩ := ((hPL _ g N hAbsNLe).2 rotatedValues hRotatedSpec).2.2.2.2.1 ℂ ρ
  have hPadicVal : ∀ k, chartData10 p k = nonpositiveCoeffPairing (ρ ∘ rotatedValues) (Φ' ((E p).f k)) := by
    intro k
    have h1 : chartData10 p k = ρ (boundedCoeff k) := (hRatMatrixApply p k).symm
    rw [h1, hShiftSpec9 k, ← hSpecialization8, ← hPhiPrimeEq, ← hCZeroSpec p]
    rfl
  have imported_bound_spec := (((hPL ℂ g (E p) hEStd).2 (chartData10 p) hPadicRel).2.2.2.2.2 (N.map ρ) 1 Φ' hReduceFst hI).2
    (ρ ∘ rotatedValues) specializedPoint2 hPadicVal
  have hMEntryEq : (M s).val i j = nonpositiveCoeffPairing (ρ ∘ rotatedValues) (Φ' (Ψ p ((M s).toSaturatedFiltration.f j))) := by
    rw [hMValEq j]
    apply imported_bound_spec
    rw [← hFiltRel.2]
    exact Subalgebra.mem_map.2 ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  have hchain := equivariant_basis_changes_trans2 hBlockStep hFiltRel hI
  obtain ⟨D, rootMap, hDSpec, hDs, hNondeg, hDAux, -, hSumBound, hScoreEq⟩ :=
    (e.blocks.hReduce ℂ g (M s).toSaturatedFiltration hStandard16).2.2.2.2.1 (μ s * Units.mk0 _ (hDetNe57 p) * 1)
  have h1 := equivariant_basis_changes_trans2 hBlockStep (equivariant_basis_changes_symm hBlockStep hNondeg) hchain
  rw [inv_mul_cancel] at h1
  have hTagEq : (N.map ρ).order_nonpos_and_gap_encard_eq = D.order_nonpos_and_gap_encard_eq := by
    show N.order_nonpos_and_gap_encard_eq = D.order_nonpos_and_gap_encard_eq
    rw [hNLe, hDs.1, hEquivariant15]
    exact (congrArg SaturatedFiltration.order_nonpos_and_gap_encard_eq (hCZeroSpec p)).trans (hE p).2.2.1
  have hNormalForm := ((e.blocks.normalForm ℂ g D hg (IsUnit.mk0 _ hSmallNe) hDSpec (hScoreEq hCe)).2.2 (N.map ρ) _
    (hSumBound hEigenSpec) hReduceFst (hReduceSnd hNatCast) hTagEq h1)
  have hPhiPsiRoot : ∀ y, Φ' (Ψ p y) = rootMap y := by
    intro y
    have := congrArg (fun F : LaurentSeries ℂ ≃ₐ[ℂ] LaurentSeries ℂ => F (rootMap y)) hNormalForm.2
    simpa using this
  rw [hPhiPsiRoot] at hMEntryEq
  set lam := μ s * Units.mk0 _ (hDetNe57 p) * 1 with hLamLowerBound
  have hfin : (lam : ℂ) ^ j * (M s).val i j = ρ z := by
    rw [hMEntryEq, value_eq_sum_of_coeff_vanish _ _ j]
    · rw [hz, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc : ρ ((N.f j).coeff (-(l : ℤ))) = (D.f j).coeff (-(l : ℤ)) := by
        rw [← hNormalForm.1]; rfl
      have hCoeffScale : (D.f j).coeff (-(l : ℤ)) =
          ((lam ^ (-(l : ℤ) + j) : ℂˣ) : ℂ) * ((M s).toSaturatedFiltration.f j).coeff (-(l : ℤ)) := by
        have := hDs.2 j (-(l : ℤ) + j)
        simp only [SaturatedFiltration.c, add_sub_cancel_right] at this
        exact this
      have hu : (lam : ℂ) ^ j * ((lam ^ (-(l : ℤ)) : ℂˣ) : ℂ) =
          ((lam ^ (-(l : ℤ) + j) : ℂˣ) : ℂ) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add, add_comm]
      rw [map_mul, hc, hCoeffScale, hDAux, ← mul_assoc, ← mul_assoc, hu]
      rfl
    · intro m hm
      rw [hDAux]
      have := hCe j (m + j) (by omega)
      simp only [SaturatedFiltration.c, add_sub_cancel_right] at this
      rw [this, mul_zero]
  have hlv : ((lam : ℂˣ) : ℂ) =
      μ s * (Matrix.of fun a b : Fin g => partitionEntropy (M' s).toSaturatedFiltration (q a) (weights21 b)).det := by
    have h : ((lam : ℂˣ) : ℂ) =
        μ s * (Matrix.of fun a b : Fin g => partitionEntropy (M' p.1).toSaturatedFiltration (q a) (weights21 b)).det := by
      rw [hLamLowerBound, Units.val_mul, Units.val_mul, Units.val_one, mul_one, Units.val_mk0]
    exact h
  rw [hFiltEq s (hBallSub s hs), ← hlv, hfin]
  exact hB p

end det_scaled_point_bound_of_inputs

theorem det_scaled_point_bound_of_inputs : DetScaledPointBoundFromInputs := by
  exact det_scaled_point_bound_of_inputs.integer_point_bound_of_field_inputs

end ArithmeticCore.MilnorWood2.StepBounds.Size2
