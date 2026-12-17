/- Reading edition
Minimizes a trace functional over compact neighborhoods in a locus, showing minimizers
commute with rational symplectic elements, to prove special points are dense in each
admissible domain.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.R.RealSpanOfRationalSubspaces
import P.Siegel.T.TraceFormProjectionStructure
import P.Siegel.C.CayleyChartsOnSiegelSpace
import P.Siegel.S.SubalgebraGradientModelAssembly
import P.Siegel.S.SliceCharacterizationOfWeakLoci
import P.Siegel.L.LocalStructureOfWeaklySpecialLoci
import P.Siegel.R.RealSpanAndSliceStructureOfLieDomains
import P.Siegel.C.ComplexStructureTraceSeparation
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma limit_eq_zero_of_eventually_mul_nonpos {G : ℝ → ℝ} {L : ℝ}
    (hG : Filter.Tendsto G (nhds 0) (nhds L)) (h : ∀ᶠ ε in nhds (0 : ℝ), ε * G ε ≤ 0) : L = 0 := by
  by_contra hL
  rcases lt_or_gt_of_ne hL with hL | hL
  · have h1 : ∀ᶠ ε in nhds (0 : ℝ), G ε < 0 := hG.eventually (gt_mem_nhds hL)
    obtain ⟨ε, ⟨hEpsProp, hε2⟩, hEpsSide⟩ :=
      ((h.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))
        |>.exists
    have : 0 < ε * G ε := mul_pos_of_neg_of_neg hEpsSide hε2
    linarith
  · have h1 : ∀ᶠ ε in nhds (0 : ℝ), 0 < G ε := hG.eventually (lt_mem_nhds hL)
    obtain ⟨ε, ⟨hEpsProp, hε2⟩, hEpsSide⟩ :=
      ((h.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
        |>.exists
    have : 0 < ε * G ε := mul_pos hEpsSide hε2
    linarith

private lemma tangent_embedding_real_smul {g : ℕ} (τ₀ s : CoordinateFamily g) (ε : ℝ) :
    realSliceMatrix τ₀ ((ε : ℂ) • s) = ε • realSliceMatrix τ₀ s := by
  ext i j
  simp [realSliceMatrix, residue_partition_sum_mem, Matrix.mul_smul, Matrix.smul_mul]
  ring

private lemma trace_orthogonal_of_local_min {g : ℕ} (𝔥 : Lie g) (τ₁ : CoordinateFamily g) (t : MatrixFamily g ℚ)
    (hN : TorsionMatrixCompatibility 𝔥 τ₁)
    (hLocalMin : ∀ᶠ τ in nhdsWithin τ₁ (lieLocus 𝔥 τ₁), -(toR t * hcLe2 τ₁).trace ≤ -(toR t * hcLe2 τ).trace) :
    ∀ Y ∈ project2 𝔥, Y ∈ anticommutingSubmodule τ₁ → IsInfinitesimallySymplectic Y → (toR t * hcLe2 τ₁ * Y).trace = 0 := by
  intro Y hYMem hYSecond hYThird
  have hs₁ : τ₁ ∈ siegelProof g := hN.1
  have hSliceData := cayley_chart_properties g τ₁ hs₁
  have h7 := subalgebra_gradient_models g τ₁ hs₁
  have hLocal := mem_locus_iff_coordinate_mem_slice g 𝔥 τ₁ hN
  have hcx : ContinuousOn (hcLe2 (g := g)) (siegelProof g) := (complex_structure_properties g).2.2.1
  obtain ⟨s, ⟨hsym, hsY⟩, -⟩ := h7.2.1 Y hYSecond hYThird
  have hSliceMem3 : s ∈ slice 𝔥 τ₁ := ((h7.2.2.2 𝔥 hN).1 s).2 ⟨hsym, hsY ▸ hYMem⟩
  obtain ⟨O, hO, hdisc⟩ := hSliceData.2.2.2.2.1
  have hEnum : co τ₁ τ₁ = 0 := hSliceData.2.2.1
  have hZeroMem5 : (0 : CoordinateFamily g) ∈ additional_joint_input_proof τ₁ := by
    have := (hSliceData.1 τ₁ hs₁).1
    rwa [hEnum] at this
  have hAtZero5 : sliceToPoint τ₁ 0 = τ₁ := by
    have := (hSliceData.1 τ₁ hs₁).2
    rwa [hEnum] at this
  set p : ℝ → CoordinateFamily g := fun ε => (ε : ℂ) • s with hp
  have hpc : Continuous p := Complex.continuous_ofReal.smul continuous_const
  have hp0 : p 0 = 0 := by simp [hp]
  have hEventuallyMem : ∀ᶠ ε in nhds (0 : ℝ), p ε ∈ additional_joint_input_proof τ₁ := by
    have hZeroMem : (0 : CoordinateFamily g) ∈ O := by
      rw [hdisc] at hZeroMem5
      exact hZeroMem5.1
    have hEventuallyMem7 : ∀ᶠ ε in nhds (0 : ℝ), p ε ∈ O :=
      hpc.continuousAt.preimage_mem_nhds (by rw [hp0]; exact hO.mem_nhds hZeroMem)
    filter_upwards [hEventuallyMem7] with ε hε
    rw [hdisc]
    exact ⟨hε, hsym.smul _⟩
  have hTendsto : Filter.Tendsto p (nhds 0) (nhdsWithin 0 (additional_joint_input_proof τ₁)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [hp0] using hpc.tendsto 0, hEventuallyMem⟩
  have hγ : Filter.Tendsto (fun ε => sliceToPoint τ₁ (p ε)) (nhds 0) (nhds τ₁) := by
    have := ((hSliceData.2.2.2.2.2.2 0 hZeroMem5).tendsto).comp hTendsto
    rwa [hAtZero5] at this
  have hEventuallyScheme : ∀ᶠ ε in nhds (0 : ℝ), sliceToPoint τ₁ (p ε) ∈ lieLocus 𝔥 τ₁ := by
    filter_upwards [hEventuallyMem] with ε hε
    have hsg := (hSliceData.2.1 _ hε).1
    refine (hLocal _ hsg).2 ?_
    rw [(hSliceData.2.1 _ hε).2.1]
    exact Submodule.smul_mem _ _ hSliceMem3
  have hEventuallyRed : ∀ᶠ ε in nhds (0 : ℝ), sliceToPoint τ₁ (p ε) ∈ siegelProof g := by
    filter_upwards [hEventuallyMem] with ε hε
    exact (hSliceData.2.1 _ hε).1
  have hEventuallyMem7 := (tendsto_nhdsWithin_iff.2 ⟨hγ, hEventuallyScheme⟩).eventually hLocalMin
  have hIndexJ : Filter.Tendsto (fun ε => hcLe2 (sliceToPoint τ₁ (p ε))) (nhds 0) (nhds (hcLe2 τ₁)) :=
    ((hcx τ₁ hs₁).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hγ, hEventuallyRed⟩)
  set G : ℝ → ℝ := fun ε => (toR t * (Y * hcLe2 τ₁ - hcLe2 (sliceToPoint τ₁ (p ε)) * Y)).trace with hGEq2
  have hContTrace : Continuous fun M : MatrixFamily g ℝ => (toR t * (Y * hcLe2 τ₁ - M * Y)).trace :=
    (continuous_const.matrix_mul (continuous_const.sub
      (continuous_id.matrix_mul continuous_const))).matrix_trace
  have hG : Filter.Tendsto G (nhds 0) (nhds ((toR t * (Y * hcLe2 τ₁ - hcLe2 τ₁ * Y)).trace)) :=
    (hContTrace.tendsto _).comp hIndexJ
  have hEventuallyNonpos : ∀ᶠ ε in nhds (0 : ℝ), ε * G ε ≤ 0 := by
    filter_upwards [hEventuallyMem, hEventuallyMem7] with ε hε hm
    have hc := (h7.2.2.1 _ hε).1
    rw [hp, tangent_embedding_real_smul, hsY] at hc
    set branchWitness := hcLe2 (sliceToPoint τ₁ ((ε : ℂ) • s)) with hBranchDef2
    have h' : branchWitness + ε • (branchWitness * Y) = hcLe2 τ₁ + ε • (Y * hcLe2 τ₁) := by
      simpa [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul] using hc
    have hk : toR t * branchWitness = toR t * hcLe2 τ₁ + ε • (toR t * (Y * hcLe2 τ₁ - branchWitness * Y)) := by
      have : branchWitness = hcLe2 τ₁ + ε • (Y * hcLe2 τ₁ - branchWitness * Y) := by
        rw [smul_sub, ← add_sub_assoc, ← h']
        abel
      conv_lhs => rw [this]
      rw [mul_add, Matrix.mul_smul]
    have hTraceExpand : (toR t * branchWitness).trace = (toR t * hcLe2 τ₁).trace + ε * G ε := by
      rw [hk, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have hm' : -(toR t * hcLe2 τ₁).trace ≤ -(toR t * branchWitness).trace := hm
    linarith
  have hL := limit_eq_zero_of_eventually_mul_nonpos hG hEventuallyNonpos
  have hanti : hcLe2 τ₁ * Y + Y * hcLe2 τ₁ = 0 := by
    simpa [anticommutingSubmodule] using hYSecond
  have hAnticomm2 : Y * hcLe2 τ₁ = -(hcLe2 τ₁ * Y) := eq_neg_of_add_eq_zero_right hanti
  rw [hAnticomm2, ← neg_add', ← two_smul ℝ, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc] at hL
  linarith

private lemma trace_eq_zero_of_anticommute2 {g : ℕ} {J M : MatrixFamily g ℝ} (hIndexJ : J * J = -1)
    (hM : J * M = -(M * J)) : M.trace = 0 := by
  have h2 : M * J * J = -M := by rw [Matrix.mul_assoc, hIndexJ, Matrix.mul_neg, Matrix.mul_one]
  have h3 : J * (M * J) = M := by rw [← Matrix.mul_assoc, hM, Matrix.neg_mul, h2, neg_neg]
  have := Matrix.trace_mul_comm (M * J) J
  rw [h2, h3, Matrix.trace_neg] at this
  linarith

private lemma infinitesimally_symplectic_ratCast {g : ℕ} {A : MatrixFamily g ℚ} (h : IsInfinitesimallySymplectic A) :
    IsInfinitesimallySymplectic (A.map (Rat.cast : ℚ → ℝ)) := by
  have hIndexJ : J (Fin g) ℝ = (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;>
      split_ifs <;> simp
  have := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) h
  simp only [map_add, map_mul, map_zero, RingHom.mapMatrix_apply] at this
  unfold IsInfinitesimallySymplectic
  rw [hIndexJ, ← Matrix.transpose_map]
  exact this

private lemma infinitesimallySymplectic_of_mem {g : ℕ} {𝔥 : Lie g} (h : IsSymplecticLieSubalgebra 𝔥) {Y : MatrixFamily g ℝ}
    (hY : Y ∈ project2 𝔥) : IsInfinitesimallySymplectic Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact infinitesimally_symplectic_ratCast (h A hA)
  | zero => simp [IsInfinitesimallySymplectic]
  | add x y _ _ hx hy =>
    unfold IsInfinitesimallySymplectic at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold IsInfinitesimallySymplectic at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private lemma bracket_complex_structure_mem {g : ℕ} {𝔥 : Lie g} {τ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔥 τ) {Y : MatrixFamily g ℝ}
    (hY : Y ∈ project2 𝔥) : hcLe2 τ * Y - Y * hcLe2 τ ∈ project2 𝔥 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact hN.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    rw [Matrix.mul_add, Matrix.add_mul]
    abel
  | smul a x _ hx =>
    convert Submodule.smul_mem _ a hx using 1
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma mem_anticommutant_iff {g : ℕ} {τ : CoordinateFamily g} {Y : MatrixFamily g ℝ} :
    Y ∈ anticommutingSubmodule τ ↔ hcLe2 τ * Y + Y * hcLe2 τ = 0 := by
  simp [anticommutingSubmodule, LinearMap.mem_ker]

private lemma complex_structure_commutes_of_trace_orthogonal {g : ℕ} (𝔥 : Lie g) (τ₁ : CoordinateFamily g) (t : MatrixFamily g ℚ)
    (hN : TorsionMatrixCompatibility 𝔥 τ₁) (ht : t ∈ 𝔥)
    (hc : ∀ Y ∈ project2 𝔥, Y ∈ anticommutingSubmodule τ₁ → IsInfinitesimallySymplectic Y → (toR t * hcLe2 τ₁ * Y).trace = 0) :
    hcLe2 τ₁ * toR t = toR t * hcLe2 τ₁ := by
  have hSqNegOne2 : hcLe2 τ₁ * hcLe2 τ₁ = -1 := ((complex_structure_properties g).1 τ₁ hN.1).1
  have h1 : hcLe2 τ₁ * hcLe2 τ₁ + 1 = 0 := by rw [hSqNegOne2]; simp
  have h5 := projection_structure_bounds g 𝔥 τ₁ hN
  have hT : toR t ∈ project2 𝔥 := Submodule.subset_span ⟨t, ht, rfl⟩
  have hanti : ∀ Z, Z ∈ anticommutingSubmodule τ₁ ↔ hcLe2 τ₁ * Z + Z * hcLe2 τ₁ = 0 := fun Z => mem_anticommutant_iff
  set J := hcLe2 τ₁ with hJDef2
  set T := toR t with hTDef
  set P := T + J * T * J with hPEq
  set K := T - J * T * J with hKDef
  have hP : P ∈ project2 𝔥 := add_mem hT (h5.1 T hT)
  have hPJ : J * P = -(P * J) := by
    have e : J * P + P * J = (J * J + 1) * T * J + J * T * (J * J + 1) := by
      rw [hPEq]; noncomm_ring
    rw [h1] at e
    simp at e
    exact eq_neg_of_add_eq_zero_left e
  have hJKComm : J * K - K * J = 0 := by
    have e : J * K - K * J = -((J * J + 1) * T * J) + J * T * (J * J + 1) := by
      rw [hKDef]; noncomm_ring
    rw [h1] at e
    simpa using e
  set Q := J * P - P * J with hQDef
  have hQ : Q ∈ project2 𝔥 := bracket_complex_structure_mem hN hP
  have hJQAnticomm : J * Q + Q * J = 0 := by
    have e : J * Q + Q * J = (J * J + 1) * P - P * (J * J + 1) := by
      rw [hQDef]; noncomm_ring
    rw [h1] at e
    simpa using e
  have hQZero : Q = 0 := by
    refine h5.2.1 Q hQ fun Z hZMem => ?_
    set zSym2 := Z + J * Z * J with hZPow
    set zAnti := Z - J * Z * J with hZPowAux
    have hSumMem5 : zSym2 ∈ project2 𝔥 := add_mem hZMem (h5.1 Z hZMem)
    have hAnticomm : J * zSym2 + zSym2 * J = 0 := by
      have e : J * zSym2 + zSym2 * J = (J * J + 1) * Z * J + J * Z * (J * J + 1) := by
        rw [hZPow]; noncomm_ring
      rw [h1] at e
      simpa using e
    have hCommZero : J * zAnti - zAnti * J = 0 := by
      have e : J * zAnti - zAnti * J = -((J * J + 1) * Z * J) + J * Z * (J * J + 1) := by
        rw [hZPowAux]; noncomm_ring
      rw [h1] at e
      simpa using e
    have hc' := hc zSym2 hSumMem5 ((hanti zSym2).2 hAnticomm) (infinitesimallySymplectic_of_mem hN.2.1 hSumMem5)
    have hTraceK : (K * J * zSym2).trace = 0 := by
      refine trace_eq_zero_of_anticommute2 hSqNegOne2 (eq_neg_of_add_eq_zero_left ?_)
      have e : J * (K * J * zSym2) + K * J * zSym2 * J = (J * K - K * J) * J * zSym2 + K * J * (J * zSym2 + zSym2 * J) := by
        noncomm_ring
      rw [e, hJKComm, hAnticomm]
      simp
    have hTraceQZ : (Q * zAnti).trace = 0 := by
      refine trace_eq_zero_of_anticommute2 hSqNegOne2 (eq_neg_of_add_eq_zero_left ?_)
      have e : J * (Q * zAnti) + Q * zAnti * J = (J * Q + Q * J) * zAnti - Q * (J * zAnti - zAnti * J) := by
        noncomm_ring
      rw [e, hJQAnticomm, hCommZero]
      simp
    have hTracePJ : (P * J * zSym2).trace = 0 := by
      have e : P * J * zSym2 = (2 : ℝ) • (T * J * zSym2) - K * J * zSym2 := by
        rw [hPEq, hKDef]; rw [two_smul]; noncomm_ring
      rw [e, Matrix.trace_sub, Matrix.trace_smul, hc', hTraceK]
      simp
    have hQp : (Q * zSym2).trace = 0 := by
      have e : Q * zSym2 = -((2 : ℝ) • (P * J * zSym2)) := by
        rw [hQDef, hPJ, two_smul]; noncomm_ring
      rw [e, Matrix.trace_neg, Matrix.trace_smul, hTracePJ]
      simp
    have e : (2 : ℝ) • (Q * Z) = Q * zSym2 + Q * zAnti := by
      rw [hZPow, hZPowAux, two_smul]; noncomm_ring
    have := congrArg Matrix.trace e
    rw [Matrix.trace_smul, Matrix.trace_add, hQp, hTraceQZ] at this
    simpa using this
  have hP0 : P = 0 := by
    have hJPAnticomm : J * P + P * J = 0 := by rw [hPJ]; abel
    have e : J * Q + (2 : ℝ) • P = (J * J + 1) * P + P * (J * J + 1) - (J * P + P * J) * J := by
      rw [hQDef, two_smul]; noncomm_ring
    rw [hQZero, h1, hJPAnticomm] at e
    simp only [Matrix.mul_zero, zero_add, Matrix.zero_mul, add_zero, sub_zero] at e
    have e' : (2 : ℝ) • P = 0 := by simpa using e
    exact (smul_eq_zero.1 e').resolve_left two_ne_zero
  have e : J * T - T * J = J * P - (J * J + 1) * T * J := by
    rw [hPEq]; noncomm_ring
  rw [hP0, h1] at e
  simpa [sub_eq_zero] using e

private lemma special_of_near_commuting {g : ℕ} (J₀ : MatrixFamily g ℝ) : ∃ V ∈ nhds (J₀, J₀),
    ∀ τ₁ ∈ siegelProof g, ∀ t : MatrixFamily g ℚ, IsInfinitesimallySymplectic t → (hcLe2 τ₁, toR t) ∈ V →
      hcLe2 τ₁ * toR t = toR t * hcLe2 τ₁ → IsSpecialPoint τ₁ := by
  let _ : NormedRing (MatrixFamily g ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (MatrixFamily g ℝ) := Matrix.linftyOpNormedAlgebra
  refine ⟨{p | ‖p.1 * (p.1 - p.2)‖ < 1}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) continuous_const
    · simp
  intro τ₁ hτ₁ t ht hV hc
  refine ⟨hτ₁, t, ht, fun A _ hAMem => ?_⟩
  set J := hcLe2 τ₁ with hJDef2
  set T := toR t with hTDef
  set B := toR A with hBDef
  have hSqNegOne2 : J * J = -1 := ((complex_structure_properties g).1 τ₁ hτ₁).1
  have hBTComm : B * T = T * B := by
    have h1 : (A * t).map (Rat.castHom ℝ) = B * T := Matrix.map_mul
    have h2 : (t * A).map (Rat.castHom ℝ) = T * B := Matrix.map_mul
    rw [← h1, ← h2, hAMem]
  set P := B + J * B * J with hPEq
  set E := J * (J - T) with hEEq
  have hCommT : J * B * J * T = T * (J * B * J) := by
    calc J * B * J * T = J * B * (J * T) := by noncomm_ring
      _ = J * B * (T * J) := by rw [hc]
      _ = J * (B * T) * J := by noncomm_ring
      _ = J * (T * B) * J := by rw [hBTComm]
      _ = (J * T) * B * J := by noncomm_ring
      _ = (T * J) * B * J := by rw [hc]
      _ = T * (J * B * J) := by noncomm_ring
  have hPTComm : P * T = T * P := by
    rw [hPEq, add_mul, mul_add, hBTComm, hCommT]
  have hJP : J * P = -(P * J) := by
    calc J * P = J * B + (J * J) * B * J := by rw [hPEq]; noncomm_ring
      _ = -(B * J + J * B * (J * J)) := by rw [hSqNegOne2]; noncomm_ring
      _ = -(P * J) := by rw [hPEq]; noncomm_ring
  have hEventuallyNonpos : P * E + E * P = -((2 : ℝ) • P) := by
    calc P * E + E * P = P * (J * J) + (J * J) * P - (P * J * T + J * (T * P)) := by
          rw [hEEq]; noncomm_ring
      _ = P * (J * J) + (J * J) * P - (P * J * T + (J * P) * T) := by rw [← hPTComm]; noncomm_ring
      _ = -((2 : ℝ) • P) := by rw [hSqNegOne2, hJP, two_smul]; noncomm_ring
  have hE : ‖E‖ < 1 := hV
  have hnorm : 2 * ‖P‖ ≤ 2 * ‖E‖ * ‖P‖ := by
    have h1 : ‖(2 : ℝ) • P‖ = 2 * ‖P‖ := by rw [norm_smul]; norm_num
    have h2 : ‖P * E + E * P‖ ≤ ‖P‖ * ‖E‖ + ‖E‖ * ‖P‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    rw [hEventuallyNonpos, norm_neg, h1] at h2
    linarith
  have hP0 : P = 0 := by
    have hNormZero : ‖P‖ = 0 := by
      have := norm_nonneg P
      nlinarith [norm_nonneg E]
    exact norm_eq_zero.1 hNormZero
  have h3 : J * P = J * B - B * J := by
    calc J * P = J * B + (J * J) * B * J := by rw [hPEq]; noncomm_ring
      _ = J * B - B * J := by rw [hSqNegOne2]; noncomm_ring
  have h4 : J * B - B * J = 0 := by rw [← h3, hP0, mul_zero]
  exact sub_eq_zero.1 h4

private lemma exists_compact_shell_neighborhood {g : ℕ} {𝔥 : Lie g} {τ₀ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔥 τ₀)
    (U : Set (CoordinateFamily g)) (hU : U ∈ nhds τ₀) : ∃ K B : Set (CoordinateFamily g), IsCompact K ∧ IsCompact B ∧
      τ₀ ∈ K ∧ τ₀ ∉ B ∧ B ⊆ K ∧ K ⊆ U ∩ lieLocus 𝔥 τ₀ ∧
      ∀ τ ∈ K \ B, K ∈ nhdsWithin τ (lieLocus 𝔥 τ₀) := by
  let _ : NormedAddCommGroup (CoordinateFamily g) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (CoordinateFamily g) := Matrix.normedSpace
  have _ : ProperSpace (CoordinateFamily g) := FiniteDimensional.proper ℂ (CoordinateFamily g)
  have hs₀ : τ₀ ∈ siegelProof g := hN.1
  obtain ⟨hSliceFirst, hSliceSecond, hEnum, -, ⟨O, hO, hdisc⟩, hCoeffSpec, hSliceSpec⟩ := cayley_chart_properties g τ₀ hs₀
  have hSliceMem3 : ∀ s, s ∈ slice 𝔥 τ₀ ↔ s.IsSymm ∧ realSliceMatrix τ₀ s ∈ project2 𝔥 :=
    ((subalgebra_gradient_models g τ₀ hs₀).2.2.2 𝔥 hN).1
  have hws : ∀ τ ∈ siegelProof g, τ ∈ lieLocus 𝔥 τ₀ ↔ co τ₀ τ ∈ slice 𝔥 τ₀ := mem_locus_iff_coordinate_mem_slice g 𝔥 τ₀ hN
  have hZeroMem5 : (0 : CoordinateFamily g) ∈ additional_joint_input_proof τ₀ := hEnum ▸ (hSliceFirst τ₀ hs₀).1
  have hAtZero5 : sliceToPoint τ₀ 0 = τ₀ := by
    have := (hSliceFirst τ₀ hs₀).2
    rwa [hEnum] at this
  have hZeroMem2 : (0 : CoordinateFamily g) ∈ O := by
    rw [hdisc] at hZeroMem5
    exact hZeroMem5.1
  obtain ⟨ε₁, hε₁, hBallSub⟩ := Metric.isOpen_iff.1 hO 0 hZeroMem2
  have hpre : sliceToPoint τ₀ ⁻¹' U ∈ nhdsWithin (0 : CoordinateFamily g) (additional_joint_input_proof τ₀) :=
    (hSliceSpec 0 hZeroMem5).preimage_mem_nhdsWithin (hAtZero5.symm ▸ hU)
  obtain ⟨ε₂, hε₂, hNhdsBall⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  set r := min ε₁ ε₂ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr₁ : r < ε₁ := by
    have := min_le_left ε₁ ε₂
    rw [hr]; linarith
  have hr₂ : r < ε₂ := by
    have := min_le_right ε₁ ε₂
    rw [hr]; linarith
  set S : Set (CoordinateFamily g) := (slice 𝔥 τ₀ : Set (CoordinateFamily g)) ∩ Metric.closedBall 0 r with hS
  have hSSub : S ⊆ additional_joint_input_proof τ₀ := by
    intro s hs
    rw [hdisc]
    refine ⟨hBallSub ?_, ((hSliceMem3 s).1 hs.1).1⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.1 hs.2) hr₁
  have hclosed : IsClosed (slice 𝔥 τ₀ : Set (CoordinateFamily g)) := Submodule.closed_of_finiteDimensional _
  have hSc : IsCompact S := (isCompact_closedBall 0 r).inter_left hclosed
  have hSphereSub : (slice 𝔥 τ₀ : Set (CoordinateFamily g)) ∩ Metric.sphere 0 r ⊆ S :=
    Set.inter_subset_inter_right _ Metric.sphere_subset_closedBall
  have hSphereCompact : IsCompact ((slice 𝔥 τ₀ : Set (CoordinateFamily g)) ∩ Metric.sphere 0 r) :=
    (isCompact_sphere 0 r).inter_left hclosed
  refine ⟨sliceToPoint τ₀ '' S, sliceToPoint τ₀ '' ((slice 𝔥 τ₀ : Set (CoordinateFamily g)) ∩ Metric.sphere 0 r),
    hSc.image_of_continuousOn (hSliceSpec.mono hSSub),
    hSphereCompact.image_of_continuousOn (hSliceSpec.mono (hSphereSub.trans hSSub)), ?_, ?_,
    Set.image_mono hSphereSub, ?_, ?_⟩
  · refine ⟨0, ⟨(slice 𝔥 τ₀).zero_mem, Metric.mem_closedBall_self hr0.le⟩, hAtZero5⟩
  · rintro ⟨s, hs, hseq⟩
    have hs2 := hSSub (hSphereSub hs)
    have h1 : co τ₀ (sliceToPoint τ₀ s) = s := (hSliceSecond s hs2).2.1
    rw [hseq, hEnum] at h1
    have h2 := Metric.mem_sphere.1 hs.2
    rw [← h1, dist_self] at h2
    linarith
  · rintro _ ⟨s, hs, rfl⟩
    have hs2 := hSSub hs
    obtain ⟨hSelectedMem, hcs, -⟩ := hSliceSecond s hs2
    refine ⟨hNhdsBall ⟨?_, hs2⟩, ?_⟩
    · rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.1 hs.2) hr₂
    · rw [hws _ hSelectedMem, hcs]
      exact hs.1
  · rintro τ ⟨⟨s, hs, rfl⟩, hnot⟩
    have hs2 := hSSub hs
    obtain ⟨hSelectedMem, hcs, -⟩ := hSliceSecond s hs2
    have hlt : dist s 0 < r := by
      rcases lt_or_eq_of_le (Metric.mem_closedBall.1 hs.2) with h | h
      · exact h
      · exact absurd ⟨s, ⟨hs.1, Metric.mem_sphere.2 h⟩, rfl⟩ hnot
    have hCoContWithin : ContinuousWithinAt (co τ₀) (siegelProof g) (sliceToPoint τ₀ s) := hCoeffSpec _ hSelectedMem
    have hmem : co τ₀ ⁻¹' Metric.ball 0 r ∈ nhdsWithin (sliceToPoint τ₀ s) (siegelProof g) :=
      hCoContWithin.preimage_mem_nhdsWithin (Metric.isOpen_ball.mem_nhds (by rwa [hcs, Metric.mem_ball]))
    have hPreimageNhds : co τ₀ ⁻¹' Metric.ball 0 r ∈ nhdsWithin (sliceToPoint τ₀ s) (lieLocus 𝔥 τ₀) :=
      nhdsWithin_mono _ (fun x hx => hx.1) hmem
    refine Filter.mem_of_superset (Filter.inter_mem hPreimageNhds self_mem_nhdsWithin) ?_
    rintro τ' ⟨hb, hw⟩
    refine ⟨co τ₀ τ', ⟨(hws τ' hw.1).1 hw, Metric.ball_subset_closedBall hb⟩, (hSliceFirst τ' hw.1).2⟩

private lemma uniform_trace_continuity_on_compact {g : ℕ} (K : Set (CoordinateFamily g)) (hK : IsCompact K)
    (hKs : K ⊆ siegelProof g) (J₀ : MatrixFamily g ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in nhds J₀, ∀ τ ∈ K, |(t * hcLe2 τ).trace - (J₀ * hcLe2 τ).trace| < ε := by
  have hC : IsCompact (hcLe2 '' K) :=
    hK.image_of_continuousOn ((complex_structure_properties g).2.2.1.mono hKs)
  have hP : ∀ M ∈ hcLe2 '' K, ∀ᶠ z : MatrixFamily g ℝ × MatrixFamily g ℝ in nhds (J₀, M),
      |(z.1 * z.2).trace - (J₀ * z.2).trace| < ε := by
    intro M _
    have hcont : Continuous fun z : MatrixFamily g ℝ × MatrixFamily g ℝ => |(z.1 * z.2).trace - (J₀ * z.2).trace| :=
      ((continuous_fst.matrix_mul continuous_snd).matrix_trace.sub
        (continuous_const.matrix_mul continuous_snd).matrix_trace).abs
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hC.eventually_forall_of_forall_eventually
    (P := fun t M => |(t * M).trace - (J₀ * M).trace| < ε) hP] with t ht τ hτ
  exact ht (hcLe2 τ) ⟨τ, hτ, rfl⟩

theorem special_points_dense : SpecialPointCountabilityAndDensity := by
  intro g 𝔥 τ₀ hA
  have hTau0Props := (block_lie_products_holds g τ₀).2.1 𝔥 hA
  have hN₀ : TorsionMatrixCompatibility 𝔥 τ₀ := hTau0Props.1
  rw [hTau0Props.2.1]
  have hSliceAt := locus_structure_properties g 𝔥 τ₀ hN₀
  have hs₀ : τ₀ ∈ siegelProof g := hA.1
  have hcont : ContinuousOn (hcLe2 (g := g)) (siegelProof g) := (complex_structure_properties g).2.2.1
  have hsq : ∀ τ ∈ siegelProof g, hcLe2 τ * hcLe2 τ = -1 := fun τ hτ => ((complex_structure_properties g).1 τ hτ).1
  have hTraceSq : -(hcLe2 τ₀ * hcLe2 τ₀).trace = (2 * g : ℝ) := by
    rw [hsq τ₀ hs₀, Matrix.trace_neg, Matrix.trace_one]
    simp [two_mul]
  obtain ⟨V, hV, hVSub⟩ := special_of_near_commuting (hcLe2 τ₀)
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.1 hV
  have hU₁ : hcLe2 ⁻¹' W₁ ∈ nhdsWithin τ₀ (siegelProof g) := hcont τ₀ hs₀ hW₁
  obtain ⟨U₁, hU1Nhds, hU1Inter⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU₁
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨K, B, hK, hB, hKCompact, hNotMem16, hBK, hKU, hKUSpec⟩ :=
    exists_compact_shell_neighborhood hN₀ (U ∩ U₁) (Filter.inter_mem hU hU1Nhds)
  have hKs : K ⊆ siegelProof g := fun x hx => (hKU hx).2.1
  have hf : ∀ M : MatrixFamily g ℝ, Continuous fun N : MatrixFamily g ℝ => -(M * N).trace := fun M =>
    (continuous_const.matrix_mul continuous_id).matrix_trace.neg
  obtain ⟨δ, hδ, hDeltaGap⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ B, (2 * g : ℝ) + δ ≤ -(hcLe2 τ₀ * hcLe2 τ).trace := by
    rcases B.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨tauMin, hTauMinMem, hLocalMin⟩ :=
        hB.exists_isMinOn h ((hf (hcLe2 τ₀)).comp_continuousOn (hcont.mono (hBK.trans hKs)))
      have hTauNe : tauMin ≠ τ₀ := fun h => hNotMem16 (h ▸ hTauMinMem)
      have hlt := Reduction20.two_g_lt_neg_trace_of_ne τ₀ tauMin hs₀ (hKs (hBK hTauMinMem)) hTauNe
      refine ⟨-(hcLe2 τ₀ * hcLe2 tauMin).trace - 2 * g, by linarith, fun τ hτ => ?_⟩
      have := isMinOn_iff.1 hLocalMin τ hτ
      simp only [Function.comp] at this
      linarith
  have hE := uniform_trace_continuity_on_compact K hK hKs (hcLe2 τ₀) (δ / 2) (by linarith)
  have hClosure := ((estimates3 g).2.2 𝔥).2.2.2.2 hA.2.2
  rw [mem_closure_iff_nhds] at hClosure
  obtain ⟨t', ⟨hTMem, hW₂'⟩, t, ht, rfl⟩ := hClosure _ (Filter.inter_mem hE hW₂)
  obtain ⟨τ₁, hTau1Mem, hLocalMin⟩ :=
    hK.exists_isMinOn ⟨τ₀, hKCompact⟩ ((hf (toR t)).comp_continuousOn (hcont.mono hKs))
  have hTau1Min : ∀ τ ∈ K, -(toR t * hcLe2 τ₁).trace ≤ -(toR t * hcLe2 τ).trace := fun τ hτ => by
    simpa [Function.comp] using isMinOn_iff.1 hLocalMin τ hτ
  have hNotB : τ₁ ∉ B := by
    intro hb
    have h1 := hTau1Min τ₀ hKCompact
    have h2 := abs_lt.1 (hTMem τ₁ hTau1Mem)
    have h3 := abs_lt.1 (hTMem τ₀ hKCompact)
    have h4 := hDeltaGap τ₁ hb
    linarith [h2.1, h2.2, h3.1, h3.2]
  have hTau1Mem2 : τ₁ ∈ lieLocus 𝔥 τ₀ := (hKU hTau1Mem).2
  have hs₁ : τ₁ ∈ siegelProof g := hTau1Mem2.1
  obtain ⟨hN₁, hTau1Spec, -⟩ := hSliceAt.2.1 τ₁ hTau1Mem2
  have hloc : ∀ᶠ τ in nhdsWithin τ₁ (lieLocus 𝔥 τ₁),
      -(toR t * hcLe2 τ₁).trace ≤ -(toR t * hcLe2 τ).trace := by
    rw [hTau1Spec]
    exact Filter.mem_of_superset (hKUSpec τ₁ ⟨hTau1Mem, hNotB⟩) fun τ hτ => hTau1Min τ hτ
  have hcomm := complex_structure_commutes_of_trace_orthogonal 𝔥 τ₁ t hN₁ ht
    (trace_orthogonal_of_local_min 𝔥 τ₁ t hN₁ hloc)
  exact ⟨τ₁, (hKU hTau1Mem).1.1, hTau1Mem2,
    hVSub τ₁ hs₁ t (hA.2.1 t ht) (hW ⟨hU1Inter ⟨(hKU hTau1Mem).1.2, hs₁⟩, hW₂'⟩) hcomm⟩

end Siegel2
