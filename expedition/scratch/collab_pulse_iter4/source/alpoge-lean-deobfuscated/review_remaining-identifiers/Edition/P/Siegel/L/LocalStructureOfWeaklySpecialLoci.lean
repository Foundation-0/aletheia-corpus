/- Reading edition
Proves loci are relatively closed, self-similar and of constant anticommutant rank, using
continuity of an integer-valued rank function, and shows a locus cannot be covered locally
by finitely many smaller loci.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.R.RealSpanOfRationalSubspaces
import P.Siegel.T.TraceFormProjectionStructure
import P.Siegel.C.CayleyChartsOnSiegelSpace
import P.Siegel.S.SubalgebraGradientModelAssembly
import P.Siegel.S.SliceCharacterizationOfWeakLoci
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix Complex Set Filter Topology Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem isInfinitesimallySymplectic_of_mem {𝔩 : Lie g} (h : IsSymplecticLieSubalgebra 𝔩) {Y : MatrixFamily g ℝ} (hY : Y ∈ project2 𝔩) : IsInfinitesimallySymplectic Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' := congrArg (Rat.castHom ℝ).mapMatrix
      (show Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0 from h A hA)
    rw [map_add, map_mul, map_mul, map_zero] at hA'
    have hIndexJ : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
      simp only [RingHom.mapMatrix_apply, Matrix.J, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
      congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [one_apply, hij]
    have hT : (Rat.castHom ℝ).mapMatrix Aᵀ = (A.map (Rat.cast : ℚ → ℝ))ᵀ := by
      simp [Matrix.transpose_map]
    have hA : (Rat.castHom ℝ).mapMatrix A = A.map (Rat.cast : ℚ → ℝ) := by
      simp
    rw [hIndexJ, hT, hA] at hA'
    exact hA'
  | zero => simp [IsInfinitesimallySymplectic]
  | add x y _ _ hx hy =>
    unfold IsInfinitesimallySymplectic at *
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold IsInfinitesimallySymplectic at *
    rw [transpose_smul, smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private theorem real_span_isClosed (𝔩 : Lie g) : IsClosed (project2 𝔩 : Set (MatrixFamily g ℝ)) :=
  Submodule.closed_of_finiteDimensional (project2 𝔩)

private theorem mem_locus_of_mem_closure (𝔩 : Lie g) (τ₀ : CoordinateFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g)
    (hc : τ ∈ closure (lieLocus 𝔩 τ₀)) : τ ∈ lieLocus 𝔩 τ₀ := by
  have hcont : ContinuousWithinAt (fun τ => hcLe2 τ - hcLe2 τ₀) (lieLocus 𝔩 τ₀) τ :=
    (((complex_structure_properties g).2.2.1 τ hτ).mono fun x hx => hx.1).sub continuousWithinAt_const
  have hsub : (fun τ => hcLe2 τ - hcLe2 τ₀) '' lieLocus 𝔩 τ₀ ⊆ project2 𝔩 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  exact ⟨hτ, (real_span_isClosed 𝔩).closure_subset_iff.2 hsub (hcont.mem_closure_image hc)⟩

private theorem compatible_of_mem_locus {𝔩 : Lie g} {τ₀ τ : CoordinateFamily g} (h : TorsionMatrixCompatibility 𝔩 τ₀) (hτ : τ ∈ lieLocus 𝔩 τ₀) :
    TorsionMatrixCompatibility 𝔩 τ := by
  obtain ⟨-, hTauCond, hn⟩ := h
  refine ⟨hτ.1, hTauCond, fun A hA => ?_⟩
  have hb := ((estimates3 g).2.2 𝔩).2.2.1 _ hτ.2 _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  have he : hcLe2 τ * toR A - toR A * hcLe2 τ = (hcLe2 τ₀ * toR A - toR A * hcLe2 τ₀) +
      ((hcLe2 τ - hcLe2 τ₀) * toR A - toR A * (hcLe2 τ - hcLe2 τ₀)) := by
    simp only [sub_mul, mul_sub]
    abel
  rw [he]
  exact add_mem (hn A hA) hb

private theorem locus_eq_of_mem {𝔩 : Lie g} {τ₀ τ : CoordinateFamily g} (hτ : τ ∈ lieLocus 𝔩 τ₀) :
    lieLocus 𝔩 τ = lieLocus 𝔩 τ₀ := by
  ext τ'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using add_mem h2 hτ.2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using sub_mem h2 hτ.2

private theorem exists_small_symmetric_perturbation {τ₁ : CoordinateFamily g} (h₁ : τ₁ ∈ siegelProof g) {s : CoordinateFamily g} (hs : s.IsSymm)
    {U : Set (CoordinateFamily g)} (hU : IsOpen U) (hτ₁ : τ₁ ∈ U) :
    ∃ ε : ℝ, ε ≠ 0 ∧ (ε : ℂ) • s ∈ additional_joint_input_proof τ₁ ∧ sliceToPoint τ₁ ((ε : ℂ) • s) ∈ U := by
  obtain ⟨hFlowMem, -, hFlowBound, -, ⟨O, hO, hdisc⟩, -, hChartSpec⟩ := cayley_chart_properties g τ₁ h₁
  have h0 : (0 : CoordinateFamily g) ∈ additional_joint_input_proof τ₁ := by
    have := (hFlowMem τ₁ h₁).1
    rwa [hFlowBound] at this
  have hFlowZero : sliceToPoint τ₁ 0 = τ₁ := by
    have := (hFlowMem τ₁ h₁).2
    rwa [hFlowBound] at this
  have hc : Continuous fun t : ℝ => (t : ℂ) • s := by fun_prop
  have hZeroMemO : (0 : CoordinateFamily g) ∈ O := by
    rw [hdisc] at h0
    exact h0.1
  have hEventuallySmulMem : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) • s ∈ additional_joint_input_proof τ₁ := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) • s ∈ O := by
      apply hc.continuousAt.preimage_mem_nhds
      simpa using hO.mem_nhds hZeroMemO
    filter_upwards [hmem] with t ht
    rw [hdisc]
    exact ⟨ht, hs.smul _⟩
  have htend : Tendsto (fun t : ℝ => (t : ℂ) • s) (𝓝 0) (𝓝[additional_joint_input_proof τ₁] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hEventuallySmulMem⟩
    simpa using hc.tendsto 0
  have hEventuallyImageMem : ∀ᶠ t : ℝ in 𝓝 0, sliceToPoint τ₁ ((t : ℂ) • s) ∈ U := by
    have hw := (hChartSpec 0 h0).tendsto.comp htend
    rw [hFlowZero] at hw
    exact hw (hU.mem_nhds hτ₁)
  have hEventuallyBothNeZero : ∀ᶠ t : ℝ in 𝓝[≠] 0, ((t : ℂ) • s ∈ additional_joint_input_proof τ₁ ∧ sliceToPoint τ₁ ((t : ℂ) • s) ∈ U) ∧ t ≠ 0 :=
    ((hEventuallySmulMem.and hEventuallyImageMem).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨ε, ⟨hd, hu⟩, hε⟩ := hEventuallyBothNeZero.exists
  exact ⟨ε, hε, hd, hu⟩

private theorem locus_subset_of_anticommutant_le {𝔩 liePrime : Lie g} {τ₀ : CoordinateFamily g} (h : TorsionMatrixCompatibility 𝔩 τ₀) (h' : TorsionMatrixCompatibility liePrime τ₀)
    (hle : project2 𝔩 ⊓ anticommutingSubmodule τ₀ ≤ project2 liePrime) : lieLocus 𝔩 τ₀ ⊆ lieLocus liePrime τ₀ := by
  intro τ hτ
  have hs := (mem_locus_iff_coordinate_mem_slice g 𝔩 τ₀ h τ hτ.1).1 hτ
  obtain ⟨hsym, hY⟩ := (((subalgebra_gradient_models g τ₀ h.1).2.2.2 𝔩 h).1 (co τ₀ τ)).1 hs
  have hanti := ((subalgebra_gradient_models g τ₀ h.1).1 (co τ₀ τ) hsym).2
  have hs' : co τ₀ τ ∈ slice liePrime τ₀ :=
    (((subalgebra_gradient_models g τ₀ h'.1).2.2.2 liePrime h').1 (co τ₀ τ)).2 ⟨hsym, hle ⟨hY, hanti⟩⟩
  exact (mem_locus_iff_coordinate_mem_slice g liePrime τ₀ h' τ hτ.1).2 hs'

private theorem tangent_embedding_real_smul2 (τ₀ s : CoordinateFamily g) (ε : ℝ) : realSliceMatrix τ₀ ((ε : ℂ) • s) = ε • realSliceMatrix τ₀ s := by
  ext i j
  simp [realSliceMatrix, residue_partition_sum_mem, Matrix.mul_smul, Matrix.smul_mul]
  ring

private theorem exists_escape_point_of_not_le {𝔩 liePrime : Lie g} {τ₁ : CoordinateFamily g} (h : TorsionMatrixCompatibility 𝔩 τ₁) (h' : TorsionMatrixCompatibility liePrime τ₁)
    (hle : ¬ project2 𝔩 ⊓ anticommutingSubmodule τ₁ ≤ project2 liePrime) {U : Set (CoordinateFamily g)} (hU : IsOpen U) (hτ₁ : τ₁ ∈ U) :
    ∃ τ ∈ U ∩ lieLocus 𝔩 τ₁, τ ∉ lieLocus liePrime τ₁ := by
  obtain ⟨Y, hYMemInf, hYNotMem⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨hYMemLeft, hYMemRight⟩ := Submodule.mem_inf.1 hYMemInf
  have h7 := subalgebra_gradient_models g τ₁ h.1
  obtain ⟨s, ⟨hsym, hsY⟩, -⟩ := h7.2.1 Y hYMemRight (isInfinitesimallySymplectic_of_mem h.2.1 hYMemLeft)
  obtain ⟨ε, hε, hd, hU'⟩ := exists_small_symmetric_perturbation h.1 hsym hU hτ₁
  obtain ⟨hSelectedMem, hSelection, -⟩ := (cayley_chart_properties g τ₁ h.1).2.1 _ hd
  have hsMemSlice : s ∈ slice 𝔩 τ₁ := ((h7.2.2.2 𝔩 h).1 s).2 ⟨hsym, hsY ▸ hYMemLeft⟩
  refine ⟨sliceToPoint τ₁ ((ε : ℂ) • s), ⟨hU', ?_⟩, fun hBounds2 => hYNotMem ?_⟩
  · refine (mem_locus_iff_coordinate_mem_slice g 𝔩 τ₁ h _ hSelectedMem).2 ?_
    rw [hSelection]
    exact (slice 𝔩 τ₁).smul_mem _ hsMemSlice
  · have hsl' := (mem_locus_iff_coordinate_mem_slice g liePrime τ₁ h' _ hSelectedMem).1 hBounds2
    rw [hSelection] at hsl'
    have hr := ((((subalgebra_gradient_models g τ₁ h'.1).2.2.2 liePrime h').1 _).1 hsl').2
    rw [tangent_embedding_real_smul2, hsY] at hr
    exact (Submodule.smul_mem_iff _ hε).1 hr

private theorem exists_continuous_rank_function (𝔩 : Lie g) : ∃ F : MatrixFamily g ℝ → ℝ, Continuous F ∧
    ∀ τ, TorsionMatrixCompatibility 𝔩 τ → F (hcLe2 τ) = finrank ℝ ↥(project2 𝔩 ⊓ anticommutingSubmodule τ) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (project2 𝔩)
  set P : MatrixFamily g ℝ →ₗ[ℝ] MatrixFamily g ℝ := (project2 𝔩).subtype ∘ₗ (project2 𝔩).projectionOnto q hq with hP
  have hProjMem : ∀ Z, P Z ∈ project2 𝔩 := fun Z => (((project2 𝔩).projectionOnto q hq) Z).2
  have hProjFix : ∀ Z ∈ project2 𝔩, P Z = Z := fun Z hDataZ => by
    simp [hP, Submodule.projectionOnto_apply_left hq ⟨Z, hDataZ⟩]
  let T : MatrixFamily g ℝ → (MatrixFamily g ℝ →ₗ[ℝ] MatrixFamily g ℝ) := fun M =>
    ((1 / 2 : ℝ) • (LinearMap.id + LinearMap.mulLeft ℝ M ∘ₗ LinearMap.mulRight ℝ M)) ∘ₗ P
  have hT : ∀ M Z, T M Z = (1 / 2 : ℝ) • (P Z + M * P Z * M) := by
    intro M Z
    simp [T, mul_assoc]
  let b := Module.finBasis ℝ (MatrixFamily g ℝ)
  refine ⟨fun M => ∑ i, b.coord i (T M (b i)), ?_, ?_⟩
  · refine continuous_finsetSum _ fun i _ => ?_
    have hc : Continuous (b.coord i) := (b.coord i).continuous_of_finiteDimensional
    refine hc.comp ?_
    simp only [hT]
    exact (continuous_const : Continuous fun _ : MatrixFamily g ℝ => (1 / 2 : ℝ)).smul
      (continuous_const.add (Continuous.matrix_mul
      (Continuous.matrix_mul continuous_id (continuous_const : Continuous fun _ : MatrixFamily g ℝ => P (b i)))
      continuous_id))
  · intro τ hN
    have hIndexJ : hcLe2 τ * hcLe2 τ = -1 := ((complex_structure_properties g).1 τ hN.1).1
    have h5 := (projection_structure_bounds g 𝔩 τ hN).1
    have hIsProj : LinearMap.IsProj (project2 𝔩 ⊓ anticommutingSubmodule τ) (T (hcLe2 τ)) := by
      constructor
      · intro Z
        rw [hT]
        refine ⟨(project2 𝔩).smul_mem _ ((project2 𝔩).add_mem (hProjMem Z) (h5 _ (hProjMem Z))), ?_⟩
        show _ ∈ LinearMap.ker _
        rw [LinearMap.mem_ker]
        simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
        set W := P Z
        have e1 : hcLe2 τ * (hcLe2 τ * W * hcLe2 τ) = -(W * hcLe2 τ) := by
          rw [show hcLe2 τ * (hcLe2 τ * W * hcLe2 τ) = (hcLe2 τ * hcLe2 τ) * W * hcLe2 τ by noncomm_ring, hIndexJ]
          noncomm_ring
        have e2 : hcLe2 τ * W * hcLe2 τ * hcLe2 τ = -(hcLe2 τ * W) := by
          rw [show hcLe2 τ * W * hcLe2 τ * hcLe2 τ = hcLe2 τ * W * (hcLe2 τ * hcLe2 τ) by noncomm_ring, hIndexJ]
          noncomm_ring
        rw [mul_smul_comm, smul_mul_assoc, ← smul_add, mul_add, add_mul, e1, e2,
          show hcLe2 τ * W + -(W * hcLe2 τ) + (W * hcLe2 τ + -(hcLe2 τ * W)) = 0 by abel, smul_zero]
      · rintro Z ⟨hZMemLeft, hZ2⟩
        rw [hT, hProjFix Z hZMemLeft]
        have hDataZ : hcLe2 τ * Z + Z * hcLe2 τ = 0 := by
          have := LinearMap.mem_ker.1 hZ2
          simpa only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
            using this
        have hSandwichEq : hcLe2 τ * Z * hcLe2 τ = Z := by
          have : hcLe2 τ * Z = -(Z * hcLe2 τ) := eq_neg_of_add_eq_zero_left hDataZ
          rw [this, neg_mul, mul_assoc, hIndexJ]
          simp
        rw [hSandwichEq, ← two_smul ℝ Z, smul_smul]
        norm_num
    rw [← hIsProj.trace, LinearMap.trace_eq_matrix_trace ℝ b]
    simp [Matrix.trace, LinearMap.toMatrix_apply, Module.Basis.coord_apply]

private theorem integer_valued_continuous_constant {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, f t = n) : f 0 = f 1 := by
  obtain ⟨a, ha⟩ := hn 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨c, hc⟩ := hn 1 ⟨zero_le_one, le_rfl⟩
  have hNatNeHalfSucc : ∀ n m : ℕ, (n : ℝ) ≠ m + 1 / 2 := by
    intro n m e
    have e' : ((2 * n : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective e'
    omega
  rw [ha, hc]
  rcases lt_trichotomy a c with hlt | heq | hlt
  · have hmem : (a : ℝ) + 1 / 2 ∈ Icc (f 0) (f 1) := by
      rw [ha, hc]
      have : (a : ℝ) + 1 ≤ c := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf hmem
    obtain ⟨n, hn'⟩ := hn t ht
    exact absurd (hn' ▸ hft) (hNatNeHalfSucc n a)
  · rw [heq]
  · have hmem : (c : ℝ) + 1 / 2 ∈ Icc (f 1) (f 0) := by
      rw [ha, hc]
      have : (c : ℝ) + 1 ≤ a := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf hmem
    obtain ⟨n, hn'⟩ := hn t ht
    exact absurd (hn' ▸ hft) (hNatNeHalfSucc n c)

private theorem anticommutant_rank_const_on_locus {𝔩 : Lie g} {τ₀ τ : CoordinateFamily g} (h : TorsionMatrixCompatibility 𝔩 τ₀) (hτ : τ ∈ lieLocus 𝔩 τ₀) :
    finrank ℝ ↥(project2 𝔩 ⊓ anticommutingSubmodule τ) = finrank ℝ ↥(project2 𝔩 ⊓ anticommutingSubmodule τ₀) := by
  obtain ⟨F, hF, hFSpec⟩ := exists_continuous_rank_function 𝔩
  obtain ⟨hFlowMem, hChartAux, hFlowBound, hFlowCont, -, -, hFlowSpec⟩ := cayley_chart_properties g τ₀ h.1
  have hSliceData := mem_locus_iff_coordinate_mem_slice g 𝔩 τ₀ h
  have hTauMem2 : τ ∈ siegelProof g := hτ.1
  set s := co τ₀ τ
  have hs : s ∈ slice 𝔩 τ₀ := (hSliceData τ hTauMem2).1 hτ
  have hsMem : s ∈ additional_joint_input_proof τ₀ := (hFlowMem τ hTauMem2).1
  have h0 : (0 : CoordinateFamily g) ∈ additional_joint_input_proof τ₀ := by
    rw [← hFlowBound]
    exact (hFlowMem τ₀ h.1).1
  have hSegmentMem : ∀ t ∈ Icc (0 : ℝ) 1, t • s ∈ additional_joint_input_proof τ₀ := fun t ht =>
    hFlowCont.smul_mem_of_zero_mem h0 hsMem ht
  have hws : ∀ t ∈ Icc (0 : ℝ) 1, sliceToPoint τ₀ (t • s) ∈ lieLocus 𝔩 τ₀ := by
    intro t ht
    obtain ⟨hSelectedMem, hSelection, -⟩ := hChartAux _ (hSegmentMem t ht)
    refine (hSliceData _ hSelectedMem).2 ?_
    rw [hSelection]
    exact Submodule.smul_of_tower_mem _ t hs
  have hf : ContinuousOn (fun t : ℝ => F (hcLe2 (sliceToPoint τ₀ (t • s)))) (Icc 0 1) := by
    refine hF.comp_continuousOn ((complex_structure_properties g).2.2.1.comp ?_ fun t ht => (hws t ht).1)
    exact hFlowSpec.comp (continuous_id.smul continuous_const).continuousOn fun t ht => hSegmentMem t ht
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, F (hcLe2 (sliceToPoint τ₀ (t • s))) = n := fun t ht =>
    ⟨_, hFSpec _ (compatible_of_mem_locus h (hws t ht))⟩
  have key := integer_valued_continuous_constant hf hn
  have e0 : sliceToPoint τ₀ ((0 : ℝ) • s) = τ₀ := by
    rw [zero_smul, ← hFlowBound]
    exact (hFlowMem τ₀ h.1).2
  have e1 : sliceToPoint τ₀ ((1 : ℝ) • s) = τ := by
    rw [one_smul]
    exact (hFlowMem τ hTauMem2).2
  simp only [e0, e1] at key
  rw [hFSpec τ₀ h, hFSpec τ (compatible_of_mem_locus h hτ)] at key
  exact_mod_cast key.symm

private theorem exists_point_avoiding_finite_union {𝔩 : Lie g} {τ₀ : CoordinateFamily g} (h : TorsionMatrixCompatibility 𝔩 τ₀)
    (𝒳 : Finset (Set (CoordinateFamily g))) (hCurve : ∀ X ∈ 𝒳, (∃ liePrime τ', TorsionMatrixCompatibility liePrime τ' ∧ X = lieLocus liePrime τ') ∧ ¬ lieLocus 𝔩 τ₀ ⊆ X)
    {U : Set (CoordinateFamily g)} (hU : IsOpen U) (hNonzero : (U ∩ lieLocus 𝔩 τ₀).Nonempty) :
    ∃ τ ∈ U ∩ lieLocus 𝔩 τ₀, τ ∉ ⋃₀ (𝒳 : Set (Set (CoordinateFamily g))) := by
  classical
  induction 𝒳 using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨τ, hτ⟩ := hNonzero
    exact ⟨τ, hτ, by simp⟩
  | insert X 𝒴 _ ih =>
    obtain ⟨⟨liePrime, τ', hN', rfl⟩, hns⟩ := hCurve _ (Finset.mem_insert_self _ _)
    obtain ⟨τ₁, hMemU5, hNotMem11⟩ := hNonzero
    have hfind : ∃ τ₂ ∈ U ∩ lieLocus 𝔩 τ₀, τ₂ ∉ lieLocus liePrime τ' := by
      by_cases hBounds2 : τ₁ ∈ lieLocus liePrime τ'
      · have hN1 := compatible_of_mem_locus h hNotMem11
        have hNAux := compatible_of_mem_locus hN' hBounds2
        have e1 := locus_eq_of_mem hNotMem11
        have e2 := locus_eq_of_mem hBounds2
        have hle : ¬ project2 𝔩 ⊓ anticommutingSubmodule τ₁ ≤ project2 liePrime := fun hle => hns (by
          rw [← e1, ← e2]
          exact locus_subset_of_anticommutant_le hN1 hNAux hle)
        obtain ⟨τ₂, ⟨hNorm9, hPowDiv3⟩, hn2⟩ := exists_escape_point_of_not_le hN1 hNAux hle hU hMemU5
        rw [e1] at hPowDiv3
        rw [e2] at hn2
        exact ⟨τ₂, ⟨hNorm9, hPowDiv3⟩, hn2⟩
      · exact ⟨τ₁, ⟨hMemU5, hNotMem11⟩, hBounds2⟩
    obtain ⟨τ₂, ⟨hNorm9, hPowDiv3⟩, hn2⟩ := hfind
    have hTauTwoNotMemClosure : τ₂ ∉ closure (lieLocus liePrime τ') := fun hc => hn2 (mem_locus_of_mem_closure liePrime τ' hPowDiv3.1 hc)
    obtain ⟨τ, ⟨hTauMem, hTauCond2⟩, hTauSpec17⟩ := ih (fun Y hY => hCurve Y (Finset.mem_insert_of_mem hY))
      (hU.inter isClosed_closure.isOpen_compl) ⟨τ₂, ⟨hNorm9, hTauTwoNotMemClosure⟩, hPowDiv3⟩
    refine ⟨τ, ⟨hTauMem.1, hTauCond2⟩, ?_⟩
    rw [Finset.coe_insert, sUnion_insert]
    rintro (h1 | h1)
    · exact hTauMem.2 (subset_closure h1)
    · exact hTauSpec17 h1

theorem locus_structure_properties : SubvarietyBasicProperties := by
  intro g 𝔩 τ₀ h
  have hTauZeroMem : τ₀ ∈ lieLocus 𝔩 τ₀ := ⟨h.1, by simp⟩
  refine ⟨hTauZeroMem, fun τ hτ => ⟨compatible_of_mem_locus h hτ, locus_eq_of_mem hτ, ?_⟩,
    fun τ hτ hc => mem_locus_of_mem_closure 𝔩 τ₀ hτ hc, fun liePrime h' => ?_, ?_⟩
  · unfold hFinMod
    rw [anticommutant_rank_const_on_locus h hτ]
  · have key : lieLocus 𝔩 τ₀ ⊆ lieLocus liePrime τ₀ ↔ project2 𝔩 ⊓ anticommutingSubmodule τ₀ ≤ project2 liePrime := by
      refine ⟨fun hsub => ?_, locus_subset_of_anticommutant_le h h'⟩
      by_contra hle
      obtain ⟨τ, ⟨-, hτ⟩, hτ'⟩ := exists_escape_point_of_not_le h h' hle isOpen_univ (mem_univ τ₀)
      exact hτ' (hsub hτ)
    refine ⟨key, fun hsub => ?_⟩
    have hle : project2 𝔩 ⊓ anticommutingSubmodule τ₀ ≤ project2 liePrime ⊓ anticommutingSubmodule τ₀ := le_inf (key.1 hsub) inf_le_right
    have h2 := (subalgebra_gradient_models g τ₀ h.1).2.2.2 𝔩 h
    have h2' := (subalgebra_gradient_models g τ₀ h.1).2.2.2 liePrime h'
    have hmono := Submodule.finrank_mono hle
    refine ⟨by omega, fun hReverseCond => Subset.antisymm hsub (locus_subset_of_anticommutant_le h' h ?_)⟩
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    rw [← heq]
    exact inf_le_left
  · intro O 𝒳 hO hFamilyCond hfin hSubset hcov
    by_contra hno
    push Not at hno
    obtain ⟨F, rfl⟩ := hfin.exists_finset_coe
    obtain ⟨τ, hτ, hTauSpec17⟩ := exists_point_avoiding_finite_union h F
      (fun X hX => ⟨hSubset X hX, hno X hX⟩) hO ⟨τ₀, hFamilyCond, hTauZeroMem⟩
    exact hTauSpec17 (hcov hτ)

end Siegel2
