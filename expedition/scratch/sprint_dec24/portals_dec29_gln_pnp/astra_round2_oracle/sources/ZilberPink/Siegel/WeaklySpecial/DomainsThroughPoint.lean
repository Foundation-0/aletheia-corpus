import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.RationalSubspaces
import ZilberPink.Siegel.WeaklySpecial.TraceProjector
import ZilberPink.Siegel.WeaklySpecial.BoundedModel
import ZilberPink.Siegel.WeaklySpecial.TangentSlice
import ZilberPink.Siegel.WeaklySpecial.SliceChart
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix Complex Set Filter Topology Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem isSymplecticLie_of_mem_realSpan₃ {𝔩 : Lie g} (h : InSymplecticLieAlgebra₂ 𝔩) {Y : Mat g ℝ} (hY : Y ∈ rs 𝔩) : IsSymplecticLie Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' := congrArg (Rat.castHom ℝ).mapMatrix
      (show Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0 from h A hA)
    rw [map_add, map_mul, map_mul, map_zero] at hA'
    have hJ : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
      simp only [RingHom.mapMatrix_apply, Matrix.J, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
      congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [one_apply, hij]
    have hT : (Rat.castHom ℝ).mapMatrix Aᵀ = (A.map (Rat.cast : ℚ → ℝ))ᵀ := by
      simp [Matrix.transpose_map]
    have hA : (Rat.castHom ℝ).mapMatrix A = A.map (Rat.cast : ℚ → ℝ) := by
      simp
    rw [hJ, hT, hA] at hA'
    exact hA'
  | zero => simp [IsSymplecticLie]
  | add x y _ _ hx hy =>
    unfold IsSymplecticLie at *
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold IsSymplecticLie at *
    rw [transpose_smul, smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private theorem isClosed_realSpan (𝔩 : Lie g) : IsClosed (rs 𝔩 : Set (Mat g ℝ)) :=
  Submodule.closed_of_finiteDimensional (rs 𝔩)

private theorem mem_weaklySpecial_of_mem_closure (𝔩 : Lie g) (τ₀ : Pt g) {τ : Pt g} (hτ : τ ∈ siegel g)
    (hc : τ ∈ closure (ws 𝔩 τ₀)) : τ ∈ ws 𝔩 τ₀ := by
  have hcont : ContinuousWithinAt (fun τ => cx τ - cx τ₀) (ws 𝔩 τ₀) τ :=
    (((L1_holds g).2.2.1 τ hτ).mono fun x hx => hx.1).sub continuousWithinAt_const
  have hsub : (fun τ => cx τ - cx τ₀) '' ws 𝔩 τ₀ ⊆ rs 𝔩 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  exact ⟨hτ, (isClosed_realSpan 𝔩).closure_subset_iff.2 hsub (hcont.mem_closure_image hc)⟩

private theorem normalises_of_mem_weaklySpecial {𝔩 : Lie g} {τ₀ τ : Pt g} (h : Nor 𝔩 τ₀) (hτ : τ ∈ ws 𝔩 τ₀) :
    Nor 𝔩 τ := by
  obtain ⟨-, hsp, hn⟩ := h
  refine ⟨hτ.1, hsp, fun A hA => ?_⟩
  have hb := ((L3_holds g).2.2 𝔩).2.2.1 _ hτ.2 _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  have he : cx τ * toR A - toR A * cx τ = (cx τ₀ * toR A - toR A * cx τ₀) +
      ((cx τ - cx τ₀) * toR A - toR A * (cx τ - cx τ₀)) := by
    simp only [sub_mul, mul_sub]
    abel
  rw [he]
  exact add_mem (hn A hA) hb

private theorem weaklySpecial_eq_of_mem {𝔩 : Lie g} {τ₀ τ : Pt g} (hτ : τ ∈ ws 𝔩 τ₀) :
    ws 𝔩 τ = ws 𝔩 τ₀ := by
  ext τ'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using add_mem h2 hτ.2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using sub_mem h2 hτ.2

private theorem exists_smul_mem_disc {τ₁ : Pt g} (h₁ : τ₁ ∈ siegel g) {s : Pt g} (hs : s.IsSymm)
    {U : Set (Pt g)} (hU : IsOpen U) (hτ₁ : τ₁ ∈ U) :
    ∃ ε : ℝ, ε ≠ 0 ∧ (ε : ℂ) • s ∈ disc τ₁ ∧ siegelChartInverse τ₁ ((ε : ℂ) • s) ∈ U := by
  obtain ⟨h6a, -, h6c, -, ⟨O, hO, hdisc⟩, -, h6u⟩ := L6_holds g τ₁ h₁
  have h0 : (0 : Pt g) ∈ disc τ₁ := by
    have := (h6a τ₁ h₁).1
    rwa [h6c] at this
  have hunco0 : siegelChartInverse τ₁ 0 = τ₁ := by
    have := (h6a τ₁ h₁).2
    rwa [h6c] at this
  have hc : Continuous fun t : ℝ => (t : ℂ) • s := by fun_prop
  have hO0 : (0 : Pt g) ∈ O := by
    rw [hdisc] at h0
    exact h0.1
  have hev1 : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) • s ∈ disc τ₁ := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) • s ∈ O := by
      apply hc.continuousAt.preimage_mem_nhds
      simpa using hO.mem_nhds hO0
    filter_upwards [hmem] with t ht
    rw [hdisc]
    exact ⟨ht, hs.smul _⟩
  have htend : Tendsto (fun t : ℝ => (t : ℂ) • s) (𝓝 0) (𝓝[disc τ₁] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev1⟩
    simpa using hc.tendsto 0
  have hev2 : ∀ᶠ t : ℝ in 𝓝 0, siegelChartInverse τ₁ ((t : ℂ) • s) ∈ U := by
    have hw := (h6u 0 h0).tendsto.comp htend
    rw [hunco0] at hw
    exact hw (hU.mem_nhds hτ₁)
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, ((t : ℂ) • s ∈ disc τ₁ ∧ siegelChartInverse τ₁ ((t : ℂ) • s) ∈ U) ∧ t ≠ 0 :=
    ((hev1.and hev2).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨ε, ⟨hd, hu⟩, hε⟩ := hev.exists
  exact ⟨ε, hε, hd, hu⟩

private theorem weaklySpecial_subset_of_le {𝔩 𝔩' : Lie g} {τ₀ : Pt g} (h : Nor 𝔩 τ₀) (h' : Nor 𝔩' τ₀)
    (hle : rs 𝔩 ⊓ anti τ₀ ≤ rs 𝔩') : ws 𝔩 τ₀ ⊆ ws 𝔩' τ₀ := by
  intro τ hτ
  have hs := (L8_holds g 𝔩 τ₀ h τ hτ.1).1 hτ
  obtain ⟨hsym, hY⟩ := (((L7_holds g τ₀ h.1).2.2.2 𝔩 h).1 (co τ₀ τ)).1 hs
  have hanti := ((L7_holds g τ₀ h.1).1 (co τ₀ τ) hsym).2
  have hs' : co τ₀ τ ∈ slice 𝔩' τ₀ :=
    (((L7_holds g τ₀ h'.1).2.2.2 𝔩' h').1 (co τ₀ τ)).2 ⟨hsym, hle ⟨hY, hanti⟩⟩
  exact (L8_holds g 𝔩' τ₀ h' τ hτ.1).2 hs'

private theorem sliceRealPart_real_smul (τ₀ s : Pt g) (ε : ℝ) : sliceRealPart τ₀ ((ε : ℂ) • s) = ε • sliceRealPart τ₀ s := by
  ext i j
  simp [sliceRealPart, xi, Matrix.mul_smul, Matrix.smul_mul]
  ring

private theorem exists_mem_weaklySpecial_not_mem {𝔩 𝔩' : Lie g} {τ₁ : Pt g} (h : Nor 𝔩 τ₁) (h' : Nor 𝔩' τ₁)
    (hle : ¬ rs 𝔩 ⊓ anti τ₁ ≤ rs 𝔩') {U : Set (Pt g)} (hU : IsOpen U) (hτ₁ : τ₁ ∈ U) :
    ∃ τ ∈ U ∩ ws 𝔩 τ₁, τ ∉ ws 𝔩' τ₁ := by
  obtain ⟨Y, hMapsIntoDomain, hYn⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨hYl, hYa⟩ := Submodule.mem_inf.1 hMapsIntoDomain
  have h7 := L7_holds g τ₁ h.1
  obtain ⟨s, ⟨hsym, hsY⟩, -⟩ := h7.2.1 Y hYa (isSymplecticLie_of_mem_realSpan₃ h.2.1 hYl)
  obtain ⟨ε, hε, hd, hU'⟩ := exists_smul_mem_disc h.1 hsym hU hτ₁
  obtain ⟨hsieg, hco, -⟩ := (L6_holds g τ₁ h.1).2.1 _ hd
  have hsl : s ∈ slice 𝔩 τ₁ := ((h7.2.2.2 𝔩 h).1 s).2 ⟨hsym, hsY ▸ hYl⟩
  refine ⟨siegelChartInverse τ₁ ((ε : ℂ) • s), ⟨hU', ?_⟩, fun hin => hYn ?_⟩
  · refine (L8_holds g 𝔩 τ₁ h _ hsieg).2 ?_
    rw [hco]
    exact (slice 𝔩 τ₁).smul_mem _ hsl
  · have hsl' := (L8_holds g 𝔩' τ₁ h' _ hsieg).1 hin
    rw [hco] at hsl'
    have hr := ((((L7_holds g τ₁ h'.1).2.2.2 𝔩' h').1 _).1 hsl').2
    rw [sliceRealPart_real_smul, hsY] at hr
    exact (Submodule.smul_mem_iff _ hε).1 hr

private theorem exists_continuous_finrank (𝔩 : Lie g) : ∃ F : Mat g ℝ → ℝ, Continuous F ∧
    ∀ τ, Nor 𝔩 τ → F (cx τ) = finrank ℝ ↥(rs 𝔩 ⊓ anti τ) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (rs 𝔩)
  set P : Mat g ℝ →ₗ[ℝ] Mat g ℝ := (rs 𝔩).subtype ∘ₗ (rs 𝔩).projectionOnto q hq with hP
  have hPmem : ∀ Z, P Z ∈ rs 𝔩 := fun Z => (((rs 𝔩).projectionOnto q hq) Z).2
  have hPid : ∀ Z ∈ rs 𝔩, P Z = Z := fun Z hZ => by
    simp [hP, Submodule.projectionOnto_apply_left hq ⟨Z, hZ⟩]
  let T : Mat g ℝ → (Mat g ℝ →ₗ[ℝ] Mat g ℝ) := fun M =>
    ((1 / 2 : ℝ) • (LinearMap.id + LinearMap.mulLeft ℝ M ∘ₗ LinearMap.mulRight ℝ M)) ∘ₗ P
  have hT : ∀ M Z, T M Z = (1 / 2 : ℝ) • (P Z + M * P Z * M) := by
    intro M Z
    simp [T, mul_assoc]
  let b := Module.finBasis ℝ (Mat g ℝ)
  refine ⟨fun M => ∑ i, b.coord i (T M (b i)), ?_, ?_⟩
  · refine continuous_finsetSum _ fun i _ => ?_
    have hc : Continuous (b.coord i) := (b.coord i).continuous_of_finiteDimensional
    refine hc.comp ?_
    simp only [hT]
    exact (continuous_const : Continuous fun _ : Mat g ℝ => (1 / 2 : ℝ)).smul
      (continuous_const.add (Continuous.matrix_mul
      (Continuous.matrix_mul continuous_id (continuous_const : Continuous fun _ : Mat g ℝ => P (b i)))
      continuous_id))
  · intro τ hN
    have hJ : cx τ * cx τ = -1 := ((L1_holds g).1 τ hN.1).1
    have h5 := (L5_holds g 𝔩 τ hN).1
    have hproj : LinearMap.IsProj (rs 𝔩 ⊓ anti τ) (T (cx τ)) := by
      constructor
      · intro Z
        rw [hT]
        refine ⟨(rs 𝔩).smul_mem _ ((rs 𝔩).add_mem (hPmem Z) (h5 _ (hPmem Z))), ?_⟩
        show _ ∈ LinearMap.ker _
        rw [LinearMap.mem_ker]
        simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
        set W := P Z
        have e1 : cx τ * (cx τ * W * cx τ) = -(W * cx τ) := by
          rw [show cx τ * (cx τ * W * cx τ) = (cx τ * cx τ) * W * cx τ by noncomm_ring, hJ]
          noncomm_ring
        have e2 : cx τ * W * cx τ * cx τ = -(cx τ * W) := by
          rw [show cx τ * W * cx τ * cx τ = cx τ * W * (cx τ * cx τ) by noncomm_ring, hJ]
          noncomm_ring
        rw [mul_smul_comm, smul_mul_assoc, ← smul_add, mul_add, add_mul, e1, e2,
          show cx τ * W + -(W * cx τ) + (W * cx τ + -(cx τ * W)) = 0 by abel, smul_zero]
      · rintro Z ⟨hZ1, hZ2⟩
        rw [hT, hPid Z hZ1]
        have hZ : cx τ * Z + Z * cx τ = 0 := by
          have := LinearMap.mem_ker.1 hZ2
          simpa only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
            using this
        have e3 : cx τ * Z * cx τ = Z := by
          have : cx τ * Z = -(Z * cx τ) := eq_neg_of_add_eq_zero_left hZ
          rw [this, neg_mul, mul_assoc, hJ]
          simp
        rw [e3, ← two_smul ℝ Z, smul_smul]
        norm_num
    rw [← hproj.trace, LinearMap.trace_eq_matrix_trace ℝ b]
    simp [Matrix.trace, LinearMap.toMatrix_apply, Module.Basis.coord_apply]

private theorem eq_of_continuousOn_natCast {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, f t = n) : f 0 = f 1 := by
  obtain ⟨a, ha⟩ := hn 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨c, hc⟩ := hn 1 ⟨zero_le_one, le_rfl⟩
  have half : ∀ n m : ℕ, (n : ℝ) ≠ m + 1 / 2 := by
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
    exact absurd (hn' ▸ hft) (half n a)
  · rw [heq]
  · have hmem : (c : ℝ) + 1 / 2 ∈ Icc (f 1) (f 0) := by
      rw [ha, hc]
      have : (c : ℝ) + 1 ≤ a := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf hmem
    obtain ⟨n, hn'⟩ := hn t ht
    exact absurd (hn' ▸ hft) (half n c)

private theorem finrank_eq_of_mem_weaklySpecial {𝔩 : Lie g} {τ₀ τ : Pt g} (h : Nor 𝔩 τ₀) (hτ : τ ∈ ws 𝔩 τ₀) :
    finrank ℝ ↥(rs 𝔩 ⊓ anti τ) = finrank ℝ ↥(rs 𝔩 ⊓ anti τ₀) := by
  obtain ⟨F, hF, hFN⟩ := exists_continuous_finrank 𝔩
  obtain ⟨h6a, h6b, h6c, h6conv, -, -, h6unco⟩ := L6_holds g τ₀ h.1
  have h8 := L8_holds g 𝔩 τ₀ h
  have hτs : τ ∈ siegel g := hτ.1
  set s := co τ₀ τ
  have hs : s ∈ slice 𝔩 τ₀ := (h8 τ hτs).1 hτ
  have hsd : s ∈ disc τ₀ := (h6a τ hτs).1
  have h0 : (0 : Pt g) ∈ disc τ₀ := by
    rw [← h6c]
    exact (h6a τ₀ h.1).1
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, t • s ∈ disc τ₀ := fun t ht =>
    h6conv.smul_mem_of_zero_mem h0 hsd ht
  have hws : ∀ t ∈ Icc (0 : ℝ) 1, siegelChartInverse τ₀ (t • s) ∈ ws 𝔩 τ₀ := by
    intro t ht
    obtain ⟨hsieg, hco, -⟩ := h6b _ (hpath t ht)
    refine (h8 _ hsieg).2 ?_
    rw [hco]
    exact Submodule.smul_of_tower_mem _ t hs
  have hf : ContinuousOn (fun t : ℝ => F (cx (siegelChartInverse τ₀ (t • s)))) (Icc 0 1) := by
    refine hF.comp_continuousOn ((L1_holds g).2.2.1.comp ?_ fun t ht => (hws t ht).1)
    exact h6unco.comp (continuous_id.smul continuous_const).continuousOn fun t ht => hpath t ht
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, F (cx (siegelChartInverse τ₀ (t • s))) = n := fun t ht =>
    ⟨_, hFN _ (normalises_of_mem_weaklySpecial h (hws t ht))⟩
  have key := eq_of_continuousOn_natCast hf hn
  have e0 : siegelChartInverse τ₀ ((0 : ℝ) • s) = τ₀ := by
    rw [zero_smul, ← h6c]
    exact (h6a τ₀ h.1).2
  have e1 : siegelChartInverse τ₀ ((1 : ℝ) • s) = τ := by
    rw [one_smul]
    exact (h6a τ hτs).2
  simp only [e0, e1] at key
  rw [hFN τ₀ h, hFN τ (normalises_of_mem_weaklySpecial h hτ)] at key
  exact_mod_cast key.symm

private theorem exists_mem_not_mem_sUnion {𝔩 : Lie g} {τ₀ : Pt g} (h : Nor 𝔩 τ₀)
    (𝒳 : Finset (Set (Pt g))) (h𝒳 : ∀ X ∈ 𝒳, (∃ 𝔩' τ', Nor 𝔩' τ' ∧ X = ws 𝔩' τ') ∧ ¬ ws 𝔩 τ₀ ⊆ X)
    {U : Set (Pt g)} (hU : IsOpen U) (hne : (U ∩ ws 𝔩 τ₀).Nonempty) :
    ∃ τ ∈ U ∩ ws 𝔩 τ₀, τ ∉ ⋃₀ (𝒳 : Set (Set (Pt g))) := by
  classical
  induction 𝒳 using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨τ, hτ⟩ := hne
    exact ⟨τ, hτ, by simp⟩
  | insert X 𝒴 _ ih =>
    obtain ⟨⟨𝔩', τ', hN', rfl⟩, hns⟩ := h𝒳 _ (Finset.mem_insert_self _ _)
    obtain ⟨τ₁, hτ₁U, hτ₁W⟩ := hne
    have hfind : ∃ τ₂ ∈ U ∩ ws 𝔩 τ₀, τ₂ ∉ ws 𝔩' τ' := by
      by_cases hin : τ₁ ∈ ws 𝔩' τ'
      · have hN1 := normalises_of_mem_weaklySpecial h hτ₁W
        have hN1' := normalises_of_mem_weaklySpecial hN' hin
        have e1 := weaklySpecial_eq_of_mem hτ₁W
        have e2 := weaklySpecial_eq_of_mem hin
        have hle : ¬ rs 𝔩 ⊓ anti τ₁ ≤ rs 𝔩' := fun hle => hns (by
          rw [← e1, ← e2]
          exact weaklySpecial_subset_of_le hN1 hN1' hle)
        obtain ⟨τ₂, ⟨hU2, hW2⟩, hn2⟩ := exists_mem_weaklySpecial_not_mem hN1 hN1' hle hU hτ₁U
        rw [e1] at hW2
        rw [e2] at hn2
        exact ⟨τ₂, ⟨hU2, hW2⟩, hn2⟩
      · exact ⟨τ₁, ⟨hτ₁U, hτ₁W⟩, hin⟩
    obtain ⟨τ₂, ⟨hU2, hW2⟩, hn2⟩ := hfind
    have hcl : τ₂ ∉ closure (ws 𝔩' τ') := fun hc => hn2 (mem_weaklySpecial_of_mem_closure 𝔩' τ' hW2.1 hc)
    obtain ⟨τ, ⟨hτU, hτW⟩, hτn⟩ := ih (fun Y hY => h𝒳 Y (Finset.mem_insert_of_mem hY))
      (hU.inter isClosed_closure.isOpen_compl) ⟨τ₂, ⟨hU2, hcl⟩, hW2⟩
    refine ⟨τ, ⟨hτU.1, hτW⟩, ?_⟩
    rw [Finset.coe_insert, sUnion_insert]
    rintro (h1 | h1)
    · exact hτU.2 (subset_closure h1)
    · exact hτn h1

theorem L9_holds : L9 := by
  intro g 𝔩 τ₀ h
  have hself : τ₀ ∈ ws 𝔩 τ₀ := ⟨h.1, by simp⟩
  refine ⟨hself, fun τ hτ => ⟨normalises_of_mem_weaklySpecial h hτ, weaklySpecial_eq_of_mem hτ, ?_⟩,
    fun τ hτ hc => mem_weaklySpecial_of_mem_closure 𝔩 τ₀ hτ hc, fun 𝔩' h' => ?_, ?_⟩
  · unfold md
    rw [finrank_eq_of_mem_weaklySpecial h hτ]
  · have key : ws 𝔩 τ₀ ⊆ ws 𝔩' τ₀ ↔ rs 𝔩 ⊓ anti τ₀ ≤ rs 𝔩' := by
      refine ⟨fun hsub => ?_, weaklySpecial_subset_of_le h h'⟩
      by_contra hle
      obtain ⟨τ, ⟨-, hτ⟩, hτ'⟩ := exists_mem_weaklySpecial_not_mem h h' hle isOpen_univ (mem_univ τ₀)
      exact hτ' (hsub hτ)
    refine ⟨key, fun hsub => ?_⟩
    have hle : rs 𝔩 ⊓ anti τ₀ ≤ rs 𝔩' ⊓ anti τ₀ := le_inf (key.1 hsub) inf_le_right
    have h2 := (L7_holds g τ₀ h.1).2.2.2 𝔩 h
    have h2' := (L7_holds g τ₀ h.1).2.2.2 𝔩' h'
    have hmono := Submodule.finrank_mono hle
    refine ⟨by omega, fun hmd => Subset.antisymm hsub (weaklySpecial_subset_of_le h' h ?_)⟩
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    rw [← heq]
    exact inf_le_left
  · intro O 𝒳 hO hτ₀ hfin hform hcov
    by_contra hno
    push Not at hno
    obtain ⟨F, rfl⟩ := hfin.exists_finset_coe
    obtain ⟨τ, hτ, hτn⟩ := exists_mem_not_mem_sUnion h F
      (fun X hX => ⟨hform X hX, hno X hX⟩) hO ⟨τ₀, hτ₀, hself⟩
    exact hτn (hcov hτ)

end SiegelZilberPink
