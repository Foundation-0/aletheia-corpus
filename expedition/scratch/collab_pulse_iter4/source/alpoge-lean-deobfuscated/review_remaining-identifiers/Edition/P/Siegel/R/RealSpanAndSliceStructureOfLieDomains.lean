/- Reading edition
Develops the real span of rational Lie subalgebras, intersections, normalizing sums and
anticommutants of the complex structure, and assembles these into structural facts about
domains, slices and their dimensions.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.R.RealSpanOfRationalSubspaces
import P.Siegel.R.RealSpanUniformizationLemmas
import P.Siegel.T.TraceFormProjectionStructure
import P.Siegel.S.SubalgebraGradientModelAssembly
import P.Siegel.L.LocalStructureOfWeaklySpecialLoci
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma toR_mem_real_span {𝔩 : Lie g} {A : MatrixFamily g ℚ} (hA : A ∈ 𝔩) : toR A ∈ project2 𝔩 :=
  Submodule.subset_span ⟨A, hA, rfl⟩

private lemma real_span_mono {𝔩 liePrime : Lie g} (h : 𝔩 ≤ liePrime) : project2 𝔩 ≤ project2 liePrime :=
  Submodule.span_mono (Set.image_mono h)

private lemma real_span_inf (𝔞 𝔟 : Lie g) : project2 (𝔞 ⊓ 𝔟) = project2 𝔞 ⊓ project2 𝔟 := by
  have h := (local_uniformization g).1 {𝔞, 𝔟}
  rw [sInf_pair, iInf_pair] at h
  exact h

private lemma real_span_bot2 : project2 (⊥ : Lie g) = ⊥ := by
  refine le_bot_iff.1 (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  rw [SetLike.mem_coe, LieSubalgebra.mem_bot] at hA
  subst hA
  simp

private lemma le_of_real_span_le {𝔞 𝔟 : Lie g} (h : project2 𝔞 ≤ project2 𝔟) : 𝔞 ≤ 𝔟 := fun A hA =>
  (((estimates3 g).2.2 𝔟).2.1 A).1 (h (toR_mem_real_span hA))

private lemma infinitesimally_symplectic_of_mem_span {𝔩 : Lie g} (h : IsSymplecticLieSubalgebra 𝔩) {Y : MatrixFamily g ℝ} (hY : Y ∈ project2 𝔩) :
    IsInfinitesimallySymplectic Y := by
  obtain ⟨𝔰, hLieCriterion, hReduction11⟩ := (local_uniformization g).2.1
  exact (hReduction11 Y).1 (real_span_mono (fun A hA => (hLieCriterion A).2 (h A hA)) hY)

private lemma symplectic_lie_of_real_span {𝔩 : Lie g} (h : ∀ Y ∈ project2 𝔩, IsInfinitesimallySymplectic Y) : IsSymplecticLieSubalgebra 𝔩 := by
  obtain ⟨𝔰, hLieCriterion, hReduction11⟩ := (local_uniformization g).2.1
  intro A hA
  exact (hLieCriterion A).1 ((((estimates3 g).2.2 𝔰).2.1 A).1 ((hReduction11 _).2 (h _ (toR_mem_real_span hA))))

private lemma mem_anticommutant_iff {τ : CoordinateFamily g} {Y : MatrixFamily g ℝ} : Y ∈ anticommutingSubmodule τ ↔ hcLe2 τ * Y + Y * hcLe2 τ = 0 := by
  simp [anticommutingSubmodule, LinearMap.mem_ker]

private lemma mem_domain_iff_complex_structure_mem {𝔥 : Lie g} {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    τ ∈ domain2 𝔥 ↔ hcLe2 τ ∈ project2 𝔥 := by
  have h := ((complex_structure_properties g).1 τ hτ).2.2.2.2
  constructor
  · rintro ⟨-, J, hIndexJ, hc⟩
    rwa [← (h J).1 hc]
  · intro hc
    exact ⟨hτ, hcLe2 τ, hc, (h _).2 rfl⟩

private lemma compatible_of_admissible3 {𝔥 : Lie g} {τ : CoordinateFamily g} (h : IsAdmissibleExtension 𝔥 τ) : TorsionMatrixCompatibility 𝔥 τ :=
  ⟨h.1, h.2.1, fun _ hA => ((estimates3 g).2.2 𝔥).2.2.1 _ h.2.2 _ (toR_mem_real_span hA)⟩

private lemma anticommuting_normalizer_mem_span {𝔥 : Lie g} {J Y : MatrixFamily g ℝ} (hIndexJ : J ∈ project2 𝔥) (hSqNegOne2 : J * J = -1)
    (hY : Y ∈ project2 𝔥.normalizer) (hAnticomm2 : J * Y + Y * J = 0) : Y ∈ project2 𝔥 := by
  have hb : ∀ Z ∈ project2 𝔥, Y * Z - Z * Y ∈ project2 𝔥 := by
    intro Z hZMem
    induction hZMem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact ((local_uniformization g).2.2.1 𝔥 Y).1 hY A hA
    | zero => simp
    | add x y _ _ hx hy =>
      convert add_mem hx hy using 1
      noncomm_ring
    | smul a x _ hx =>
      convert Submodule.smul_mem _ a hx using 1
      simp [smul_sub]
  have h1 : J * Y = -(Y * J) := eq_neg_of_add_eq_zero_left hAnticomm2
  have h2 : J * Y * J = Y := by
    rw [h1, neg_mul, mul_assoc, hSqNegOne2]
    simp
  have hm := ((estimates3 g).2.2 𝔥).2.2.1 J hIndexJ _ (hb J hIndexJ)
  have he : J * (Y * J - J * Y) - (Y * J - J * Y) * J = (4 : ℝ) • Y := by
    have : J * (Y * J - J * Y) - (Y * J - J * Y) * J =
        J * Y * J + J * Y * J - (J * J) * Y - Y * (J * J) := by noncomm_ring
    rw [this, h2, hSqNegOne2]
    simp only [neg_mul, one_mul, mul_neg, mul_one, sub_neg_eq_add]
    module
  rw [he] at hm
  have := Submodule.smul_mem _ (4⁻¹ : ℝ) hm
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at this

private lemma mem_domain_of_admissible_of_compatible {𝔥 : Lie g} {τ τ' : CoordinateFamily g} (h : IsAdmissibleExtension 𝔥 τ) (h' : TorsionMatrixCompatibility 𝔥 τ') :
    τ' ∈ domain2 𝔥 := by
  obtain ⟨𝔰, hLieCriterion, hReduction11⟩ := (local_uniformization g).2.1
  have hτ := h.1
  have hτ' := h'.1
  have hle : 𝔥 ≤ 𝔥.normalizer ⊓ 𝔰 := fun A hA =>
    (LieSubalgebra.mem_inf _ _ _).2 ⟨LieSubalgebra.le_normalizer _ hA, (hLieCriterion A).2 (h.2.1 A hA)⟩
  have hrs := real_span_inf 𝔥.normalizer 𝔰
  have hadm : IsAdmissibleExtension (𝔥.normalizer ⊓ 𝔰) τ :=
    ⟨hτ, fun A hA => (hLieCriterion A).1 ((LieSubalgebra.mem_inf _ _ _).1 hA).2, real_span_mono hle h.2.2⟩
  have hcx : hcLe2 τ' ∈ project2 (𝔥.normalizer ⊓ 𝔰) := by
    rw [hrs]
    exact ⟨((local_uniformization g).2.2.1 𝔥 _).2 h'.2.2, (hReduction11 _).2 ((complex_structure_properties g).1 τ' hτ').2.1⟩
  have hsub : lieLocus (𝔥.normalizer ⊓ 𝔰) τ ⊆ lieLocus 𝔥 τ := by
    refine (((locus_structure_properties g _ τ (compatible_of_admissible3 hadm)).2.2.2.1 𝔥 (compatible_of_admissible3 h)).1).2 ?_
    intro Y hY
    rw [Submodule.mem_inf, hrs, Submodule.mem_inf] at hY
    exact anticommuting_normalizer_mem_span h.2.2 ((complex_structure_properties g).1 τ hτ).1 hY.1.1 (mem_anticommutant_iff.1 hY.2)
  obtain ⟨-, hd⟩ := hsub ⟨hτ', sub_mem hcx hadm.2.2⟩
  exact (mem_domain_iff_complex_structure_mem hτ').2 (by simpa using add_mem hd h.2.2)

private lemma period_coordinate_model_mono {𝔩 liePrime : Lie g} (τ : CoordinateFamily g) (h : 𝔩 ≤ liePrime) : hFinMod 𝔩 τ ≤ hFinMod liePrime τ :=
  Nat.div_le_div_right (Submodule.finrank_mono (inf_le_inf_right _ (real_span_mono h)))

private lemma slice_eq_of_dim_le {𝔩 liePrime : Lie g} {τ : CoordinateFamily g} (hl : TorsionMatrixCompatibility 𝔩 τ) (hl' : TorsionMatrixCompatibility liePrime τ)
    (hle : 𝔩 ≤ liePrime) (hPeriodLe2 : hFinMod liePrime τ ≤ hFinMod 𝔩 τ) : slice liePrime τ = slice 𝔩 τ := by
  have h7 := subalgebra_gradient_models g τ hl.1
  have hsub : project2 𝔩 ⊓ anticommutingSubmodule τ ≤ project2 liePrime ⊓ anticommutingSubmodule τ := inf_le_inf_right _ (real_span_mono hle)
  have heq : project2 𝔩 ⊓ anticommutingSubmodule τ = project2 liePrime ⊓ anticommutingSubmodule τ := by
    refine Submodule.eq_of_le_of_finrank_eq hsub ?_
    rw [(h7.2.2.2 𝔩 hl).2.2.2, (h7.2.2.2 liePrime hl').2.2.2]
    have := period_coordinate_model_mono τ hle
    omega
  ext s
  rw [(h7.2.2.2 liePrime hl').1, (h7.2.2.2 𝔩 hl).1]
  refine and_congr_right fun hs => ?_
  have ha := (h7.1 s hs).2
  constructor
  · intro h
    have : realSliceMatrix τ s ∈ project2 𝔩 ⊓ anticommutingSubmodule τ := by
      rw [heq]
      exact ⟨h, ha⟩
    exact this.1
  · intro h
    exact (hsub ⟨h, ha⟩).1

private def normalizingSup (𝔞 𝔩 : Lie g) (h : 𝔞 ≤ 𝔩.normalizer) : Lie g :=
  { 𝔞.toSubmodule ⊔ 𝔩.toSubmodule with
    lie_mem' := by
      intro x y hx hy
      obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨a', ha', l', hl', rfl⟩ := Submodule.mem_sup.1 hy
      have hn := fun {b} (hb : b ∈ 𝔞) => (LieSubalgebra.mem_normalizer_iff _ _).1 (h hb)
      show _ ∈ 𝔞.toSubmodule ⊔ 𝔩.toSubmodule
      rw [lie_add, add_lie, add_lie]
      refine add_mem (add_mem (Submodule.mem_sup_left (𝔞.lie_mem ha ha')) ?_)
        (add_mem (Submodule.mem_sup_right (hn ha l' hl')) (Submodule.mem_sup_right
          (𝔩.lie_mem hl hl')))
      rw [← lie_skew]
      exact Submodule.mem_sup_right (neg_mem (hn ha' l hl)) }

private lemma mem_normalizingSup_iff {𝔞 𝔩 : Lie g} {h : 𝔞 ≤ 𝔩.normalizer} {x : MatrixFamily g ℚ} :
    x ∈ normalizingSup 𝔞 𝔩 h ↔ x ∈ 𝔞.toSubmodule ⊔ 𝔩.toSubmodule :=
  Iff.rfl

private lemma real_span_normalizingSup (𝔞 𝔩 : Lie g) (h : 𝔞 ≤ 𝔩.normalizer) :
    project2 (normalizingSup 𝔞 𝔩 h) = project2 𝔞 ⊔ project2 𝔩 := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 (mem_normalizingSup_iff.1 hx)
    show toR (a + l) ∈ _
    rw [show toR (a + l) = toR a + toR l from Matrix.map_add _ Rat.cast_add _ _]
    exact add_mem (Submodule.mem_sup_left (toR_mem_real_span ha))
      (Submodule.mem_sup_right (toR_mem_real_span hl))
  · exact sup_le (real_span_mono fun x hx => mem_normalizingSup_iff.2 (Submodule.mem_sup_left hx))
      (real_span_mono fun x hx => mem_normalizingSup_iff.2 (Submodule.mem_sup_right hx))

private lemma tangent_embedding_sub (τ₀ s t : CoordinateFamily g) : realSliceMatrix τ₀ (s - t) = realSliceMatrix τ₀ s - realSliceMatrix τ₀ t := by
  ext i j
  simp [realSliceMatrix, residue_partition_sum_mem, Matrix.mul_sub, Matrix.sub_mul]
  ring

private lemma complex_structure_projection_anticommutes {J : MatrixFamily g ℝ} (hSqNegOne2 : J * J = -1) (X : MatrixFamily g ℝ) :
    J * ((1 / 2 : ℝ) • (X + J * X * J)) + (1 / 2 : ℝ) • (X + J * X * J) * J = 0 ∧
      (J * X + X * J = 0 → (1 / 2 : ℝ) • (X + J * X * J) = X) := by
  constructor
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    have : J * (X + J * X * J) + (X + J * X * J) * J =
        J * X + (J * J) * X * J + X * J + J * X * (J * J) := by noncomm_ring
    rw [this, hSqNegOne2]
    simp
  · intro h
    have h1 : J * X = -(X * J) := eq_neg_of_add_eq_zero_left h
    rw [h1, neg_mul, mul_assoc, hSqNegOne2]
    simp only [mul_neg, mul_one, neg_neg]
    module

private lemma slice_eq_sup_of_span_eq_sup {𝔞 𝔩 𝔥 : Lie g} {τ : CoordinateFamily g} (ha : TorsionMatrixCompatibility 𝔞 τ) (hl : TorsionMatrixCompatibility 𝔩 τ) (hh : TorsionMatrixCompatibility 𝔥 τ)
    (hs : project2 𝔥 = project2 𝔞 ⊔ project2 𝔩) : slice 𝔥 τ = slice 𝔞 τ ⊔ slice 𝔩 τ := by
  have hτ := ha.1
  have h7 := subalgebra_gradient_models g τ hτ
  have hSqNegOne2 := ((complex_structure_properties g).1 τ hτ).1
  apply le_antisymm
  · intro s hsAux7
    rw [(h7.2.2.2 𝔥 hh).1] at hsAux7
    obtain ⟨hsym, hY⟩ := hsAux7
    have hSymmMem := mem_anticommutant_iff.1 (h7.1 s hsym).2
    rw [hs] at hY
    obtain ⟨a, haMem, b, hbMem, hab⟩ := Submodule.mem_sup.1 hY
    set P : MatrixFamily g ℝ → MatrixFamily g ℝ := fun X => (1 / 2 : ℝ) • (X + hcLe2 τ * X * hcLe2 τ) with hP
    have hPa : P a ∈ project2 𝔞 := Submodule.smul_mem _ _ (add_mem haMem ((projection_structure_bounds g 𝔞 τ ha).1 a haMem))
    have hPb : P b ∈ project2 𝔩 := Submodule.smul_mem _ _ (add_mem hbMem ((projection_structure_bounds g 𝔩 τ hl).1 b hbMem))
    have hsum : P a + P b = realSliceMatrix τ s := by
      rw [← (complex_structure_projection_anticommutes hSqNegOne2 (realSliceMatrix τ s)).2 hSymmMem, ← hab]
      simp only [hP]
      rw [← smul_add]
      congr 1
      noncomm_ring
    obtain ⟨s₁, ⟨hs₁, hy₁⟩, -⟩ := h7.2.1 (P a) (mem_anticommutant_iff.2 (complex_structure_projection_anticommutes hSqNegOne2 a).1)
      (infinitesimally_symplectic_of_mem_span ha.2.1 hPa)
    have h₁ : s₁ ∈ slice 𝔞 τ := ((h7.2.2.2 𝔞 ha).1 s₁).2 ⟨hs₁, hy₁ ▸ hPa⟩
    have h₂ : s - s₁ ∈ slice 𝔩 τ := by
      refine ((h7.2.2.2 𝔩 hl).1 _).2 ⟨hsym.sub hs₁, ?_⟩
      rw [tangent_embedding_sub, hy₁, ← hsum, add_sub_cancel_left]
      exact hPb
    simpa using Submodule.add_mem_sup h₁ h₂
  · refine sup_le ?_ ?_
    · intro s hsAux7
      rw [(h7.2.2.2 𝔞 ha).1] at hsAux7
      rw [(h7.2.2.2 𝔥 hh).1, hs]
      exact ⟨hsAux7.1, Submodule.mem_sup_left hsAux7.2⟩
    · intro s hsAux7
      rw [(h7.2.2.2 𝔩 hl).1] at hsAux7
      rw [(h7.2.2.2 𝔥 hh).1, hs]
      exact ⟨hsAux7.1, Submodule.mem_sup_right hsAux7.2⟩

private lemma finrank_symmetric_matrices (S : Submodule ℂ (CoordinateFamily g)) (hS : ∀ s, s ∈ S ↔ s.IsSymm) :
    Module.finrank ℂ S = g * (g + 1) / 2 := by
  let φ : (Sym2 (Fin g) → ℂ) →ₗ[ℂ] CoordinateFamily g :=
    { toFun := fun f => Matrix.of fun i j => f s(i, j)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hinj : Function.Injective φ := by
    intro f₁ f₂ h
    funext z
    induction z using Sym2.ind with
    | h i j => exact congr_fun₂ h i j
  have hrange : LinearMap.range φ = S := by
    ext s
    rw [hS]
    constructor
    · rintro ⟨f, rfl⟩
      exact Matrix.IsSymm.ext fun i j => by simp [φ, Sym2.eq_swap]
    · intro hs
      refine ⟨Sym2.lift ⟨fun i j => s i j, fun i j => (hs.apply i j).symm⟩, ?_⟩
      ext i j
      simp [φ]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem block_lie_products_holds : BlockLieProducts := by
  intro g τ
  obtain ⟨𝔰, hLieCriterion, hReduction11⟩ := (local_uniformization g).2.1
  have hWitnessMem2 : ∀ τ' ∈ siegelProof g, hcLe2 τ' ∈ project2 𝔰 := fun τ' hτ' =>
    (hReduction11 _).2 ((complex_structure_properties g).1 τ' hτ').2.1
  have hadm : ∀ {𝔥 : Lie g} {τ' : CoordinateFamily g}, IsAdmissibleExtension 𝔥 τ → τ' ∈ domain2 𝔥 → IsAdmissibleExtension 𝔥 τ' := fun h h' =>
    ⟨h'.1, h.2.1, (mem_domain_iff_complex_structure_mem h'.1).1 h'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro 𝔥 hSubalgMem
    have hτ : τ ∈ siegelProof g := hSubalgMem.1
    refine ⟨𝔥 ⊓ 𝔰, ⟨hτ, fun A hA => (hLieCriterion A).1 ((LieSubalgebra.mem_inf _ _ _).1 hA).2, ?_⟩, ?_⟩
    · rw [real_span_inf]
      exact ⟨(mem_domain_iff_complex_structure_mem hτ).1 hSubalgMem, hWitnessMem2 τ hτ⟩
    · ext τ'
      constructor
      · intro h
        have hτ' := h.1
        rw [mem_domain_iff_complex_structure_mem hτ', real_span_inf] at h
        exact (mem_domain_iff_complex_structure_mem hτ').2 (Submodule.mem_inf.1 h).1
      · intro h
        have hτ' := h.1
        rw [mem_domain_iff_complex_structure_mem hτ'] at h ⊢
        rw [real_span_inf]
        exact ⟨h, hWitnessMem2 τ' hτ'⟩
  · intro 𝔥 h
    have hN := compatible_of_admissible3 h
    have hτ := h.1
    have hmt := (local_uniformization g).2.2.2.2 τ hτ
    have hle : partner τ ≤ 𝔥 := hmt.2 𝔥 h.2.2
    refine ⟨hN, ?_, fun τ' => ⟨fun h' => compatible_of_admissible3 (hadm h h'), mem_domain_of_admissible_of_compatible h⟩,
      fun τ' => ⟨hadm h, fun h' => (mem_domain_iff_complex_structure_mem h'.1).2 h'.2.2⟩, period_coordinate_model_mono τ hle,
      fun hPeriodLe2 => slice_eq_of_dim_le (compatible_of_admissible3 hmt.1) hN hle hPeriodLe2⟩
    ext τ'
    constructor
    · intro h'
      exact ⟨h'.1, sub_mem ((mem_domain_iff_complex_structure_mem h'.1).1 h') h.2.2⟩
    · intro h'
      exact (mem_domain_iff_complex_structure_mem h'.1).2 (by simpa using add_mem h'.2 h.2.2)
  · intro 𝔩 hl
    have hτ := hl.1
    obtain ⟨witness9, hWitness17⟩ := (local_uniformization g).2.2.2.2 τ hτ
    have hnorm : partner τ ≤ 𝔩.normalizer := hWitness17 _ (((local_uniformization g).2.2.1 𝔩 (hcLe2 τ)).2 hl.2.2)
    have hrs := real_span_normalizingSup (partner τ) 𝔩 hnorm
    have hTauProp : IsAdmissibleExtension (normalizingSup (partner τ) 𝔩 hnorm) τ := by
      refine ⟨hτ, symplectic_lie_of_real_span fun Y hY => ?_, ?_⟩
      · rw [hrs] at hY
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hY
        have h1 := infinitesimally_symplectic_of_mem_span witness9.2.1 ha
        have h2 := infinitesimally_symplectic_of_mem_span hl.2.1 hb
        unfold IsInfinitesimallySymplectic at h1 h2 ⊢
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        calc _ = (aᵀ * J (Fin g) ℝ + J (Fin g) ℝ * a) + (bᵀ * J (Fin g) ℝ + J (Fin g) ℝ * b) := by
              abel
          _ = 0 := by rw [h1, h2, add_zero]
      · rw [hrs]
        exact Submodule.mem_sup_left witness9.2.2
    have hN := compatible_of_admissible3 hTauProp
    have h7 := subalgebra_gradient_models g τ hτ
    refine ⟨_, hTauProp, fun τ' h' => ?_, le_of_real_span_le (hrs ▸ le_sup_left), ?_⟩
    · refine (mem_domain_iff_complex_structure_mem h'.1).2 ?_
      have := add_mem (le_of_eq hrs.symm (Submodule.mem_sup_right h'.2) :
        hcLe2 τ' - hcLe2 τ ∈ project2 (normalizingSup (partner τ) 𝔩 hnorm)) hTauProp.2.2
      simpa using this
    · have key := Submodule.finrank_sup_add_finrank_inf_eq (slice (partner τ) τ) (slice 𝔩 τ)
      rw [← slice_eq_sup_of_span_eq_sup (compatible_of_admissible3 witness9) hl hN hrs, (h7.2.2.2 _ hN).2.2.1,
        (h7.2.2.2 _ (compatible_of_admissible3 witness9)).2.2.1, (h7.2.2.2 _ hl).2.2.1, inf_comm] at key
      exact key
  · intro hτ
    have hBotCompatible : TorsionMatrixCompatibility ⊥ τ := by
      refine ⟨hτ, fun A hA => ?_, fun A hA => ?_⟩ <;>
        rw [LieSubalgebra.mem_bot] at hA <;> subst hA
      · simp [IsInfinitesimallySymplectic]
      · simp [toR]
    have hLieCompatible : IsAdmissibleExtension 𝔰 τ := ⟨hτ, fun A hA => (hLieCriterion A).1 hA, hWitnessMem2 τ hτ⟩
    refine ⟨hBotCompatible, ?_, 𝔰, hLieCompatible, ?_, ?_⟩
    · ext τ'
      constructor
      · rintro ⟨hτ', hd⟩
        rw [real_span_bot2, Submodule.mem_bot, sub_eq_zero] at hd
        exact (complex_structure_properties g).2.1 hτ' hτ hd
      · rintro rfl
        exact ⟨hτ, by simp⟩
    · ext τ'
      exact ⟨fun h => h.1, fun h => (mem_domain_iff_complex_structure_mem h).2 (hWitnessMem2 τ' h)⟩
    · have h7 := subalgebra_gradient_models g τ hτ
      rw [← (h7.2.2.2 𝔰 (compatible_of_admissible3 hLieCompatible)).2.2.1]
      refine finrank_symmetric_matrices _ fun s => ?_
      rw [(h7.2.2.2 𝔰 (compatible_of_admissible3 hLieCompatible)).1]
      exact ⟨And.left, fun hs => ⟨hs, (hReduction11 _).2 (h7.1 s hs).1⟩⟩

end Siegel2
