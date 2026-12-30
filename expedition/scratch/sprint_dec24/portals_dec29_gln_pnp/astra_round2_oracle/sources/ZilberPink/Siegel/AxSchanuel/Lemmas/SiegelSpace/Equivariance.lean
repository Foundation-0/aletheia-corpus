import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

variable {g : ℕ}

private lemma exists_sym_apply (i j : Fin g) : ∃ p : UpperTriangleIndex g, ∀ w : SymmetricCoordinateSpace g, sym w i j = w p := by
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, fun w => by simp [sym, h]⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, fun w => by simp [sym, h]⟩

private lemma isOpen_setOf_posDef {X : Type} [TopologicalSpace X] {n : Type} [Fintype n]
    (M : X → Matrix n n ℝ) (hM : Continuous M) (hS : ∀ x, (M x).IsHermitian) :
    IsOpen {x | (M x).PosDef} := by
  rw [isOpen_iff_mem_nhds]
  intro x0 hx0
  have hc : Continuous fun z : X × (n → ℝ) => z.2 ⬝ᵥ (M z.1 *ᵥ z.2) :=
    continuous_snd.dotProduct ((hM.comp continuous_fst).matrix_mulVec continuous_snd)
  have hev : ∀ᶠ x in 𝓝 x0, ∀ y ∈ sphere (0 : n → ℝ) 1, 0 < y ⬝ᵥ (M x *ᵥ y) := by
    apply (isCompact_sphere (0 : n → ℝ) 1).eventually_forall_of_forall_eventually
    intro y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    have hpos : 0 < y ⬝ᵥ (M x0 *ᵥ y) := by
      simpa using hx0.dotProduct_mulVec_pos hy0
    exact (hc.tendsto (x0, y)).eventually (lt_mem_nhds hpos)
  filter_upwards [hev] with x hx
  refine PosDef.of_dotProduct_mulVec_pos (hS x) fun y hy => ?_
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hu : ‖y‖⁻¹ • y ∈ sphere (0 : n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h := hx _ hu
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  have hi : 0 < ‖y‖⁻¹ := inv_pos.mpr hn
  simp only [star_trivial]
  by_contra hq
  replace hq := not_lt.mp hq
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hi hi).le hq]

private lemma matrixAnalyticOnNhd_fromBlocks {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {l m n o : Type} {A : E → Matrix n l 𝕜} {B : E → Matrix n m 𝕜}
    {C : E → Matrix o l 𝕜} {D : E → Matrix o m 𝕜} (hA : MatrixAnalyticOnNhd 𝕜 A s) (hB : MatrixAnalyticOnNhd 𝕜 B s)
    (hC : MatrixAnalyticOnNhd 𝕜 C s) (hD : MatrixAnalyticOnNhd 𝕜 D s) :
    MatrixAnalyticOnNhd 𝕜 (fun x => fromBlocks (A x) (B x) (C x) (D x)) s := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa using hA i j
  · simpa using hB i j
  · simpa using hC i j
  · simpa using hD i j

private lemma matrixAnalyticOnNhd_neg {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} {A : E → Matrix m n 𝕜} (hA : MatrixAnalyticOnNhd 𝕜 A s) :
    MatrixAnalyticOnNhd 𝕜 (fun x => -A x) s := fun i j => fun x hx => (hA i j x hx).neg

private lemma matrixAnalyticOnNhd_add {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} {A B : E → Matrix m n 𝕜} (hA : MatrixAnalyticOnNhd 𝕜 A s)
    (hB : MatrixAnalyticOnNhd 𝕜 B s) : MatrixAnalyticOnNhd 𝕜 (fun x => A x + B x) s := fun i j =>
  fun x hx => (hA i j x hx).add (hB i j x hx)

private lemma matrixAnalyticOnNhd_const {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} (A : Matrix m n 𝕜) : MatrixAnalyticOnNhd 𝕜 (fun _ : E => A) s :=
  fun _ _ => analyticOnNhd_const

private lemma matrixAnalyticOnNhd_sym (s : Set (SymmetricCoordinateSpace g)) : MatrixAnalyticOnNhd ℂ (fun v : SymmetricCoordinateSpace g => sym v) s := by
  intro i j
  obtain ⟨p, hp⟩ := exists_sym_apply (g := g) i j
  simp only [hp]
  exact (ContinuousLinearMap.proj (R := ℂ) p).analyticOnNhd s

private lemma matrixAnalyticOnNhd_sym_re_im (s : Set (SymmetricCoordinateSpace g)) :
    MatrixAnalyticOnNhd ℝ (fun v : SymmetricCoordinateSpace g => (sym v).map re) s ∧ MatrixAnalyticOnNhd ℝ (fun v : SymmetricCoordinateSpace g => (sym v).map im) s := by
  constructor <;>
  · intro i j
    obtain ⟨p, hp⟩ := exists_sym_apply (g := g) i j
    simp only [map_apply, hp]
    first
    | exact (reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)).analyticOnNhd s
    | exact (imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)).analyticOnNhd s

private lemma im_sym_posDef_iff (hJ2 : J2) (v : SymmetricCoordinateSpace g) :
    v ∈ HS g ↔ ((sym v).map im).PosDef := by
  have hs := ((hJ2 g).2.1 v).2
  exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩

private lemma map_ofReal_adR (γ : Sp g) (b : Mat g ℝ) :
    (AdR ℝ γ b).map ofReal = spR ℂ γ * b.map ofReal * spR ℂ γ⁻¹ := by
  have hsp : ∀ δ : Sp g, (spR ℝ δ).map ofReal = spR ℂ δ := fun δ => by
    ext i j
    simp [spR]
  have hm : ∀ M N : Mat g ℝ, (M * N).map ofReal = M.map ofReal * N.map ofReal :=
    fun M N => Matrix.map_mul (f := ofRealHom)
  simp only [AdR, hm, hsp]

private lemma spR_inv_mul (γ : Sp g) : spR ℂ γ⁻¹ * spR ℂ γ = 1 := by
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have h2 : spR ℂ γ⁻¹ * spR ℂ γ = ((γ⁻¹).1 * γ.1).map (Int.castRingHom ℂ) :=
    (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  rw [h2, h1]
  simp

theorem J3_of_holds : J3_of := by
  intro hU1 hJ1 hJ2 g
  refine ⟨?_, ?_, fun γ => ⟨?_, fun v hv => ?_⟩⟩
  ·
    have hset : HS g = {v : SymmetricCoordinateSpace g | ((sym v).map im).PosDef} :=
      Set.ext fun v => im_sym_posDef_iff hJ2 v
    rw [hset]
    refine isOpen_setOf_posDef _ ?_ fun v => ?_
    · refine continuous_pi fun i => continuous_pi fun j => ?_
      obtain ⟨p, hp⟩ := exists_sym_apply (g := g) i j
      simp only [map_apply, hp]
      exact continuous_im.comp (continuous_apply p)
    · refine IsHermitian.ext fun i j => ?_
      simp only [star_trivial, map_apply]
      rw [((hJ2 g).2.1 v).2.apply i j]
  ·
    obtain ⟨hmul, -, hinv⟩ := hU1 ℝ (SymmetricCoordinateSpace g) (HS g)
    obtain ⟨hre, him⟩ := matrixAnalyticOnNhd_sym_re_im (g := g) (HS g)
    have hY : MatrixAnalyticOnNhd ℝ (fun v : SymmetricCoordinateSpace g => ((sym v).map im)⁻¹) (HS g) :=
      (hinv _ _ him).2.2 fun v hv => ((im_sym_posDef_iff hJ2 v).1 hv).det_pos.ne'
    have hXY := (hmul _ _ _ _ _ hre hY).1
    have hXYX := (hmul _ _ _ _ _ hXY hre).1
    have hYX := (hmul _ _ _ _ _ hY hre).1
    exact matrixAnalyticOnNhd_fromBlocks hXY (matrixAnalyticOnNhd_neg (matrixAnalyticOnNhd_add him hXYX)) hY (matrixAnalyticOnNhd_neg hYX)
  ·
    obtain ⟨hmul, -, hinv⟩ := hU1 ℂ (SymmetricCoordinateSpace g) (HS g)
    have hs := matrixAnalyticOnNhd_sym (g := g) (HS g)
    have hden : MatrixAnalyticOnNhd ℂ (fun v : SymmetricCoordinateSpace g => den γ.1 (sym v)) (HS g) :=
      matrixAnalyticOnNhd_add (hmul _ _ _ _ _ (matrixAnalyticOnNhd_const _) hs).1 (matrixAnalyticOnNhd_const _)
    have hdinv : MatrixAnalyticOnNhd ℂ (fun v : SymmetricCoordinateSpace g => (den γ.1 (sym v))⁻¹) (HS g) :=
      (hinv _ _ hden).2.2 fun v hv => ((hJ2 g).2.2.2 γ v hv).1
    have hnum : MatrixAnalyticOnNhd ℂ (fun v : SymmetricCoordinateSpace g =>
        (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v + (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂)
        (HS g) :=
      matrixAnalyticOnNhd_add (hmul _ _ _ _ _ (matrixAnalyticOnNhd_const _) hs).1 (matrixAnalyticOnNhd_const _)
    have hact := (hmul _ _ _ _ _ hnum hdinv).1
    exact AnalyticOnNhd.pi fun p => hact p.1.1 p.1.2
  ·
    obtain ⟨hd, hmem, heq, -⟩ := (hJ2 g).2.2.2 γ v hv
    have hτ : sym v ∈ siegel g := hv
    have hτ' : sym (actV γ v) ∈ siegel g := hmem
    have hcx := (hJ1 g _ hτ).1
    obtain ⟨hcx', -, hinj⟩ := hJ1 g _ hτ'
    set P := fromRows (sym v) (1 : Pt g)
    set P' := fromRows (sym (actV γ v)) (1 : Pt g)
    set d := den γ.1 (sym v)
    have hdd : d * d⁻¹ = 1 := mul_nonsing_inv d (isUnit_iff_ne_zero.mpr hd)
    have hP' : P' = spR ℂ γ * P * d⁻¹ := by
      rw [heq, Matrix.mul_assoc, hdd, Matrix.mul_one]
    have hAd : (AdR ℝ γ (SiegelComplexStructureOfCoords v)).map ofReal * P' = I • P' := by
      rw [map_ofReal_adR, hP']
      calc spR ℂ γ * (SiegelComplexStructureOfCoords v).map ofReal * spR ℂ γ⁻¹ * (spR ℂ γ * P * d⁻¹)
          = spR ℂ γ * ((SiegelComplexStructure (sym v)).map ofReal * P) * d⁻¹ := by
            simp only [SiegelComplexStructureOfCoords, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (spR ℂ γ⁻¹), spR_inv_mul, Matrix.one_mul]
        _ = I • (spR ℂ γ * P * d⁻¹) := by
            rw [hcx, Matrix.mul_smul, Matrix.smul_mul]
    symm
    rw [← sub_eq_zero]
    apply hinj
    have hcx'' : (SiegelComplexStructureOfCoords (actV γ v)).map ofReal * P' = I • P' := hcx'
    rw [Matrix.map_sub, Matrix.sub_mul, hAd, hcx'', sub_self]
    exact fun a b => ofReal_sub a b

end SiegelZilberPink.AxSchanuelOnArc
