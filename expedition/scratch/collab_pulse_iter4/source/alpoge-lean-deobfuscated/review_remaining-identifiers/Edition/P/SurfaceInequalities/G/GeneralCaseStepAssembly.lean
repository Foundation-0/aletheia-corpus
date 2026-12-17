/- Reading edition
Proves the general-case step of the local drop argument by extracting combined generator
data from the tower mean hypothesis and the base hypotheses.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts
import P.SurfaceInequalities.I.IndependentTorsionCoordinates

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsGeneralCaseBasis
open scoped NNReal Classical

theorem general_case_step_proof : GeneralCaseStep := by
  intro k hKBound L Ω _ _ _ t hB r ν P a hν ha
  have hConj := k.hMoment3 hB
  obtain ⟨N, r', e, hSpan, hUnique, -⟩ := hν.2
  obtain ⟨k₀, hk⟩ := hKBound.indexWitness L Ω t hB (Fin (r + 1) → Ω) ν ⊤ hν
  obtain ⟨A, hA⟩ := hk k₀ le_rfl
  have hSpanRepr : ∀ v : Fin (r + 1) → Ω, ∃ α : Fin r' → Ω, ∑ i, α i • e i = v := fun v =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (hSpan ▸ Submodule.mem_top)
  choose co hSpanRepr using hSpanRepr
  obtain ⟨N', hNN', hN'⟩ : ∃ N' : FiniteIntermediateField L t, N.1 ≤ N'.1 ∧ ∀ v ∈ A ∪ P, ∀ i, co v i ∈ N'.1 := by
    obtain ⟨N', h1, h2, -⟩ := hConj.level N ((A ∪ P).biUnion fun v => Finset.univ.image (co v))
    exact ⟨N', h1, fun v hWitness i => h2 _ (Finset.mem_biUnion.2 ⟨v, hWitness, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)⟩
  obtain ⟨s, hs⟩ := hConj.finite N' (fun b => b.1 a = 1) ⟨a, ha, fun b hb => hb⟩
  obtain ⟨b₀⟩ := k.nonempty_scaled_point hB
  have htNe : t ≠ 0 := hB.trans.ne_zero
  let τ : NormalizedPlace L t → Ω := fun b => if b.1 t ≤ 1 then 1 else t ^ k₀
  have hTauNe : ∀ b, τ b ≠ 0 := fun b => by
    dsimp only [τ]
    split_ifs
    · exact one_ne_zero
    · exact pow_ne_zero _ htNe
  have hτ : ∀ b : NormalizedPlace L t, b.1 (τ b) = max 1 (b.1 t) ^ k₀ := fun b => by
    dsimp only [τ]
    split_ifs with h
    · simp [max_eq_left h]
    · rw [map_pow, max_eq_right (not_le.1 h).le]
  have hpos : ∀ b : NormalizedPlace L t, 0 < max 1 (b.1 t) ^ k₀ := fun b =>
    pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have hQ : ∀ (b : NormalizedPlace L t) (q : A), ν b ((τ b)⁻¹ • (q : Fin (r + 1) → Ω)) ≤ 1 := fun b q => by
    rw [norm_smul3 (hν.1 b), map_inv₀, hτ, inv_mul_le_iff₀ (hpos b), mul_one]
    exact ((hA b).1 q q.2).2
  have hgen : ∀ (b : NormalizedPlace L t) (v : Fin (r + 1) → Ω), ν b v ≤ 1 → ∃ c : A → Ω, (∀ q, b.1 (c q) ≤ 1) ∧
      v = ∑ q, c q • ((τ b)⁻¹ • (q : Fin (r + 1) → Ω)) := by
    intro b v hWitness
    obtain ⟨c, hc, hcRepr⟩ := (hA b).2 (τ b • v) Submodule.mem_top
      (by rw [norm_smul3 (hν.1 b), hτ]; exact mul_le_of_le_one_right' hWitness)
    refine ⟨fun q => c q, fun q => hc q, ?_⟩
    have hv' : v = (τ b)⁻¹ • (τ b • v) := by rw [smul_smul, inv_mul_cancel₀ (hTauNe b), one_smul]
    rw [hv', hcRepr, Finset.smul_sum, Finset.sum_coe_sort A (fun q => c q • ((τ b)⁻¹ • q))]
    exact Finset.sum_congr rfl fun q _ => smul_comm _ _ _
  have hunit : ∀ (b : NormalizedPlace L t) (p : Fin (r + 1) → Ω), p ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ ν b (c • p) = 1 :=
    fun b p hp => exists_smul_norm_eq_one (hν.1 b) hp
  choose! cn hC0Eq hComparison5 using hunit
  have hSingleNe : (Pi.single 0 1 : Fin (r + 1) → Ω) ≠ 0 := by
    intro h
    simpa using congr_fun h 0
  let Con : Finset (NormalizedPlace L t × (Fin (r + 1) → Ω)) :=
    insert (b₀, cn b₀ (Pi.single 0 1) • Pi.single 0 1)
      ((s ×ˢ P.filter (· ≠ 0)).image fun x => (x.1, cn x.1 x.2 • x.2))
  have hConValue : ∀ x ∈ Con, ν x.1 x.2 = 1 := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hComparison5 b₀ _ hSingleNe
    · obtain ⟨⟨b, p⟩, hmem, rfl⟩ := Finset.mem_image.1 hx
      exact hComparison5 b p (Finset.mem_filter.1 (Finset.mem_product.1 hmem).2).2
  obtain ⟨h, hη, hEtaSpec⟩ := exists_orthonormal_extension k hB hν.1 e N' A co hSpanRepr (fun v hWitness => hN' v (Finset.mem_union_left _ hWitness))
    τ hQ hgen Con hConValue r le_rfl
  have hli : LinearIndependent Ω h := by
    have h1 := (hEtaSpec _ (Finset.mem_insert_self _ _)).linear_independent2
    have h2 : LinearIndependent Ω (fun j => (τ b₀)⁻¹ • h j) := by
      simpa using h1.comp Fin.succ (Fin.succ_injective _)
    have h3 := h2.units_smul (fun _ => Units.mk0 (τ b₀) (hTauNe b₀))
    convert h3 using 1
    funext j
    simp [Units.smul_def, smul_smul, hTauNe b₀]
  have hSpanNeTop : Submodule.span Ω (Set.range h) ≠ ⊤ := by
    intro htop
    have h1 : finrank Ω (Submodule.span Ω (Set.range h)) ≤ r := by
      simpa [Set.finrank] using finrank_range_le_card (R := Ω) h
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span Ω (Set.range h) := by
    by_contra hc
    exact hSpanNeTop (eq_top_iff.2 fun x _ => not_not.1 fun hx => hc ⟨x, hx⟩)
  refine ⟨Matrix.of (Fin.snoc h w), ?_, ?_⟩
  · have hLinInd : LinearIndependent Ω (Fin.snoc h w : Fin (r + 1) → Fin (r + 1) → Ω) :=
      linearIndependent_finSnoc.2 ⟨hli, hw⟩
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      ((Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of (Fin.snoc h w))).1 hLinInd)).ne_zero
  intro b' hb' p hp v hWitness
  have hSnocCast : (fun i : Fin r => Matrix.of (Fin.snoc h w) i.castSucc) = h := by
    funext i
    show (Fin.snoc h w : Fin (r + 1) → Fin (r + 1) → Ω) i.castSucc = h i
    simp
  rw [hSnocCast] at hWitness
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hWitness
  obtain ⟨b, hbs, hbsEq⟩ := (hs b').resolve_left hb'
  obtain ⟨γ, hγ⟩ := hConj.conj N' b b' fun x hx => (hbsEq x hx).symm
  have hfix : ∀ x ∈ N'.1, γ x = x := fun x hx => γ.commutes ⟨x, hx⟩
  have hGammaApp := hUnique (restrictAut hNN' γ) b b' fun x => by rw [restrictAut_apply]; exact hγ x
  choose η hGenNotMem hEtaClosure using hη
  have hCoMem : ∀ n, co p n ∈ N'.1 := hN' p (Finset.mem_union_right _ hp)
  have hExpand : ∀ d' : Fin r → Ω, p + ∑ j, d' j • h j = ∑ n, (co p n + ∑ j, d' j * η j n) • e n := by
    intro d'
    simp only [hEtaClosure, add_smul, Finset.sum_add_distrib, Finset.sum_smul, mul_smul, Finset.smul_sum, hSpanRepr p]
    rw [Finset.sum_comm]
  have e1 : ν b' p = ν b p := by
    conv_lhs => rw [← hSpanRepr p]
    rw [hGammaApp]
    congr 1
    conv_rhs => rw [← hSpanRepr p]
    exact Finset.sum_congr rfl fun n _ => by rw [restrictAut_apply, hfix _ (hCoMem n)]
  have e2 : ν b' (p + ∑ j, d j • h j) = ν b (p + ∑ j, γ (d j) • h j) := by
    rw [hExpand d, hGammaApp, hExpand fun j => γ (d j)]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [restrictAut_apply, map_add, map_sum, map_mul, hfix _ (hCoMem n), hfix _ (hGenNotMem _ n)]
  rw [e1, e2]
  by_cases hp0 : p = 0
  · rw [hp0, norm_zero_eq (hν.1 b)]
    exact zero_le
  have hx : (b, cn b p • p) ∈ Con := Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨(b, p), Finset.mem_product.2 ⟨hbs, Finset.mem_filter.2 ⟨hp, hp0⟩⟩, rfl⟩)
  have hmem : cn b p • ∑ j, γ (d j) • h j ∈ Submodule.span Ω (Set.range fun j => (τ b)⁻¹ • h j) := by
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
    have : h j = τ b • ((τ b)⁻¹ • h j) := by rw [smul_smul, mul_inv_cancel₀ (hTauNe b), one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h4 := ExistsGeneralCaseBasis.IsOrthonormal2.head_norm_le_add_span (hEtaSpec _ hx) hmem
  rw [← smul_add, norm_smul3 (hν.1 b), norm_smul3 (hν.1 b)] at h4
  exact le_of_mul_le_mul_left h4 (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hC0Eq b p hp0)))

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
