/- Reading edition
Obtains bounded homogeneous equations over a finitely generated field for closed sets and
uses projection estimates to bound the complexity of arithmetic orbits.
-/

import P.AdditionalResults.A.AlgebraicSpecializationOfPoints
import P.AdditionalResults.S.SiegelActionSpecialSetCounting

set_option autoImplicit false
noncomputable section
namespace GrowthBounds
open Siegel2 Matrix Complex MvPolynomial Polynomial5
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem exists_field_of_definition {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (hN : F.NoetherianClosedSystem X (F.coordForm θ)) {V : Set A}
    (hV : F.Closed2 X (F.coordForm θ) V) : ∃ δ D K, FinitelyGeneratedOfDegree2 D K ∧ IsCutOutByHomogeneousEquations X θ K δ V := by
  classical
  obtain ⟨T, hT, rfl⟩ := hV
  obtain ⟨_, ⟨s, hs, rfl⟩, hMin⟩ := hN.wf {Y | ∃ s : Finset (A → ℂ), ↑s ⊆ T ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, by simp, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hs.trans hT, rfl⟩)
  choose k P h1 _ h3 using fun f : s => hT (hs f.2)
  obtain ⟨r, e, b, hb, H⟩ := nonzeroPointFinset.exists_transcendence_basis_bound (Finset.univ.biUnion fun f => (P f).coeffs)
  obtain ⟨a1, a2⟩ := H 1 ⊥ inferInstance IntermediateField.finrank_bot.le _ fun x hx =>
    IntermediateField.mem_bot.2 ⟨⟨x, Subfield.subset_closure hx⟩, rfl⟩
  refine ⟨Finset.univ.sup k, _, _, ⟨r, b, _, hb, a1, a2, rfl⟩, Set.range P, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    refine ⟨⟨k f, Finset.le_sup (Finset.mem_univ f), h1 f⟩, fun m => ?_⟩
    by_cases h0 : (P f).coeff m = 0
    · rw [h0]
      exact IntermediateField.zero_mem _
    · exact IntermediateField.subset_adjoin (IntermediateField.adjoin ℚ (Set.range b)) _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ f, coeff_mem_coeffs m h0⟩)
  · ext τ
    refine and_congr_right fun hτ => ⟨?_, fun h f hf => ?_⟩
    · rintro h _ ⟨f, rfl⟩
      exact (congrFun (h3 f) τ).symm.trans (h f (hs f.2))
    · exact (hMin ⟨insert f s, by simpa [Set.insert_subset_iff, hf] using hs, rfl⟩
        (fun x hx => ⟨hx.1, fun f' hf' => hx.2 f' (Finset.mem_insert_of_mem hf')⟩)
        ⟨hτ, fun f' hf' => (congrFun (h3 ⟨f', hf'⟩) τ).trans (h _ ⟨_, rfl⟩)⟩).2 f (Finset.mem_insert_self f s)

theorem complexity_bound_of_orbit_count (f : IsTrivialOn) {M N : ℕ} {𝒯} {c C ω : ℝ} (hl : GradingRep g M 𝒯) {Γ : Subgroup (SubFamily g)} (hΓ : Over Γ M)
    (hFundamentalDomain : ∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, IsReduced3 c (act2 γ.1 τ)) (hS : projectionEntryBound g c C) {S : Set (CoordinateFamily g)} (h : HasSpecialLevel M S N)
    (hω : C * N ^ 2 ≤ ω) : ComplexityAtMost2 Γ ω (orbitSet Γ S) := by
  obtain ⟨𝔥, τ, hA, hD, rfl⟩ := h
  obtain ⟨γ, hγ⟩ := hFundamentalDomain τ hA.1
  obtain ⟨hcj, -, hDen⟩ := f.hRouting2 g _ ((f.hLTwo g).2.1 γ).1
  obtain ⟨hAdm2, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := hDen 𝔥 hAdm2 h'
  obtain ⟨-, -, hadm, hws, -⟩ := hτ τ hA.1
  rw [← funext ((f.hLTwo g).1 γ.1)] at hadm hws
  obtain ⟨hAdm, hdom, -⟩ := (f.hStabilizer g _).2.1 hAdm2 (hadm hA)
  have hD' := hden γ rfl N hD
  obtain ⟨v, hb, hv⟩ := hS hAdm2 _ N hγ hAdm hD'
  have hs : ∀ (q : SymplecticIndex g × SymplecticIndex g) i j, map_mem2 v (single q.1 q.2 1) i j = v (i, j) q := fun q i j => by
    rw [map_mem2, Matrix.of_apply, Finset.sum_eq_single q (fun q' _ h => by
      rw [single_apply_of_ne _ _ _ _ _ fun h' => h (Prod.ext h'.1.symm h'.2.symm), mul_zero]) (by simp)]
    simp
  refine ⟨γ⁻¹, hAdm2, ?_, fun A hA' => ?_⟩
  · rw [saturate_level_subgroup_eq f.hLTwo hl hΓ fun _ h => h.1, hdom, ← hws, ← ((f.hStabilizer g τ).2.1 𝔥 hA).2.1, Set.image_image,
      Set.image_congr fun x hx => arithmetic_action_inv_action f.hLTwo γ hx.1, Set.image_id']
  · have h1 := ((f.polyPerturbation g hAdm2 _ hAdm).2.2.2.2.2 N v ⟨hD'.1, hv⟩).2.1 (toR A) (Submodule.subset_span ⟨A, hA', rfl⟩)
    have hN : (N : ℚ) ≠ 0 := by exact_mod_cast hD'.1.ne'
    have e : A = ∑ q : SymplecticIndex g × SymplecticIndex g, (A q.1 q.2 / N) • intToRat (map_mem2 v (single q.1 q.2 1)) := by
      ext i j
      have h2 := congrFun (congrFun h1 i) j
      simp only [map_mem2, toR, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h2
      have h3 : ∑ q : SymplecticIndex g × SymplecticIndex g, (v (i, j) q : ℚ) * A q.1 q.2 = N * A i j := by exact_mod_cast h2
      simp only [Matrix.sum_apply, Matrix.smul_apply, intToRat, Matrix.map_apply, hs, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div,
        mul_comm (A _ _), h3]
      rw [mul_div_cancel_left₀ _ hN]
    rw [e]
    refine sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(hv _).1, _, rfl, fun i j => ?_⟩)
    rw [hs]
    exact (hb _ _).trans hω

end GrowthBounds
