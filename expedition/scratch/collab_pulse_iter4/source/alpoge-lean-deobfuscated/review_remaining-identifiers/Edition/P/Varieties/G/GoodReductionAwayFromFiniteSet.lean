/- Reading edition
Combines the good reduction inputs, a full pair witness, height transfer and residue
powers of small coordinates to prove good reduction at every place outside the exceptional
set S.
-/

import P.Varieties.G.GoodReductionStepDecomposition
import P.Varieties.S.SaturatedSpecialFiberLinearForms
set_option autoImplicit false

namespace ProjectiveVarieties2.F
open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.SmoothCase2

theorem good_reduction_away_from_S_of_inputs : GoodReductionInputs → IrreducibilityStatement → HeightTransfer2 → IntegralNormalizationStatement → GoodReductionAwayFromS := by
  intro o cn tr hEntrywise N n d K _ _ S I scaleChain cut go v hv
  suffices h : ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∃ g, FieldCase2.ProjectiveSmoothnessCondition n ((move g I).comap (map O.subtype))) → HasSmoothModelAt n O I from
    h _ inferInstance (go v hv)
  rintro O hODvr ⟨g₀, s₀⟩
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  have e : I = hom_isSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext cut
  have a : ∀ g, ImportedIsSmooth n (move g I) ∧ hom_isSaturated (move g I) = move g I ∧ Hom (move g I) := fun g => ⟨((o.additionLawsExistIff N n K I).2 scaleChain).1 g,
    (o.move N K I g).2.2.2.1.trans (congrArg _ ((congrArg hom_isSaturated e).trans ((o.sat N K _).2.1.trans e.symm))), SpecialFiberLinearForms.hDist8 o.subst o.move (W.ChartIdealSaturation.hom cut) g⟩
  obtain ⟨a1, a2, a3⟩ := a g₀
  have p₀ := cn N n K O π _ hODvr ir a1 a2 a3 s₀ _ (IsLocalRing.residue O)
  obtain ⟨g, hg, sp⟩ := hEntrywise N n K O π _ hODvr ir a1 a2 a3 s₀ (by rw [← SpecialFiberLinearForms.comap_saturation_residue ir.maximalIdeal_eq]; exact Ideal.comap_isPrime _ _)
  have s₁ := tr N n K O π _ hODvr ir a1 a2 a3 s₀ g hg
  rw [(o.move N K I g₀).2.2.1] at sp s₁
  obtain ⟨hScaledLe, hTagCapacity, hFirstIndexCard⟩ := a (g₀ * g)
  refine ⟨g₀ * g, fun k _ φ => ⟨_, cn N n K O π _ hODvr ir hScaledLe hTagCapacity hFirstIndexCard s₁ k φ, fun _ => Iff.rfl, fun f hf h1 => ?_⟩, s₁⟩
  by_cases z : φ π = 0
  · exact SpecialFiberLinearForms.linearForm_eq_zero_of_mem_saturation ir.maximalIdeal_eq _ o.field sp φ z f hf h1
  have inj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun x h => by_contra fun x0 => by
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible x0 ir
    rw [map_mul, map_pow] at h
    exact mul_ne_zero (u.isUnit.map φ).ne_zero (pow_ne_zero m z) h
  have q : φ = (IsFractionRing.lift inj : K →+* k).comp O.subtype := RingHom.ext fun x => (IsFractionRing.lift_algebraMap inj x).symm
  generalize (IsFractionRing.lift inj : K →+* k) = ψ at q
  rw [q, ← W.ChartIdealSaturation.map_map_comp3, (o.closure N K K O O (RingHom.id _) _ fun _ => rfl).1] at hf
  obtain ⟨P, -, h2, h3⟩ := hScaledLe.integral k ψ
  exact h3 f ((h2 f).2 hf) h1

end ProjectiveVarieties2.F
