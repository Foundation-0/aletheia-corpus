/- Reading edition
Proves that suitable ideals over number fields admit, after a linear change of
coordinates, bounded degree generators with integral models controlled by the discriminant
and bad primes.
-/

import P.Varieties.D.DedekindIntegralGenerators
import P.Varieties.I.IntegralGeneratorsOfHomogeneousIdeals
set_option autoImplicit false

namespace ProjectiveVarieties2.C
open MvPolynomial hiding funext
open NumberField IsDedekindDomain SmoothHypersurfaces2 Module ProjectiveVarieties2.B
open IntegralGenerators in
theorem normalized_integral_generators : CoreFoundations → NormalizedIntegralGenerators := by
  classical
  intro o
  have k := o.toDirectionsIncluded.toFormLaws.toEquationLaws
  obtain ⟨sectionDefect, hComputable, hSection9⟩ := o.orderInput
  obtain ⟨cf, c₁, g1⟩ := o.localApproximation
  have ad := fun f g a b => ((o.addClosure f g).2 a b).1
  have cp := ad _ _ c₁ (ad _ _ hComputable ((o.addClosure _ _).2 (Computable.const 2) ((o.addClosure _ _).2 (ad _ _ hComputable (Computable.const 1)) Computable.id).2.2.1).2.1)
  obtain ⟨C, hCComputable, hC⟩ : ∃ C : ℕ → ℕ, Computable C ∧ ∀ σ, cf σ + (sectionDefect σ + 2 * (sectionDefect σ + 1) ^ σ) = C σ := ⟨_, cp, fun _ => rfl⟩
  refine ⟨C, hCComputable, fun σ N n d K _ _ S I hσ hI => ?_⟩
  obtain ⟨basis, cut, gt, red⟩ := hI
  obtain ⟨sigmaBound, hSection9⟩ := hSection9 σ
  replace g1 := g1 σ N (le_self_add.trans hσ) K
  replace hC := hC σ
  generalize sectionDefect σ = D at sigmaBound hSection9 hC
  generalize cf σ = c at g1 hC
  generalize C σ = c' at hC ⊢
  have hPowLe := Nat.pow_le_pow_right D.succ_pos (le_self_add.trans hσ)
  obtain ⟨-, D1, -⟩ := LocalEquivalenceHeightBounds.norm2 S
  obtain ⟨hValSubringClass, hMinPoly⟩ := o.heightInput.2 K
  have m₀ : importedIsModel n d 0 0 I := ⟨cut, basis.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (basis.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  have m₁ := ((o.additionLawsExistIff N n K I).1 d 0 0 m₀).2.2 D ((le_add_self.trans hσ).trans sigmaBound)
  obtain ⟨q, F, hF⟩ := weightedColumnBlocks I D
  have a := fun j => (hF _).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨T, hT⟩ := exists_finset_eventually_holds k a (generators_saturate_and_stay_prime k o.saturation6 m₁ a fun f p => mem_gen_of_mem_span ((hF f).2 p)).2.1
  obtain ⟨S₀, h₀⟩ := LocalEquivalenceHeightBounds.exists_finite_exceptional_primes T
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ g : GL (Fin N) K, (v ∉ S₀ → g = 1) ∧ (v ∉ S → P (N - (n + 1)) D (v.valuation K).valuationSubring (move g I)) := fun v => by
    by_cases m : v ∈ S₀ ∧ v ∉ S
    · obtain ⟨g, h⟩ := red v m.2
      have : IsDiscreteValuationRing (v.valuation K).valuationSubring := inferInstance
      obtain ⟨q, G, e⟩ := weightedColumnBlocks ((move g I).comap (map (v.valuation K).valuationSubring.subtype)) D
      exact ⟨g, fun h => (h m.1).elim, fun _ => ⟨q, G, fun j => (e _).1 (Submodule.subset_span ⟨j, rfl⟩),
        (hSection9 N n d 0 0 K _ _ hσ ((k.hEquationTransfer N n 0 0 K I g).2 d m₀) h q G this e).1⟩⟩
    · exact ⟨1, fun _ => rfl, fun h => by rw [(k.move N K I 1).1]; exact hT _ (h₀ v fun s => m ⟨s, h⟩)⟩
  choose g hgEqOne three_le_two_pow_I_one using ch
  obtain ⟨γ, t, t0, hApprox, ht⟩ := g1 S₀ g hgEqOne
  obtain ⟨G, hG⟩ := DedekindIdealGenerators.exists_integral_homogeneous_generators (D := D) (c := c') ((Nat.mul_le_mul_left 2 hPowLe).trans (le_add_self.trans (le_add_self.trans hC.le))) (move γ I)
  have hTopMem := ValuationSubring.mem_top (K := K)
  obtain ⟨G₀, rfl, e₀⟩ := hG ⊤
  have m₂ := (k.hEquationTransfer N n 0 0 K I γ).2 D m₁
  obtain ⟨e, -, f, pr⟩ := generators_saturate_and_stay_prime k o.saturation6 m₂ (G := quarterMin (⊤ : ValuationSubring K).subtype G₀)
    (fun j => ((e₀ _).1 (Submodule.subset_span ⟨j, rfl⟩)).imp id fun h => h.map _) fun f h => by
      obtain ⟨f, rfl⟩ := map_surjective (⊤ : ValuationSubring K).subtype (fun x => ⟨⟨x, hTopMem x⟩, rfl⟩) f
      rw [((k.gen N _ _ G₀).2.2.2 K _).1]
      exact Ideal.mem_map_of_mem _ (mem_gen_of_mem_span ((e₀ f).2 ⟨h.1, h.2.of_map (ValuationSubring.subtype_injective _)⟩))
  obtain ⟨R, _, _, x, hX, hStage, ge⟩ := o.periodExport N n D K _ _ f (pr _)
  refine ⟨D, le_self_add.trans (le_add_self.trans hC.le), γ, t, _, t0, hApprox.trans ((o.heightBound19 c c' _ _ 0 _ _ finrank_pos D1).2.2.1 (le_self_add.trans hC.le) le_rfl le_rfl), e, m₂,
    ⟨f, R, _, _, x, hX, hStage, ge, gt R _ (isFunctionField_mulVec_of_move k e hX)⟩, fun O u => ?_⟩
  obtain ⟨p1, hp1⟩ := LocalEquivalenceHeightBounds.valuation_nat_factors_eq_one _ u
  obtain ⟨G₁, b, e₁⟩ := hG O
  refine ⟨G₁, b, P.symplecticIndex_of_span_subset k (D := D) (I := move γ I) ?_ fun f h => mem_gen_of_mem_span ((e₁ f).2 h)⟩
  obtain rfl | ⟨v, rfl⟩ := hValSubringClass O
  · exact (hT _ fun x _ => hTopMem x).of_move_integral k fun _ _ => ⟨hTopMem _, hTopMem _⟩
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  rw [← mul_inv_cancel_left (g v) γ, ← (k.move N K I (g v)).2.2.1]
  refine (three_le_two_pow_I_one v fun m => hMinPoly S v m hp1).of_move_integral k fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact LocalEquivalenceHeightBounds.mem_of_unit_valuation_mul_mem _ p1 (mm _ (ht v i j).2)
end ProjectiveVarieties2.C
