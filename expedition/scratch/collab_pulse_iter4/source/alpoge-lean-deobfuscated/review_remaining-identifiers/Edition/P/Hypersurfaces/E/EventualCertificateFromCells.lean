/- Reading edition
Combines size facts, an eventual bounded-witness criterion and a cell decomposition to
show that algebraically independent parameters admit certificates for all sufficiently
large bounds b.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates

namespace SmoothHypersurfaces2.Vojta
open Filter

theorem eventually_certificate_of_cells : Sized2 → DiagonalRestrictionOfValuations → CellDecomposition → JacobianDataOfFrames := by
  intro sz cc ce ι K _ _ _ p m y τ f top hFormula hfNeZero h
  obtain ⟨c, u, ξ, D, h1, h2⟩ := ce ι K p m y τ f hFormula h
  have q := fun t => (sz ι K y t).1 (top.ge IntermediateField.mem_top)
  have hValGeOne : ∀ (O : ValuationSubring K) (x : K), x ≠ 0 → x⁻¹ ∈ O → 1 ≤ O.valuation x := fun O x n a =>
    (inv_le_one₀ ((O.valuation.pos_iff).2 n)).1 ((map_inv₀ O.valuation x).ge.trans ((O.valuation_le_one_iff _).2 a))
  have on : ∀ k : Option (Fin p), k.elim 1 τ ≠ 0 ∧ ∃ i, one2 τ i = k.elim 1 τ := fun k => by
    cases k with
    | none => exact ⟨one_ne_zero, 0, rfl⟩
    | some a => exact ⟨hFormula.ne_zero a, a.succ, rfl⟩
  have c1 := cc Unit (Option (Fin p)) K c (fun _ => 0) (fun j i => base_scale_input (u j) (fun a i => D j a (u j i)) ^ m / f / i.elim 1 τ) (fun _ _ => 0) fun O o _ =>
    (h2 O o).imp fun j r k _ => by
      obtain ⟨n, i, e⟩ := on k
      refine hValGeOne O _ (div_ne_zero (div_ne_zero (pow_ne_zero _ (h1 j).2.1) hfNeZero) n) ?_
      have := mul_mem (r.2.1 i) (pow_mem r.1 m)
      rwa [e, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero m (h1 j).1), ← inv_div, ← div_div] at this
  have c2 := cc ι (Option (Fin p) ⊕ Option (Fin p ⊕ Fin p)) K c y (fun j => scaledAndReciprocalFamily ((base_scale_input (u j) (fun a i => D j a (u j i)) * ξ j) ^ m / f) τ (u j) (ξ j))
    (fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹) fun O o z => (h2 O o).imp fun j r k a => by
      rcases k with k | k
      · obtain ⟨n, i, e⟩ := on k
        refine hValGeOne O _ (div_ne_zero (div_ne_zero (pow_ne_zero _ (mul_ne_zero (h1 j).2.1 (h1 j).1)) hfNeZero) n) ?_
        have := r.2.1 i
        rwa [e, ← inv_div, ← div_div] at this
      have w := (r.2.2 z).resolve_left (hValGeOne O _ (h1 j).1 a).not_gt
      rcases k with _ | i | i
      · exact hValGeOne O _ (inv_ne_zero (h1 j).1) ((inv_inv (ξ j)).symm ▸ r.1)
      · exact (w i).ge
      · exact ((map_inv₀ O.valuation (u j i)).trans ((congrArg _ (w i)).trans inv_one)).ge
  have hAlgCoeffs := fun j i => ((sz (Fin p) K τ (u j i)).2 (isAlgebraic_algebraMap (⟨u j i, (h1 j).2.2.2 i⟩ : IntermediateField.adjoin ℚ (Set.range τ)))).2 (D j) (h1 j).2.2.1
  filter_upwards [c1, c2, eventually_ge_atTop c, eventually_ge_atTop m, q f, eventually_all.2 fun a => q (τ a),
    eventually_all.2 fun j => (q (ξ j)).and (eventually_all.2 fun i => (q (u j i)).and (hAlgCoeffs j i))] with b a1 a2 a3 hCoeffPos2 hDegPos13 hNe51 a7 E
  exact ⟨c, a3, m, hCoeffPos2, u, fun j a i => D j a (u j i), ξ, f,
    fun P _ z => (hFormula.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero P z, hfNeZero, hDegPos13, fun a => ⟨hFormula.ne_zero a, hNe51 a⟩,
    fun j => ⟨(h1 j).1, (h1 j).2.1, a7 j⟩, a1, a2⟩

end SmoothHypersurfaces2.Vojta
