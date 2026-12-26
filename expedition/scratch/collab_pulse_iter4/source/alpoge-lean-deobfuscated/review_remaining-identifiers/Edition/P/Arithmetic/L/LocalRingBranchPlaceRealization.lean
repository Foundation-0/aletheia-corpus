/- Reading edition
Proves from bundled local ring hypotheses that every non-generic parameter local ring
above a base valuation subring arises both from a component branch and from composite
place valuations bounded on that ring.
-/

import P.Arithmetic.V.ValuationSubringCoverLemmas

namespace ArithmeticCore.Pipeline
open coordinateData.V IsLocalRing ParameterLocalRing ValuationCovers

theorem local_ring_branch_place_realization (h : HypValuationBounds) : LocalRingRealization := by
  intro K L _ _ _ _ _ _ W hW f hf U hU m
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  obtain ⟨φ, hφ, hPhiSpec, hPhiAux, hPhiExtra, el⟩ := exists_transcendental_replacement hU (h.closure K L W hW f hf).2.2.1 hf m
  simp only [GoodReductionData.localizedCoordinateSubring, hPhiExtra, el]
  obtain ⟨fin, ne, -, top, cl, -⟩ := h.closure K L W hW φ hPhiSpec
  have hHProp := (h.valuationBounds K L W hW φ hPhiSpec U hU).2.2.2.2.2.2.1 hPhiAux
  obtain ⟨a, ha, va⟩ := exists_scalar_sub_valuation_lt_one hU hφ hPhiAux
  have mem : φ - algebraMap K L a ∈ localizedCoordinateSubring W φ U := sub_mem (integral_closure_le_local_ring hφ generator_mem_integral_closure) (algebra_map_mem_local_ring ha)
  have a0 : φ - algebraMap K L a ≠ 0 := fun e => hPhiSpec (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  have hExistsP : ∀ V ∈ residualTranscendenceLocus W φ, localizedCoordinateSubring W φ U ≤ V.V.toSubring → ∃ P, localizedCoordinateSubring W φ (GoodReductionData.ring ⟨V, P⟩) = localizedCoordinateSubring W φ U := by
    intro V hVMem11 le
    obtain ⟨_, -⟩ := hV V
    let ρ : localizedCoordinateSubring W φ U →+* V.residueField4 := (residue V.V).comp ((localizedCoordinateSubring W φ U).subtype.codRestrict V.V fun y => le y.2)
    have hρ : ∀ y, ρ y = V.reduce2 y := fun y => (V.reduce_of_mem3 (le y.2)).symm
    let I : Ideal (localizedCoordinateSubring W φ U) := (maximalIdeal U).comap ((localizedCoordinateSubring W φ U).subtype.codRestrict U fun y => local_ring_le_valuation_subring hU y.2)
    have hI : ∀ y, y ∈ I ↔ U.valuation y < 1 := fun y => U.valuation_lt_one_iff _
    obtain ⟨O, hO⟩ := exists_valuationSubring_of_ideal ρ I fun y hy e => by
      obtain ⟨n, i⟩ := one_sub_inv_mem_of_small y.2 ((hI y).1 hy)
      refine V.reduce_ne_zero_iff.2 (valuation_eq_one_of_mem_of_inv_mem2 n (le (sub_mem (one_mem _) y.2)) (le i)) ?_
      rw [V.reduce_sub5 V.V.one_mem (le y.2), V.reduce_one4, ← hρ, e, sub_self]
    obtain ⟨P, hP⟩ := exists_place_of_valuation_subring (k := ResidueField W) O (fun e => by
      have := (valuation_lt_one_iff2 _).1 ((hO ⟨_, mem⟩).2 ((hI _).2 va))
      rw [hρ, V.reduce_eq_zero_iff2 (le mem), e] at this
      exact this.elim (hVMem11.2 a).not_gt fun c => c (ValuationSubring.mem_top _)) fun c => by
      obtain ⟨c, rfl⟩ := residue_surjective c
      rw [← V.reduce_algebraMap3]
      exact hρ ⟨_, algebra_map_mem_local_ring c.2⟩ ▸ (hO _).1
    obtain ⟨hCompat85, hr⟩ := hb ⟨V, P⟩
    refine ⟨P, ((local_ring_eq_iff_dominates hU hCompat85).2 fun x hx => ⟨(hr x).2.1.2 ⟨le hx, (hP _).1 (hρ ⟨x, hx⟩ ▸ (hO _).1)⟩,
      fun l => (hr x).2.2.2 ⟨le hx, ?_⟩⟩).symm⟩
    have := (hO ⟨x, hx⟩).2 ((hI _).2 l)
    rw [hρ, show O = P.1.valuationSubring from ValuationSubring.ext _ _ hP] at this
    exact P.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2 this
  have hQCompare : ∀ Q : Place2 K L, (∀ x ∈ localizedCoordinateSubring W φ U, Q.1 x ≤ 1) → localizedCoordinateSubring W φ (compositeValuationSubring W Q) = localizedCoordinateSubring W φ U := by
    intro Q le
    obtain ⟨hCompat85, hr⟩ := hQ Q
    have lt : ∀ x ∈ localizedCoordinateSubring W φ U, U.valuation x < 1 → (compositeValuationSubring W Q).valuation x < 1 := fun x hx l => by
      refine (hr x).2.2.2 ⟨le x hx, (valuation_lt_one_iff2 _).2 (or_iff_not_imp_left.2 fun c0 ci => ?_)⟩
      obtain ⟨n, i⟩ := one_sub_inv_mem_of_small (mul_mem (algebra_map_mem_local_ring ci) hx) (by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 ((hU _).2 ci))).trans_lt l)
      have := le _ i
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 n)), show 1 - algebraMap K L (Q.ev x)⁻¹ * x =
        algebraMap K L (-(Q.ev x)⁻¹) * (x - algebraMap K L (Q.ev x)) by
          rw [mul_sub, ← map_mul, neg_mul, inv_mul_cancel₀ c0, map_neg, map_neg, map_one]; ring,
        map_mul, Q.2.2 _ (by simpa using c0), one_mul] at this
      exact this.not_gt (Q.valuation_sub_ev_lt_one (le x hx))
    refine ((local_ring_eq_iff_dominates hU hCompat85).2 fun x hx => ⟨?_, lt x hx⟩).symm
    obtain ⟨c, hc, l⟩ := hHProp x hx
    simpa using (compositeValuationSubring W Q).add_mem _ _ (((compositeValuationSubring W Q).valuation_le_one_iff _).1
      (lt _ (sub_mem hx (algebra_map_mem_local_ring hc)) l).le) ((hCompat85 c).2 hc)
  have hB : ∀ V ∈ residualTranscendenceLocus W φ, hScaleBound10 W.toSubring φ ≤ V.V.toSubring := fun V hVMem11 => integral_closure_le_valuation_subring V.above hVMem11.1
  refine ⟨?_, ?_, hExistsP, hQCompare⟩
  · by_contra! c
    choose! t hMem165 ht using fun V (hVMem11 : V ∈ residualTranscendenceLocus W φ) => exists_denominator_valuation_lt_one hφ (hB V hVMem11)
      fun le => (hExistsP V hVMem11 le).elim fun P => c ⟨V, P⟩ hVMem11
    have hProdMem14 : ∏ V ∈ fin.toFinset, t V ∈ den W U φ := prod_mem fun V hVMem11 => hMem165 V (fin.mem_toFinset.1 hVMem11)
    obtain ⟨e, e0, ⟨V, hVMem11, ev⟩, he⟩ := exists_normalizing_constant_on_finite_set fin ne (x := ∏ V ∈ fin.toFinset, t V)
      (fun z => by simpa [z] using hProdMem14.2) fun V => (hV V).2.1 _
    have := integral_closure_le_valuation_subring hU hφ ((cl _).2 ⟨by
      rw [div_eq_mul_inv, ← map_inv₀]; exact mul_mem (integral_closure_of_generator_mono le_top hProdMem14.1) (algebraMap_mem_integral_closure trivial), he⟩)
    refine ((div_mem_iff_valuation_le2 U (by simpa using e0)).1 this).not_gt ?_
    classical
    rw [hProdMem14.2, valuation_algebraMap_lt_one_iff hU, ← valuation_algebraMap_lt_one_iff V.above, ← ev, ← Finset.prod_erase_mul _ t (fin.mem_toFinset.2 hVMem11), map_mul]
    refine (mul_le_of_le_one_left' ((V.V.valuation_le_one_iff _).2 ?_)).trans_lt (ht V hVMem11)
    exact prod_mem fun V' m' => hB V hVMem11 (hMem165 V' (fin.mem_toFinset.1 (Finset.mem_of_mem_erase m'))).1
  · by_contra! c
    obtain ⟨s, hProdMem14, hs⟩ := clear (W := W) (x := (φ - algebraMap K L a)⁻¹) hφ top fun Q le => (c Q (hQCompare Q le)).elim
    rw [← div_eq_mul_inv] at hs
    have := integral_closure_le_valuation_subring hU hφ ((cl _).2 ⟨hs, fun V hVMem11 => (div_mem_iff_valuation_le2 _ a0).2
      (((V.V.valuation_le_one_iff _).2 (hB V hVMem11 hProdMem14.1)).trans (hVMem11.2 a))⟩)
    exact ((div_mem_iff_valuation_le2 U a0).1 this).not_gt (hProdMem14.2 ▸ va)

end ArithmeticCore.Pipeline
