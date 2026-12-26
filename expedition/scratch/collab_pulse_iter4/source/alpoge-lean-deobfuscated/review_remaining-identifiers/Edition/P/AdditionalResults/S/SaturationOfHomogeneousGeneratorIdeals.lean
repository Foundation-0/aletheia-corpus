/- Reading edition
Combines saturation properties of ideals and generator properties to show that homogeneous
degree-d generators spanning a saturated ideal satisfy the expected conditions and their
generated ideal saturates back to it.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness
set_option autoImplicit false

open MvPolynomial ProjectiveVarieties2 SmoothHypersurfaces2

theorem ProjectiveVarieties2.saturation_of_homogeneous_generators : ProjectiveVarieties2.SaturationLaws → ProjectiveVarieties2.GeneratorLaws → ProjectiveVarieties2.CompleteIntersectionCriterion → ProjectiveVarieties2.NiceGeneratorsOfIdeal := by
  intro hSB hGEstimate hGDivE N n d a b K J _ _ _ I G hM hLocalData hG
  obtain ⟨h1, h2, -, -, h5, h6, -⟩ := hSB N K (ProjectiveVarieties2.gen G)
  obtain ⟨hGenSpec, -, -, -⟩ := hGEstimate N K J G
  have hgen : ProjectiveVarieties2.gen G = Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} := by
    show Ideal.span (Set.range G) = _
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 fun g hg => ?_)
    · rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ((hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩))
    · exact (Submodule.span_le (p := (Ideal.span (Set.range G)).restrictScalars K)).2
        (fun x hx => Ideal.subset_span hx) ((hG g).2 hg)
  have hSatEq : ProjectiveVarieties2.hom_isSaturated (ProjectiveVarieties2.gen G) = I := by
    ext f
    rw [hM.cut f, ← hgen]
    exact Iff.rfl
  obtain ⟨P, hPp, hPIntegral, hPSpec12⟩ := hM.integral K (RingHom.id K)
  have hMapId : I.map (MvPolynomial.map (RingHom.id K)) = I := by
    rw [show (MvPolynomial.map (RingHom.id K) : ProjectiveVarieties2.Poly2 N K →+* ProjectiveVarieties2.Poly2 N K) = RingHom.id _ from
      RingHom.ext MvPolynomial.map_id, Ideal.map_id]
  have hSaturationEq : ProjectiveVarieties2.hom_isSaturated I = I := by rw [← hSatEq]; exact h2
  have hIP : ∀ f ∈ I, f ∈ P := fun f hf => (hPIntegral f).2 (by rw [hMapId]; exact fun _ => ⟨0, by simpa using hf⟩)
  have hPSubI : ∀ f ∈ P, f ∈ I := fun f hf => by
    have h := (hPIntegral f).1 hf
    rw [hMapId] at h
    rw [← hSaturationEq]
    exact h
  have hXNotMem : ∀ l, (X l : ProjectiveVarieties2.Poly2 N K) ∉ P := fun l h =>
    MvPolynomial.X_ne_zero l (hPSpec12 _ h (MvPolynomial.isHomogeneous_X (R := K) l))
  obtain ⟨e, γ, hc⟩ := hM.canonical
  have hHeightCond : ProjectiveVarieties2.DeterminantChartData n a b e (ProjectiveVarieties2.gen G) γ := (h6 n a b e γ).1 (by rw [hSatEq]; exact hc)
  have hfr : ∀ (k : Type) [Field k] (φ : K →+* k) (x : Fin N → k), ProjectiveVarieties2.On2 (ProjectiveVarieties2.gen G) φ x →
      ∃ w : Fin (n + 1) → Fin N → k, ProjectiveVarieties2.IsAdaptedBasis2 (ProjectiveVarieties2.gen G) φ x w := by
    intro k _ φ x hx
    obtain ⟨w, -, hw, hs, -⟩ := hHeightCond.2 k φ x hx.1 hx.2
    exact ⟨w, hw, hs⟩
  have hProp : ProjectiveVarieties2.IsLocalCompleteIntersection (N - (n + 1)) G := by
    refine hGDivE N (N - (n + 1)) K J G (fun k _ φ x hx => ?_) (fun ι κ => ?_)
    · obtain ⟨w, hw⟩ := hfr k φ x hx
      exact (((hGenSpec k φ x).2 hx).2 n w hw).2.1
    · intro l
      obtain ⟨f, hf⟩ := h5 (jacobianMinor G ι κ) (fun k _ φ x hx => by
        obtain ⟨w, hw⟩ := hfr k φ x hx
        exact (((hGenSpec k φ x).2 hx).2 n w hw).2.2 ι κ) l
      have hfI : (X l * jacobianMinor G ι κ) ^ f ∈ I := by rw [← hSatEq]; exact h1 hf
      have hm : jacobianMinor G ι κ ∈ P :=
        (hPp.mem_or_mem (hPp.mem_of_pow_mem f (hIP _ hfI))).resolve_left (hXNotMem l)
      have hMem : jacobianMinor G ι κ ∈ ProjectiveVarieties2.hom_isSaturated (ProjectiveVarieties2.gen G) := by rw [hSatEq]; exact hPSubI _ hm
      exact hMem l
  have hGenProp : ProjectiveVarieties2.IsNondegenerate3 (ProjectiveVarieties2.gen G) := by
    intro k _ _ φ l hl
    obtain ⟨Q, hQp, hQIntegral2, hQSpec20⟩ := hM.integral k φ
    have hMapSubQ : ∀ p ∈ I.map (MvPolynomial.map φ), p ∈ Q := fun p hp =>
      (hQIntegral2 p).2 fun _ => ⟨0, by simpa using hp⟩
    have hRadical : (∑ i, C (l i) * X i : ProjectiveVarieties2.Poly2 N k) ∈ (I.map (MvPolynomial.map φ)).radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k), MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      by_cases h0 : x = 0
      · subst h0
        simp
      · have hon : ProjectiveVarieties2.On2 (ProjectiveVarieties2.gen G) φ x := ⟨h0, fun f hf => by
          have hfI : f ∈ I := by rw [← hSatEq]; exact h1 hf
          have := MvPolynomial.mem_zeroLocus_iff.1 hx _ (Ideal.mem_map_of_mem (MvPolynomial.map φ) hfI)
          simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] using this⟩
        have := hl x hon
        simpa [MvPolynomial.aeval_def, map_sum] using this
    obtain ⟨m, hm⟩ := hRadical
    have hLinearZero : (∑ i, C (l i) * X i : ProjectiveVarieties2.Poly2 N k) = 0 := hQSpec20 _ (hQp.mem_of_pow_mem m (hMapSubQ _ hm))
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => (MvPolynomial.isHomogeneous_X (R := k) i).C_mul (l i))
    funext i
    have := congrArg (MvPolynomial.eval (Pi.single i (1 : k))) hLinearZero
    simpa [Pi.single_apply] using this
  refine ⟨?_, hSatEq⟩
  unfold ProjectiveVarieties2.IsNiceSystem ProjectiveVarieties2.IsSmoothCanonical
  refine ⟨⟨fun j => ((hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)).2, hProp, e, γ, hHeightCond⟩, hGenProp,
    by rw [hSatEq]; exact hLocalData, fun f hf hd => (hG f).2 ⟨by rw [← hSatEq]; exact hf, hd⟩⟩
