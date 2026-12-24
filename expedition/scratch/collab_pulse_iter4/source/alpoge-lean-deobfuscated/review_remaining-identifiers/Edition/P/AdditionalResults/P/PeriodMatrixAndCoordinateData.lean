/- Reading edition
Combines the existence of coordinate functions with a lattice normalization result to
construct compatible coordinates, a period matrix and auxiliary lattice data.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.Heights.F.FiniteThetaCoordinatesForComplexTori
import P.Heights.S.SchemePointDescentAndChartEvaluation
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Matrix CanonicalHeights2.P.SchemeChartsAndPeriods in
open diagonalEqualizer.stepFiber (KernelTestBounds conjugateMap) in
theorem CanonicalHeights2.P.exists_period_and_coordinate_data (projective_chart_result_of_embedding : CanonicalHeights2.EmbeddingCoordinateProperties) (period_matrices_of_integral_pairing : CanonicalHeights2.IntegralPolarizationPeriodReduction) : CanonicalHeights2.CoordinateRankEmbeddingExists := by
  intro K _ A m c e
  obtain ⟨y, hy⟩ := (projective_chart_result_of_embedding K A m c).1
  obtain ⟨Ω₀, j₀, t₀⟩ := diagonalEqualizer.stepFiber.exists_complex_uniformization (g := A.dim) (mollify A) e rfl
  obtain ⟨U, t, u, N₀, x, -⟩ := t₀.exp
  let mem : KernelTestBounds (mollify A) e → Fin m → Prop := fun P j => ⊤ ≤ P.schemeHom ⁻¹ᵁ c.U j
  let val : KernelTestBounds (mollify A) e → Fin m → Fin m → ℂ := fun P j i => Hypotheses.ev P.schemeHom (c.U j) (c.s j i)
  have h0 : ∀ P, ∃ j, mem P j := fun P => cast_val_of_dvd P.schemeHom c.U c.cover
  have h1 : ∀ P j, mem P j → val P j j = 1 := fun P j p => (congrArg (Hypotheses.ev P.schemeHom (c.U j)) (c.self j)).trans (ev_one_of_mem_open P.schemeHom _ p)
  have h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i := fun P j i p n => mem_chart_of_ev_ne_zero P.schemeHom p (c.s j i) n (c.inf i j)
  have h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k := fun P i j k p q =>
    c.mul ℂ (e.comp (algebraMap K Q)) P i j k p q
  have h4 : ∀ P P' j, mem P j → mem P' j → (∀ i, val P j i = val P' j i) → P = P' := fun P P' j p q h =>
    c.inj ℂ (e.comp (algebraMap K Q)) P P' j p q h
  obtain ⟨Ω, N, n, j, Λ, H, ϑ, sg, dt, n0, hj, hAdjPairs, hkAddTwo, hΛ, lt, pr, hComparison, t1, t2, hAdSumZero, hZilberPink⟩ :=
    tor period_matrices_of_integral_pairing u (Hypotheses.exponential_kernel_is_lattice K (mollify A) U t _ u x) mem val h0 h1 h2 h3 h4 fun j i => x.holomorphic (c.U j) (c.s j i)
  let ι : GeometricPoint2 A →+ KernelTestBounds (mollify A) e := Hypotheses.CoordinateFamily.map (mollify A) e rfl
  obtain ⟨G, hG⟩ := graph_subgroup_of_pairing_inputs u N ι
  refine ⟨y, Ω, j, Λ, G, hy, ⟨rfl, sg, ⟨hAdjPairs, n, n0, hkAddTwo⟩, U, t, u, N, x, dt, hj⟩, ⟨fun a => ?_, fun a P => ?_⟩,
    ⟨lt, pr, fun a => ?_, ⟨fun z => ?_, fun a h => ?_⟩, fun z n n0 h => ?_⟩, H, ϑ, hComparison, t1, t2, fun z P h => ?_, hAdSumZero, fun z κ η h => ?_⟩
  · rw [hΛ, hj]
  · rw [hG, hj]
  · obtain ⟨w, hw⟩ := x.surj (ι a)
    obtain ⟨z, rfl⟩ := exists_mulVec_eq_of_det_ne_zero dt w
    exact ⟨z, (hG z a).2 hw⟩
  · rw [hG, hΛ, map_zero]
  · rw [hG, mulVec_zero, map_zero] at h
    exact Hypotheses.map_injective_of_field (mollify A) e rfl (h.symm.trans (map_zero ι).symm)
  · obtain ⟨P, hP⟩ := exists_geometric_point_of_fixed (u (N *ᵥ z)) fun σ k => diagonalEqualizer.stepFiber.map_torsion_eq_of_fixes_algebraics k (finite_order_of_nsmul_mem_kernel u N n0 ((hΛ _).1 h))
    exact ⟨P, (hG z P).2 hP.symm⟩
  · obtain ⟨i, p, q⟩ := hy P
    obtain ⟨p1, p2⟩ := map_mem_open_and_eval (mollify A) e rfl P (U := c.U i) p
    have h5 := hZilberPink z i
    rw [(hG z P).1 h] at h5
    obtain ⟨κ, -, r⟩ := h5 p1
    refine ⟨κ, r.trans (congrArg (κ • ·) (funext fun l => ?_))⟩
    exact (p2 (c.s i l)).trans (congrArg e (congrFun q l).symm)
  · obtain ⟨i, p⟩ := h0 (u (N *ᵥ z))
    obtain ⟨a, ha, r⟩ := hZilberPink z i p
    obtain ⟨P, hP⟩ := exists_geometric_point_of_fixed (u (N *ᵥ z)) fun σ k => by
      have q : mem (conjugateMap (mollify A) (fun z _ => k z) (u (N *ᵥ z))) i ∧ ∀ s, Hypotheses.ev (conjugateMap (mollify A) (fun z _ => k z) (u (N *ᵥ z))).schemeHom (c.U i) s =
          (σ : ℂ →+* ℂ) (Hypotheses.ev (u (N *ᵥ z)).schemeHom (c.U i) s) := map_mem_open_and_eval (mollify A) (σ : ℂ →+* ℂ) _ (u (N *ᵥ z)) (U := c.U i) p
      exact h4 _ _ i q.1 p fun l => (q.2 (c.s i l)).trans (perm_apply_eq_of_fixes_torsion e (σ : ℂ →+* ℂ) k ha (h1 _ i p) (r.symm.trans h) l)
    exact ⟨P, (hG z P).2 hP.symm⟩
