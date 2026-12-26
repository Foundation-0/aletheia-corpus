/- Reading edition
Combines auxiliary structural assumptions, analytic realizations of derivations and a
derivative formula to establish energy invariance under substitution.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.G.GramMatricesAndLinearCoordinateChange
set_option autoImplicit false

theorem ProjectiveVarieties2.energy_substitution_invariance : ProjectiveVarieties2.FormLaws → ProjectiveVarieties2.AnalyticArcThroughPoint → ProjectiveVarieties2.DerivativeOfSpecialization → ProjectiveVarieties2.EnergySubstitutionInvariance := by
  intro hAux fl hFiniteOrder s N n d a b p c θ k A _ _ _ _ _ δ F g m mu f f'
  funext φ
  refine congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M.det.re) (ProjectiveVarieties2.GramAndLinearCoordinateChange.gram_eq_of_norm_eq fun v => ?_)
  obtain ⟨r, Φ, hPhi, rfl, h⟩ := fl p k A δ φ v
  obtain ⟨u, w⟩ := hFiniteOrder s N n d a b 1 k A F _ Φ f Metric.isOpen_ball fun x => (h x).1
  obtain ⟨u', w'⟩ := hFiniteOrder s N n d a b 1 k A _ _ Φ f' Metric.isOpen_ball fun x => (h x).1
  have q := m.invariant 1 _ _ _ (fun y => g.val.map (Φ y : A →+* ℂ)) u u' (fun i j => (h (g.val i j)).1)
    (fun y _ => ⟨ProjectiveVarieties2.GramAndLinearCoordinateChange.det_map_ne_zero _ g, ProjectiveVarieties2.GramAndLinearCoordinateChange.vanish_iff_vanish_mulVec (Φ y : A →+* ℂ) g (((hAux.components3 s N d).2 A F mu).2.1 g)⟩) 0 (Metric.mem_ball_self hPhi) fun _ => 1
  rw [ProjectiveVarieties2.directionalPairing, ProjectiveVarieties2.directionalPairing, w p δ v 0 _ fun x => (h x).2, w' p δ v 0 _ fun x => (h x).2, map_sum, map_sum] at q
  simp only [map_smul] at q
  exact q
