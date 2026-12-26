/- Reading edition
Derives the projective disk bound from a metric Schwarz inequality using the constant unit
vector in a one-dimensional complex coordinate space.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.G.GramMatricesAndLinearCoordinateChange
set_option autoImplicit false

open Metric Filter Topology in
theorem ProjectiveVarieties2.disk_bound_of_schwarz_disk_bound : SmoothHypersurfaces2.OperatorModel.SchwarzDiskBound → ProjectiveVarieties2.DiskBoundFromMetric := by
  intro hAux N n d a b J c R θ G m hMono f
  obtain ⟨e, he, e1⟩ : ∃ e : Fin 1 → ℂ, (fun _ => 1) = e ∧ ‖e‖ = 1 := ⟨_, rfl, (pi_norm_const (1 : ℂ)).trans norm_one⟩
  have v : ∀ y, ProjectiveVarieties2.pairingGramDet d θ G y = ‖ProjectiveVarieties2.directionalPairing d θ G y e‖ ^ 2 := fun y => (ProjectiveVarieties2.GramAndLinearCoordinateChange.one2 _).trans (congrArg (fun u => ‖ProjectiveVarieties2.directionalPairing d θ G y u‖ ^ 2)
    ((funext fun i => by rw [Subsingleton.elim i 0, Pi.single_eq_same]).trans he))
  have mt : ∀ t ∈ ball (0 : ℂ) R, t • e ∈ ball (0 : Fin 1 → ℂ) R := fun t h => by rwa [mem_ball_zero_iff, norm_smul, e1, mul_one, ← mem_ball_zero_iff]
  have hCont : ContinuousOn (fun t : ℂ => ProjectiveVarieties2.pairingGramDet d θ G (t • e)) (ball 0 R) :=
    (Complex.continuous_re.comp_continuousOn ((m.cont 1 _ G f e e).comp (continuous_id.smul continuous_const).continuousOn mt)).congr fun t _ =>
      (v _).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have q := hAux (fun t => ProjectiveVarieties2.pairingGramDet d θ G (t • e)) 0 R c m.pos hCont (fun t h p => by
    obtain ⟨g, C, g1, g2, hSupport⟩ := m.support 1 _ G f _ (mt t h) p e
    have s : Tendsto (fun s : ℂ => s - t) (𝓝 t) (𝓝 0) := (continuous_id.sub continuous_const).tendsto' t 0 (sub_self t)
    refine ⟨fun s => g (s - t), C, g1.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self t), ?_, (s.eventually hSupport).mono fun z k => ?_⟩
    · simpa only [sub_self, zero_smul, add_zero] using g2
    · simpa only [sub_zero, ← add_smul, add_sub_cancel, ← v] using k) 0 (mem_ball_self hMono)
  simp only [zero_smul, v, sub_zero, norm_zero, zero_pow two_ne_zero] at q
  rw [he]
  refine q.trans_eq ?_
  rw [sq (R ^ 2), mul_div_mul_right _ _ (pow_pos hMono 2).ne']
