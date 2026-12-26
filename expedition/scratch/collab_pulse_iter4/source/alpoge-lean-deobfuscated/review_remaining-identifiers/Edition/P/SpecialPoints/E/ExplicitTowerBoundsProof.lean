/- Reading edition
Transfers coordinate models, uniform bounds and equations along a lattice translation,
bounds triple iterates of a ground function by an Ackermann tower, and assembles these
into the explicit tower bounds statement.
-/

import P.SpecialPoints.Z.ZilberPinkReductionStatements
import P.SpecialPoints.T.TowerBoundsForUniformCoordinates
import P.SpecialPoints.H.HermitianDomainBasepointInvariance
import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.F.TowerBounds
open PureShimura2 PureShimura2.Datum2 PureShimuraBounds2.U.CoordPolynomial

theorem sigma_equivariant {n r M R k : ℕ} {L : LieLattice2 n} {J J' : Fin n → ℝ} (m : J' ∈ hermitianDomain2 L J) {θ' : Fin r → Frame2 L J' → ℂ} {ζ C c} (a : ImportedModel L J' θ' M R ζ)
    (b : UniformCoordinateBounds L J' θ' M ζ C k) (d : Eqns2 L J' θ' M c) : ∃ θ : Fin r → Frame2 L J → ℂ, ImportedModel L J θ M R ζ ∧ UniformCoordinateBounds L J θ M ζ C k ∧ Eqns2 L J θ M c := by
  have h := hermitian_domain_eq_of_mem L m
  have h' := complex_dimension_eq_of_mem L m
  obtain ⟨θ, p, q⟩ : ∃ θ, ThetaModelOnDomain L (hermitianDomain2 L J) (complexDimension2 L J) (level2 L J) θ M R ζ ∧
      scaledThetaImage L (hermitianDomain2 L J) (complexDimension2 L J) θ = scaledThetaImage L (hermitianDomain2 L J') (complexDimension2 L J') θ' := by
    rw [← h, ← h', ← congruence_subgroup_eq_of_domain_eq h]
    exact ⟨θ', (model_iff_model_on_domain L).1 a, rfl⟩
  refine ⟨θ, (model_iff_model_on_domain L).2 p, ?_⟩
  unfold UniformCoordinateBounds FewOptimal2 CutOutOverField2 Eqns2 CutOutOverIntegers2 at *
  rw [show cone2 L J θ = cone2 L J' θ' from q, ← h, ← congruence_subgroup_eq_of_domain_eq h, ← closed_eq_of_domain_eq h h', ← optimal_eq_of_domain_eq h h', ← component_eq_of_domain_eq h h',
    ← special_set_eq_of_domain_eq h, ← complexity_eq_of_domain_eq h]
  exact ⟨b, d⟩
theorem triple_comp_le_ackermannBound {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (h : ∀ R, ScaleAtLeast65536 R → F R ≤ ack 18 R) (s : ℕ) : F (F (F (s + 65536))) ≤ ackermannBound2 s := by
  have b : ScaleAtLeast65536 (s + 65536) := le_add_self
  have hContainsSLShift : ScaleAtLeast65536 (F (s + 65536)) := b.trans (PureShimuraBounds2.J.le_ground_apply g _)
  have u : s + 65536 ≤ ack 20 (s + 5) := by
    have := PureShimuraBounds2.J.iteration_count_le_ack (m := 19) (i := 3) (by decide) (by decide) (s + 4)
    have := lt_ack_right (19 + 1) (s + 4)
    rw [ack_succ_succ]
    refine le_trans ?_ (ack_mono_left _ (show 2 ≤ 19 by decide))
    simp only [ack_two]
    omega
  have k : ∀ {x y}, x ≤ ack 20 y → ack 18 x ≤ ack 20 (y + 1) := fun l =>
    (ack_le_ack (by decide) l).trans_eq (ack_succ_succ 19 _).symm
  exact (h _ (hContainsSLShift.trans (PureShimuraBounds2.J.le_ground_apply g _))).trans ((k ((h _ hContainsSLShift).trans (k ((h _ b).trans (k u))))).trans (PureShimuraBounds2.J.ack_monotone_arg 20 (by omega)))
theorem explicit_tower_bounds_holds : Q.uniformFromCore := fun sp fr cm F ok hF eq => by
  intro n L J M s m hmProp M0 hM l
  have g := ok.inducedMap.1.toMonotoneWithAckermannLowerBound
  have b : ScaleAtLeast65536 (s + 65536) := le_add_self
  have r := PureShimuraBounds2.J.le_ground_apply g
  have hBoundMono : ∀ {x}, s ≤ x → Small2 L x := fun o => ⟨hmProp.1.trans o, fun a j k => (hmProp.2 a j k).trans (Int.ofNat_le.2 o)⟩
  obtain ⟨J', hFirstCond, hSecondCond⟩ := ok.hyPos n L _ b (hBoundMono le_self_add) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Datum2, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ hFirstCond⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : isBoundedDatum D (F (s + 65536)) := ⟨b.trans (r _), hBoundMono (le_self_add.trans (r _)), hSecondCond⟩
  have l : logT M (F (s + 65536)) := ⟨M0, hM, l.trans (le_self_add.trans (r _))⟩
  obtain ⟨S, N, hSD⟩ := exists_choice_with_source ok.hFinMod
  obtain ⟨a, a1, q, θ, ζ, z, weightedMonomial, t, matrixCentralizer⟩ := hF D _ M _ sd (hSD D) l
  have k := hCeilLe g ok.inducedMap.2 s
  have k' := le_ackermann_bound (ackermannBound2 s)
  have b' : 65536 ≤ F (F (s + 65536)) := sd.1.trans (r _)
  obtain ⟨θ', u⟩ := sigma_equivariant hFirstCond (imported_model_mono (b := ackermannBound2 s) weightedMonomial (by omega)) (fin sp fr M0 hM z weightedMonomial t (ok.chartData2 D _ M _ sd (hSD D) l)
    (ok.hcLe2 D _ M _ sd (hSD D) l) (by omega) ((N.nm D M _ sd l).r.trans (ok.inducedMap.1.hAtZero3 _)) (k.trans k') (by omega))
    (c := fun ω => ackermannBound2 (ω + s)) fun Γ u v T => ⟨fun ω ⟨B, c, d⟩ => by
      have o : F (s + 65536) ≤ F (ω + s + 65536) := g.mono (by omega)
      have o' : ω ≤ F (ω + s + 65536) := le_trans (by omega) (r _)
      obtain ⟨η, ⟨P, p⟩, 𝓔, x, y⟩ := matrixCentralizer _ T (b'.trans (g.mono o)) (eq D _ M _ (LatticeExpressionJoinBound.bounded_datum_mono o sd) (hSD D) ⟨M0, hM, l.2.2.trans o⟩ Γ u v T
        ⟨B, fun a h i => (c a h i).trans (Nat.cast_le.2 o'), d⟩)
      have e := (g.le _).trans (triple_comp_le_ackermannBound g ok.inducedMap.2 (ω + s))
      have z : ∀ {σ} {P : MvPolynomial σ ℤ}, SizeAtMost2 _ P → SizeAtMost2 _ P := fun u => ⟨u.1.trans e, fun m => (u.2 m).trans (Nat.cast_le.2 e)⟩
      exact ⟨η, ⟨P, p.1, z p.2.1, p.2.2⟩, 𝓔, fun P h => z (x P h), y⟩, cm D M Γ M0 u v T⟩
  exact ⟨q, θ', ζ, u⟩

end PureShimuraBounds2.F.TowerBounds
