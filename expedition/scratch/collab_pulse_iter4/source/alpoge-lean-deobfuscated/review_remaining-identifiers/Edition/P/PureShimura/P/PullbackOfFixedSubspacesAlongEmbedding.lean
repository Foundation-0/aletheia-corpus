/- Reading edition
Pulls back common fixed subspaces of rational matrices along an embedding of data and
characterizes the real span of the pullback by fixedness of the transported point.
-/

import P.PureShimura.S.SimpleStabilizerAndPullback
import P.PureShimura.F.FixedPointLeavesAndTwistedFixedSets

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.PullbackFixedSpaces
open Matrix PureShimura2.Z.logT OrbitClosuresAndStabilizers
open PureShimura2.LinearGroup (roundedWeight_le_scaled arithmetic_action_inv_apply2)
open PureShimura2.EntrywiseAnalyticAt.P (arithmeticAction_mul_apply arithmeticAction_one_apply)
open PureShimura2.H (modularAction)
open W (reindexRat)
open Siegel2.F (coordForm)
variable {D D₁ : Datum2} {ι : SymplecticGrowth D D₁} {s M : ℕ} {τ : Fin s → SquareMatrix D₁.n ℚ} {x y : Vec2 D.n ℝ}
def pullbackFixedSubspace (ι : SymplecticGrowth D D₁) (τ : Fin s → SquareMatrix D₁.n ℚ) : RationalSubspace D.n := (fixedSubspace τ).comap ι.mulVecLin
theorem mem_realSpan_pullbackFixed_iff : y ∈ project2 (pullbackFixedSubspace ι τ) ↔ ∀ j, modularAction D₁ (τ j) (reindexRat ι y) = reindexRat ι y := by
  rw [← mem_realSpan_fixedSpace_iff, L.mem_real_span_iff_rho_add_central, L.mem_real_span_iff_rho_add_central]
  refine forall_congr' fun φ => ?_
  rw [show φ ∘ reindexRat ι y = ι *ᵥ (φ ∘ y) from funext fun i => by simp [reindexRat, mulVec, dotProduct, ← Rat.smul_def]]
  rfl
theorem ignoreExtra (b : ∀ a, ι * ad D.L ℚ a = ad D₁.L ℚ (ι *ᵥ a) * ι) (i : ∀ j, D₁.EquivariantBasisChanges D₁ (τ j)) (m : x ∈ D.X) (m₁ : reindexRat ι x ∈ D₁.X)
    (h : ∀ j, modularAction D₁ (τ j) (reindexRat ι x) = reindexRat ι x) :
    D.IsAdmissibleExtension (pullbackFixedSubspace ι τ) x ∧ D.subspaceSlice (pullbackFixedSubspace ι τ) x = {y ∈ D.X | ∀ j, modularAction D₁ (τ j) (reindexRat ι y) = reindexRat ι y} :=
  ⟨⟨m, fun v a v' a' => show ι *ᵥ ad D.L ℚ v *ᵥ v' ∈ fixedSubspace τ by
    rw [mulVec_mulVec, b, ← mulVec_mulVec]; exact (isAdmissible_fixedSpace_of_fixed i m₁ h).2.1 _ a _ a', mem_realSpan_pullbackFixed_iff.2 h⟩,
    Set.ext fun _ => and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (mem_realSpan_pullbackFixed_iff.2 h)).trans mem_realSpan_pullbackFixed_iff⟩
theorem uniform_bound_of_inputs (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (ch : FunctionalTranscendence.PeriodCoordinateTopology) (hDistLe6 : ThetaBaseExistence) (al : ThetaAlgebraicityFromTorsion) (hLower8 : Siegel2.F.ProductExpansionNormBounds) (p2 : Siegel2.F.BinaryPolynomial2) (S : Scheme2) : ModularPullbackAssembly S := by
  intro exceptionRateNNReal ta re hStep D cr
  have hCutProp : W.isIrreducibleDatum D := let ⟨_, _, _, _, _, _, _, _, d⟩ := cr; d.cut.chartData2.1
  obtain ⟨n, c₁, ta⟩ := ta D hCutProp
  obtain ⟨c₂, r, z, exceptionRateNNReal⟩ := exceptionRateNNReal D cr (n + D.n)
  obtain ⟨w₀, E₀, -⟩ := (exceptionRateNNReal D 1 ((killingMatrix2 D.L ℤ).det.natAbs + 3) 3 hCutProp (by omega) ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _), fun x => by simp, fun y m => Set.mem_of_eq_of_mem (modularAction_one2 y) m, by
    push_cast; omega, fun v _ => Submodule.subset_span ⟨1, v, fun _ => by simp, by simp⟩⟩ three_pos dvd_rfl (by omega)).1
  generalize ((killingMatrix2 D.L ℤ).det.natAbs + 3 + 2) ^ c₂ = Δ at E₀
  refine ⟨Δ + (3 + c₁ * 2) * D.n ^ 2 + (2 * n * w₀ + (c₁ + 3) * c₂) * W.domainComplexDimension D ^ 2, fun y U B M₀ a d hEntrywise m0 hBound2 => ?_⟩
  obtain ⟨D₁, ι, X, N, s, τ, s₁, n₁, hs1Spec, sz, hSize, ht, hU, ex⟩ := ta y U B a d hEntrywise
  obtain rfl : U = pullbackFixedSubspace ι τ := Submodule.ext fun v => (hU v).trans mem_fixedSubmodule_iff.symm
  obtain ⟨w, E, -⟩ := (exceptionRateNNReal D₁ ι (X + 3) 3 s₁ (by omega) ⟨hs1Spec.1.imp fun _ p => ⟨p.1, by omega, p.2.2⟩, hs1Spec.2.1, hs1Spec.2.2.1, hs1Spec.2.2.2.1,
    hs1Spec.2.2.2.2.1.trans (by push_cast; omega), hs1Spec.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)).1
  obtain ⟨e, j, e0, en, hjSpec, re⟩ := re D D₁ ι X X hCutProp s₁ hs1Spec
  obtain ⟨c, -⟩ := ch D₁
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N ^ 2 * M₀ := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have hThreeDvd : 3 ∣ M := hM ▸ hBound2.mul_left _
  obtain ⟨_, θ, 𝒯, b⟩ := hDistLe6 D M M0 hThreeDvd
  obtain ⟨K, G⟩ := exists_graded_framework b
  have A := al D M _ θ 𝒯 M0 hThreeDvd b
  have I := fun j => basisChange_of_unit_det (ht j).2.2.1.isUnit (ht j).1.1 (ht j).1.2
  have l : ∀ j, ∀ γ ∈ D₁.level2 M, ∃ β ∈ D₁.level2 3, τ j * castMap2 γ = castMap2 β * τ j := fun j γ g => by
    obtain ⟨P, P', p, p'⟩ := (ht j).2.2.2
    obtain ⟨S, s1, s2⟩ := exists_integral_conjugate (I j) ⟨_, p.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩ ⟨_, p'.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
      ⟨_, hM⟩ (congr_one_of_mem_congruence g)
    obtain ⟨β, hScaledLe, hTagCapacity⟩ := exists_mem_congruence_eq_one_add_smul (basisChange_mul (basisChange_mul (I j) (basisChange_of_mem_congruence g)) (basisChange_inv (I j))) s1 s2
    exact ⟨β, hScaledLe, by rw [hTagCapacity, nonsing_inv_mul_cancel_right _ _ (isUnit_det_of_basisChange (I j))]⟩
  obtain ⟨T, u, v⟩ := exists_forms_cutting_twistedFixedSet I l cn c E hThreeDvd
  have im := hs1Spec.2.2.2.1
  have up : ∀ β ∈ D.level2 M, ∃ β₁ ∈ D₁.level2 3, (∀ x, reindexRat ι (act2 β x) = act2 β₁ (reindexRat ι x)) ∧ ∀ j, ∃ ε ∈ D₁.level2 3, ∀ x,
      modularAction D₁ (τ j) (act2 β₁ x) = act2 ε (modularAction D₁ (τ j) x) := fun β g => by
    obtain ⟨β₁, p, q⟩ := ex M M0 hThreeDvd β g
    refine ⟨β₁, roundedWeight_le_scaled hThreeDvd p, fun x => ?_, fun j => (l j β₁ p).imp fun ε t => ⟨t.1, fun x => ?_⟩⟩
    · rw [← actOn_intCast_eq_arithmeticAction, ← actOn_intCast_eq_arithmeticAction]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) ((L.ratMatrixToReal_mul _ _).symm.trans ((congrArg realMatrix q).trans (L.ratMatrixToReal_mul _ _)))).trans
        (mulVec_mulVec _ _ _).symm)
    · rw [← actOn_intCast_eq_arithmeticAction, ← actOn_intCast_eq_arithmeticAction, ← action_mul4, t.2, action_mul4]
  have h := mem_realSpan_pullbackFixed_iff.1 a.2.2
  have ws := (ignoreExtra hs1Spec.2.2.1 I a.1 (im y a.1) h).2
  have hZeroSetIff : ∀ x, x ∈ {x ∈ D.X | ∀ f ∈ (fun f x => j x ^ (w + w) * f (reindexRat ι x)) '' T, f x = 0} ↔ x ∈ D.X ∧ reindexRat ι x ∈ scaledOrbitSet τ := fun x =>
    and_congr_right fun m => by
      rw [← v, Set.forall_mem_image]
      exact ⟨fun p => ⟨im x m, fun f q => (mul_eq_zero.1 (p q)).resolve_left (pow_ne_zero _ (hjSpec x m))⟩,
        fun p f q => mul_eq_zero_of_right _ (p.2 f q)⟩
  obtain ⟨t1, t2⟩ := A ⊤ D.y₀ ⟨EntrywiseAnalyticAt.P.base_point_mem_domain, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩
  rw [show orbitSet (D.level2 M) (D.subspaceSlice ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact action_mem_domain2 g n.1)
    fun y n => mem_orbit_self2 ⟨n, L.mem_realSpan_top⟩] at t1 t2
  replace t2 : Siegel2.F.dim D.X (coordForm θ) D.X = W.domainComplexDimension D := by rw [t2, Datum2.hFinMod, inf_eq_right.2 fun _ _ => L.mem_realSpan_top]; rfl
  obtain ⟨-, -, -, hPosAux, wd⟩ := E.pos
  refine fun k => dimBound_mono (hStep _ _ _ θ 𝒯 _ K G _ _ (e * (w + w)) w₀ (Δ * M ^ D.n ^ 2) _ t1 (fun k f a => by_contra fun n => ?_)
    (Set.image_subset_iff.2 fun f q => re _ (roundedWeight_le_scaled hThreeDvd) _ (roundedWeight_le_scaled hThreeDvd) (ex M M0 hThreeDvd) _ f (u q)) (by positivity) E₀.pos.2.2.2.1
    (fun y n => ?_) k) (weighted_sections_antitone (roundedWeight_le_scaled ⟨_, hM.trans (mul_comm _ _)⟩)) (fun x m => ⟨_, ⟨(A _ _ (L.compatible_of_admissible a)).2,
      ⟨(A _ _ (L.compatible_of_admissible a)).1, ?_⟩, fun W ⟨hWMem, le⟩ ge => ?_⟩, mem_orbit_self2 m⟩) (Nat.mul_le_mul_right _ ?_)
  · refine (E₀.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
      (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
    rw [t2]; exact Nat.lt_succ_self _
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z D 3 y = 0 => (E₀.exists_uniform_bound8 y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
    exact ⟨_, weighted_sections_antitone (roundedWeight_le_scaled hThreeDvd) (E₀.coordForm a), a0⟩
  · rintro _ ⟨β, g, x, n, rfl⟩
    obtain ⟨β₁, p, q, t⟩ := up β g
    refine (hZeroSetIff _).2 ⟨action_mem_domain2 g n.1, im _ (action_mem_domain2 g n.1), fun j => ?_⟩
    obtain ⟨ε, t1, t2⟩ := t j
    exact ⟨ε * β₁⁻¹, mul_mem t1 (inv_mem p), by rw [q, t2, (ws.subset n).2, arithmeticAction_mul_apply, arithmetic_action_inv_apply2]⟩
  · haveI : Countable (SquareMatrix D₁.n ℤ) := inferInstanceAs (Countable (Fin D₁.n → Fin D₁.n → ℤ))
    haveI : Countable (IntGL D₁.n) := Units.val_injective.countable
    obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := exists_mem_superset_of_countable_closed_cover hLower8 p2 b.model hWMem ((Set.to_countable {γ : Fin s → IntGL D₁.n | (∀ j, γ j ∈ D₁.level2 3) ∧
        ∃ y ∈ D.X, ∀ j, modularAction D₁ (castMap2 (γ j) * τ j) (reindexRat ι y) = reindexRat ι y}).image fun γ => orbitSet (D.level2 M)
          {y ∈ D.X | ∀ j, modularAction D₁ (castMap2 (γ j) * τ j) (reindexRat ι y) = reindexRat ι y}) (by
      rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
      obtain ⟨p, q⟩ := ignoreExtra hs1Spec.2.2.1 (fun j => basisChange_mul (basisChange_of_mem_congruence (g j)) (I j)) n (im y n) e
      beta_reduce
      rw [← q]
      exact (A _ _ (L.compatible_of_admissible p)).1.1) fun y n => by
      obtain ⟨p, -, q⟩ := (hZeroSetIff y).1 (le n)
      choose γ g e using q
      have : ∀ j, modularAction D₁ (castMap2 (γ j)⁻¹ * τ j) (reindexRat ι y) = reindexRat ι y := fun j => by rw [action_mul4, e, actOn_intCast_eq_arithmeticAction, arithmetic_action_inv_apply2]
      exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, p, this⟩, rfl⟩, mem_orbit_self2 ⟨p, this⟩⟩
    obtain ⟨β, u, x', n, e'⟩ := sub (ge (mem_orbit_self2 (self_mem_slice a.1)))
    obtain ⟨β₁, p, q, t⟩ := up β u
    refine sub.trans ?_
    rintro _ ⟨β', u', y', n', rfl⟩
    refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, ws.superset ⟨action_mem_domain2 u n'.1, fun j => ?_⟩, by rw [arithmeticAction_mul_apply, arithmetic_action_inv_apply2]⟩
    obtain ⟨ε, t1, t2⟩ := t j
    have k : ∀ y, modularAction D₁ (castMap2 (γ j) * τ j) y = y → act2 (β₁ * γ j) (modularAction D₁ (τ j) y) = act2 β₁ y := fun y a => by
      rw [arithmeticAction_mul_apply, ← actOn_intCast_eq_arithmeticAction (γ j), ← action_mul4, a]
    rw [q, t2, eq_of_action_eq t1 (mul_mem p (g j)) (mapsTo2 (I j) (im _ n.1)) (by rw [← t2, k _ (n.2 j), ← q, ← e', h j]), k _ (n'.2 j)]
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = B + M₀ + 2 := ⟨_, rfl⟩
    have p : ∀ k, k + 1 ≤ Y ^ k := fun k => Nat.lt_pow_self (by omega)
    have q : X + N ≤ Y ^ c₁ := sz.trans (Nat.pow_le_pow_left (by omega) _)
    have hSixLeCube : 6 ≤ Y ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 3)
    have q' : w ≤ Y ^ ((c₁ + 3) * c₂) := by
      rw [pow_mul, pow_add]; exact le_trans (by omega) (wd.trans (Nat.pow_le_pow_left (by nlinarith) _))
    rw [t2, ← hY, pow_add, pow_add, pow_mul, pow_mul Y (_ + _), pow_add, pow_add, pow_mul Y c₁, hM, mul_right_comm 3]
    refine Nat.mul_le_mul (Nat.mul_le_mul (by linarith [p Δ]) (Nat.pow_le_pow_left (Nat.mul_le_mul ?_
      (Nat.pow_le_pow_left (by omega) _)) _)) (Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul (p _) q')) _)
    · rw [pow_succ]; exact Nat.mul_le_mul (p 2) (by omega)
    · nlinarith [Nat.mul_le_mul_right ((w + w) * w₀) (en.trans n₁)]

end PureShimura2.GeometricPointStabilizers.PullbackFixedSpaces
