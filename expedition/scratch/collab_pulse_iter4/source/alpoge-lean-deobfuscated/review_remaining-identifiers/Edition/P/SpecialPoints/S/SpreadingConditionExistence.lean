/- Reading edition
Reformulates the spreading condition through matrix column spaces and shows that, absent
invariant isotropic subspaces, spreading constants exist for all sufficiently large
parameters.
-/

import P.SpecialPoints.L.LocalApproximationCoreStatements
import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.TorusRealizesGoodSet.Approx4
open Matrix Filter Topology Metric PureShimura2 PureShimura2.SubdataAndModularForms PureShimuraBounds2.K
theorem hCompact2 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {q : V → ℝ} (qc : Continuous q)
    (qs : ∀ (c : ℝ) u, q (c • u) = c ^ 2 * q u) (qp : ∀ u ≠ 0, 0 < q u) {C S : Set V} (hC : IsClosed C) (hS : ∀ (c : ℝ), ∀ v ∈ S, c • v ∈ S)
    {a : V → V →ₗ[ℝ] V} (ha : ∀ (c : ℝ) v x, a (c • v) x = c • a v x)
    (h : ∀ W : Submodule ℝ V, (∀ x ∈ W, x ∈ C ∧ ∀ v ∈ S, a v x ∈ W) → W = ⊥) : ∃ᶠ b : ℝ in atTop, ∀ W : Submodule ℝ V, W ≠ ⊥ →
      (∀ x ∈ W, x ∈ C) → ∃ v ∈ S, q v ≤ 1 ∧ ∃ x ∈ W, q x ≤ 1 ∧ ∀ z ∈ W, 1 ≤ b * q (a v x - z) := by
  intro H
  simp only [not_forall, not_exists, not_and, not_le] at H
  obtain ⟨𝒰, g⟩ := Ultrafilter.exists_le (atTop : Filter ℝ)
  obtain ⟨W, H⟩ := (H.filter_mono g).choice
  have un : ∀ u : V, u ≠ 0 → ‖u‖⁻¹ • u ∈ sphere (0 : V) 1 := fun u z => mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm z)
  obtain ⟨l, hlSphere, hl⟩ := (isCompact_sphere (0 : V) 1).exists_forall_le' qc.continuousOn fun u m => qp u (ne_zero_of_mem_unit_sphere ⟨u, m⟩)
  have q0 : q 0 = 0 := by simpa using qs 0 0
  have lo : ∀ u, ‖u‖ ^ 2 ≤ l⁻¹ * q u := fun u => by
    by_cases z : u = 0
    · simp [z, q0]
    have := hl _ (un u z)
    rwa [qs, inv_pow, le_inv_mul_iff₀ (by positivity), ← le_div_iff₀ hlSphere, div_eq_inv_mul] at this
  have hScaleSmall : ∀ u, ∃ c : ℝ, c ≠ 0 ∧ q (c • u) < 1 := fun u => (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (s := {0}ᶜ)
    (((qc.comp (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) 0 (by simp [q0])).eventually (gt_mem_nhds one_pos)))).exists
  let U : Submodule ℝ V :=
    { carrier := {x | ∃ f : ℝ → V, (∀ᶠ n in (𝒰 : Filter ℝ), f n ∈ W n) ∧ Tendsto f 𝒰 (𝓝 x)}
      add_mem' := fun ⟨f, p, r⟩ ⟨f', p', r'⟩ => ⟨f + f', (p.and p').mono fun _ m => add_mem m.1 m.2, r.add r'⟩
      zero_mem' := ⟨0, .of_forall fun _ => zero_mem _, tendsto_const_nhds⟩
      smul_mem' := fun c _ ⟨f, p, r⟩ => ⟨c • f, p.mono fun _ => Submodule.smul_mem _ c, r.const_smul c⟩ }
  have e := h U fun x m => ⟨m.elim fun f p => hC.mem_of_tendsto p.2 ((p.1.and H).mono fun _ m => m.2.2.1 _ m.1), fun v s => by
    obtain ⟨c, c0, hc⟩ := hScaleSmall v
    obtain ⟨d, d0, hd⟩ := hScaleSmall x
    obtain ⟨f, p, r⟩ := U.smul_mem d m
    rw [← U.smul_mem_iff d0, ← map_smul, ← U.smul_mem_iff c0, ← ha]
    obtain ⟨z, hz⟩ := ((p.and (H.and (((qc.tendsto _).comp r).eventually (gt_mem_nhds hd)))).mono fun n m =>
      m.2.1.2.2 _ (hS c v s) hc.le _ m.1 m.2.2.le).choice
    have t : Tendsto (fun n => a (c • v) (f n) - z n) 𝒰 (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n => √(l⁻¹ * n⁻¹)) ((hz.and (g (eventually_gt_atTop 0))).mono fun n m =>
        Real.le_sqrt_of_sq_le ((lo _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))) ?_
      · exact (le_inv_mul_iff₀ m.2).2 m.1.2.le |>.trans_eq (mul_one _)
      · simpa using ((tendsto_inv_atTop_zero.mono_left g).const_mul l⁻¹).sqrt
    exact ⟨z, hz.mono fun _ m => m.1, by
      simpa using (((a (c • v)).continuous_of_finiteDimensional.tendsto _).comp r).sub t⟩⟩
  obtain ⟨f, p⟩ := (H.mono fun n m => ((W n).ne_bot_iff.1 m.1).elim fun x k =>
    (⟨_, (W n).smul_mem _ k.1, un x k.2⟩ : ∃ u ∈ W n, u ∈ sphere (0 : V) 1)).choice
  obtain ⟨x, m, r⟩ := (isCompact_sphere (0 : V) 1).ultrafilter_le_nhds' (𝒰.map f) (p.mono fun _ => And.right)
  exact ne_zero_of_mem_unit_sphere ⟨x, m⟩ (e.le ⟨f, p.mono fun _ => And.left, r⟩)
theorem pieceRange {n : ℕ} (W : Submodule ℝ (Vec2 n ℝ)) : ∃ B : SquareMatrix n ℝ, LinearMap.range B.mulVecLin = W := by
  obtain ⟨g, e⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  refine ⟨LinearMap.toMatrix' (W.subtype ∘ₗ g), ?_⟩
  rw [← toLin'_apply', toLin'_toMatrix', LinearMap.range_comp_of_range_eq_top _ ((LinearMap.range_eq_top (f := g)).2 fun x =>
    ⟨x, LinearMap.congr_fun e x⟩), W.range_subtype]
theorem spread_iff_matrix_range {b : ℝ} {D : Datum2} {y : Vec2 D.n ℝ} {t P : SquareMatrix D.n ℝ} : scaledIdealSubmodule b D y t P ↔ ∀ B : SquareMatrix D.n ℝ, (∃ u, B *ᵥ u ≠ 0) →
    (∀ u, P *ᵥ B *ᵥ u = B *ᵥ u ∧ B *ᵥ u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ B *ᵥ u = 0) → ∃ v, (∃ w, ad D.L ℝ y *ᵥ w = v) ∧ t *ᵥ v = v ∧ hPolar D y v ≤ 1 ∧
      ∃ u, hPolar D y (B *ᵥ u) ≤ 1 ∧ ∀ u', 1 ≤ b * hPolar D y (ad D.L ℝ v *ᵥ B *ᵥ u - B *ᵥ u') :=
  (Function.Surjective.forall pieceRange).trans (forall_congr' fun B => by simp [Submodule.ne_bot_iff, Datum2.pp])
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem avoids_kernels_of_ackermann_lower_bound {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : AvoidsKernels (hxPolar F) := fun D y t P R b l hy ht m i h => by
  have := everyAtom.real_equivalence_extension.hcLe3 b
  have : levelPowerOperator (hcLe3 b) D.n 0 := ⟨l.1⟩
  have : smallCols ℝ (hcLe3 b) y 0 := ⟨hy⟩
  have : smallCols ℝ (hcLe3 b) t 0 := ⟨ht⟩
  have : ∀ x, smallCols ℝ (hcLe3 b) ((D.L.c x).map (Int.cast : ℤ → ℝ)) 1 := fun x => ⟨fun z => (smallCols.int (c := D.L.c x z.1 z.2.1) (h := ⟨Int.ofNat_le.1
    ((Int.natCast_natAbs _).trans_le (show _ ≤ (R : ℤ) by simpa [ad, Pi.single_apply] using l.2 x z.1 z.2.1))⟩)).al z.2.2⟩
  have : smallCols ℝ (hcLe3 b) (killingMatrix2 D.L ℝ) 9 := ⟨(show of (fun x z => ((D.L.c x).map (Int.cast : ℤ → ℝ) * (D.L.c z).map (Int.cast : ℤ → ℝ)).trace) =
    killingMatrix2 D.L ℝ from ext fun x z => by simp [killingMatrix2, trace, mul_apply]) ▸ degreeBlock _ 9⟩
  have : smallCols ℝ (hcLe3 b) (ad D.L ℝ y) 9 := ⟨degreeBlock (b := ∑ x, y x • (D.L.c x).map (Int.cast : ℤ → ℝ)) _ 9⟩
  have : smallCols ℝ (hcLe3 b) (D.twistedKillingForm y) 19 := ⟨degreeBlock (b := -(killingMatrix2 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))) _ 19⟩
  have a : Place2 ℝ (hcLe3 b) (ad D.L ℝ) 9 := (inferInstance : Place2 ℝ (hcLe3 b) (fun v : Vec2 D.n ℝ => ∑ x, v x • (D.L.c x).map (Int.cast : ℤ → ℝ)) _).up
  have := a.comp
  have d : PointedDifferentialAlgebra ((hcLe3 b).affineLineGrading 60) fun u : ℝ => ∃ P', IsAdStable D P' ∧ scaledIdealSubmodule u D y t P' := by
    simp only [spread_iff_matrix_range, IsAdStable, hPolar]
    exact predicate_bound_at_level (hcLe3 b) 60
  have p : (D.twistedKillingForm y).PosDef := (connectedComponentIn_subset _ _ m).2
  refine (everyAtom.upperRay _ ((hcLe3 b).exists_model_with_given_periods 60)).1 _ d ((hCompact2 (q := hPolar D y) (by unfold hPolar; fun_prop) (fun c u => by
      simp only [hPolar, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring) (fun u z => p.dotProduct_mulVec_pos z)
    (C := {x | P *ᵥ x = x ∧ x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0}) (S := {v ∈ D.pp y | t *ᵥ v = v})
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
    (fun c v s => ⟨Submodule.smul_mem _ c s.1, by rw [mulVec_smul, s.2]⟩) (a := fun v => (ad D.L ℝ v).mulVecLin)
    (fun c v x => by simp [ad, mul_smul, ← Finset.smul_sum, smul_mulVec]) fun W w => h W fun x k =>
      ⟨(w x k).1.1, (w x k).1.2, fun v r s => (w x k).2 v ⟨r, s⟩⟩).mono fun u k => ⟨P, i, fun W z w => (k W z w).imp fun v =>
        and_assoc.1⟩) _ (Nat.cast_le.2 (((hcLe3 b).succ_of_scale_by_q 60).ge.trans (aLeM g (j := 61) (by omega) R)))
end PureShimuraBounds2.TorusRealizesGoodSet.Approx4
