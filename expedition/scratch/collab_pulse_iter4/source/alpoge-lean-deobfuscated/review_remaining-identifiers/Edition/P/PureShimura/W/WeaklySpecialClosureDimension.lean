/- Reading edition
Relates weakly special sets for nested groups through saturation, proves special closure
exists, shows period coordinates of holomorphic curves have controlled transcendence, and
bounds dimensions of sets containing such curves.
-/

import P.PureShimura.A.ArithmeticSaturationUnderSubgroups
import P.PureShimura.Z.ZilberPinkStructuralHypotheses
import P.PureShimura.R.RationalSubspaceRealSpans
import P.SpecialSubvarieties.O.OptimalFinitenessTransfer

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.HasLocalProductExpansion
open Matrix Complex Set Filter Topology HermitianTransfer.B HermitianTransfer.FrameTransport
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix Control)
open Siegel4.FiniteIndexZilberPink (closed_iff2 FinitelyManyOptimal dim_saturation)
open Metric MvPolynomial
variable {D : Datum2} {Λ Γ : Subgroup (IntGL D.n)}

def IsSpecialOrbit (D : Datum2) (G : Subgroup (IntGL D.n)) (U : RationalSubspace D.n) (S : Set (Vec2 D.n ℝ)) : Prop := ∃ y, D.TorsionMatrixCompatibility U y ∧ S = orbitSet G (D.subspaceSlice U y)
theorem arithmeticAction_torsionCompatibility (lv : F.CanonicalHeights2) (hFInput : F.LieDomainTransportByIsomorphism) {γ} (g : γ ∈ D.level2 1) {U y} (h : D.TorsionMatrixCompatibility U y) :
    D.TorsionMatrixCompatibility (U.map (castMap2 γ).mulVecLin) (act2 γ y) ∧ act2 γ '' D.subspaceSlice U y = D.subspaceSlice (U.map (castMap2 γ).mulVecLin) (act2 γ y) := by
  obtain ⟨a, b, -⟩ := hFInput D D _ U y ((lv D 1).2 γ (isAut_unipotent_real lv g)) h
  rw [show realMatrix (castMap2 γ) = hgZero2 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at a b
  exact ⟨a, b⟩
theorem coset_eq_of_mem {U y x} (h : x ∈ D.subspaceSlice U y) : D.subspaceSlice U x = D.subspaceSlice U y := Set.ext fun z => and_congr_right fun _ => by
  rw [← sub_add_sub_cancel z x y, (project2 U).add_mem_iff_left h.2]
theorem special_set_iff_saturated_image (le : Λ ≤ Γ) (U S') : IsSpecialOrbit D Γ U S' ↔ ∃ S, IsSpecialOrbit D Λ U S ∧ S' = Siegel2.F.hom_isSaturated (fun γ : Γ => act2 γ.1) ⊤ S := by
  simp only [saturation_eq_orbitSet]
  exact ⟨fun ⟨y, a, e⟩ => ⟨_, ⟨y, a, rfl⟩, e.trans (orbit_is_invariant_family le _).symm⟩,
    fun ⟨_, ⟨y, a, e⟩, e'⟩ => ⟨y, a, (e'.trans (congrArg _ e)).trans (orbit_is_invariant_family le _)⟩⟩

theorem has_special_closure (lv : F.CanonicalHeights2) (energyBounds : F.SubvarietyBasicProperties) (hFInput : F.LieDomainTransportByIsomorphism) {κ : Type} {θ : Vec2 D.n ℝ → κ → ℂ} (K : AuxiliaryLevelData D θ Γ Λ) :
    Siegel2.F.hasSpecialClosure D.X (adjugateTracePairing D Λ) fun S => ∃ U, IsSpecialOrbit D Λ U S := by
  obtain ⟨g1, -, le, -, -, -, -, -, n, gen, sp, -⟩ := K
  have s1 : ∀ S, (∃ U, IsSpecialOrbit D Λ U S) → Siegel2.F.Subvariety2 D.X (adjugateTracePairing D Λ) S := fun S ⟨U, y, u, e⟩ => e ▸ sp U y u
  refine ⟨s1, fun W w => ?_⟩
  obtain ⟨_, ⟨⟨U, y, u, rfl⟩, l⟩, m⟩ := n.wf {S | (∃ U, IsSpecialOrbit D Λ U S) ∧ W ⊆ S}
    ⟨_, ⟨⊤, D.y₀, ⟨base_proof D, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩, rfl⟩,
      fun x v => subset_arithmetic_saturation _ _ ⟨(closed_iff2.1 w.1).1 v, L.mem_realSpan_top⟩⟩ fun S v => (s1 S v.1).1
  refine ⟨_, ⟨⟨U, y, u, rfl⟩, l⟩, ?_⟩
  rintro _ ⟨⟨U', y', u', rfl⟩, l'⟩
  have : Countable (SquareMatrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (IntGL D.n) := Units.val_injective.countable
  have k : ∀ γ ∈ {γ ∈ Λ | (D.subspaceSlice U y ∩ act2 γ '' D.subspaceSlice U' y').Nonempty},
      ∃ V, IsSpecialOrbit D Λ V (orbitSet Λ (D.subspaceSlice U y ∩ act2 γ '' D.subspaceSlice U' y')) := fun γ ⟨g, x, a, b⟩ => by
    obtain ⟨p, q⟩ := arithmeticAction_torsionCompatibility lv hFInput (g1 (le g)) u'
    rw [q] at b ⊢
    refine ⟨_, x, L.compatible_inf ((energyBounds D U y u).1 x a).1 ((energyBounds D _ _ p).1 x b).1, congrArg _ ?_⟩
    rw [← coset_eq_of_mem a, ← coset_eq_of_mem b]
    exact Set.ext fun z => ⟨fun v => ⟨v.1.1, L.realSpan_inf.ge ⟨v.1.2, v.2.2⟩⟩,
      fun v => ⟨⟨v.1, (L.realSpan_inf.le v.2).1⟩, v.1, (L.realSpan_inf.le v.2).2⟩⟩
  obtain ⟨_, ⟨γ, g, rfl⟩, z⟩ := gen W w _ ((to_countable _).image fun γ => orbitSet Λ (D.subspaceSlice U y ∩ act2 γ '' D.subspaceSlice U' y'))
    (forall_mem_image.2 fun γ g => (s1 _ (k γ g)).1) fun x v => by
      obtain ⟨α, a, p, hp, rfl⟩ := l v
      obtain ⟨β, b, q, hq, e⟩ := l' v
      have : p ∈ D.subspaceSlice U y ∩ act2 (α⁻¹ * β) '' D.subspaceSlice U' y' := ⟨hp, q, hq, by rw [arithmeticAction_mul_apply, ← e, arithmetic_action_inv_apply2]⟩
      exact ⟨_, ⟨_, ⟨mul_mem (inv_mem a) b, p, this⟩, rfl⟩, α, a, p, this, rfl⟩
  refine (m ⟨k γ g, z⟩ fun _ ⟨δ, d, x, v, e⟩ => ⟨δ, d, x, v.1, e⟩).trans ?_
  rintro _ ⟨δ, d, _, ⟨-, x, v, rfl⟩, rfl⟩
  exact ⟨δ * γ, mul_mem d g.1, x, v, (arithmeticAction_mul_apply _ _ x).symm⟩
theorem differentiableOn_coord (fr : LocalStructureStatement) {y : ℂ → Vec2 D.n ℝ} {F : ℂ → Frame2 D.L D.y₀} (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, IsAdaptedFrame2 D.L D.y₀ (y t) (F t)) :
    DifferentiableOn ℂ (fun t => D.co D.y₀ (y t)) (ball 0 1) := by
  obtain ⟨_, T, d, _, -, hFrame, -, h⟩ := fr D
  have a1 : DifferentiableOn ℂ (fun t => D.co D.y₀ (y t)) (ball 0 1) := fun t u =>
    have k := fun t u => (h _ (f2 t u).1).2.2.2.2.2 _ (f2 t u)
    (((hFrame _).2 ((k t u).2.elim fun _ w => w.2.2.trans_ne w.1)).differentiableAt.comp_differentiableWithinAt t
      (f1 t u)).congr (fun s v => (k s v).1.symm) (k t u).1.symm
  exact a1
theorem transcendence_of_frame_lift (hc : Lie.Comparison2) (hGData2 : G.TranscendenceDegreeComparison) {y : ℂ → Vec2 D.n ℝ} {F : ℂ → Frame2 D.L D.y₀} (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, IsAdaptedFrame2 D.L D.y₀ (y t) (F t)) (hCombined3 : D.LocalModelGrowth y) {a : ℕ}
    (tr : HasPolynomialRelations a fun t (p : Fin D.n × Fin (complexDimension2 D.L D.y₀)) => F t p.1 p.2) : Siegel2.HasTranscendenceDegreeAtMost a fun t => D.co D.y₀ (y t) := by
  refine hGData2 D y (fun t => of fun p q => if h : q.1 < complexDimension2 D.L D.y₀ then F t p ⟨q, h⟩ else 0) a hCombined3 (fun p => ?_)
    (fun t u => ⟨?_, ?_⟩) fun j => ?_
  · simp only [Siegel2.partitionEntropy, of_apply]
    split_ifs
    exacts [differentiableOn_pi.1 (differentiableOn_pi.1 f1 _) _, differentiableOn_const _]
  · have : (1 - D.bracket2 (y t)) * of (F t) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, digitCombo_eq_baseChange, ← ad_ofReal_eq_map, HermitianTransfer.FrameCompactness.mul_eq_self2 (D := HermitianTransfer.FrameCompactness.hMem8 _) (f2 t u).2.1, sub_self]
    ext p q
    simp only [Matrix.mul_apply, of_apply]
    split_ifs with h
    exacts [congrFun (congrFun this p) ⟨q, h⟩, by simp]
  · have le : complexDimension2 D.L D.y₀ ≤ D.n := (Nat.div_le_self _ _).trans (rank_le_width _)
    refine ⟨(1 : SquareMatrix D.n ℂ).submatrix id (Fin.castLE le) * _, Eq.trans ((Matrix.mul_assoc _ _ _).symm.trans
      (congrArg (· * _) ?_)) (projector_eq_gram_formula (complex_dimension_sl_two hc (f2 t u).1) (point2 (f2 t u).1) (f2 t u).2.1 (f2 t u).2.2).symm⟩
    ext p q
    simp [Matrix.mul_apply, one_apply]
  · by_cases z : ∀ i, (j i).2.1 < complexDimension2 D.L D.y₀
    · simpa only [Siegel2.partitionEntropy, of_apply, z, dif_pos] using tr fun i => ((j i).1, ⟨_, z i⟩)
    · obtain ⟨i, z⟩ := not_forall.1 z
      exact ⟨X i, X_ne_zero i, fun t _ => (eval_X i).trans (dif_neg z)⟩
theorem dim_bound_of_holomorphic_curve (n1 : Siegel2.F.hNPos4) (k1_2 : Siegel2.F.AdjointPairs) (k2 : Siegel2.F.OperatorAnticommutators) (tensor2 : Siegel2.F.ModelDimensionFormula) (hc : Lie.Comparison2) (fr : LocalStructureStatement) (ch : PeriodCoordinateTopology) (as : AnalyticUniformization)
    (hGData2 : G.TranscendenceDegreeComparison) {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (K : AuxiliaryLevelData D θ Γ Λ)
    (cartanForm_map_one : Siegel2.F.NoetherianClosedSystem D.X (adjugateTracePairing D Γ)) (hBounds20 : ∀ U y, D.TorsionMatrixCompatibility U y → Siegel2.F.Closed2 D.X (adjugateTracePairing D Γ) (orbitSet Γ (D.subspaceSlice U y)))
    (d3 : ∀ Z, Siegel2.F.Subvariety2 D.X (adjugateTracePairing D Λ) Z →
      Siegel2.F.dim D.X (adjugateTracePairing D Γ) (orbitSet Γ Z) = Siegel2.F.dim D.X (Siegel2.F.coordForm θ) (orbitSet (D.level2 3) Z))
    (hDim13 : ∀ U y, D.TorsionMatrixCompatibility U y → Siegel2.F.dim D.X (adjugateTracePairing D Γ) (orbitSet Γ (D.subspaceSlice U y)) = D.hFinMod U y)
    (y : ℂ → Vec2 D.n ℝ) (F : ℂ → Frame2 D.L D.y₀) (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, IsAdaptedFrame2 D.L D.y₀ (y t) (F t)) (hCombined3 : ∃ t ∈ ball (0 : ℂ) 1, y t ≠ y 0) :
    ∃ S, (∃ U, IsSpecialOrbit D Γ U S) ∧ y '' ball 0 1 ⊆ S ∧ ∀ V a, Siegel2.F.Subvariety2 D.X (adjugateTracePairing D Γ) V → y '' ball 0 1 ⊆ V →
      HasPolynomialRelations a (fun t (p : Fin D.n × Fin (complexDimension2 D.L D.y₀)) => F t p.1 p.2) →
        Siegel2.F.dim D.X (adjugateTracePairing D Γ) S < a + Siegel2.F.dim D.X (adjugateTracePairing D Γ) V := by
  obtain ⟨-, -, -, -, -, c, c', -, n, -⟩ := K
  have a1 := differentiableOn_coord fr f1 f2
  have a0 := fun a => transcendence_of_frame_lift hc hGData2 f1 f2 ⟨differentiableOn_pi.1 a1, fun t u => (f2 t u).1, hCombined3⟩ (a := a)
  obtain ⟨t₀, h₀, hCombined3⟩ := hCombined3
  obtain ⟨-, -, -, -, ψ, -, hChart⟩ := ch D
  have o := mem_ball_self (x := (0 : ℂ)) one_pos
  have a2 : ∀ f, D.IsHolomorphicAtIdentity f → AnalyticOnNhd ℂ (fun t => f (y t)) (ball 0 1) := fun f ⟨φ, p, q⟩ =>
    ((p.comp a1 fun t u => ⟨_, (f2 t u).1, rfl⟩).congr fun t u => q _ (f2 t u).1).analyticOnNhd isOpen_ball
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (B.model.ne _ (f2 0 o).1)
  obtain ⟨ρ, hRhoPos, hρ⟩ := Metric.eventually_nhds_iff_ball.1 (((a2 _ (B.holomorphic c₀).1 0 o).continuousAt.eventually_ne hc₀).and
    (ball_mem_nhds (0 : ℂ) one_pos))
  have m : ∀ t ∈ ball (0 : ℂ) 1, θ (y (ρ * t)) c₀ ≠ 0 ∧ ρ * t ∈ ball (0 : ℂ) 1 := fun t u => hρ _ (mem_ball_zero_iff.2 (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hRhoPos.le]
    exact mul_lt_of_lt_one_right hRhoPos (mem_ball_zero_iff.1 u)))
  have pc := (convex_ball (0 : ℂ) 1).isPreconnected
  have ext : ∀ f, D.IsHolomorphicAtIdentity f → (∀ t ∈ ball (0 : ℂ) 1, f (y (ρ * t)) = 0) → ∀ t ∈ ball (0 : ℂ) 1, f (y t) = 0 := fun f p q =>
    (a2 f p).eqOn_zero_of_preconnected_of_eventuallyEq_zero pc o (mem_of_superset (ball_mem_nhds 0 hRhoPos) fun t u =>
      (congrArg (fun s => f (y s)) (mul_div_cancel₀ t (ofReal_ne_zero.2 hRhoPos.ne')).symm).trans (q _ (mem_ball_zero_iff.2 (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hRhoPos.le, div_lt_one hRhoPos]
        exact mem_ball_zero_iff.1 u))))
  obtain ⟨U, u1, hUSpec, hUProp⟩ := as D 3 _ θ 𝒯 three_pos dvd_rfl B (fun t => y (ρ * t)) c₀
    ⟨differentiableOn_pi.1 (a1.comp ((differentiable_id.const_mul _).differentiableOn) fun t u => (m t u).2),
      fun t u => (f2 _ (m t u).2).1, by_contra fun z => hCombined3 ((hChart _ (f2 t₀ h₀).1).symm.trans ((congrArg ψ (funext fun i =>
        sub_eq_zero.1 (ext (fun x => D.co D.y₀ x i - D.co D.y₀ (y 0) i)
          ⟨_, ((differentiable_apply i).sub_const _).differentiableOn, fun _ _ => rfl⟩ (fun t u => by
            rw [show y (ρ * t) = y (ρ * 0) from by_contra fun w => z ⟨t, u, w⟩, mul_zero, sub_self]) t₀ h₀))).trans
        (hChart _ (f2 0 o).1)))⟩ fun t u => (m t u).1
  refine ⟨_, ⟨U, _, u1, rfl⟩, forall_mem_image.2 fun t u => by_contra fun z => ?_, fun V a v l tr => ?_⟩
  · obtain ⟨f, ⟨_, p, -⟩, hScaledLe, hTagCapacity⟩ := (closed_iff2.1 (hBounds20 U _ u1)).2 _ (f2 t u).1 z
    exact hScaledLe (ext f p (fun s w => hTagCapacity _ (subset_arithmetic_saturation _ _ (hUSpec s w))) t u)
  refine (hDim13 U _ u1).trans_lt (hUProp a (Siegel2.F.dim D.X (adjugateTracePairing D Γ) V)
    (fun j => (a0 a tr j).imp fun P b => ⟨b.1, fun t u => b.2 _ (m t u).2⟩) fun j => ?_)
  have hl : ∀ f ∈ Siegel2.F.coordForm θ, D.IsHolomorphicAtIdentity f := fun f ⟨_, P, _, _, e⟩ => e ▸ (eval_poly_mem_holomorphic_growth B.holomorphic P).1
  have z := (k2 _ _ _ θ 𝒯 B.model).1 (y '' ball 0 1) (forall_mem_image.2 fun t u => (f2 t u).1) ⟨_, 0, o, rfl⟩
    fun f p f' p' w => ((a2 f (hl f p)).eq_zero_or_eq_zero_of_mul_eq_zero (a2 f' (hl f' p')) (fun t u => w _ ⟨t, u, rfl⟩)
      pc).imp forall_mem_image.2 forall_mem_image.2
  have hImageInClosure : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ {x ∈ D.X | ∀ f ∈ Siegel2.F.coordForm θ, (∀ p ∈ y '' ball 0 1, f p = 0) → f x = 0} :=
    fun t u => ⟨(f2 t u).1, fun _ _ w => w _ ⟨t, u, rfl⟩⟩
  obtain ⟨v1, v2⟩ := (c'.cl V).1 v.1
  obtain ⟨Z, hZFinite, hZSubset, hZCover⟩ := Siegel4.FiniteIndexZilberPink.exists_subvariety_of_saturate c.cl n1 n c.act c.finite_top z v1 fun x u => by_contra fun w =>
    let ⟨f, hScaledLe, hTagCapacity, first_index_card_le_two_pow_T⟩ := (closed_iff2.1 (c.hom_isSaturated v1)).2 x u.1 w
    hTagCapacity (u.2 f hScaledLe fun p t => first_index_card_le_two_pow_T p ((saturation_eq_orbitSet _ V).ge (subset_arithmetic_saturation _ _ (l t))))
  rw [← hZCover, saturation_eq_orbitSet] at z hImageInClosure
  exact (rel k1_2 k2 tensor2 B.model z ⟨_, hImageInClosure 0 o, hc₀⟩ ((d3 Z hZFinite).ge.trans ((n1 _ _ _ cartanForm_map_one).2.2.2.1 _ _
    ((saturation_eq_orbitSet Γ Z).ge.trans ((Siegel4.FiniteIndexZilberPink.saturate_mono hZSubset).trans v2.le)))) j).imp fun R b => ⟨b.1, fun t s => b.2 _ (hImageInClosure _ (m t s).2) (m t s).1⟩

theorem outputMatrix (n1 : Siegel2.F.hNPos4) (hDefinable4 : Siegel2.F.QuotientByGroupTransfer) (k1_2 : Siegel2.F.AdjointPairs) (k2 : Siegel2.F.OperatorAnticommutators) (tensor2 : Siegel2.F.ModelDimensionFormula) (p2 : Siegel2.F.BinaryPolynomial2) (hc : Lie.Comparison2)
    (lv : F.CanonicalHeights2) (energyBounds : F.SubvarietyBasicProperties) (hFInput : F.LieDomainTransportByIsomorphism) (fr : LocalStructureStatement) (ch : PeriodCoordinateTopology) (finiteIndex : ComponentBoundsTransfer) (ho : HolomorphicFunctionAxioms) (hOrderAux : AutomorphicClosedSetCriterion) (coordForm : AnalyticFrameCoordinates) (sp : HomogeneousHeightComparison)
    (snd : ThetaBaseExistence → HoldsForArithmeticSubgroups) : G.uniformPrimeIndexedPeriodBound := fun hBase as al hCond hGData2 _ ge => by
  suffices h : ∀ (D : Datum2) Γ, IsArithmeticSubgroup D.L D.y₀ Γ → SpecialDimensionFormula D.L D.y₀ Γ ∧ HolomorphicCurveDimensionBound D.L D.y₀ Γ ∧ FinitelyManyOptimalTypes D.L D.y₀ Γ from
    fun n L J Γ m a => ⟨snd hBase n L J Γ m a, h ⟨n, L, J, m⟩ Γ a⟩
  intro D Γ ar
  obtain ⟨r, θ, 𝒯, B⟩ := hBase D 3 three_pos dvd_rfl
  obtain ⟨Λ, K⟩ := exists_auxiliaryLevel n1 tensor2 p2 lv hCond finiteIndex ho hOrderAux coordForm sp B ar
  have hKey := has_special_closure lv energyBounds hFInput K
  have hMainStep := dim_bound_of_holomorphic_curve n1 k1_2 k2 tensor2 hc fr ch as hGData2 B K
  obtain ⟨g1, hgOne, le, hKProp, nm, c, c', n0, n, gen, sp, e⟩ := K
  have t1 : ∀ {G}, G ≤ D.level2 1 → ∀ U (γ : G), ∃ U', ∀ S, IsSpecialOrbit D Λ U S → IsSpecialOrbit D Λ U' (act2 γ.1 '' S) := fun a U γ =>
    ⟨_, fun S ⟨y, u, e⟩ => ⟨_, (arithmeticAction_torsionCompatibility lv hFInput (a γ.2) u).1, by rw [e, action_image_saturation_of_normal nm (a γ.2), (arithmeticAction_torsionCompatibility lv hFInput (a γ.2) u).2]⟩⟩
  obtain ⟨cartanForm_map_one, -, -, hBounds20, -⟩ := hDefinable4 _ _ (fun γ : Γ => act2 γ.1) ⊤ D.X (adjugateTracePairing D Λ) (adjugateTracePairing D Γ) (fun S => ∃ U, IsSpecialOrbit D Λ U S)
    (fun S => ∃ U, IsSpecialOrbit D Γ U S) n c'.act c'.finite_top c'.cl (fun S ⟨U, h⟩ γ _ => (t1 g1 U γ).imp fun _ u => u S h) (fun S' => ⟨fun ⟨U, h⟩ => ((special_set_iff_saturated_image le U S').1 h).imp
      fun _ u => ⟨⟨U, u.1⟩, u.2⟩, fun ⟨S, ⟨U, h⟩, e⟩ => ⟨U, (special_set_iff_saturated_image le U S').2 ⟨S, h, e⟩⟩⟩) hKey
  have d3 : ∀ Z, Siegel2.F.Subvariety2 D.X (adjugateTracePairing D Λ) Z →
      Siegel2.F.dim D.X (adjugateTracePairing D Γ) (orbitSet Γ Z) = Siegel2.F.dim D.X (Siegel2.F.coordForm θ) (orbitSet (D.level2 3) Z) := fun Z z => by
    rw [← saturation_eq_orbitSet, ← saturation_eq_orbitSet, dim_saturation c.cl n1 n c.act c.finite_top z, dim_saturation c'.cl n1 n c'.act c'.finite_top z]
  have hDim13 : ∀ U y, D.TorsionMatrixCompatibility U y → Siegel2.F.dim D.X (adjugateTracePairing D Γ) (orbitSet Γ (D.subspaceSlice U y)) = D.hFinMod U y := fun U y u => by
    rw [← orbit_is_invariant_family le, d3 _ (sp U y u), orbit_is_invariant_family hKProp, (al D 3 _ θ 𝒯 three_pos dvd_rfl B U y u).2]
  have hOrbitEq : leftLeaf D.L D.y₀ Γ = fun U y => orbitSet Γ (D.subspaceSlice U y) := funext fun U => funext fun y => Set.ext fun _ =>
    ⟨fun ⟨γ, g, x, a, b, e⟩ => ⟨γ, g, x, ⟨a, b⟩, e⟩, fun ⟨γ, g, x, a, e⟩ => ⟨γ, g, x, a.1, a.2, e⟩⟩
  have ty := c'.optimalCover_transfer_forward n1 n (t1 g1) (special_set_iff_saturated_image le) hKey (c.optimalCover_transfer_backward n1 n (t1 hgOne) (special_set_iff_saturated_image hKProp) hKey fun V v =>
    (ge D 3 _ θ 𝒯 three_pos dvd_rfl B V v).imp fun 𝒰 u => ⟨u.1, fun W w => (u.2 W w).imp fun U a =>
      ⟨a.1, a.2.elim fun y b => ⟨_, ⟨y, b.1, rfl⟩, b.2⟩⟩⟩)
  unfold SpecialDimensionFormula HolomorphicCurveDimensionBound FinitelyManyOptimalTypes IsOptimalIn specialDefect2 IsWeaklySpecial dim chains2 Subvariety2
  rw [e, hOrbitEq]
  exact ⟨⟨fun U y u => ⟨hBounds20.1 _ ⟨U, y, u, rfl⟩, hDim13 U y u⟩, hBounds20.2⟩, hMainStep cartanForm_map_one (fun U y u => (hBounds20.1 _ ⟨U, y, u, rfl⟩).1) d3 hDim13, fun V v =>
    (ty V v).imp fun 𝒰 u => ⟨u.1, fun W w => (u.2 W w).imp fun U a => ⟨a.1, a.2.elim fun S b => b.1.elim fun y z =>
      ⟨y, z.1, (congrArg (IsLeast _) z.2).mp b.2⟩⟩⟩⟩

end PureShimura2.HasLocalProductExpansion
