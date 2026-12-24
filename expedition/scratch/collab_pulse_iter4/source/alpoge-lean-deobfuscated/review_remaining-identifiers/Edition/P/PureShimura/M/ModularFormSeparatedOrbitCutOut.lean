/- Reading edition
Shows that weight-graded automorphic products multiply weights, that translates of form
zero loci are again form zero loci, and that form-separated sets have orbits cut out by
homogeneous theta equations.
-/

import P.PureShimura.U.UniformBoundsOnNondegenerateFibers
import P.PureShimura.G.GaloisOrbitProjectiveEquivalence
import P.PureShimura.O.OptimalMaximalSubvarietyStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords
open Matrix Set PureShimura2.HasLocalProductExpansion PureShimura2.LinearGroup MvPolynomial
open Siegel4.FiniteIndexZilberPink (closed_iff2 subset_of_closed3)
open Siegel2.F (coordForm)
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix Control)
variable {D : Datum2} {Γ Λ : Subgroup (IntGL D.n)} {k w : ℕ} {u f : Vec2 D.n ℝ → ℂ} {V : Set (Vec2 D.n ℝ)}

theorem automorphy_mul (a : AutomorphyHypothesis D Γ k u) (b : AutomorphyHypothesis D Γ w f) : AutomorphyHypothesis D Γ (k + w) (u * f) := fun γ g y m => by
  rw [Pi.mul_apply, a γ g y m, b γ g y m, pow_add, mul_mul_mul_comm]; rfl
variable (D Λ w V) in
def IsFormSeparated : Prop := V ⊆ D.X ∧ ∀ y ∈ D.X, y ∉ V → ∃ u ∈ D.polynomialGrowthFunctions, AutomorphyHypothesis D Λ w u ∧ u y ≠ 0 ∧ ∀ x ∈ V, u x = 0
variable (v : Environment)
include v
theorem exists_form_zero_iff_translate_zero (le : Λ ≤ D.level2 1) (nm : ∀ γ ∈ D.level2 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) {γ} (g : γ ∈ D.level2 1) (m : u ∈ D.polynomialGrowthFunctions)
    (l : AutomorphyHypothesis D Λ w u) : ∃ f ∈ D.polynomialGrowthFunctions, AutomorphyHypothesis D Λ w f ∧ ∀ y ∈ D.X, f y = 0 ↔ u (act2 γ y) = 0 := by
  have K := (v.nu D).2 _ le_rfl
  refine ⟨(fun y => u (act2 γ y)) * (D.idx5 (domainActionMatrix D γ))⁻¹ ^ w, ?_, fun s a y b => ?_, fun y b =>
    mul_eq_zero.trans (or_iff_left (pow_ne_zero _ (inv_ne_zero (K.automorphyFactor_ne_zero ⟨γ, g⟩ b))))⟩
  · obtain ⟨C, n, n0, hC⟩ := K.dec
    exact mul_mem (comp_aut_mem_holomorphic_growth v.ho (isAut_unipotent_real v.lv g) m) (pow_mem (mem_of_bounded_weight (k := 1) v.nu (isHolomorphicAtIdentity_inv ((v.ho D).1 _) fun y b => K.automorphyFactor_ne_zero ⟨γ, g⟩ b)
      (isLinearApproach_iff_bounded.2 ⟨max 1 C, fun y b => by
        obtain ⟨p, q⟩ := K.pos _ (K.mem ⟨γ, g⟩ y b)
        rw [pow_one, ← K.wittVariables ⟨γ, g⟩ y b, Pi.inv_apply, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (K.automorphyFactor_ne_zero ⟨γ, g⟩ b))]
        exact (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right (((le_self_pow₀ w n0.ne').trans
          (le_mul_of_one_le_right (by positivity) q)).trans (hC _ (K.mem ⟨γ, g⟩ y b)))⟩)) w)
  · have e := l _ (nm γ g s a) _ (arithmeticAction_mem_of_terms v.lv g b)
    have e1 : D.idx5 (domainActionMatrix D (γ * s)) y = D.idx5 (domainActionMatrix D γ) (act2 s y) * D.idx5 (domainActionMatrix D s) y := (K.mul ⟨γ, g⟩ ⟨s, le a⟩ y b).2
    have e2 : D.idx5 (domainActionMatrix D (γ * s * γ⁻¹ * γ)) y = D.idx5 (domainActionMatrix D (γ * s * γ⁻¹)) (act2 γ y) * D.idx5 (domainActionMatrix D γ) y :=
      (K.mul ⟨_, le (nm γ g s a)⟩ ⟨γ, g⟩ y b).2
    have n1 : D.idx5 (domainActionMatrix D γ) y ≠ 0 := K.automorphyFactor_ne_zero ⟨γ, g⟩ b
    have hNeZero : D.idx5 (domainActionMatrix D γ) (act2 s y) ≠ 0 := K.automorphyFactor_ne_zero ⟨γ, g⟩ (arithmeticAction_mem_of_terms v.lv (le a) b)
    rw [inv_mul_cancel_right, e1] at e2
    rw [arithmeticAction_mul_apply, arithmetic_action_inv_apply2, arithmeticAction_mul_apply, (eq_div_iff n1).2 e2.symm] at e
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, e, div_pow, mul_pow, inv_pow]
    field_simp
theorem orbit_cut_out_of_form_separated (hProd5 : GaloisEquivThetaRatios) {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (f : IntegralOverCoordinates D 3 Λ) (w : ℕ) :
    ∃ N, ∀ V, IsFormSeparated D Λ w V → CutOutInWeight2 D.X θ N (orbitSet (D.level2 3) V) := by
  classical
  obtain ⟨N, h⟩ := hProd5 D 3 κ θ 𝒯 three_pos dvd_rfl B Λ w f
  obtain ⟨T, t, r⟩ := exists_finite_coset_representatives2 f.2
  refine ⟨N, fun V ⟨a, b⟩ => ⟨{P | P.IsHomogeneous N ∧ ∀ x ∈ orbitSet (D.level2 3) V, eval (θ x) P = 0}, fun _ => And.left,
    Subset.antisymm (fun x m => ⟨m.elim fun _ ⟨g, _, i, e⟩ => e ▸ arithmeticAction_mem_of_terms v.lv g (a i), fun _ p => p.2 x m⟩)
      fun y m => by_contra fun n => ?_⟩⟩
  choose u u1 hLeMul3 hVanish40 u4 using fun s : T => b _ (arithmeticAction_mem_of_terms v.lv (t s s.2) m.1) fun z => n ⟨_, inv_mem (t s s.2), _, z, (arithmetic_action_inv_apply2 _ y).symm⟩
  obtain ⟨P, p1, p2⟩ := h T u fun i => ⟨u1 i, hLeMul3 i⟩
  have q : ∀ (a : T → ℂ) x, eval (θ x) (eval (C ∘ a) P) = eval a (map (eval (θ x)) P) := fun a x => by
    rw [map_eval]; exact congrArg (eval · _) (funext fun _ => eval_C _)
  obtain ⟨γ, g, o⟩ := exists_uniform_translate_vanishing v (u := fun y i => u i y) f hLeMul3 m.1 ⊤ fun c _ => (p2 c y m.1).1 ((q c y).symm.trans (m.2 _ ⟨by
    rw [eval_eq']
    refine IsHomogeneous.sum _ _ _ fun d _ => (p1 d).mul (n := 0) ?_
    simpa only [map_prod, map_pow, Function.comp_apply] using isHomogeneous_C κ (∏ i, c i ^ d i), fun _ ⟨γ, g, x, i, e⟩ =>
      (q c _).trans ((p2 c _ (e ▸ arithmeticAction_mem_of_terms v.lv g (a i))).2 ⟨_, inv_mem g, by simp [e, arithmetic_action_inv_apply2, u4 _ x i]⟩)⟩))
  obtain ⟨β, i, s, j, rfl⟩ := r γ g
  have := o (Pi.single ⟨β, i⟩ 1) trivial
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, arithmeticAction_mul_apply,
    hLeMul3 _ s j _ (arithmeticAction_mem_of_terms v.lv (t β i) m.1)] at this
  exact mul_ne_zero (pow_ne_zero _ (((v.nu D).2 _ le_rfl).automorphyFactor_ne_zero ⟨s, mem_level_one_of_isAut v.lv (isAut_unipotent_real v.lv (f.1 j))⟩
    (arithmeticAction_mem_of_terms v.lv (t β i) m.1))) (hVanish40 ⟨β, i⟩) this

theorem uniform_of_inputs (zp : ZilberPink2) (fb : RelativeScaledBasisBound) (sc : FiniteOptimalCount) (periodRepBounds : PeriodRepresentationOfChartBounds) (hProd5 : GaloisEquivThetaRatios) (formChar : HasFrameModularForms) (dg : BoundedDegreeAlgebraicRelations) (c2 : QuotientOptimalTransfer) (hAuxiliary7 : TranslateIntersectionComplexity)
    (S : Scheme2) (ar : IsArithmeticSubgroup D.L D.y₀ Γ) : OptimalFiniteness D.L D.y₀ Γ := by
  have h := grading_rep v ar
  refine ⟨fun V ⟨T, t, e⟩ => ?_, fun δ => ?_⟩
  · obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h.n.wf (range fun δ : ℕ => {J ∈ D.X | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, IsForm2 D.L D.y₀ Γ k f},
      ∀ B, IsAdaptedFrame2 D.L D.y₀ J B → f B = 0}) (range_nonempty _)
      (forall_mem_range.2 fun δ => h.e ▸ ⟨_, fun f a => t f a.1, rfl⟩)
    refine ⟨δ, _, fun _ => And.right, e.trans (Subset.antisymm (fun J j => ⟨j.1, fun f a => j.2 f a.1⟩) fun J j =>
      ⟨j.1, fun f a => (t f a).elim fun k b => (m ⟨δ + k, rfl⟩ (fun J j => ⟨j.1, fun f a => j.2 f
        ⟨a.1, a.2.imp fun _ z => ⟨z.1.trans le_self_add, z.2⟩⟩⟩) j).2 f ⟨a, k, le_add_self, b⟩⟩)⟩
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨Λ, g1, hGamma, le, hLambda, nm, c, c', -, n, -⟩ := exists_auxiliaryLevel v.n1 v.tensor2 v.p2 v.lv v.algRoot v.finiteIndex v.ho v.hOrderAux v.coordForm v.sp B ar
  have a := grading_rep v (isArithmeticSubgroup_of_bounds v.lv (Γ := Λ) ⟨le.trans g1, ⟨Subgroup.relIndex_ne_zero_trans c.fin.index_ne_zero
    ((v.finiteIndex D).1 3 three_pos).2.index_ne_zero⟩⟩)
  have mv : ∀ S, IsSpecialSet D.L D.y₀ Λ S → ∀ γ ∈ D.level2 1, IsSpecialSet D.L D.y₀ Λ (act2 γ '' S) := by
    rintro _ ⟨U, a, b, rfl⟩ γ g
    obtain ⟨U', a', e⟩ := exists_sub_image_domain v.lv g a
    exact ⟨U', a', e ▸ b.image _, (action_image_saturation_of_normal nm g _).trans (congrArg _ e)⟩
  obtain ⟨k₀, hk0Pos, hFull⟩ := B.full
  obtain ⟨N, hN⟩ := orbit_cut_out_of_form_separated v hProd5 B ⟨hLambda, c.fin⟩ (k₀ * δ)
  obtain ⟨C, hC⟩ := sc _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (exists_count_bound_nonLifted v zp fb B) N
  obtain ⟨C', up⟩ := (periodRepBounds _ _ _ _ _ _ _ _ D.SpecialSet2 c n (fun S h γ => mv S h _ (hGamma γ.2))
    (fun S => by simpa only [saturation_eq_orbitSet] using special_iff_saturation_of_subgroup hLambda S) (a.snd v)).2 C
  have hClosedProps : ∀ V ∈ {V | IsFormSeparated D Λ (k₀ * δ) V}, Siegel2.F.Closed2 D.X (adjugateTracePairing D Λ) V ∧ (∀ γ : D.level2 3, IsFormSeparated D Λ (k₀ * δ) (act2 γ.1 '' V)) ∧
      ∀ V' ∈ {V | IsFormSeparated D Λ (k₀ * δ) V}, IsFormSeparated D Λ (k₀ * δ) (V ∩ V') := fun V b => ⟨(a.cl V).2 ⟨closed_iff2.2 ⟨b.1, fun y i j =>
      (b.2 y i j).imp fun _ z => ⟨z.1, z.2.2⟩⟩, orbit_eq_saturation.2 fun γ g x i => by_contra fun j =>
      let ⟨_, _, hLeMul3, hVanish40, u4⟩ := b.2 _ (arithmeticAction_mem_of_terms v.lv (hLambda g) (b.1 i)) j
      hVanish40 ((hLeMul3 γ g x (b.1 i)).trans (mul_eq_zero_of_right _ (u4 x i)))⟩,
    fun γ => ⟨forall_mem_image.2 fun x i => arithmeticAction_mem_of_terms v.lv γ.2 (b.1 i), fun y i j => by
      obtain ⟨u, u1, hLeMul3, hVanish40, u4⟩ := b.2 _ (arithmeticAction_mem_of_terms v.lv γ⁻¹.2 i) fun z => j ⟨_, z, arithmetic_action_inv_apply2 γ.1⁻¹ y⟩
      obtain ⟨f, f1, f2, hCombined3⟩ := exists_form_zero_iff_translate_zero v a.g1 nm (hGamma γ⁻¹.2) u1 hLeMul3
      exact ⟨f, f1, f2, mt (hCombined3 y i).1 hVanish40, forall_mem_image.2 fun x z => (hCombined3 _ (arithmeticAction_mem_of_terms v.lv γ.2 (b.1 z))).2
        ((congrArg u (arithmetic_action_inv_apply2 γ.1 x)).trans (u4 x z))⟩⟩,
    fun V' b' => ⟨inter_subset_left.trans b.1, fun y i j => (not_and_or.1 j).elim
      (fun j => (b.2 y i j).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, fun x s => z.2.2.2 x s.1⟩)
      fun j => (b'.2 y i j).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, fun x s => z.2.2.2 x s.2⟩⟩⟩
  replace up := up _ fun V b => ⟨(hClosedProps V b).1, (hClosedProps V b).2.1, (hClosedProps V b).2.2, (saturation_eq_orbitSet _ V).symm ▸ hC _ (hN V b)⟩
  obtain ⟨N', dg⟩ := dg _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (exists_count_bound_nonLifted v zp fb B) N
  obtain ⟨-, u1, hLeMul3, -⟩ := c2 _ _ _ _ _ _ _ _ D.SpecialSet2 c n (fun S h γ => mv S h _ (hGamma γ.2))
    (fun S => by simpa only [saturation_eq_orbitSet] using special_iff_saturation_of_subgroup hLambda S) (a.snd v)
  obtain ⟨hVanish40, -, -, u4⟩ := c2 _ _ _ _ _ _ _ _ (IsSpecialSet D.L D.y₀ Γ) c' n (fun S h γ => mv S h _ (g1 γ.2))
    (fun S => by simpa only [saturation_eq_orbitSet] using special_iff_saturation_of_subgroup le S) (a.snd v)
  have := c'.fin
  choose b hAuxiliary7 using hAuxiliary7 D Γ _ _ _ ar B N' (Γ ⧸ Λ.subgroupOf Γ) fun q => q.out
  obtain ⟨C₁, c1⟩ := (finite_range b).bddAbove
  obtain ⟨F, d1, d2, d3⟩ := formChar D
  refine ⟨C' + C₁, fun V ⟨T, t, e⟩ => ?_⟩
  have cl : Siegel2.F.Closed2 D.X (adjugateTracePairing D Γ) V := h.e ▸ ⟨T, fun f i => (t f i).imp fun _ => And.right, e⟩
  have hVProp : IsFormSeparated D Λ (k₀ * δ) V := ⟨fun _ i => (e.le i).1, fun y i j => by
      obtain ⟨f, f1, G, f2, hCombined3⟩ : ∃ f ∈ T, ∃ G, IsAdaptedFrame2 D.L D.y₀ y G ∧ f G ≠ 0 := by
        by_contra! z
        exact j (e.ge ⟨i, z⟩)
      obtain ⟨k, l, b⟩ := t f f1
      obtain ⟨hScaledLe, hTagCapacity, hRest⟩ := (d3 Γ g1 k).1 f b
      obtain ⟨s, -, q⟩ := d2 y G f2
      obtain ⟨r, p⟩ := Function.ne_iff.1 (B.model.ne y i)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l
      obtain ⟨x1, hxSpec⟩ := (hFull m fun x => (S.C D).θ 3 x r ^ m).2 ⟨_, isHomogeneous_X_pow r m, by simp⟩
      exact ⟨_, mul_mem (pow_mem (mem_of_bounded_weight v.nu hScaledLe hRest) k₀) (show _ ∈ hFinMod D from x1), mul_add k₀ k m ▸ automorphy_mul
        (pow_automorphy (fun γ g => hTagCapacity γ (le g)) k₀) fun γ g => hxSpec γ (hLambda g), mul_ne_zero
          (pow_ne_zero _ (right_ne_zero_of_mul (q Γ k f b ▸ hCombined3))) (pow_ne_zero _ p), fun x z => mul_eq_zero_of_left
            (pow_eq_zero_iff hk0Pos.ne' |>.2 ((e.le z).2 f f1 _ (d1 x (e.le z).1))) _⟩⟩
  unfold Optimal2 sectionMassDefect dim chains2 Subvariety2
  rw [h.e]
  refine ⟨(((periodRepBounds _ _ _ _ _ _ _ _ (IsSpecialSet D.L D.y₀ Γ) c' n (fun S h γ => mv S h _ (g1 γ.2)) (fun S => by
    simpa only [saturation_eq_orbitSet] using special_iff_saturation_of_subgroup le S) (a.snd v)).1 V cl).trans (up V hVProp)).trans (Nat.cast_le.2 le_self_add), fun W w => ?_⟩
  obtain ⟨Y, y, rfl⟩ := hVanish40 V W cl w
  obtain ⟨V', i, j⟩ := u1 _ hClosedProps V hVProp Y y
  obtain ⟨Z, hTraceOrth, topGram⟩ := dg _ ((saturation_eq_orbitSet _ V').symm ▸ hN V' i) _ j
  have z : Siegel2.F.Closed2 D.X (coordForm ((S.C D).θ 3)) Z := let ⟨T, a, e⟩ := hTraceOrth; ⟨(fun P x => eval ((S.C D).θ 3 x) P) '' T,
    forall_mem_image.2 fun P m => ⟨N', P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, o⟩ := u4 Z Y ((c.cl Z).1 z).1 (hLeMul3 Z Y z y.1 topGram)
  obtain ⟨R, r1, r2⟩ := hAuxiliary7 s Z hTraceOrth
  exact ⟨_, ⟨R, fun f m => (r1 f m).imp fun _ l => ⟨l.1.trans ((c1 ⟨s, rfl⟩).trans le_add_self), l.2⟩, (saturation_eq_orbitSet _ _).trans r2⟩, o⟩

end PureShimura2.FiniteCoords
