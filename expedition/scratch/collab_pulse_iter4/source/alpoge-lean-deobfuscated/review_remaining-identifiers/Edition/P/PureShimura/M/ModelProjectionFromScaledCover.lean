/- Reading edition
Builds a projection from a scaled cover model to the domain using its point equivalence
and group isomorphism, and produces model generators whose values are products of theta
coordinates times an automorphy factor.
-/

import P.PureShimura.T.TransportAutomorphicDataAlongIsomorphisms

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.FrobeniusNorm.G
open Matrix Complex MvPolynomial PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.MatrixGroup
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex queryKey)
variable {D D' : Datum2} {c : ThetaCoordinateChange D} {Y : PointCountHypotheses} {integralInput2 : analyticDivisionProperty} {T : AuxiliaryBounds} (K : (chartData2 c Y integralInput2).shareChannel T)

theorem model_coord_smul_invariant (s : ℂˣ) (x : T.X) : (K.pt.symm (s • x)).2 = (K.pt.symm x).2 := by
  obtain ⟨⟨t, y⟩, rfl⟩ := K.pt.surjective x
  rw [K.sc, K.pt.symm_apply_apply, K.pt.symm_apply_apply]
theorem eq_smul_pt_symm (x : T.X) : x = (K.pt.symm x).1 • K.pt (1, (K.pt.symm x).2) := by rw [K.sc, mul_one]; exact (K.pt.apply_symm_apply x).symm
theorem forall_level_iff {M : ℕ} {P : T.G → Prop} : (∀ γ ∈ isInversePair_id.logT M, P (K.g γ)) ↔ ∀ g, ∀ γ ∈ D.level2 M, (K.g.symm g).1.1 = queryKey γ.1 → P g :=
  ⟨fun h g γ a e => K.g.apply_symm_apply g ▸ h _ (isInversePair_id.mem_hom_iff_intertwines.2 ⟨γ, a, (one_mul _).trans (e.trans (mul_one _).symm)⟩), fun h g m =>
    let ⟨γ, a, e⟩ := isInversePair_id.mem_hom_iff_intertwines.1 m; h _ γ a ((congrArg (·.1.1) (K.g.symm_apply_apply g)).trans ((one_mul _).symm.trans (e.trans (mul_one _))))⟩
open scoped Classical in
def toDomainPoint (y : Vec2 D.n ℝ) : D.X := if h : y ∈ D.X then ⟨y, h⟩ else ⟨_, base_point_mem_domain⟩
theorem toDomainPoint_of_mem {y : Vec2 D.n ℝ} (h : y ∈ D.X) : toDomainPoint y = ⟨y, h⟩ := dif_pos h
def optionIdx (J : truncated (D := D) (D' := D) 1 1) (n : c.N = complexDimension2 D.L D.y₀) : TorsionExponents T D where
  pr x := (K.pt.symm x).2.1
  mat := (Units.coeHom _).comp ((selfHomUnits D).subtype.comp K.g.symm.toMonoidHom)
  im := ⟨(Set.range_subset_iff.2 fun x => (K.pt.symm x).2.2).antisymm fun y h => ⟨K.pt (1, ⟨y, h⟩), congrArg (·.2.1)
    (K.pt.symm_apply_apply _)⟩, fun x x' => ⟨fun e => ⟨(K.pt.symm x').1 * (K.pt.symm x).1⁻¹, by
      rw [mul_smul, inv_smul_eq_iff.2 (eq_smul_pt_symm K x), show (K.pt.symm x).2 = (K.pt.symm x').2 from Subtype.ext e]
      exact eq_smul_pt_symm K x'⟩, fun ⟨s, e⟩ => by rw [e, model_coord_smul_invariant]⟩⟩
  inj := ⟨Units.val_injective.comp (Subtype.val_injective.comp K.g.symm.injective), fun α => ⟨fun ⟨g, e⟩ => e ▸ (autGroup_isInversePair (K.g.symm g)).height_properties_of_number_field_eq,
    fun ⟨_, _, a, β, b, e, e', _⟩ => ⟨K.g ⟨⟨α, β, e', e⟩, a, b⟩, congrArg (·.1.1) (K.g.symm_apply_apply _)⟩⟩⟩
  eqv g x := by
    obtain ⟨s, e, -⟩ := K.act (K.g.symm g) (K.pt.symm x).2
    rw [K.g.apply_symm_apply] at e
    rw [congrArg (g • ·) (eq_smul_pt_symm K x), T.stabilizer_proj_eq_of_cond_indep, model_coord_smul_invariant, ← model_coord_smul_invariant K s, ← e, K.pt.symm_apply_apply]
    rfl
  op A := (K.op A).trans (exists_congr fun _ => and_congr_right fun _ => forall_level_iff K (P := (· ∈ A)))
  can := ⟨K.can.1, K.can.2.trans n⟩
  sec y := K.pt (1, toDomainPoint y)
  sc y h := ⟨by rw [K.pt.symm_apply_apply, toDomainPoint_of_mem h], fun g => by
    obtain ⟨s, e, k⟩ := K.act (K.g.symm g) ⟨y, h⟩
    rw [K.g.apply_symm_apply] at e
    exact ⟨s, (congrArg (fun z => K.pt (1, z)) (toDomainPoint_of_mem ((K.g.symm g).2.1.2 y h))).trans (e.trans (by rw [toDomainPoint_of_mem h])),
      k.trans (congrArg (· ^ _) (det_jacobian_eq_factor c Y _ _))⟩⟩
  coordForm M i f p := by
    have q : ∀ {f} (m : f ∈ D.polynomialGrowthFunctions), (chartData2 c Y integralInput2).HasAutomorphyWeight (isInversePair_id.logT M) (T.k * i) (mk m) ↔ D.IsAutomorphicForm M (T.k * i) f := fun m =>
      invariant_iff_modular_weight c Y integralInput2 isInversePair_id J m fun y => by rw [rational_action_one, Pi.one_apply, inv_one, one_pow, mul_one]; rfl
    refine ⟨fun k => (K.coordForm _ ⟨M, p, le_rfl⟩ i _ ((q k.1).2 k)).imp fun l => .imp fun a => .imp fun b e => ⟨fun z => ⟨(e.1 z).1,
      (forall_level_iff K (P := fun g => T.ρ g (b z) = b z)).1 (e.1 z).2⟩, fun y h => by rw [toDomainPoint_of_mem h]; exact e.2 ⟨y, h⟩⟩, fun ⟨l, a, b, u, e⟩ => ?_⟩
    choose F hF using K.holomorphic
    replace e : ∀ y : D.X, f y = ∑ z, a z * T.ev (K.pt (1, y)) (b z) := fun y => (e _ y.2).trans (by rw [toDomainPoint_of_mem y.2])
    refine (q (mem_polynomialGrowth_of_eqOn (adjustedPlaceLogSum Finset.univ fun z => (relMatrix D).smul_mem (mem_span_image2 (F (b z))) (a z)) fun y h => (e ⟨y, h⟩).trans
      (Finset.sum_congr rfl fun z _ => congrArg (a z * ·) ((extend_apply_of_mem _ h).trans (hF _ _)).symm))).1 fun (g : selfHomUnits D) m => (weight_invariant_iff_transform c Y integralInput2 g).2 fun y =>
        (e (g • y)).trans (.trans ?_ (congrArg _ (e y).symm))
    obtain ⟨s, k, k'⟩ := K.act g y
    rw [Finset.mul_sum, pow_mul, ← k'.trans (congrArg (· ^ _) (det_jacobian_eq_factor c Y g y))]
    refine Finset.sum_congr rfl fun z _ => (congrArg (a z * T.ev · _) k).trans ?_
    have r := T.ev_smul_action (K.g g) (b z) (K.pt (1, y))
    rw [show T.ρ (K.g g) (b z) = b z from (forall_level_iff K (P := fun g => T.ρ g (b z) = b z)).2 (u z).2 g m] at r
    exact (congrArg (a z * ·) (((u z).1 s _).trans (congrArg (_ * ·) r))).trans (mul_left_comm _ _ _)
theorem exists_model_with_theta_coords (J₁ n) {α β j} (h : scaledDerivative D D' α β) (J : truncated α j) (C : D'.ThetaFamilyData) {M w e : ℕ} (p : 0 < M) (d : 3 ∣ M) (wt : HasLocalProductExpansion.LaurentPoly D' M (C.θ M) w)
    (k : T.k = w * (e + 1)) : ∃ m, Is (optionIdx K J₁ n) α C M m ∧ ∃ (ε : m.κ ≃ (Fin (e + 1) → Fin (C.r M))) (s : ℂ), ∀ y ∈ D.X, ∀ i,
      T.ev ((optionIdx K J₁ n).sec y) (m.z i) = ∏ l, C.θ M (translateWitt α y) (ε i l) * (s * (j y)⁻¹ ^ w) := by
  obtain ⟨s, θ, s0, hθ, b⟩ := model_bound_of_growth_and_coordinates c Y integralInput2 h J C p d wt
  obtain ⟨m, ε, m1, hEpsilonSpec, hModelBound, hMul, E, hStep⟩ := K.hFinMod _ _ _ _ _ e b k
  replace hEpsilonSpec := fun y i => (hEpsilonSpec y i).trans (Finset.prod_congr rfl fun l _ => hθ y (ε i l))
  obtain ⟨ζ, hOneLeZ2, hScaledIntegral⟩ := heightSubmodule.P.exists_scalar_mul_integral_poly ((E.finite_toSet.image Subtype.val).insert (C.ζ M)) (Set.forall_mem_insert.2
    ⟨(C.base M p d).2, Set.forall_mem_image.2 fun a _ => mem_algebraicClosure_iff.1 a.2⟩)
  refine ⟨m, ⟨fun g => ((congrArg (· ∈ m.Γ) (K.g.apply_symm_apply g)).to_iff.symm.trans (m1 _)).trans h.mem_hom_iff_intertwines, ⟨e, ε, fun x =>
    ⟨(K.pt.symm x).1 * (s * (j (K.pt.symm x).2.1)⁻¹ ^ w) ^ (e + 1), fun i => (congrArg (T.ev · _) (eq_smul_pt_symm K x)).trans
      ((m.hOneLeZ2 i _ _).trans ?_)⟩, hModelBound, hMul⟩, ζ, (hOneLeZ2.tower_top (A := ℚ)).isAlgebraic, fun σ y y' u a q r => ?_⟩, ε, s, fun y q i =>
        (congrArg (fun z => T.ev (K.pt (1, z)) _) (toDomainPoint_of_mem q)).trans (hEpsilonSpec ⟨y, q⟩ i)⟩
  · beta_reduce
    rw [hEpsilonSpec, pow_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_assoc, mul_comm (∏ l, _)]
    rfl
  have relativeMass : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  obtain ⟨Φ, f1, f2, hPhiSpec⟩ := hStep σ _ _ (fun b t => heightSubmodule.P.galois_fix_level_three_root (hScaledIntegral _ (.inr ⟨b, t, rfl⟩)) a) (positivePowerValues_transport c Y integralInput2 h J C p d q)
    (fun N => h.le (dvd_mul_right M N)) fun (y y' : D.X) ⟨v, t, t'⟩ => by
      rw [mul_one] at t'
      have := proportional_mul_const ((C.ex M σ p d (heightSubmodule.P.galois_fix_level_three_root (hScaledIntegral _ (.inl rfl)) a)).2 _ _ v t (LinearGroup.sameValueAt_trans t' r)).2.2 ((map_ne_zero σ).2 (relativeMass y)) (relativeMass y')
      simp only [← map_mul, ← hθ] at this
      exact this
  refine ⟨Φ, f1, f2, fun N A t l x x' v a b => ?_⟩
  have := hPhiSpec N A t (fun γ m => (h.mem_hom_iff_intertwines.1 (h.le (dvd_mul_left N M) m)).elim fun δ k => l _ δ k.1 ((congrArg (α * ·.1.1)
    (K.g.symm_apply_apply γ)).trans k.2)) _ _ (K.pt.symm x).1 (K.pt.symm x').1 ⟨v, a, b⟩
  rwa [Prod.mk.eta, Prod.mk.eta, K.pt.apply_symm_apply, K.pt.apply_symm_apply] at this

theorem mainTheorem_of_pointCount (Y : PointCountHypotheses) : modelInputsFromAnalyticInputs := fun input integralInput2 hInput => by
  have hExistsNormalizedIndex : ∀ {D D' : Datum2} {α β}, scaledDerivative D D' α β → ∃ j, truncated α j ∧ (D = D' → α ≍ (1 : SquareMatrix D.n ℚ) → j = 1) := fun h =>
    h.height_properties_of_number_field_eq.elim fun d k => let ⟨j, a, b, c, e, _, f, g⟩ := hInput _ _ d _ k; ⟨j, ⟨a, b, c, f, g⟩, e⟩
  have J₁ : ∀ D : Datum2, truncated (D := D) (D' := D) 1 1 := fun D => (hExistsNormalizedIndex isInversePair_id).elim fun j k => k.2 rfl .rfl ▸ k.1
  have key : ∀ {D D' : Datum2} {α β j}, scaledDerivative D D' α β → truncated α j → ∀ (C : D'.ThetaFamilyData) {M w}, 0 < M → 3 ∣ M → HasLocalProductExpansion.LaurentPoly D' M (C.θ M) w → ∀ e,
      ∃ (c : ThetaCoordinateChange D) (T : AuxiliaryBounds), c.N = complexDimension2 D.L D.y₀ ∧ T.k = w * (e + 1) ∧ Nonempty ((chartData2 c Y integralInput2).shareChannel T) := fun {D D' α β j} h J C M w p d wt e => by
    obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.height_bound_of_offdiag D) (Y.height_bound_of_offdiag D')
    obtain ⟨_, θ, -, -, m⟩ := model_bound_of_growth_and_coordinates c Y integralInput2 h J C p d wt
    obtain ⟨T, k⟩ := input (chartData2 c Y integralInput2) _ ⟨⟨_, w, _, e, θ, m.toExpansionTermIndex, rfl⟩, exists_level_comparison c Y integralInput2 h J C⟩
    have := (Y.map_arithmeticAction2 D D' α ⊤ _ h.first_joint_of_inputs EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.left_combined_of_linear_input).2.2.1
    rw [Submodule.map_top, LinearMap.range_eq_top.2 fun x => ⟨β *ᵥ x, (mulVec_mulVec _ _ _).trans (by rw [h.2.2.2, one_mulVec])⟩,
      show D.hFinMod ⊤ D.y₀ = complexDimension2 D.L D.y₀ by rw [Datum2.hFinMod, show project2 (⊤ : RationalSubspace D.n) = ⊤ from top_unique fun _ _ => L.mem_realSpan_top, top_inf_eq]; rfl] at this
    exact ⟨c, T, (Nat.succ.inj (J.wr c c').1).symm.trans ((Y.wz D' M _ _ _ p d (C.base M p d).1 c' _ (h.1.2 _ base_point_mem_domain)).1.trans this), k⟩
  refine ⟨fun D l D' C α M relativeMass h => ?_, fun D C M p d => ?_⟩
  · choose β v using fun i => (h i).1.elim fun _ ⟨_, a, β, b, e, e', _⟩ => (⟨β, a, b, e, e'⟩ : ∃ β, scaledDerivative D (D' i) (α i) β)
    choose j J _ using fun i => hExistsNormalizedIndex (v i)
    choose w wt using fun i => ((C i).base _ (h i).2.1 (h i).2.2).1.full
    choose e he using fun i => Nat.exists_eq_succ_of_ne_zero (Finset.prod_pos (s := Finset.univ.erase i) fun i _ => (wt i).1).ne'
    replace he : ∀ i, ∏ i, w i = w i * (e i + 1) := fun i => (Finset.mul_prod_erase _ w (Finset.mem_univ i)).symm.trans (congrArg _ (he i))
    obtain ⟨c, T, n, k, ⟨K⟩⟩ := key (v ⟨0, relativeMass⟩) (J _) (C _) (h _).2.1 (h _).2.2 (wt _) (e ⟨0, relativeMass⟩)
    exact ⟨T, optionIdx K (J₁ D) n, fun i => (exists_model_with_theta_coords K _ n (v i) (J i) (C i) (h i).2.1 (h i).2.2 (wt i) (k.trans ((he _).symm.trans (he i)))).imp
      fun _ => And.left⟩
  obtain ⟨w, wt⟩ := (C.base M p d).1.full
  obtain ⟨c, T, n, k, ⟨K⟩⟩ := key isInversePair_id (J₁ D) C p d wt 0
  obtain ⟨m, a, ε, s, b⟩ := exists_model_with_theta_coords K (J₁ D) n isInversePair_id (J₁ D) C p d wt k
  exact ⟨T, _, m, a, (k.trans (mul_one w)).symm ▸ wt, ε.trans (Equiv.funUnique (Fin 1) _), s, fun y q i => (b y q i).trans (by
    simp [rational_action_one, mul_comm])⟩

end PureShimura2.FrobeniusNorm.G
