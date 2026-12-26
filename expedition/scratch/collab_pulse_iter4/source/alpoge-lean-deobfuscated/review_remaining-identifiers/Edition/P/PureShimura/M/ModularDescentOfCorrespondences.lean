/- Reading edition
Proves slash invariance under congruence subgroups and their cosets, modularity from
generators, scaling of jet correspondences, and assembles a descent showing conjugate data
is proportional after fixing finitely many constants.
-/

import P.PureShimura.A.AnalyticAndGaloisHypotheses
import P.PureShimura.G.GaloisDatumUniqueness
import P.PureShimura.S.SlashActionOnGrowthFunctions

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura2.scaleFactor5.ModularDescentOfCorrespondences
open Matrix Complex Filter Topology PureShimura2.EntrywiseAnalyticAt.P PureShimura2.scaleFactor5.Ab
open EntrywiseAnalyticAt (domainActionMatrix)
open Siegel2 (NonzeroScalarProportional)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)
open MvPolynomial (eval)
variable {D : Datum2} {K : LocalAlgebraicChart D} (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hcLe2 : torsionLevelFromThreeBounds) (hBlockEnd : ConjugationDataLaws) (it : ChartAnalyticityLaws) (haStep : EntrywiseAnalyticAt.automorphicFormsClosure) {k M N : ℕ} {f g f' g' : ComplexFunction2 D}
  {y : Vec2 D.n ℝ} {β γ δ : IntGL D.n} {c : HasBoundedDuplicationModel D}

theorem roundedWeight_le_scaled (d : M ∣ N) : D.level2 N ≤ D.level2 M := by
  exact Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem nhdsWithin_self : PolynomialAction D D.X := by
  exact fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem slash_rat_cast_eq : certificateBoxes D (realMatrix (castMap2 γ)) k f = EntrywiseAnalyticAt.certificateBoxes D γ k f := by
  rw [K.intSlash_eq_realSlash_cast, show realMatrix (castMap2 γ) = L.hgZero2 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
theorem shifted_power_root_bound (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer) (D : Datum2) (h : 0 < N) : ∃ Δ : Set (IntGL D.n), Δ.Finite ∧ Δ ⊆ D.level2 3 ∧
    ∀ γ ∈ D.level2 3, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ D.level2 N := by
  exact K.exists_finite_coset_reps fun z => ((finiteIndex D).1 N h).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right (roundedWeight_le_scaled (one_dvd 3)) z)
theorem finite_divisors_multiple_three (h : 0 < N) : Finite {M // 3 ∣ M ∧ M ∣ N} := by
  exact ((Set.finite_Iic N).subset (t := {M | 3 ∣ M ∧ M ∣ N}) fun _ m => Nat.le_of_dvd h m.2).to_subtype

section
include cn
theorem slash_eq_of_congruence (m : D.IsAutomorphicForm M k f) (h : γ ∈ D.level2 M) (hy : y ∈ D.X) : EntrywiseAnalyticAt.certificateBoxes D γ k f y = f y := by
  exact (congrArg (· / _) (m.2 γ h y hy)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k (finite_coord_valuations_below_one cn (isAut_of_mem_congruence h) hy).1))
theorem slash_eq_of_coset (m : D.IsAutomorphicForm M k f) (h : δ ∈ D.level2 3) (e : γ * δ⁻¹ ∈ D.level2 M) (hy : y ∈ D.X) :
    EntrywiseAnalyticAt.certificateBoxes D δ k f y = EntrywiseAnalyticAt.certificateBoxes D γ k f y := by
  rw [← inv_mul_cancel_right γ δ, ← certificateBoxes_comp cn h hy]
  exact congrArg (· / _) (slash_eq_of_congruence cn m e (arithmeticAction_mem_of_terms (isAut_of_mem_congruence h) hy)).symm
include haStep in
theorem growthRate (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer) (h0 : 0 < M) (m : D.IsAutomorphicForm M k f) (h : β ∈ D.level2 3) : TaggedMatrixRank D k (EntrywiseAnalyticAt.certificateBoxes D β k f) ∧ TaggedMatrixRank D k f := by
  obtain ⟨Δ, a, b, e⟩ := shifted_power_root_bound finiteIndex D h0
  have : (fun γ (y : D.X) => EntrywiseAnalyticAt.certificateBoxes D γ k f y) '' D.level2 3 ⊆ (fun γ (y : D.X) => EntrywiseAnalyticAt.certificateBoxes D γ k f y) '' Δ := by
    rintro _ ⟨γ, p, rfl⟩
    exact (e γ p).imp fun δ q => ⟨q.1, funext fun y => slash_eq_of_coset cn m (b q.1) q.2 y.2⟩
  refine ⟨⟨((haStep D).2.2 β k f (isAut_of_mem_congruence h)).1 m.1, ((a.image _).subset this).subset ?_⟩, m.1, (a.image _).subset this⟩
  rintro _ ⟨γ, p, rfl⟩
  exact ⟨β * γ, mul_mem h p, funext fun y => (certificateBoxes_comp cn p y.2).symm⟩
theorem modular_of_generators (d : 3 ∣ M) {S : Set (IntGL D.n)} (s : D.level2 M ≤ Subgroup.closure (S ∩ D.level2 M)) (m : f ∈ D.polynomialGrowthFunctions)
    (h : ∀ γ ∈ S, γ ∈ D.level2 M → ∀ y ∈ D.X, EntrywiseAnalyticAt.certificateBoxes D γ k f y = f y) : D.IsAutomorphicForm M k f := by
  have : ∀ γ ∈ Subgroup.closure (S ∩ D.level2 M), γ ∈ D.level2 3 ∧ ∀ y ∈ D.X, EntrywiseAnalyticAt.certificateBoxes D γ k f y = f y := fun γ p => by
    induction p using Subgroup.closure_induction with
    | mem γ p => exact ⟨roundedWeight_le_scaled d p.2, h γ p.1 p.2⟩
    | one => exact ⟨one_mem _, fun y hy => by
        rw [EntrywiseAnalyticAt.certificateBoxes, arithmeticAction_one_apply, show domainActionMatrix D 1 = 1 from L.cast_integral_matrix_one, matrixPointMap_one cn hy, one_pow, div_one]⟩
    | mul γ δ _ _ a b => exact ⟨mul_mem a.1 b.1, fun y hy => (certificateBoxes_comp cn b.1 hy).symm.trans
        ((congrArg (· / _) (a.2 _ (arithmeticAction_mem_of_terms (isAut_of_mem_congruence b.1) hy))).trans (b.2 y hy))⟩
    | inv γ _ a => exact ⟨inv_mem a.1, fun y hy => (congrArg (· / _) (a.2 _ (arithmeticAction_mem_of_terms (isAut_of_mem_congruence (inv_mem a.1)) hy)).symm).trans
        (certificateBoxes_inv_cancel cn a.1 hy)⟩
  exact ⟨m, fun γ p y hy => ((div_eq_iff (pow_ne_zero k (finite_coord_valuations_below_one cn (isAut_of_mem_congruence p) hy).1)).1 ((this γ (s p)).2 y hy)).trans
    (mul_comm _ _)⟩
end

include hBlockEnd
theorem jetCorrespondence_congr (h : K.J c k f f') (a : ∀ x ∈ D.X, f x = g x) (b : ∀ x ∈ D.X, f' x = g' x) : K.J c k g g' := by
  exact (j_left_iff_eventuallyEq K hBlockEnd ((((hBlockEnd D K c).2.2.2.1 _ _ _ h).2.2.2.1 g').2 (eventually_mem_nhdsWithin.mono b))).2
    (eventually_mem_nhdsWithin.mono a)
theorem jetCorrespondence_smul (h : K.J c k f f') (a : ℂ) : K.J c k (a • f) (c.σ a • f') := by
  have := (((hBlockEnd D K c).2.2.2.1 _ _ _ h).2.2.2.2 _ _ _ (a - 1) h).2 rfl
  rwa [map_sub, map_one, sub_smul, sub_smul, one_smul, one_smul, sub_add_cancel, sub_add_cancel] at this
theorem proportional_theta_at_correspondence {κ : Type} {θ θ' : Vec2 D.n ℝ → κ → ℂ} (h : K.IsComponentwiseRelated c k θ θ') : NonzeroScalarProportional (θ' c.y') (c.σ ∘ θ c.y) := by
  exact ⟨_, pow_ne_zero k c.ok.2.2.2.1, funext fun i => ((hBlockEnd D K c).2.2.2.1 _ _ _ (h i)).2.2.1⟩
include it in
theorem defectIdeal {r j : ℕ} {θ θ' : Vec2 D.n ℝ → Fin r → ℂ} (B : ExpansionTermIndex M k θ) (h : K.IsComponentwiseRelated c k θ θ') {P : MvPolynomial (Fin r) ℂ}
    (p : P.IsHomogeneous j) (z : ∀ x ∈ D.X, eval (θ' x) (P.map (c.σ : ℂ →+* ℂ)) = 0) : ∀ x ∈ D.X, eval (θ x) P = 0 := by
  obtain ⟨⟨_, B, -⟩, -⟩ := B
  obtain ⟨_, -, u⟩ := B.full
  have a := (hBlockEnd D K c).2.2.2.2.1 _ _ _ _ _ P h p
  exact (it D _).2.2 0 _ nhdsWithin_self isPreconnected_connectedComponentIn (fun x m => ⟨(it D _).1.1 ((u j _).2
    ⟨P, p, fun _ _ => rfl⟩).1.1 x m, 0, analyticAt_const, .of_forall fun _ => rfl⟩) _ c.ok.1 ((j_left_iff_eventuallyEq K hBlockEnd a).1
      (jetCorrespondence_congr hBlockEnd (jetCorrespondence_smul hBlockEnd a 0) (fun _ _ => zero_mul _) fun x m => by simp [z x m]))
include cn it in
theorem exists_finite_special_points_proportional {r : ℕ} {η : Vec2 D.n ℝ → Fin r → ℂ} (d : 3 ∣ M) (B : ExpansionTermIndex M k η) (R : ProjectiveRigidity η) {S : Set (IntGL D.n)}
    (s : D.level2 M ≤ Subgroup.closure (S ∩ D.level2 M)) : ∃ Q : Set (Vec2 D.n ℝ), Q.Finite ∧ (∀ q ∈ Q, D.IsSpecialPoint q) ∧
    ∀ (σ : ℂ ≃+* ℂ) (η' : Vec2 D.n ℝ → Fin r → ℂ), (∀ i, (η' · i) ∈ D.polynomialGrowthFunctions) → (∀ x ∈ D.X,
      (∃ c : HasBoundedDuplicationModel D, c.σ = σ ∧ c.y' = x ∧ (x ∈ Q → c.y = x) ∧ K.IsComponentwiseRelated c k η η') ∧ ∃ c : HasBoundedDuplicationModel D, c.y' = x ∧ K.IsComponentwiseRelated c k η η' ∧
        ∀ γ ∈ S, ∀ i, K.J c k (EntrywiseAnalyticAt.certificateBoxes D γ k (η · i)) (EntrywiseAnalyticAt.certificateBoxes D γ k (η' · i))) → ∃ t : ℂ, t ≠ 0 ∧ ∀ x ∈ D.X, η' x = t • η x := by
  obtain ⟨Q, hQFinite, hQEventually2, R⟩ := R
  refine ⟨Q, hQFinite, hQEventually2, fun σ η' m h => ?_⟩
  choose A hA using fun i => show ∃ a : Fin r → ℂ, ∀ x ∈ D.X, η' x i = a ⬝ᵥ η x by
    obtain ⟨P, p, e⟩ := B.2.2.2.2 1 (η' · i) ((mul_one k).symm ▸ modular_of_generators cn d s (m i) fun γ a b x hx => by
      obtain ⟨c, rfl, u, v⟩ := (h x hx).2
      exact (((((hBlockEnd D K c).2.2.2.1 _ _ _ (u i)).2.2.2.1 _).1 (jetCorrespondence_congr hBlockEnd (v γ a i) (fun _ => slash_eq_of_congruence cn (B.2.2.1 i) b)
        fun _ _ => rfl)).eq_of_nhdsWithin hx).symm)
    rw [← MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.homogeneousSubmodule_one_eq_span_X,
      Submodule.mem_span_range_iff_exists_fun] at p
    obtain ⟨a, rfl⟩ := p
    exact ⟨a, fun x hx => (e x hx).trans (by simp [dotProduct])⟩
  have e : ∀ x ∈ D.X, of A *ᵥ η x = η' x := fun x hx => funext fun i => (hA i x hx).symm
  obtain ⟨t, t0, ht⟩ := R σ (of A) (fun x hx => by
    obtain ⟨c, rfl, rfl, u, v⟩ := (h x hx).1
    exact ⟨c.y, c.ok.1, (e _ hx).symm ▸ proportional_theta_at_correspondence hBlockEnd v, u⟩) fun j P p => ⟨fun z x hx => by
      obtain ⟨c, rfl, rfl, -, v⟩ := (h x hx).1
      have := ((hBlockEnd D K c).2.2.2.1 _ _ _ ((hBlockEnd D K c).2.2.2.2.1 _ _ _ _ _ P v p)).2.2.1
      simp only [z _ c.ok.1, map_zero] at this
      rw [e _ hx]
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ c.ok.2.2.2.1), fun z => by
      obtain ⟨c, rfl, -, -, v⟩ := (h _ base_point_mem_domain).1
      exact defectIdeal hBlockEnd it B v p fun x hx => e x hx ▸ z x hx⟩
  exact ⟨t, t0, fun x hx => by rw [← e x hx, ht, smul_mulVec, one_mulVec]⟩

include cn it haStep in
theorem descent_from_finite_generation (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer) (fg : FinitelyGeneratedOfDegree2) (el : SpecialPointStructure2) (ex : GlobalGaloisDeformation) : EventualGaloisConjugates := by
  intro D K Y N h0
  have h3 : 0 < 3 * N := by positivity
  obtain ⟨Δ, d1, d2, d3⟩ := shifted_power_root_bound finiteIndex D h3
  obtain ⟨S, s1, s2⟩ := (Subgroup.fg_iff _).1 (fg D _ h3)
  have hSubsetClosure : S ⊆ D.level2 (3 * N) := s1 ▸ Subgroup.subset_closure
  have := finite_divisors_multiple_three h3
  let ι := {M // 3 ∣ M ∧ M ∣ 3 * N}
  have := Fintype.ofFinite ι
  have b := fun M : ι => Y.bs M (Nat.pos_of_dvd_of_pos M.2.2 h3) M.2.1
  choose j hj using fun M => (b M).1
  choose Q hQFinite hQEventually2 hQExtend using fun M : ι => exists_finite_special_points_proportional (K := K) cn hBlockEnd it M.2.1 (b M).2.1 (b M).2.2 (S := S ∪ Δ) fun γ p => by
    obtain ⟨δ, u, v⟩ := d3 γ (roundedWeight_le_scaled M.2.1 p)
    rw [← inv_mul_cancel_right γ δ]
    exact mul_mem (Subgroup.closure_mono (Set.subset_inter Set.subset_union_left fun a q => roundedWeight_le_scaled M.2.2 (hSubsetClosure q)) (s1.ge v))
      (Subgroup.subset_closure ⟨.inr u, inv_mem_iff.1 ((mul_mem_cancel_left p).1 (roundedWeight_le_scaled M.2.2 v))⟩)
  let o : ι := ⟨3, dvd_rfl, dvd_mul_right _ _⟩
  refine (ex D K _ _ _ (b o).2.1 (Σ M : ι, Fin (Y.r M)) (fun a => j a.1) (fun a x => Y.η a.1 x a.2) (castMap2 '' (S ∪ Δ)) _
    (fun a => hj a.1 ▸ (growthRate cn haStep finiteIndex (Nat.pos_of_dvd_of_pos a.1.2.2 h3) ((b a.1).2.1.2.2.1 a.2) (one_mem _)).2)
    ((s2.union d1).image _) (Set.forall_mem_image.2 fun γ p => (el D).2.2.1 γ (p.elim (fun p => roundedWeight_le_scaled o.2.2 (hSubsetClosure p)) (d2 ·)))
    (Set.finite_iUnion hQFinite) fun q p => (Set.mem_iUnion.1 p).elim fun M => hQEventually2 M q).mono fun σ ⟨θ', f', _, m, h⟩ x hx => ?_
  have e : ∀ (d : HasBoundedDuplicationModel D) γ, Eqv K (Y.w 3) (Y.η 3) d θ' (fun a : Σ M : ι, Fin (Y.r M) => j a.1) (fun a x => Y.η a.1 x a.2) f'
      (castMap2 γ) → ∀ (M : ι) i, K.J d (Y.w M) (EntrywiseAnalyticAt.certificateBoxes D γ (Y.w M) (Y.η M · i)) (EntrywiseAnalyticAt.certificateBoxes D γ (Y.w M) (f' ⟨M, i⟩)) :=
    fun d γ a M i => by rw [← slash_rat_cast_eq, ← slash_rat_cast_eq, hj M]; exact a.2 ⟨M, i⟩
  choose t t0 ht using fun M : ι => hQExtend M σ (fun x i => f' ⟨M, i⟩ x) (fun i => m _) fun x hx => by
    obtain ⟨⟨c, u, v, w⟩, d, u', v', w'⟩ := h x hx
    exact ⟨⟨c, u.1, u.2.1, fun q => v (Set.mem_iUnion.2 ⟨M, q⟩), fun i => hj M ▸ w ⟨M, i⟩⟩, d, u'.2.1,
      fun i => hj M ▸ v' ⟨M, i⟩, fun γ p => e d γ (w' _ ⟨γ, p, rfl⟩) M⟩
  obtain ⟨d, u, -, w⟩ := (h x hx).2
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (t o) (b o).2.1.2.1
  have hTauNeZero : τ ≠ 0 := fun z => t0 o (by rw [← hτ, z, zero_pow (b o).2.1.2.1.ne'])
  obtain ⟨c, c1, -, c2, -, -, hCConclusion⟩ := (hBlockEnd D K d).2.2.2.2.2.1 τ hTauNeZero
  have a : ∀ M : ι, ∀ γ ∈ D.level2 3, ∀ i, K.J c (Y.w M) (EntrywiseAnalyticAt.certificateBoxes D γ (Y.w M) (Y.η M · i))
      ((t M / τ ^ Y.w M) • EntrywiseAnalyticAt.certificateBoxes D γ (Y.w M) (Y.η M · i)) := fun M γ p i => by
    obtain ⟨δ, q, q'⟩ := d3 γ p
    have r := fun x => slash_eq_of_coset cn ((b M).2.1.2.2.1 i) (d2 q) (roundedWeight_le_scaled M.2.2 q') (y := x)
    rw [hCConclusion, smul_smul, mul_div_cancel₀ _ (pow_ne_zero _ hTauNeZero)]
    refine jetCorrespondence_congr hBlockEnd (e d δ (w _ ⟨δ, .inr q, rfl⟩) M i) r fun x m => ?_
    rw [Pi.smul_apply, ← r x m]
    exact (congrArg (· / _) (congrFun (ht M _ (arithmeticAction_mem_of_terms (isAut_of_mem_congruence (d2 q)) m)) i)).trans (mul_div_assoc _ _ _)
  refine ⟨c, c1.trans u.1, c2.trans u.2.1, fun i => ?_, fun M p q => ⟨_, div_ne_zero (t0 ⟨M, p, q.mul_left 3⟩)
    (pow_ne_zero _ hTauNeZero), a ⟨M, p, q.mul_left 3⟩⟩⟩
  have r := fun x => slash_eq_of_congruence cn ((b o).2.1.2.2.1 i) (one_mem _) (y := x)
  exact jetCorrespondence_congr hBlockEnd (a o 1 (one_mem _) i) r fun x m => by rw [hτ, div_self (t0 o), one_smul]; exact r x m

include hcLe2 in
theorem sigma_equivariant (c : HasBoundedDuplicationModel D) (h : β ∈ D.level2 3) (hy : y ∈ D.X) : ∃ m : HasBoundedDuplicationModel D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = act2 β y ∧
    ∀ k f, isChartAnalyticAt D f (act2 β y) → K.J m k (EntrywiseAnalyticAt.certificateBoxes D β k f) f := by
  have a := integral_automorph_props (isAut_of_mem_congruence h)
  obtain ⟨t, t1, t2, hTCondition, hTRelation, hTConclusion⟩ := (hBlockEnd D K c).2.2.2.2.2.2.2.2.2 _ a.1 _ hy _ (a.2.2 _ hy)
  refine ⟨t, t1, t2, hTCondition, fun k f o => (((hBlockEnd D K t).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨hTCondition ▸ o,
    eventually_mem_nhdsWithin.mono fun x hx => ?_⟩⟩
  rw [hTConclusion, one_pow, one_smul, hTRelation, weightedPullback, lifted_action_eq K hcLe2 h hx]
  rfl
include cn hcLe2 it haStep in
theorem hasPlaceSum_of_forall {Y : depth4 D} {σ : ℂ ≃+* ℂ} (h0 : 0 < N) (h : ∀ x ∈ D.X, ∃ c : HasBoundedDuplicationModel D, c.σ = σ ∧ c.y' = x ∧ TaggedIndex K Y N c) :
    ParameterFiberPair σ (TaggedIndex K Y N) := by
  refine fun y hy => ⟨?_, h y hy⟩
  have B := (Y.bs 3 three_pos dvd_rfl).2.1
  obtain ⟨𝒯, b, -⟩ := B.1
  obtain ⟨x, hx, s, s0, e⟩ := b.model.image (σ ∘ Y.η 3 y) (fun z => b.model.ne y hy (funext fun i =>
    (map_eq_zero σ).1 (congrFun z i))) ((b.model.ratIndicator y hy).imp fun T p => ⟨p.1, fun z => p.2 ((map_eq_zero σ).1
      ((map_prod σ _ _).trans z))⟩) fun j P p z => by
    obtain ⟨c, rfl, -, u, -⟩ := h y hy
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (c.σ : ℂ →+* ℂ) c.σ.surjective P
    have := congrArg (c.σ : ℂ →+* ℂ) (defectIdeal hBlockEnd it B u (p.of_map c.σ.injective) z y hy)
    rwa [MvPolynomial.map_eval, map_zero] at this
  obtain ⟨c, rfl, rfl, u, v⟩ := h x hx
  obtain ⟨s', s1, e'⟩ := proportional_theta_at_correspondence hBlockEnd u
  obtain ⟨β, p, rfl⟩ := (b.sep _ c.ok.1 _ hy).1 ⟨c.σ.symm (s / s'), (map_ne_zero _).2 (div_ne_zero s0 s1), funext fun i =>
    c.σ.injective ((congrFun e i).trans (by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, c.σ.apply_symm_apply,
        show c.σ _ = s' * _ from congrFun e' i, ← mul_assoc, div_mul_cancel₀ _ s1]))⟩
  obtain ⟨m, m1, hMEquality, hMRelation, hMPeriod⟩ := sigma_equivariant (K := K) hcLe2 hBlockEnd c p c.ok.1
  obtain ⟨n, n1, hNEquality, -, hNPeriod⟩ := sigma_equivariant (K := K) hcLe2 hBlockEnd c p hx
  obtain ⟨l, l1, hLCondition, hLEquality, -, -, hLConclusion⟩ := (hBlockEnd D K m).2.2.2.2.2.2.1
  obtain ⟨d, d1, d2, d3, -, -, -, hDConclusion⟩ := (hBlockEnd D K l).2.2.2.2.2.2.2.1 c (hLEquality.trans hMEquality).symm
  obtain ⟨a, a1, a2, -, -, -, -, hAConclusion⟩ := (hBlockEnd D K d).2.2.2.2.2.2.2.1 n (hNEquality.trans d3.symm)
  have w : ∀ k (t : ℂ), ∀ f ∈ D.polynomialGrowthFunctions, K.J c k (EntrywiseAnalyticAt.certificateBoxes D β k f) (t • EntrywiseAnalyticAt.certificateBoxes D β k f) → K.J a k f (t • f) := fun k t f o j => by
    have := jetCorrespondence_smul hBlockEnd (hNPeriod k f ((it D f).1.1 o.1 _ (arithmeticAction_mem_of_terms (isAut_of_mem_congruence p) hx))) t
    rw [n1] at this
    exact hAConclusion _ _ _ _ (hDConclusion _ _ _ _ ((hLConclusion _ _ _).1 (hMPeriod k f ((it D f).1.1 o.1 _ hy))) j) this
  refine ⟨a, by rw [a1, d1, l1, m1, n1]; rfl, a2.trans (d2.trans (hLCondition.trans hMRelation)), fun i => ?_, fun M q q' => (v M q q').imp
    fun t z => ⟨z.1, fun γ o i => w _ _ _ (((haStep D).2.2 γ _ _ (isAut_of_mem_congruence o)).1 ((Y.bs M (Nat.pos_of_dvd_of_pos q' h0) q).2.1.2.2.1
      i).1) (jetCorrespondence_congr hBlockEnd (z.2 _ (mul_mem o p) i) (fun x m => (certificateBoxes_comp cn p m).symm) fun x m => congrArg (t * ·) (certificateBoxes_comp cn p m).symm)⟩⟩
  have r := fun x m => (slash_eq_of_congruence cn (B.2.2.1 i) p (y := x) m).symm
  simpa only [one_smul] using w _ 1 _ (B.2.2.1 i).1 (jetCorrespondence_congr hBlockEnd (u i) r fun x m => (r x m).trans (one_mul _).symm)
include cn it haStep in
theorem exists_finset_fixing_tagged (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer) (hyPolar : AdaptedProfileScheme) (pf : ValuationLowerBound2) (logDetDefect : BoundedGenericLift2) (sp : ModelTransitionBounds) (ignoreExtra : ContinuationAlongContractible) (shiftedVertexProduct : TraceBallsContractibleAndCovering) (Y : depth4 D) (h0 : 0 < N) :
    ∃ b : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, σ z = z) → ∀ x ∈ D.X, ∃ c : HasBoundedDuplicationModel D, c.σ = σ ∧ c.y' = x ∧ TaggedIndex K Y N c := by
  classical
  have B := (Y.bs 3 three_pos dvd_rfl).2.1
  obtain ⟨Δ, d1, d2, d3⟩ := shifted_power_root_bound finiteIndex D h0
  obtain ⟨⟨𝒢, g1, g2, hGroupCondition⟩, -⟩ := hyPolar D K _ _ _ B
  have := finite_divisors_multiple_three h0
  have := d1.to_subtype
  have := g1.fintype
  let ι := Σ M : {M // 3 ∣ M ∧ M ∣ N}, Fin (Y.r M) × Δ
  have := Fintype.ofFinite ι
  have b := fun M : {M // 3 ∣ M ∧ M ∣ N} => Y.bs M (Nat.pos_of_dvd_of_pos M.2.2 h0) M.2.1
  choose j hj using fun M => (b M).1
  have r : ∀ a : ι, TaggedMatrixRank D (Y.w 3 * j a.1) (EntrywiseAnalyticAt.certificateBoxes D a.2.2 (Y.w a.1) (Y.η a.1 · a.2.1)) := fun a =>
    hj a.1 ▸ (growthRate cn haStep finiteIndex (Nat.pos_of_dvd_of_pos a.1.2.2 h0) ((b a.1).2.1.2.2.1 _) (d2 a.2.2.2)).1
  have P := pf D K _ _ _ B _ base_point_mem_domain
  choose b1 h1 using fun i => (logDetDefect D K _ _ _ base_point_mem_domain ((P 1).1 (Y.η 3 · i) (by
    rw [mul_one]; exact (growthRate cn haStep finiteIndex three_pos (B.2.2.1 i) (one_mem _)).2))).2.1
  choose b2 h2 using fun a : 𝒢 × Fin D.n × Fin D.n => (logDetDefect D K _ _ _ base_point_mem_domain ((P _).2 _ (g2 _ a.1.2) a.2.1 a.2.2)).2.1
  choose first_index_card_le_two_pow_T h3 using fun a => (logDetDefect D K _ _ _ base_point_mem_domain ((P _).1 _ (r a))).2.1
  refine ⟨Finset.univ.biUnion b1 ∪ Finset.univ.biUnion b2 ∪ Finset.univ.biUnion first_index_card_le_two_pow_T ∪
    Finset.univ.image fun a : Fin D.n × Fin D.n => D.bracket2 D.y₀ a.1 a.2, fun σ h x hx => ?_⟩
  simp only [Finset.forall_mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.forall_mem_image,
    forall_exists_index, forall_true_left] at h
  obtain ⟨⟨⟨hInitialCondition, hKAddTwo⟩, hLower⟩, hFirstTerm⟩ := h
  let c : HasBoundedDuplicationModel D := ⟨σ, _, _, 1, 1, base_point_mem_domain, base_point_mem_domain, ⟨by simp, by simp⟩, one_ne_zero, by
    rw [show (D.bracket2 D.y₀).map σ = D.bracket2 D.y₀ from Matrix.ext fun i j => @hFirstTerm (i, j), mul_one, one_mul, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.antiholoProj_idempotent D.mem]⟩
  have u : K.IsComponentwiseRelated c (Y.w 3) (Y.η 3) (Y.η 3) := fun i => by
    simpa only [mul_one] using h1 i c rfl rfl rfl rfl fun z => hInitialCondition z i
  obtain ⟨f', v, w⟩ := ignoreExtra D K _ _ _ B c _ _ ι _ _ nhdsWithin_self (shiftedVertexProduct D _ base_point_mem_domain).2.1 (fun x hx => by
    obtain ⟨G, p, q⟩ := hGroupCondition x hx
    obtain ⟨𝒯, t, -⟩ := B.1
    obtain ⟨s1, s2⟩ := sp D K _ _ _ B c _ _ _ G.2 _ (g2 G p) u (fun i l => h2 (⟨G, p⟩, i, l) c rfl rfl rfl rfl fun z => hKAddTwo z _)
      nhdsWithin_self isPreconnected_connectedComponentIn base_point_mem_domain (fun y hy => ⟨fun i => (it D _).1.1 (t.holomorphic i).1 y hy,
        fun i l => (it D _).1.1 ((g2 G p).1 i l).1 y hy⟩) x hx
    obtain ⟨y, hy, e⟩ := s1 𝒯 t (t.model.ratIndicator x hx) (t.model.ne x hx)
    exact (s2 y hy q e).imp fun d z => ⟨z.1, z.2.2.1, z.2.2.2.1⟩) base_point_mem_domain u r
  obtain ⟨d, a, a'⟩ := w x hx
  refine ⟨d, a.1, a.2.1, a.2.2, fun M p q => ⟨1, one_ne_zero, fun γ o i => ?_⟩⟩
  obtain ⟨δ, s, s'⟩ := d3 γ o
  have z := fun x => slash_eq_of_coset cn ((b ⟨M, p, q⟩).2.1.2.2.1 i) (d2 s) (roundedWeight_le_scaled q s') (y := x)
  have e := (it D _).2.2 _ _ nhdsWithin_self isPreconnected_connectedComponentIn (fun y hy => ⟨(w y hy).elim fun d z => z.1.2.1 ▸
    ((hBlockEnd D K d).2.2.2.1 _ _ _ (z.2 _)).2.1, (it D _).1.1 (r _).1.1 y hy⟩) _ base_point_mem_domain ((((hBlockEnd D K c).2.2.2.1 _ _ _
      (v ⟨⟨M, p, q⟩, i, δ, s⟩)).2.2.2.1 _).1 (h3 _ c rfl rfl rfl rfl fun z => hLower z _))
  have := jetCorrespondence_congr hBlockEnd (a' ⟨⟨M, p, q⟩, i, δ, s⟩) z fun x m => (e m).trans (z x m)
  rw [one_smul]
  exact hj ⟨M, p, q⟩ ▸ this
include cn hcLe2 it haStep in
theorem final_assembly_theorem (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer) (hyPolar : AdaptedProfileScheme) (pf : ValuationLowerBound2) (logDetDefect : BoundedGenericLift2) (sp : ModelTransitionBounds) (ignoreExtra : ContinuationAlongContractible) (shiftedVertexProduct : TraceBallsContractibleAndCovering) (inducedMap : compatibleLevelsExist) (hProd5 : EventualGaloisConjugates) : AlgebraicFieldOfDefinition := by
  intro D K Y N h0
  obtain ⟨b, hb⟩ := exists_finset_fixing_tagged (K := K) cn hBlockEnd it haStep finiteIndex hyPolar pf logDetDefect sp ignoreExtra shiftedVertexProduct Y h0
  have T := fun σ => hasPlaceSum_of_forall (K := K) (Y := Y) (σ := σ) cn hcLe2 hBlockEnd it haStep h0
  exact inducedMap
    { carrier := {σ | ParameterFiberPair σ (TaggedIndex K Y N)}
      one_mem' := T _ (hb _ fun _ _ => rfl)
      mul_mem' := fun p q => T _ fun x hx => by
        obtain ⟨d, rfl, rfl, u, v⟩ := (p x hx).2
        obtain ⟨c, rfl, e, u', v'⟩ := (q _ d.ok.1).2
        obtain ⟨a, a1, -, a2, -, -, -, a3⟩ := (hBlockEnd D K c).2.2.2.2.2.2.2.1 d e.symm
        refine ⟨a, a1, a2, fun i => a3 _ _ _ _ (u' i) (u i), fun M m m' => ?_⟩
        obtain ⟨t, t0, w⟩ := v M m m'
        obtain ⟨s, s0, w'⟩ := v' M m m'
        exact ⟨_, mul_ne_zero ((map_ne_zero d.σ).2 s0) t0, fun γ o i => by
          rw [← smul_smul]; exact a3 _ _ _ _ (w' γ o i) (jetCorrespondence_smul hBlockEnd (w γ o i) s)⟩
      inv_mem' := fun p => T _ fun x hx => by
        obtain ⟨c, rfl, rfl, u, v⟩ := (p x hx).1
        obtain ⟨a, a1, -, a2, -, -, a3⟩ := (hBlockEnd D K c).2.2.2.2.2.2.1
        refine ⟨a, a1, a2, fun i => (a3 _ _ _).1 (u i), fun M m m' => (v M m m').elim fun t w =>
          ⟨_, (map_ne_zero a.σ).2 (inv_ne_zero w.1), fun γ o i => ?_⟩⟩
        simpa only [inv_smul_smul₀ w.1] using jetCorrespondence_smul hBlockEnd ((a3 _ _ _).1 (w.2 γ o i)) t⁻¹ }
    b (fun σ h => T σ (hb σ h)) ((hProd5 D K Y N h0).mono T)

omit hBlockEnd
theorem all : True ∧ True := (fun _ _ => ⟨trivial, trivial⟩) @descent_from_finite_generation @final_assembly_theorem
end PureShimura2.scaleFactor5.ModularDescentOfCorrespondences
