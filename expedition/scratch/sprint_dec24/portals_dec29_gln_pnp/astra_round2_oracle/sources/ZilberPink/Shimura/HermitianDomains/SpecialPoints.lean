import ZilberPink.Shimura.HermitianDomains.SubdomainDimension
import ZilberPink.Shimura.HermitianDomains.DerivationExponential

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Module
open Filter Topology
open NormedSpace (exp)
variable {D : LieLatticeDatum} {U : RationalSubspace₃ D.n} {x y : CoordVector D.n ℝ}

theorem normalises_centraliser (h : D.Nor U y) : D.Nor (D.cen U) y :=
  ⟨h.1, fun z a w b => mem_cen.2 fun x c => by rw [jac, mem_cen.1 a x c, mem_cen.1 b x c, ad_0, zero_mulVec,
    mulVec_zero, add_zero], fun z a => mem_realSpan_centraliser.2 fun x c => by
      rw [jac, mem_realSpan_centraliser.1 (ratCast_mem_realSpan_of_mem a) x c, mulVec_zero, add_zero, ad_alt x, ad_neg, neg_mulVec,
        mem_realSpan_centraliser.1 (ratCast_mem_realSpan_of_mem a) _ (bracket_mem_of_mem_realSpan h.2.2 x c), neg_zero]⟩
theorem bracket_eq_zero_of_derived_eq_bot (h : D.der U = ⊥) : ∀ x ∈ rs U, ∀ z ∈ rs U, ad D.L ℝ x *ᵥ z = 0 :=
  fun x a z b => mem_realSpan_centraliser.1 (realSpan_le_realSpan_iff.2 (fun w c => mem_cen.2 fun v e =>
    h.le (Submodule.subset_span ⟨v, e, w, c, rfl⟩)) b) x a
theorem complexMultiplication_iff_mumfordTate_inf_eq_bot (h : y ∈ D.X) : D.IsComplexMultiplicationPoint₂ y ↔ rs (D.mt y) ⊓ D.pp y = ⊥ := by
  have M := admissible_mumfordTate h
  refine ⟨fun c => eq_bot_iff.2 fun w a => neg_eq_zero.1 (by
    rw [← ad_ad_eq_neg_of_mem_cartanComplement h a.2, bracket_eq_zero_of_derived_eq_bot c.2 y M.2.2 w a.1, mulVec_zero]), fun c => ⟨h, Submodule.span_eq_bot.2 ?_⟩⟩
  rintro _ ⟨x, a, z, b, rfl⟩
  refine mem_cen.1 (sInf_le (s := {U | D.Sub U ∧ y ∈ rs U}) ⟨(normalises_centraliser (normalises_of_isAdmissible M)).2.1, mem_realSpan_centraliser.2 fun w e => ?_⟩ b) x a
  rw [ad_alt, neg_eq_zero]
  exact c.le ⟨bracket_mem_of_mem_realSpan (normalises_of_isAdmissible M).2.2 w e, w, rfl⟩

section
open scoped Matrix.Norms.Operator
theorem exp_mulVec_mem_of_mulVec_mem {n : ℕ} {V : Submodule ℝ (CoordVector n ℝ)} {A : SquareMatrix₁₁ n ℝ} (h : ∀ v ∈ V, A *ᵥ v ∈ V) : ∀ v ∈ V, exp A *ᵥ v ∈ V := by
  let S : Subalgebra ℝ (SquareMatrix₁₁ n ℝ) := ⟨⟨⟨⟨{A | ∀ v ∈ V, A *ᵥ v ∈ V}, fun a b v c => by
    rw [← mulVec_mulVec]; exact a _ (b v c)⟩, fun v c => (one_mulVec v).symm ▸ c⟩, fun a b v c =>
    (add_mulVec _ _ v).symm ▸ add_mem (a v c) (b v c), fun v _ => (zero_mulVec v).symm ▸ zero_mem V⟩, fun r v c => by
      rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem r c⟩
  exact NormedSpace.exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional h
theorem exists_hasStrictFDerivAt_exp_mulVec {n : ℕ} (a : CoordVector n ℝ →ₗ[ℝ] SquareMatrix₁₁ n ℝ) (P : SquareMatrix₁₁ n ℝ) (y : CoordVector n ℝ) : ∃ f : CoordVector n ℝ →L[ℝ] CoordVector n ℝ,
    (∀ v, f v = P *ᵥ v + a v *ᵥ y) ∧ HasStrictFDerivAt (fun v => exp (a v) *ᵥ (y + P *ᵥ v)) f 0 := by
  let B : SquareMatrix₁₁ n ℝ →L[ℝ] CoordVector n ℝ →L[ℝ] CoordVector n ℝ := (toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have h1 : HasStrictFDerivAt exp (1 : SquareMatrix₁₁ n ℝ →L[ℝ] SquareMatrix₁₁ n ℝ) (a.toContinuousLinearMap 0) :=
    (map_zero a.toContinuousLinearMap).symm ▸ hasStrictFDerivAt_exp_zero
  exact ⟨_, fun v => by simp [B, add_comm]; rfl, ((B.hasStrictFDerivAt.comp 0 (h1.comp 0
    a.toContinuousLinearMap.hasStrictFDerivAt)).clm_apply ((B P).hasStrictFDerivAt.const_add y) :)⟩
end

theorem eventually_exists_commuting_point {V : Submodule ℝ (CoordVector D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (m : y ∈ V) {O} (o : O ∈ 𝓝 y) :
    ∀ᶠ t : V in 𝓝 ⟨y, m⟩, ∃ x ∈ O, x ∈ D.X ∧ x ∈ V ∧ ad D.L ℝ t *ᵥ x = 0 := by
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  replace hπ : ∀ v (a : v ∈ V), π v = ⟨v, a⟩ := fun v a => LinearMap.congr_fun hπ ⟨v, a⟩
  obtain ⟨f, f1, f2⟩ := exists_hasStrictFDerivAt_exp_mulVec (adL D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) (1 + ad D.L ℝ y ^ 2) y
  obtain ⟨g, -, g2⟩ := exists_hasStrictFDerivAt_exp_mulVec (adL D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) 0 y
  simp only [LinearMap.comp_apply, mulVecLin_apply, ← ad_eq_adLinearMap, zero_mulVec, add_zero, add_mulVec, one_mulVec, pow_two,
    ← mulVec_mulVec, ad_alt (_ *ᵥ _) y, add_neg_cancel_right] at f1 f2 g2
  have e := (π.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : V) (HasStrictFDerivAt.comp (f := V.subtypeL) (0 : V) f2
    V.subtypeL.hasStrictFDerivAt)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v =>
      ⟨v, (congrArg π (f1 v)).trans (hπ v v.2)⟩)
  have e0 : exp (ad D.L ℝ (ad D.L ℝ y *ᵥ 0)) = 1 := by rw [mulVec_zero, ad_0, NormedSpace.exp_zero]
  simp only [map_zero, e0, mulVec_zero, add_zero, one_mulVec, LinearMap.coe_toContinuousLinearMap', hπ y m, ad_0,
    NormedSpace.exp_zero] at e
  rw [← e, eventually_map]
  refine ((ContinuousAt.comp (f := V.subtypeL) (x := 0) g2.continuousAt V.subtypeL.continuous.continuousAt).eventually_mem
    (by simpa [ad_0] using o)).mono fun v a => ?_
  have k := exp_mulVec_mem_of_mulVec_mem (s _ (s y m v v.2))
  refine ⟨_, a, exp_dom _ h, k y m, ?_⟩
  rw [hπ _ (by exact k _ (add_mem m (add_mem v.2 (s y m _ (s y m v v.2)))))]
  refine ((exp_ad _).br _ _).symm.trans ?_
  rw [ad_alt (_ + _), mulVec_add, mulVec_add, ad_self, ad_ad_eq_neg_of_mem_cartanComplement (x := ad D.L ℝ y *ᵥ _) h ⟨_, rfl⟩]
  simp

theorem special_points_of_domainChartAgreement (hc : Lie.HarishChandraEmbedding) (co : Lie.DomainChartAgreement) : F.CMPointsCountableDense := by
  refine fun D => ⟨?_, fun y h => (complexMultiplication_iff_mumfordTate_inf_eq_bot h).trans (by
    rw [← Submodule.finrank_eq_zero, finrank_realSpan_inf_cartanComplement (normalises_of_isAdmissible (admissible_mumfordTate h)), LieLatticeDatum.sd]; omega), fun U y h =>
      mem_closure_iff_nhds.2 fun O o => ?_⟩
  · have : Countable (RationalSubspace₃ D.n) := Function.Surjective.countable
      (f := fun s : Finset (CoordVector D.n ℚ) => Submodule.span ℚ (s : Set (CoordVector D.n ℚ))) fun U => IsNoetherian.noetherian U
    refine Set.MapsTo.countable_of_injOn (Set.mapsTo_univ D.mt _) (fun x a y b e => ?_) Set.countable_univ
    obtain ⟨c, c1, c2⟩ := coord hc co b.1 a.1
    have M := admissible_mumfordTate b.1
    exact sub_eq_zero.1 ((c2 ⊥ (fun _ _ z k => (congrArg _ k).trans (mulVec_zero _)) fun z k =>
      (congrArg _ k).trans (mulVec_zero _)).2 (((complexMultiplication_iff_mumfordTate_inf_eq_bot b.1).1 b).le ⟨(c2 _ (subalgebra_realSpan M.2.1) (subalgebra_realSpan M.2.1 y M.2.2)).1
        (sub_mem (e ▸ (admissible_mumfordTate a.1).2.2) M.2.2), c1⟩))
  have c : Continuous (ad D.L ℝ) := (adL D.L ℝ).continuous_of_finiteDimensional
  obtain ⟨p, p1, q, q1, pq⟩ := eventually_prod_iff.1 (nhds_prod_eq.ge ((((c.comp continuous_fst).add (continuous_const.add
    ((c.comp continuous_snd).pow 2))).matrix_det.continuousAt (x := (y, y))).eventually_ne (det_ne_zero_of_right_inverse
      (A := ad D.L ℝ y + (1 + ad D.L ℝ y ^ 2)) (B := 1 + ad D.L ℝ y ^ 2 - ad D.L ℝ y) (by
        linear_combination (norm := noncomm_ring) ad D.L ℝ y * (connectedComponentIn_subset _ _ h.1).1))))
  have d : y ∈ closure (cq '' (U : Set (CoordVector D.n ℚ))) := by
    refine Submodule.span_induction (fun _ a => subset_closure a) (subset_closure ⟨0, U.zero_mem,
      funext fun _ => Rat.cast_zero⟩) (fun _ _ _ _ a b => map_mem_closure₂ continuous_add a b ?_)
      (fun t _ _ a => map_mem_closure₂ continuous_smul (Rat.denseRange_cast t) a ?_) h.2.2
    · rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, add_mem a b, ratCast_vector_add u v⟩
    · rintro _ ⟨t, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, U.smul_mem t b, funext fun _ => Rat.cast_mul _ _⟩
  have f := eventually_exists_commuting_point h.1 (subalgebra_realSpan h.2.1) h.2.2 (inter_mem o q1)
  rw [nhds_subtype_eq_comap, eventually_comap] at f
  obtain ⟨_, ⟨t1, t2⟩, t, t3, rfl⟩ := mem_closure_iff_nhds.1 d _ (p1.and f)
  obtain ⟨x, ⟨x0, x1⟩, x2, x3, x4⟩ := t2 ⟨_, ratCast_mem_realSpan_of_mem t3⟩ rfl
  refine ⟨x, x0, ⟨x2, sub_mem x3 h.2.2⟩, (complexMultiplication_iff_mumfordTate_inf_eq_bot x2).2 (eq_bot_iff.2 fun w a => eq_zero_of_mulVec_eq_zero (pq t1 x1) ?_)⟩
  have z : ∀ w, w ∈ rs (Submodule.comap (ad D.L ℚ t).mulVecLin ⊥) ↔ ad D.L ℝ (cq t) *ᵥ w = 0 := fun w => by
    rw [mem_realSpan_comap, ad_ratCast_eq, eq_bot_iff.2 (realSpan_le_iff.2 fun v (e : v = 0) => e ▸ funext fun _ => Rat.cast_zero),
      Submodule.mem_bot]
  show (ad D.L ℝ (cq t) + (1 + ad D.L ℝ x ^ 2)) *ᵥ w = 0
  rw [add_mulVec, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, ad_ad_eq_neg_of_mem_cartanComplement x2 a.2, add_neg_cancel, add_zero]
  refine (z w).1 (realSpan_le_realSpan_iff.2 (sInf_le (s := {U | D.Sub U ∧ x ∈ rs U}) ⟨fun u b v e => ?_, (z x).2 x4⟩) a.1)
  replace b : ad D.L ℚ t *ᵥ u = 0 := b
  replace e : ad D.L ℚ t *ᵥ v = 0 := e
  show ad D.L ℚ t *ᵥ ad D.L ℚ u *ᵥ v = 0
  rw [jac, b, e, ad_0, zero_mulVec, mulVec_zero, add_zero]

end ShimuraZilberPink.L
