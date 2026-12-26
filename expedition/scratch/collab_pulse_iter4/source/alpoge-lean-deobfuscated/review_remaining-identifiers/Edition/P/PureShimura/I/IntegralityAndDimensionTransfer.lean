/- Reading edition
Proves integrality over generated subalgebras, extracts algebraically independent
subfamilies, transfers dimension through monic relations, bounds algebraic relations on
subvarieties, and records automorphy of combined theta coordinates.
-/

import P.PureShimura.L.LocalWeaklySpecialCharts

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.HasLocalProductExpansion
open Matrix Complex Set Filter Topology HermitianTransfer.B HermitianTransfer.FrameTransport
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix Control)
open MvPolynomial Metric
variable {D : Datum2}

theorem eval_smul_of_isHomogeneous11 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : d.degree = k := by_contra fun h => (mem_support_iff.1 hd) (hP.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_eq_sum, this]
  ring
theorem isIntegral_adjoin_self {A ι : Type} [CommRing A] [Algebra ℂ A] (f : ι → A) (i : ι) :
    IsIntegral (Algebra.adjoin ℂ (range f)) (f i) :=
  isIntegral_algebraMap (R := Algebra.adjoin ℂ (range f)) (x := ⟨f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
theorem integral_of_monic_relation {A ι : Type} [CommRing A] [Algebra ℂ A] (x : ι → A) (a : A) (P : Polynomial (MvPolynomial ι ℂ)) (m : P.Monic)
    (h : P.eval₂ (aeval (R := ℂ) x).toRingHom a = 0) : IsIntegral (Algebra.adjoin ℂ (range x)) a := by
  let φ := aeval (R := ℂ) fun i => (⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℂ (range x))
  refine ⟨P.map φ.toRingHom, m.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← h]
  congr 1
  exact ringHom_ext (fun c => (congrArg Subtype.val (aeval_C _ c)).trans (aeval_C x c).symm)
    fun i => (congrArg Subtype.val (aeval_X _ i)).trans (aeval_X x i).symm
theorem exists_algIndep_subfamily2 {A ι : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] {n : ℕ} (x : ι → A)
    (h : Algebra.IsIntegral (Algebra.adjoin ℂ (range x)) A) {q : Fin n → A} (a : AlgebraicIndependent ℂ q) :
    ∃ j : Fin n → ι, AlgebraicIndependent ℂ fun i => x (j i) := by
  obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (range x)
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 (a.cardinalMk_le_trdeg.trans_eq t2.cardinalMk_eq_trdeg.symm)
  choose j hj using fun i => t1 (f i).2
  exact ⟨j, by simp only [hj]; exact t2.1.comp f f.injective⟩
theorem dimLe_of_integral {κ κ' : Type} {S : Set (κ → ℂ)} {n : ℕ} (p : (vanishingIdeal ℂ S).IsPrime) (e : κ' → κ)
    (h : ∀ i, IsIntegral (Algebra.adjoin ℂ (range fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (e i))))
      (Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X i)))
    (r : ∀ j : Fin (n + 1) → κ', ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ ∀ x ∈ S, eval (fun i => x (e (j i))) R = 0) :
    TaggedMatrixRank S n := fun q => by
  have k : ∀ (q : Fin (n + 1) → MvPolynomial κ ℂ) R, aeval (fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (q i)) R = 0 ↔
      aeval q R ∈ vanishingIdeal ℂ S := fun q R => by
    rw [← comp_aeval_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have : Algebra.IsIntegral (Algebra.adjoin ℂ (range fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (e i))))
      (MvPolynomial κ ℂ ⧸ vanishingIdeal ℂ S) := ⟨fun a => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ _ a
    induction P using MvPolynomial.induction_on with
    | C c => exact IsIntegral.tower_top (isIntegral_algebraMap (x := c))
    | add _ _ a b => rw [map_add]; exact a.add b
    | mul_X _ i a => rw [map_mul]; exact a.mul (h i)⟩
  by_contra z
  obtain ⟨j, hj⟩ := exists_algIndep_subfamily2 _ this (algebraicIndependent_iff.2 fun R u => by_contra fun v => z ⟨R, v, (k q R).1 u⟩)
  obtain ⟨R, hrZeroCond, hR⟩ := r j
  refine hrZeroCond (algebraicIndependent_iff.1 hj R ((k (fun i => X (e (j i))) R).2 fun x u => ?_))
  rw [comp_aeval_apply]
  simpa using hR x u
theorem monic_relation_dim_transfer : IntegralExtensionPreservesRank := fun κ _ S n P p m h r => dimLe_of_integral p Sum.inl (by
  rintro (i | i)
  · exact isIntegral_adjoin_self _ i
  refine integral_of_monic_relation _ _ P m ?_
  have e : (aeval (R := ℂ) fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (Sum.inl i))).toRingHom =
      (Ideal.Quotient.mk _).comp (rename Sum.inl).toRingHom := ringHom_ext
    (fun c => (aeval_C _ c).trans (congrArg (Ideal.Quotient.mk _) (rename_C _ c)).symm)
    fun i => (aeval_X _ i).trans (congrArg (Ideal.Quotient.mk _) (rename_X _ i)).symm
  rw [e, Ideal.Quotient.mkₐ_eq_mk, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
  refine fun x u => (Polynomial.hom_eval₂ P _ (eval x) _).trans ?_
  rw [← h x u, Polynomial.eval_map, eval_X]
  congr 1
  exact ringHom_ext (fun c => by simp) fun i => by simp) fun j => (r fun i => X (j i)).imp fun R a => ⟨a.1, fun x u => by
    have := a.2 _ ⟨x, u, rfl⟩
    rw [comp_aeval_apply] at this
    simpa using this⟩
theorem vanishingIdeal_isPrime2 {κ : Type} (b : κ → ℕ) {u : Vec2 D.n ℝ → κ → ℂ} (h : ∀ i, D.IsHolomorphicAtIdentity fun y => u y i) {S : Set (Vec2 D.n ℝ)}
    (i : D.IsAnalyticallyIrreducible S) (n : S.Nonempty) : (vanishingIdeal ℂ (weightedScalingOrbit b u S)).IsPrime := by
  let R := (holomorphic D).map (Pi.ringHom fun y : S => Pi.evalRingHom (fun _ => ℂ) y.1)
  have := n.to_subtype
  have : NoZeroDivisors R := ⟨by
    rintro ⟨_, f, a, rfl⟩ ⟨_, f', a', rfl⟩ z
    exact (i f f' a a' fun y v => congrFun (congrArg Subtype.val z) ⟨y, v⟩).imp
      (fun w => Subtype.ext (funext fun y => w y.1 y.2)) fun w => Subtype.ext (funext fun y => w y.1 y.2)⟩
  have := NoZeroDivisors.to_isDomain R
  let φ : MvPolynomial κ ℂ →+* Polynomial R := eval₂Hom (Polynomial.C.comp ((Pi.constRingHom S ℂ).codRestrict R
    fun z => ⟨_, (const_mem_holomorphic_growth z).1, rfl⟩)) fun j => Polynomial.X ^ b j * Polynomial.C ⟨_, _, h j, rfl⟩
  have e : ∀ (y : S) s P, ((φ P).map ((Pi.evalRingHom _ y).comp R.subtype)).eval s =
      aeval (fun j => s ^ b j * u y j) P := fun y s P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add _ _ a b => rw [map_add, map_add, Polynomial.map_add, Polynomial.eval_add, a, b]
    | mul_X _ j a =>
      rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, a, aeval_X]
      congr 1
      simp only [φ, coe_eval₂Hom, eval₂_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      rfl
  convert RingHom.ker_isPrime φ using 1
  refine Ideal.ext fun P => ⟨fun a => Polynomial.ext fun k => Subtype.ext (funext fun y => ?_), fun a => ?_⟩
  · exact (Polynomial.coeff_map ((Pi.evalRingHom _ y).comp R.subtype) k).symm.trans (congrArg (·.coeff k)
      (Polynomial.eq_zero_of_infinite_isRoot _ ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s v =>
        (e y s P).trans (a _ ⟨s, v, y.1, y.2, fun _ => rfl⟩))))
  · rintro x ⟨s, -, y, v, w⟩
    rw [funext w, ← e ⟨y, v⟩, RingHom.mem_ker.1 a, Polynomial.map_zero, Polynomial.eval_zero]
theorem mem_own_lie_domain {U y} (h : D.TorsionMatrixCompatibility U y) : y ∈ D.subspaceSlice U y := ⟨h.1, (sub_self y).symm ▸ zero_mem _⟩
theorem exists_homogenized_poly {m : ℕ} (R : MvPolynomial (Fin m) ℂ) : ∃ (Q : MvPolynomial (Fin (m + 1)) ℂ) (d : ℕ), ∀ (c : ℂ) (x : Fin m → ℂ),
    eval (Fin.cons c (c • x) : Fin (m + 1) → ℂ) Q = c ^ d * eval x R := by
  refine ⟨∑ k ∈ Finset.range (R.totalDegree + 1), X 0 ^ (R.totalDegree - k) * rename Fin.succ (homogeneousComponent k R),
    R.totalDegree, fun c x => ?_⟩
  rw [← congrArg (eval x) (sum_homogeneousComponent R), map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k u => ?_
  rw [map_mul, map_pow, eval_X, eval_rename, show (Fin.cons c (c • x) : Fin (m + 1) → ℂ) ∘ Fin.succ = c • x from rfl,
    eval_smul_of_isHomogeneous11 (homogeneousComponent_isHomogeneous k R), Fin.cons_zero, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 u)]
theorem rel (k1_2 : Siegel2.F.AdjointPairs) (k2 : Siegel2.F.OperatorAnticommutators) (tensor2 : Siegel2.F.ModelDimensionFormula) {A κ : Type} [Fintype κ] {Y W : Set A} {θ : A → κ → ℂ} {𝒯 c₀}
    (m : Siegel2.F.ImportedModel Y θ 𝒯) (v : Siegel2.F.Subvariety2 Y (Siegel2.F.coordForm θ) W) (z : ∃ x ∈ W, θ x c₀ ≠ 0) {r : ℕ}
    (d : Siegel2.F.dim Y (Siegel2.F.coordForm θ) W ≤ r) (j : Fin (r + 1) → κ) : ∃ R : MvPolynomial (Fin (r + 1)) ℂ, R ≠ 0 ∧
      ∀ x ∈ W, θ x c₀ ≠ 0 → eval (fun i => Siegel2.F.embed2 θ c₀ x (j i)) R = 0 := by
  by_contra n
  have a := ((k1_2 κ _ (((k2 A κ Y θ 𝒯 m).2 c₀).1 W v z).1).1 (r + 1)).2 ⟨j, fun R u => by_contra fun w =>
    n ⟨R, w, fun x p q => by
      have := u _ ⟨x, ⟨p, q⟩, rfl⟩
      rw [aeval_rename] at this
      exact this⟩⟩
  rw [← (tensor2 A κ Y θ 𝒯 m).2 W c₀ v z] at a
  omega
theorem prod_mul_pow_eq_prod_updates {A κ : Type} {S : Set A} {θ : A → κ → ℂ} {r : ℕ} (j : Fin (r + 1) → κ) (h : (∃ x ∈ S, θ x (j 0) ≠ 0) →
    ∃ R : MvPolynomial (Fin r) ℂ, R ≠ 0 ∧ ∀ x ∈ S, θ x (j 0) ≠ 0 → eval (fun i => Siegel2.F.embed2 θ (j 0) x (j i.succ)) R = 0) :
    ∃ R : MvPolynomial (Fin (r + 1)) ℂ, R ≠ 0 ∧ ∀ x ∈ weightedScalingOrbit (fun _ => 1) θ S, eval (fun i => x (j i)) R = 0 := by
  by_cases z : ∃ x ∈ S, θ x (j 0) ≠ 0
  swap
  · exact ⟨X 0, X_ne_zero 0, fun x ⟨s, _, p, u, e⟩ => (eval_X _).trans ((e _).trans
      (mul_eq_zero_of_right _ (by_contra fun n => z ⟨p, u, n⟩)))⟩
  obtain ⟨R, hrZeroCond, r1⟩ := h z
  obtain ⟨Q, _, e⟩ := exists_homogenized_poly R
  refine ⟨X 0 * Q, mul_ne_zero (X_ne_zero 0) fun q => hrZeroCond (MvPolynomial.funext fun x => by simpa [q] using (e 1 x).symm),
    fun x ⟨s, _, p, u, w⟩ => ?_⟩
  rw [map_mul, eval_X, mul_eq_zero, or_iff_not_imp_left]
  intro n
  have n' := right_ne_zero_of_mul ((w _).symm.trans_ne n)
  have h2 : (fun i => x (j i)) = Fin.cons (x (j 0)) (x (j 0) • fun i => Siegel2.F.embed2 θ (j 0) p (j i.succ)) :=
    _root_.funext (Fin.cases rfl fun i => by
      show x (j i.succ) = x (j 0) * (θ p (j i.succ) / θ p (j 0))
      rw [w (j i.succ), w (j 0), mul_assoc, mul_div_cancel₀ _ n'])
  rw [h2, e, r1 p u n', mul_zero]
theorem exists_lift_embedding : TranscendenceBoundImplication := fun k1_2 k2 tensor2 overflow_le_bucket_capacity al D M κ _ θ 𝒯 m0 base_ad_cube_mul_vec b U y N => by
  obtain ⟨v, d⟩ := al D M κ θ 𝒯 m0 base_ad_cube_mul_vec b U y N
  have hSubOrbit : D.subspaceSlice U y ⊆ orbitSet (D.level2 M) (D.subspaceSlice U y) := fun x u => ⟨1, one_mem _, x, u, (arithmeticAction_one_apply x).symm⟩
  have p := vanishingIdeal_isPrime2 (fun _ => 1) (fun i => (b.holomorphic i).1) (overflow_le_bucket_capacity D U y N).2.2.2.2.2.2.2.1 ⟨y, mem_own_lie_domain N⟩
  generalize D.hFinMod U y = m at d ⊢
  exact dimLe_of_integral p (fun i => i) (fun i => isIntegral_adjoin_self (fun i => Ideal.Quotient.mkₐ ℂ _ (X i)) i) fun j => prod_mul_pow_eq_prod_updates j fun ⟨x, u, z⟩ =>
    (rel k1_2 k2 tensor2 b.model v ⟨x, hSubOrbit u, z⟩ d.le fun i => j i.succ).imp fun R a => ⟨a.1, fun x u => a.2 x (hSubOrbit u)⟩

theorem int : IntegralityOverThetaRing := fun lv ho nu D M κ _ θ 𝒯 _ _ _ k b Λ u hU11 ⟨_, hPairSpec⟩ ⟨le, hLeSpec⟩ l => by
  classical
  have K := (nu D).2 (D.level2 M) fun _ v => mem_level_one_of_isAut lv (isAut_unipotent_real lv v)
  have := Fintype.ofFinite (D.level2 M ⧸ Λ.subgroupOf (D.level2 M))
  let sl := fun γ : D.level2 M => Siegel4.HasPermutationExpansion.unipotentCriterion_holds (fun γ : D.level2 M => act2 γ.1) (fun γ => D.idx5 (domainActionMatrix D γ.1)) (k * b) u γ
  have s1 : ∀ γ δ, ∀ y ∈ D.X, sl γ (act2 δ.1 y) = D.idx5 (domainActionMatrix D δ.1) y ^ (k * b) * sl (γ * δ) y := fun γ δ y v => by
    simp only [sl, Siegel4.HasPermutationExpansion.unipotentCriterion_holds]
    rw [(K.mul γ δ y v).1, (K.mul γ δ y v).2, mul_pow, ← mul_div_assoc, mul_comm (D.idx5 _ y ^ _),
      mul_div_mul_right _ _ (pow_ne_zero _ (K.automorphyFactor_ne_zero δ v))]
  have s0 : ∀ s : D.level2 M, s.1 ∈ Λ → ∀ y ∈ D.X, sl s y = u y := fun s w y v =>
    (div_eq_iff (pow_ne_zero _ (K.automorphyFactor_ne_zero s v))).2 ((l s.1 w y v).trans (mul_comm _ _))
  have s2 : ∀ γ : D.level2 M, ∀ y ∈ D.X, sl (γ : _ ⧸ Λ.subgroupOf (D.level2 M)).out⁻¹ y = sl γ⁻¹ y := fun γ y v => by
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.level2 M)) γ
    refine mul_left_cancel₀ (pow_ne_zero (k * b) (K.automorphyFactor_ne_zero γ⁻¹ v)) ?_
    rw [e, _root_.mul_inv_rev, ← s1 _ _ y v, s0 _ (Λ.inv_mem s.2) _ (K.mem _ y v), ← s0 1 Λ.one_mem _ (K.mem _ y v),
      s1 _ _ y v, one_mul]
  have hSlMem : ∀ γ, sl γ ∈ hFinMod D := fun γ => by
    obtain ⟨C, n, n0, hC⟩ := K.dec
    have := mul_mem (comp_aut_mem_holomorphic_growth ho (isAut_unipotent_real lv γ.2) hU11) (pow_mem (mem_of_bounded_weight (k := 1) nu (isHolomorphicAtIdentity_inv ((ho D).1 _) fun y v => K.automorphyFactor_ne_zero γ v)
      (isLinearApproach_iff_bounded.2 ⟨max 1 C, fun y v => by
        obtain ⟨p, q⟩ := K.pos _ (K.mem γ y v)
        rw [pow_one, ← K.wittVariables γ y v, Pi.inv_apply, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (K.automorphyFactor_ne_zero γ v))]
        exact (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right (((le_self_pow₀ w n0.ne').trans
          (le_mul_of_one_le_right (by positivity) q)).trans (hC _ (K.mem γ y v)))⟩)) (k * b))
    rwa [inv_pow] at this
  let N := Finset.card (Finset.univ : Finset (D.level2 M ⧸ Λ.subgroupOf (D.level2 M)))
  let c := fun (i : ℕ) (s : ℂ) y => (∏ q : _ ⧸ Λ.subgroupOf (D.level2 M),
    (Polynomial.X + Polynomial.C (s * -sl q.out⁻¹ y))).coeff i
  have c1 : ∀ i ≤ N, ∀ s y, c i s y = s ^ (N - i) * c i 1 y := fun i h s y => by
    simp only [c, Finset.prod_X_add_C_coeff _ _ h, Finset.mul_sum, one_mul]
    exact Finset.sum_congr rfl fun t w => by
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 w).2]
  choose P p1 p2 using fun i : Fin N => (hPairSpec (b * (N - i)) (c i 1)).1 ⟨by
    simp only [c, Finset.prod_X_add_C_coeff _ _ i.2.le, one_mul]
    exact adjustedPlaceLogSum (R := hFinMod D) fun t _ => prod_mem_subring fun q _ => neg_mem (hSlMem _), fun δ w y v => by
      rw [← mul_assoc k, pow_mul, ← c1 i i.2.le]
      refine congrArg (fun p : Polynomial ℂ => p.coeff i) (Fintype.prod_equiv (MulAction.toPerm (⟨δ, w⟩⁻¹ : D.level2 M)) _ _ fun q => ?_)
      rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, s2 _ y v, smul_eq_mul, _root_.mul_inv_rev, inv_inv,
        one_mul, s1 _ ⟨δ, w⟩ y v, mul_neg]
      rfl⟩
  refine ⟨_, Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt P), fun s y v => ?_⟩
  have m := Polynomial.monic_prod_of_monic Finset.univ (fun q : _ ⧸ Λ.subgroupOf (D.level2 M) =>
    Polynomial.X + Polynomial.C (s ^ b * -sl q.out⁻¹ y)) fun _ _ => Polynomial.monic_X_add_C _
  have e := congrArg (Polynomial.eval (s ^ b * u y)) m.as_sum
  rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ ((1 : D.level2 M) : _ ⧸ Λ.subgroupOf (D.level2 M))) (by
    simp [s2 1 y v, s0 1 Λ.one_mem y v]), Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _,
    Finset.sum_congr rfl fun _ _ => Polynomial.natDegree_X_add_C _, ← Finset.card_eq_sum_ones, Finset.sum_range] at e
  rw [e, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  refine congrArg (fun z => Polynomial.eval _ (_ + z)) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, eval_smul_of_isHomogeneous11 (p1 i), ← p2 i y v, pow_mul,
    ← c1 i i.2.le]

theorem continuous_arithmeticAction {n : ℕ} (γ : IntGL n) : Continuous (act2 γ) := continuous_const.matrix_mulVec continuous_id
theorem eq_of_comp_equiv_symm_eq (lv : F.CanonicalHeights2) (hRegular36 : F.LocalFinitenessAndTranslateLifting) (cl : IsClosed D.X) {M : ℕ} {Λ U y} (f : IntegralOverCoordinates D M Λ) (N : D.TorsionMatrixCompatibility U y) {C : Set (Vec2 D.n ℝ)}
    (c1 : C ⊆ D.X) (c2 : IsCompact C) : ∃ K ⊆ D.subspaceSlice U y, IsCompact K ∧ ∀ x ∈ D.subspaceSlice U y, x ∈ orbitSet (D.level2 M) C → x ∈ orbitSet Λ K := by
  have := f.2
  let φ := fun γ : D.level2 M => (act2 γ.1 '' D.subspaceSlice U y, (γ : _ ⧸ Λ.subgroupOf (D.level2 M)))
  have h := (((hRegular36 D U y N).1 C c1 c2).prod finite_univ).image (Function.invFun φ)
  refine ⟨_, inter_subset_right, (h.isCompact_biUnion fun γ _ => c2.image (continuous_arithmeticAction γ.1⁻¹)).inter_right
    (cl.inter ((project2 U).closed_of_finiteDimensional.preimage (continuous_sub_right y))), ?_⟩
  rintro _ u ⟨γ, g, x, v, rfl⟩
  have m : x ∈ (φ ⟨γ, g⟩⁻¹).1 := ⟨_, u, arithmetic_action_inv_apply2 γ x⟩
  have e := Function.invFun_eq (f := φ) ⟨⟨γ, g⟩⁻¹, rfl⟩
  obtain ⟨p, p1, p2⟩ := (congrArg Prod.fst e).ge m
  have e2 : ((⟨γ, g⟩⁻¹ : D.level2 M) : _ ⧸ Λ.subgroupOf (D.level2 M)) = (Function.invFun φ (φ ⟨γ, g⟩⁻¹) : D.level2 M) :=
    (congrArg Prod.snd e).symm
  refine ⟨_, Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e2), p, ⟨mem_biUnion (mem_image_of_mem _ (x := φ ⟨γ, g⟩⁻¹)
    ⟨⟨⟨_, isAut_unipotent_real lv (inv_mem g), rfl⟩, x, m, v⟩, trivial⟩) ⟨x, v, (congrArg _ p2.symm).trans (arithmetic_action_inv_apply2 _ p)⟩, p1⟩, ?_⟩
  rw [← p2, ← arithmeticAction_mul_apply, inv_inv]
  rfl
theorem automorphy_sum_elim {M k b : ℕ} {κ : Type} {θ : Vec2 D.n ℝ → κ → ℂ} {Λ u} (w : LaurentPoly D M θ k) (le : Λ ≤ D.level2 M)
    (l : AutomorphyHypothesis D Λ (k * b) u) {γ} (g : γ ∈ Λ) {x} (v : x ∈ D.X) (i : κ ⊕ Unit) :
    Sum.elim (θ (act2 γ x)) (fun _ => u (act2 γ x)) i = (D.idx5 (domainActionMatrix D γ) x ^ k) ^ Sum.elim (fun _ => 1) (fun _ => b) i *
      Sum.elim (θ x) (fun _ => u x) i := by
  rw [← pow_mul]
  rcases i with i | i
  exacts [((w.2 1 fun y => θ y i).2 ⟨X i, isHomogeneous_X ℂ i, fun _ _ => (eval_X i).symm⟩).2 γ (le g) x v, l γ g x v]

theorem localPairing : BoundedRepresentativesImplication := fun fl lv overflow_le_bucket_capacity hStep hRegular36 _ ch ho _ hChart lo hrZeroCond it hAux D M κ _ θ 𝒯 m0 base_ad_cube_mul_vec B k b Λ U y u hU11 w f l N => by
  intro A x hx x0 ⟨T, hT, hTSpec⟩
  obtain ⟨i₀, x0⟩ := Function.ne_iff.1 x0
  have hU : ∀ i : κ ⊕ Unit, D.IsHolomorphicAtIdentity fun x => Sum.elim (θ x) (fun _ => u x) i := Sum.rec (fun i => (B.holomorphic i).1) fun _ => hU11.1
  have p : (vanishingIdeal ℂ A).IsPrime := vanishingIdeal_isPrime2 _ hU (overflow_le_bucket_capacity D U y N).2.2.2.2.2.2.2.1 ⟨y, mem_own_lie_domain N⟩
  have a1 : ∀ {z : κ ⊕ Unit → ℂ} {s : ℂ} {q}, (∀ i, z i = s ^ Sum.elim (fun _ => 1) (fun _ => b) i *
      Sum.elim (θ q) (fun _ => u q) i) → z ∘ Sum.inl = s • θ q := fun e => funext fun i => by simpa using e (.inl i)
  obtain ⟨P, p1, p2⟩ := it D M κ θ 𝒯 m0 base_ad_cube_mul_vec B k b Λ u hU11 w f l
  have ev : ∀ z : κ ⊕ Unit → ℂ, eval z (X (.inl i₀) * ∏ i ∈ T, X (.inl i)) = z (.inl i₀) * ∏ i ∈ T, z (.inl i) :=
    fun z => by simp
  refine fl _ _ (X (.inl i₀) * ∏ i ∈ T, X (.inl i)) (D.hFinMod U y + 1) A p rfl (hAux κ A _ P p p1 (fun z ⟨s, _, q, v, e⟩ => by
    rw [a1 e, e]; exact p2 s q v.1) fun q => (hrZeroCond D M κ θ 𝒯 m0 base_ad_cube_mul_vec B U y N q).imp fun R a => ⟨a.1, fun _ ⟨z, ⟨s, s0, q, v, e⟩, t⟩ =>
      a.2 _ ⟨s, s0, q, v, fun i => t ▸ e (.inl i)⟩⟩) (fun x hx e => ?_) ?_ x hx ((ev x).trans_ne (mul_ne_zero x0 hTSpec))
  · rw [ev] at e
    obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt (norm_pos_iff.2 (right_ne_zero_of_mul e)) (‖x ∘ Sum.inl‖ ^ T.card)
    obtain ⟨C, c1, c2, hLoSpec⟩ := lo D M κ θ 𝒯 m0 base_ad_cube_mul_vec B ε ε0
    obtain ⟨K, k1_2, k2, hKSpec⟩ := eq_of_comp_equiv_symm_eq lv hRegular36 (ch D).2.2.1 f N c1 c2
    have hHoFam := fun i => ((ho D).2.1 _ (hU i)).1.mono fun _ v => (k1_2 v).1
    obtain ⟨δ, δ0, hδ⟩ := k2.exists_forall_le' (f := fun q => ‖θ q‖) (continuousOn_pi.2 fun i => hHoFam (.inl i)).norm
      fun q v => norm_pos_iff.2 (B.model.ne q (k1_2 v).1)
    obtain ⟨⟨s, q⟩, ⟨-, v⟩, rfl⟩ := (((isCompact_closedBall (0 : ℂ) ((‖x ∘ Sum.inl‖ + 1) / δ)).prod k2).image_of_continuousOn
      (f := fun a i => a.1 ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i * Sum.elim (θ a.2) (fun _ => u a.2) i)
      (continuousOn_pi.2 fun i => (continuous_fst.pow _).continuousOn.mul
        ((hHoFam i).comp continuousOn_snd fun _ v => v.2))).isClosed.closure_subset (closure_mono (by
        rintro z ⟨⟨hzMem, hzSpec⟩, s, s0, q, v, t⟩
        obtain ⟨γ, g, q', v', rfl⟩ := hKSpec q v (hLoSpec T hT q v.1 ((smul_prod_norm_bound_iff s0).1 (by
          rw [← a1 t]; exact ((mul_comm _ _).trans_lt hzMem).le)))
        simp only [automorphy_sum_elim w f.1 l g (k1_2 v').1, ← mul_assoc, ← mul_pow] at t
        refine ⟨(_, q'), ⟨mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ?_), v'⟩, (funext t).symm⟩
        exact (mul_le_mul_of_nonneg_left (hδ _ v') (norm_nonneg _)).trans
          (((norm_smul _ _).symm.trans (congrArg _ (a1 t).symm)).trans_le (le_of_lt hzSpec)))
      (((isOpen_lt (f := fun z : κ ⊕ Unit → ℂ => ‖z ∘ Sum.inl‖ ^ T.card * ε) (g := fun z => ‖∏ i ∈ T, (z ∘ Sum.inl) i‖)
        (by fun_prop) (by fun_prop)).inter (isOpen_lt (f := fun z : κ ⊕ Unit → ℂ => ‖z ∘ Sum.inl‖)
          (g := fun _ => ‖x ∘ Sum.inl‖ + 1) (by fun_prop) (by fun_prop))).inter_closure ⟨⟨hε, lt_add_one ‖x ∘ Sum.inl‖⟩, hx⟩))
    exact ⟨s, fun z => e (by simp [z]), q, k1_2 v, fun _ => rfl⟩
  rintro x ⟨s, s0, q, v, e⟩ -
  obtain ⟨n1, hStepEq⟩ := (hStep D U y N).1 q v
  rw [← hStepEq]
  obtain ⟨r, Φ, hrZeroCond, hPhiProp, f1, f2, hPhiSpec⟩ := hChart D M κ θ 𝒯 m0 base_ad_cube_mul_vec B U q n1
  have r1 := lt_min hrZeroCond (norm_pos_iff.2 s0)
  have hTailMemBall : ∀ z ∈ ball (0 : Fin (D.hFinMod U q + 1) → ℂ) (min r ‖s‖), Fin.tail z ∈ ball (0 : Fin (D.hFinMod U q) → ℂ) r :=
    fun z t => mem_ball_zero_iff.2 (((pi_norm_le_iff_of_nonneg (x := Fin.tail z)
      (norm_nonneg z)).2 fun i => norm_le_pi_norm z (Fin.succ i)).trans_lt
      ((mem_ball_zero_iff.1 t).trans_le (min_le_left _ _)))
  have d : DifferentiableOn ℂ (fun (z : Fin (D.hFinMod U q + 1) → ℂ) i => (s + z 0) ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i *
      Sum.elim (θ (Φ (Fin.tail z))) (fun _ => u (Φ (Fin.tail z))) i) (ball 0 (min r ‖s‖)) :=
    differentiableOn_pi.2 fun i => (((differentiable_apply 0).const_add s).pow _).differentiableOn.mul ((f2 _ (hU i)).comp
      (differentiable_pi.2 fun j => differentiable_apply j.succ).differentiableOn hTailMemBall)
  refine ⟨_, _, r1, funext fun i => ?_, d, ?_, fun z t => ⟨_, fun c => ?_, _, ⟨(f1 _ (hTailMemBall z t)).1,
    sub_add_sub_cancel _ q y ▸ add_mem (f1 _ (hTailMemBall z t)).2 v.2⟩, fun _ => rfl⟩⟩
  · rw [e, Pi.zero_apply, add_zero]
    exact congrArg (fun x => _ * Sum.elim (θ x) (fun _ => u x) i) hPhiProp
  · let π : (κ ⊕ Unit → ℂ) →L[ℂ] (κ → ℂ) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have h := hPhiSpec s s0
    rw [((π.hasFDerivAt.comp 0 (d.differentiableAt (ball_mem_nhds 0 r1)).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (a1 fun _ => rfl).symm)).fderiv, ContinuousLinearMap.coe_comp'] at h
    exact h.of_comp
  · exact ((norm_le_pi_norm z 0).trans_lt ((mem_ball_zero_iff.1 t).trans_le (min_le_right _ _))).ne
      (by rw [eq_neg_of_add_eq_zero_right c, norm_neg])

end PureShimura2.HasLocalProductExpansion
