/- Reading edition
Relates rational Lie subspaces to their complexifications and centralizers, constructs
self-centralizing intermediate subspaces, and shows matrices in the relevant span lie in
the complex span of the endomorphism algebra.
-/

import P.PureShimura.C.CartanBasesAndAdEigenspaces
import P.PureShimura.R.RoutingSymmetryAndKillingCasts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.R
open Matrix Complex Module PureShimura2.L PureShimura2.LinearGroup PureShimura2.E PureShimura2.LT PureShimura2.E.Estimates31
open SubdataAndModularForms (hMem8)

theorem exists_generic_element {ι M : Type} [Fintype ι] [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] (φ : (ι → ℚ) →ₗ[ℚ] End ℚ M)
    (h : ∀ c b, φ c (φ c b) = 0 → φ c b = 0) : ∃ c : ι → ℕ, (∀ i, c i ≤ finrank ℚ M) ∧
      ∀ a, (∀ b, φ a (φ (c ·) b) = φ (c ·) (φ a b)) → ∀ b, φ (c ·) b = 0 → φ a b = 0 := by
  classical
  have k : ∀ c, finrank ℚ (LinearMap.ker (φ c)) = (φ c).charpoly.natTrailingDegree := fun c => by
    have : ∀ (j : ℕ) b, (φ c ^ j) b = 0 → φ c b = 0 := fun j => Nat.rec (fun b (u : b = 0) => by rw [u, map_zero])
      (fun j ih b u => h c b (ih _ ((LinearMap.congr_fun (pow_succ _ j) b).symm.trans u))) j
    rw [← LinearMap.finrank_maxGenEigenspace_zero_eq, show (φ c).maxGenEigenspace 0 = LinearMap.ker (φ c) from Submodule.ext fun b => by
      simp only [End.mem_maxGenEigenspace, zero_smul, sub_zero]
      exact ⟨fun ⟨j, u⟩ => this j b u, fun u => ⟨1, u⟩⟩]
  obtain ⟨c, c1, c2⟩ : ∃ c : ι → ℕ, (∀ i, c i ≤ finrank ℚ M) ∧ φ.IsNilRegular (c ·) := by
    by_contra! z
    refine φ.polyCharpoly_coeff_nilRank_ne_zero (Pi.basisFun ℚ ι) (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (finrank ℚ M + 1)).image Nat.cast) (fun i => ?_) fun x u => ?_)
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree _ i).trans ((φ.polyCharpoly_coeff_isHomogeneous _ _ _
        (Nat.add_sub_cancel' φ.nilRank_le_finrank)).totalDegree_le.trans (Nat.sub_le _ _)))
    · choose c c1 c2 using fun i => Finset.mem_image.1 (u i)
      obtain rfl := funext c2
      exact (φ.polyCharpoly_coeff_eval (Pi.basisFun ℚ ι) _ _).trans (not_not.1 (z c fun i =>
        Nat.le_of_lt_succ (Finset.mem_range.1 (c1 i))))
  refine ⟨c, c1, fun a u => ?_⟩
  generalize (fun i => (c i : ℚ)) = t at c2 u
  obtain ⟨g, g1⟩ := ((φ t).domRestrict (LinearMap.range (φ t))).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2
    fun ⟨_, b, rfl⟩ v => Subtype.ext (h t b v))
  obtain ⟨μ, m⟩ := (End.finite_hasEigenvalue (g.comp ((φ a).domRestrict _))).exists_notMem
  have e : ∀ b, b ∈ LinearMap.ker (φ (a - μ • t)) ↔ φ a b = μ • φ t b := fun b => by simp [sub_eq_zero]
  have l : LinearMap.ker (φ (a - μ • t)) ≤ LinearMap.ker (φ t) := fun b v => by_contra fun d => m
    (End.hasEigenvalue_of_hasEigenvector (x := ⟨_, b, rfl⟩) ⟨End.mem_eigenspace_iff.2 (show g (φ a (φ t b)) = _ by
      rw [u, (e b).1 v, map_smul, map_smul]; exact congrArg _ (LinearMap.congr_fun g1 ⟨_, b, rfl⟩)),
        fun z => d (congrArg Subtype.val z)⟩)
  refine fun b v => ((e b).1 ((Submodule.eq_of_le_of_finrank_le l ?_).ge v)).trans (by rw [v, smul_zero])
  rw [k, k, (φ.isNilRegular_iff_natTrailingDegree_charpoly_eq_nilRank t).1 c2]
  exact φ.nilRank_le_natTrailingDegree_charpoly _

variable {D : Datum2} {U V W 𝔱 : RationalSubspace D.n} {x y : Vec2 D.n ℝ} {e : SquareMatrix D.n ℂ}
theorem complexify_mem_iff {a : Vec2 D.n ℚ} : hLowBound3 D.n a ∈ degreeBlock W ↔ a ∈ W := ⟨fun h => cast_mem_realSpan_iff.1 (mem_real_span_iff_rho_add_central.2 fun φ => by
  rw [ratToComplex_eq_ofReal] at h; exact mem_rationalSpan_iff_forall_functional.1 h (φ.comp (reCLM.toLinearMap.restrictScalars ℚ))), mem_degreeBlock2⟩
theorem lie_eq_zero_of_lie_lie_eq_zero (h : x ∈ D.X) {a : Vec2 D.n ℚ} (u : IsKilledByAd D x a) {z} (k : monoElt D.L (hLowBound3 D.n a) (monoElt D.L (hLowBound3 D.n a) z) = 0) :
    monoElt D.L (hLowBound3 D.n a) z = 0 := by
  rw [ratToComplex_eq_ofReal] at k ⊢
  exact (fiberPerm (l := 0) (PrimeFiltrationFamily.mem_period_points_of_mem_domain h) u).2 k
theorem gen {ι : Type} [Fintype ι] (h : x ∈ D.X) {s : ι → Vec2 D.n ℚ} (o : Submodule.span ℚ (Set.range s) = W) (k : ∀ a ∈ W, IsKilledByAd D x a) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ D.n) ∧ ∀ t, t = ∑ i, (c i : ℚ) • s i → t ∈ W ∧ ∀ a ∈ W, ad D.L ℚ a *ᵥ t = 0 →
      ∀ b, ad D.L ℚ t *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := by
  have m : ∀ a, a ∈ W ↔ ∃ c : ι → ℚ, ∑ i, c i • s i = a := fun a => o ▸ Submodule.mem_span_range_iff_exists_fun ℚ
  obtain ⟨c, c1, c2⟩ := exists_generic_element (toLin'.toLinearMap ∘ₗ adLinear D.L ℚ ∘ₗ Fintype.linearCombination ℚ s) fun c b
    (u : ad D.L ℚ (∑ i, c i • s i) *ᵥ ad D.L ℚ (∑ i, c i • s i) *ᵥ b = 0) => (complexify_mem_iff (W := ⊥)).1 (Set.mem_of_eq_of_mem
      ((ratToComplex_ad_mulVec _ b).trans (lie_eq_zero_of_lie_lie_eq_zero h (k _ ((m _).2 ⟨c, rfl⟩)) (by rw [monoElt, monoElt, ← ratToComplex_ad_mulVec, ← ratToComplex_ad_mulVec, u, map_zero]))) (zero_mem (degreeBlock ⊥)))
  refine ⟨c, by simpa using c1, fun t e => ⟨(m t).2 ⟨_, e.symm⟩, fun a u v => ?_⟩⟩
  obtain ⟨a, rfl⟩ := (m a).1 u
  subst e
  exact c2 a fun b => (base_scale_input (∑ i, a i • s i) (∑ i, (c i : ℚ) • s i) b).trans (by rw [v, ad_zero, zero_mulVec, zero_add]; rfl)
theorem le_centralizer_comm (h : U ≤ D.lieCenter V) : V ≤ D.lieCenter U := fun a u => mem_centralizer_iff2.2 fun b v => by rw [ad_mul_vec_antisymm, mem_centralizer_iff2.1 (h v) a u, neg_zero]
theorem exists_self_centralizing_between (l : W ≤ V) (c : W ≤ D.lieCenter W) : ∃ 𝔱, W ≤ 𝔱 ∧ 𝔱 ≤ V ∧ 𝔱 ≤ D.lieCenter 𝔱 ∧ V ⊓ D.lieCenter 𝔱 ≤ 𝔱 := by
  obtain ⟨𝔱, a, m⟩ := exists_maximal_ge_of_wellFoundedGT (fun A => A ≤ V ∧ A ≤ D.lieCenter A) W ⟨l, c⟩
  refine ⟨𝔱, a, m.1.1, m.1.2, fun z u => ?_⟩
  have k := (Submodule.span_singleton_le_iff_mem z _).2 u.2
  exact m.2 (y := 𝔱 ⊔ .span ℚ {z}) ⟨sup_le m.1.1 ((Submodule.span_singleton_le_iff_mem z _).2 u.1), sup_le (le_centralizer_comm (sup_le m.1.2 k))
    (le_centralizer_comm (sup_le (le_centralizer_comm k) ((Submodule.span_singleton_le_iff_mem z _).2 (CoordinateAgreement.mem_centralizer_span_singleton_iff.2 (ad_mulVec_self z)))))⟩ le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
theorem degreeBlock_mono2 (l : U ≤ V) : degreeBlock U ≤ degreeBlock V := span_le_of_real_mem.2 fun _ u => mem_degreeBlock2 (l u)
theorem mem_complexify_centralizer_iff {z} : z ∈ degreeBlock (D.lieCenter W) ↔ ∀ t ∈ W, monoElt D.L (hLowBound3 D.n t) z = 0 := mem_rationalSpan_iff_forall_functional.trans ⟨fun k t u => funext fun i =>
  (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun ((ad_ratToComplex t ▸ linearMap_comp_mulVec_map φ _ z :).trans (mem_centralizer_iff2.1 (k φ) t u)) i,
  fun k φ => mem_centralizer_iff2.2 fun t u => by rw [← linearMap_comp_mulVec_map, ← ad_ratToComplex, show _ *ᵥ z = 0 from k t u]; exact funext fun _ => φ.map_zero⟩
theorem height_bound_of_offdiag (h : x ∈ D.X) (m : x ∈ project2 𝔱) (h1 : ∀ t ∈ 𝔱, ∀ b ∈ W, ad D.L ℚ t *ᵥ b ∈ W) (h2 : 𝔱 ≤ D.lieCenter 𝔱) (h3 : W ⊓ D.lieCenter 𝔱 ≤ 𝔱) :
    IsCartanLike D.L (degreeBlock W) (degreeBlock 𝔱) :=
  ⟨fun t u => ⟨bracket_mem_complexSpan h1 t u, fun _ v => forall_mem_degreeBlock (S := ⊥) (mem_complexify_centralizer_iff.1 (degreeBlock_mono2 h2 v)) t u⟩, fun _ u k => degreeBlock_mono2 h3 (complexSpan_inf.ge
    ⟨u, mem_complexify_centralizer_iff.2 fun t v => lie_eq_zero_of_lie_lie_eq_zero h (mem_realSpan_centralizer_iff.1 (cast_mem_realSpan (h2 v)) x m) (k _ (mem_degreeBlock2 v))⟩)⟩
theorem lo_top_of_self_centralizing (h : x ∈ D.X) (m : x ∈ project2 𝔱) (h2 : 𝔱 ≤ D.lieCenter 𝔱) (h3 : ⊤ ⊓ D.lieCenter 𝔱 ≤ 𝔱) : IsCartanLike D.L ⊤ (degreeBlock 𝔱) :=
  (eq_top_iff.2 fun x _ => Top.U.mem_degreeBlock_top x : degreeBlock (⊤ : RationalSubspace D.n) = ⊤) ▸ height_bound_of_offdiag h m (fun _ _ _ _ => trivial) h2 h3
theorem mem_span_endomorphism_algebra {X : SquareMatrix D.n ℂ} (h : X ∈ adCentralizer D.L ℂ) : X ∈ Submodule.span ℂ (hMem8 '' PureShimura2.W.boundedIntegralGeneratorData D) := by
  let r := fun (K : Type) [Field K] => (⟨⟨fun v => of fun i j => v (finProdFinEquiv (i, j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    Vec2 (D.n * D.n) K →ₗ[K] SquareMatrix D.n K)
  obtain ⟨v, rfl⟩ : ∃ v, r ℂ v = X := ⟨fun k => X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, Matrix.ext fun i j =>
    congrArg (fun p : _ × _ => X p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, j))⟩
  refine (span_le_of_real_mem (W := (adCentralizer D.L ℚ).toSubmodule.comap (r ℚ)) (S := (Submodule.span ℂ (hMem8 '' PureShimura2.W.boundedIntegralGeneratorData D)).comap (r ℂ))).2
    (fun a u => Submodule.subset_span ⟨r ℚ a, mem_centralizer_iff3.1 u, rfl⟩) (mem_rationalSpan_iff_forall_functional.2 fun φ => show (r ℂ v).map φ ∈ adCentralizer D.L ℚ from ?_)
  generalize r ℂ v = X at h
  exact mem_centralizer_iff3.2 fun a => Matrix.ext fun i j => by
    simpa only [ad_ratToComplex, mul_apply, map_apply, map_sum, mul_comm (X _ _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm (φ _)]
      using congrArg φ (congrFun₂ (mem_centralizer_iff3.1 h (hLowBound3 D.n a)) i j)
theorem exists_idempotent_projection (s : hasBoundedSpanningSet D.L (degreeBlock (toFamily2 D U))) (h : RestIndex D.L (degreeBlock (toFamily2 D U)) e) : ∃ ε, RestIndex D.L ⊤ ε ∧ ε * e = e ∧
    ε ∈ Submodule.span ℂ (hMem8 '' PureShimura2.W.boundedIntegralGeneratorData D) ∧ ∀ ω ∈ PureShimura2.W.boundedIntegralGeneratorData D, ∃ z : ℂ, ε * hMem8 ω = z • ε := by
  obtain ⟨T, -, t1, t2⟩ := s.top.exists_scaled_trace_projection
  obtain ⟨x, x1, hSumNe⟩ := h.ex
  obtain ⟨ε, u, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((t2 x trivial).trans_ne hSumNe)
  have f := (t1 ε).1 u
  have c : ε ∈ adCentralizer D.L ℂ := mem_centralizer_iff3.2 fun a => ext_iff_mulVec.2 fun b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact f.mul_eq_smul_one_of_reverse s.top (fun _ _ => trivial) b
  obtain ⟨z, k, -⟩ := h.lieCenter s c fun a v => (Submodule.span_le (p := (degreeBlock (toFamily2 D U)).comap ((mulVecBilin ℂ ℂ).flip a))).2
    (Set.image_subset_iff.2 fun _ w => complex_commutant_preserves_span (mem_centralizer_iff3.2 w) a v) (mem_span_endomorphism_algebra c)
  have z0 : z ≠ 0 := fun q => d (by rw [← x1, mulVec_mulVec, k, q, zero_smul, zero_mulVec])
  refine ⟨ε, f, smul_right_injective _ z0 (show z • _ = z • e by rw [← mul_smul_comm, ← k, ← mul_assoc, f.id]), mem_span_endomorphism_algebra c,
    fun ω w => (f.lieCenter s.top (ω := hMem8 ω) (ratCastMatrix_mem_adCentralizer (mem_centralizer_iff3.2 w)) fun _ _ => trivial).imp fun _ => And.right⟩
theorem third_joint_of_generation_and_bounds (h : x ∈ D.X) (m : x ∈ project2 𝔱) (σ : ℂ ≃+* ℂ) : σ ∘ (-I • permutationTags x) ∈ degreeBlock 𝔱 ∧ ∀ y, monoElt D.L (σ ∘ (-I • permutationTags x))
    (monoElt D.L (σ ∘ (-I • permutationTags x)) (monoElt D.L (σ ∘ (-I • permutationTags x)) y)) = monoElt D.L (σ ∘ (-I • permutationTags x)) y :=
  ⟨ringEquiv_mem_complexSpan σ (Submodule.smul_mem _ _ (complexify_mem_iff_mem_real m)), forall_of_forall_conj σ fun y => by
    simp only [monoElt, ← galois_ad_mulVec]
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', ad_smul, smul_pow, ad_complex_cube (PrimeFiltrationFamily.mem_period_points_of_mem_domain h), smul_neg, ← neg_smul,
      show -(-I) ^ 3 = -I by rw [neg_pow, I_pow_three]; ring]⟩

theorem main_of_lie_inputs (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (frameworkInput : F.SpecialPointCountabilityAndDensity) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) (S : Scheme2) : ExtImpliesTorusDecomposition S := fun X D U y ex => by
  have s := semisimple_commutantSpan minLie ex.1
  have key := fun e ε V x 𝔱 hIdeal3 (h : RestIndex D.L (degreeBlock (toFamily2 D U)) e) (h₀ : RestIndex D.L ⊤ ε) (hIdem4 : ε * e = e) (a : D.IsAdmissibleExtension V y)
    (o : ∀ a ∈ V, ∀ b ∈ toFamily2 D U, ad D.L ℚ a *ᵥ b ∈ toFamily2 D U) (w : x ∈ D.subspaceSlice V y) (m : x ∈ project2 hIdeal3) (l : hIdeal3 ≤ 𝔱) (l' : hIdeal3 ≤ V)
    (c1 : 𝔱 ≤ D.lieCenter 𝔱) (c2 : ⊤ ⊓ D.lieCenter 𝔱 ≤ 𝔱) (finiteness_branch_of_auxiliary_results : toFamily2 D U ⊓ D.lieCenter hIdeal3 ≤ hIdeal3) =>
    even_weight_space_dichotomy X.lie.2.2.2.2.2.1 X.lie.2.2.1 s h h₀ hIdem4 (lo_top_of_self_centralizing w.1 (realSpan_le_realSpan_iff.2 l m) c1 c2) (height_bound_of_offdiag w.1 m (fun t u => o t (l' u))
      (l.trans (le_centralizer_comm (l.trans c1))) finiteness_branch_of_auxiliary_results) (degreeBlock_mono2 l) (third_joint_of_generation_and_bounds w.1 m) fun ι _ _ R r1 r2 hR3 => LinearMap.ext fun b =>
        have ho : IsLieRepresentation D.L R (degreeBlock V) := fun a u b _ => r2 a (bracket_mem_complexSpan o a u) b
        (h.jet_block_map_eq_top s b).elim fun c k => by
          rw [← r1, ← k.2, r1]
          exact rep_eq_zero_of_le X overflow_le_bucket_capacity energyBounds minLie on ex (ex.2.1.trans (partner_le2 a)) ho
            (AuxiliaryBounds.move a w ho fun σ => (hR3 σ).imp fun _ u => ⟨u.1, fun b _ => u.2 b⟩) c k.1
  refine ⟨?_, fun e V x 𝔱 f a o w t c l => ?_⟩
  · have n := commutantSpan_preserves_admissible ex.1.1
    have a := commutatorPreimage_admissible n
    obtain ⟨x, w, cm⟩ := closure_nonempty_iff.1 ⟨y, (frameworkInput D).2.2 _ y a⟩
    obtain ⟨hIdeal3, a1, a2, a3, hA4⟩ := exists_self_centralizing_between (partner_le2 ⟨w.1, a.2.1, sub_add_cancel x y ▸ add_mem w.2 a.2.2⟩) fun z v =>
      mem_centralizer_iff2.2 fun b u => cm.2.le (Submodule.subset_span ⟨b, u, z, v, rfl⟩)
    obtain ⟨𝔱, hScaledLe, -, hFirstCard, hCostLe⟩ := exists_self_centralizing_between le_top a3
    have m := realSpan_le_realSpan_iff.2 a1 (admissible_minimal_subspace w.1).2.2
    obtain ⟨k, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (toFamily2 D U ⊓ hIdeal3))
    obtain ⟨c, -, hc⟩ := gen w.1 hg fun b u => mem_realSpan_centralizer_iff.1 (cast_mem_realSpan (a3 u.2)) x m
    obtain ⟨c1, c2⟩ := hc _ rfl
    obtain ⟨T, -, t1, t2⟩ := s.exists_scaled_trace_projection
    refine ⟨_, c1.1, fun b u => commutatorPreimage_le_sup_centralizer n (mem_commutatorPreimage_iff.2 fun d v => complexify_mem_iff.1 ?_)⟩
    rw [ratToComplex_ad_mulVec, ← t2 _ (mem_degreeBlock2 v), mulVec_sum]
    refine sum_mem fun e f => ?_
    replace f := (t1 e).1 f
    obtain ⟨ε, e1, e2, -⟩ := exists_idempotent_projection s f
    obtain ⟨_, ⟨p, rfl⟩, q, hqDefinable, hqFormula⟩ := Submodule.mem_sup.1 ((key e ε _ x 𝔱 hIdeal3 f e1 e2 a (fun _ => mem_commutatorPreimage_iff.1) w m hScaledLe a2 hFirstCard hCostLe
      fun z v => hA4 ⟨mem_commutatorPreimage_iff.2 (n.2.1 z v.1), v.2⟩).1 (hLowBound3 D.n b) fun t v v' => forall_mem_degreeBlock (S := ⊥) (fun z k => (ratToComplex_ad_mulVec z b).symm.trans (by
        rw [c2 z k (mem_centralizer_iff2.1 (a3 c1.2) z k.2) b u, map_zero])) t (complexSpan_inf.ge ⟨v' ▸ f.le t, v⟩))
    rw [← hqFormula, ad_add, add_mulVec, ad_mul_vec_antisymm q, show ad D.L ℂ (e *ᵥ hLowBound3 D.n d) *ᵥ q = 0 from (Submodule.mem_iInf _).1
      ((Submodule.mem_iInf _).1 hqDefinable _) ⟨_, rfl⟩, neg_zero, add_zero]
    exact s.sub _ (f.le _) _ (f.le _)
  · obtain ⟨ε, e1, e2, hErr, hProj⟩ := exists_idempotent_projection s (localRelation_iff_minimalProjector.1 f)
    obtain ⟨-, hKey2, σ, ν, hKey5⟩ := key e ε V x 𝔱 𝔱 (localRelation_iff_minimalProjector.1 f) e1 e2 a o w t.2.2 le_rfl l c.ge (inf_le_right.trans c.le)
      (inf_le_right.trans c.le)
    exact ⟨hKey2, ε, σ, _, ν, e1.id, e2, hErr, hProj, rfl, hKey5⟩

end PureShimura2.GeometricPointStabilizers.R
