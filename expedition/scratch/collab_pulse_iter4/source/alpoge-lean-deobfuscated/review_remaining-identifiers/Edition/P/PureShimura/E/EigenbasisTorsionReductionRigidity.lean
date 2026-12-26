/- Reading edition
Proves eigenvector lemmas for complex matrices, including additivity of adjoint
eigenvalues and uniqueness in simple eigenbases, and uses them to establish the torsion
reduction rigidity statement for maximal admissible tori.
-/

import Mathlib
import P.PureShimura.F.FrobeniusWeightHypothesisStatements
import P.PureShimura.G.GaloisActionOnRationalTori
import P.PureShimura.C.CartanWeightBasesAndKillingForm
import P.PureShimura.R.RootMultiplicativeCharacters
import P.PureShimura.G.GaloisRestrictionAndFrobeniusRoots
import P.PureShimura.A.AdjointEquivarianceAndIsometryRoots

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Polynomial

section ErrorEstimates
variable {n : ℕ}

theorem aeval_mulVec_eigen5 {M : SquareMatrix n ℂ} {w : Fin n → ℂ} {μ : ℂ} (h : M *ᵥ w = μ • w) (P : ℂ[X]) :
    aeval M P *ᵥ w = aeval μ P • w := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Matrix.add_mulVec, hp, hq, add_smul]
  | monomial k c =>
    have hk : M ^ k *ᵥ w = μ ^ k • w := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, pow_succ', mul_smul]
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hk, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_assoc]

theorem ad_eigen_add (L : LieLattice2 n) {z u v : Fin n → ℂ} {l m : ℂ} (hu : ad L ℂ z *ᵥ u = l • u)
    (hWitness : ad L ℂ z *ᵥ v = m • v) : ad L ℂ z *ᵥ (ad L ℂ u *ᵥ v) = (l + m) • (ad L ℂ u *ᵥ v) := by
  rw [PureShimura2.L.base_scale_input, hu, hWitness, PureShimura2.L.ad_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, add_smul]

theorem ringEquiv_comp_mulVec (σ : ℂ ≃+* ℂ) (M : SquareMatrix n ℚ) (z : Fin n → ℂ) :
    σ ∘ (M.map (algebraMap ℚ ℂ) *ᵥ z) = M.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ z) := by
  funext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem eigenvalue_mem_roots (M : SquareMatrix n ℚ) {μ : ℂ} {z : Fin n → ℂ} (hz : z ≠ 0) (h : M.map (algebraMap ℚ ℂ) *ᵥ z = μ • z) :
    μ ∈ minpolyRootSet M := by
  have m0 := minpoly.ne_zero (isIntegral_rat_matrix M)
  have e1 := aeval_mulVec_eigen3 h (minpoly ℚ M)
  rw [← aeval_map_algebraMap5, minpoly.aeval, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec] at e1
  exact mem_rootSet.2 ⟨m0, by by_contra hNonzero; exact hz ((smul_eq_zero.1 e1.symm).resolve_left hNonzero)⟩

theorem exists_eigenvector2 (M : SquareMatrix n ℚ) {μ : ℂ} (hμ : μ ∈ minpolyRootSet M) : ∃ z : Fin n → ℂ, z ≠ 0 ∧ M.map (algebraMap ℚ ℂ) *ᵥ z = μ • z := by
  have hb' := (mem_rootSet.1 hμ).2
  have hch : eval μ ((M.map (algebraMap ℚ ℂ)).charpoly) = 0 := by
    rw [Matrix.charpoly_map, eval_map_algebraMap]
    obtain ⟨g, hg⟩ := Matrix.minpoly_dvd_charpoly M
    rw [hg, map_mul, hb', zero_mul]
  rw [Matrix.eval_charpoly] at hch
  obtain ⟨v, hvNe4, hWitness⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hch
  refine ⟨v, hvNe4, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hWitness
  rw [← hWitness]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem eigenvalue_eq_of_repr_ne_zero2 {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M : SquareMatrix n ℂ} {lam : I → ℂ}
    (hB : ∀ j, M *ᵥ B j = lam j • B j) {μ : ℂ} {z : Fin n → ℂ} (hz : M *ᵥ z = μ • z) :
    ∀ j, B.repr z j ≠ 0 → lam j = μ := by
  have h1 : M *ᵥ z = ∑ k, (B.repr z k * lam k) • B k := by
    conv_lhs => rw [← B.sum_repr z]
    rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hB, smul_smul]
  have h2 : μ • z = ∑ k, (B.repr z k * μ) • B k := by
    conv_lhs => rw [← B.sum_repr z]
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_comm]
  have h3 : ∑ k, (B.repr z k * (lam k - μ)) • B k = 0 := by
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
    rw [← h1, ← h2, hz, sub_self]
  intro j hj
  have := Fintype.linearIndependent_iff.1 B.linearIndependent _ h3 j
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hj)

theorem eigenvector_eq_repr_smul {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M : SquareMatrix n ℂ} {lam : I → ℂ}
    (hB : ∀ j, M *ᵥ B j = lam j • B j) {j : I} (hj : ∀ k, lam k = lam j → k = j) {z : Fin n → ℂ}
    (hz : M *ᵥ z = lam j • z) : z = B.repr z j • B j := by
  have hc := eigenvalue_eq_of_repr_ne_zero2 B hB hz
  conv_lhs => rw [← B.sum_repr z]
  rw [Finset.sum_eq_single j]
  · intro k _ hk
    by_cases h : B.repr z k = 0
    · rw [h, zero_smul]
    · exact absurd (hj k (hc k h)) hk
  · simp

theorem aeval_fixes_kernel {A : SquareMatrix n ℚ} {P : ℚ[X]} (hEvalZero50 : aeval (0 : ℚ) P = 1) {R : Type} [Field R] [Algebra ℚ R]
    {w : Fin n → R} (hw : A.map (algebraMap ℚ R) *ᵥ w = 0) : (aeval A P).map (algebraMap ℚ R) *ᵥ w = w := by
  rw [aeval_map_algebraMap5, aeval_mulVec_eigen3 (μ := (0 : R)) (by rw [hw, zero_smul]) P, ← map_zero (algebraMap ℚ R),
    aeval_algebraMap_apply, hEvalZero50, map_one, one_smul]

theorem matrix_eq_of_basis {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M N : SquareMatrix n ℂ}
    (h : ∀ j, M *ᵥ B j = N *ᵥ B j) : M = N :=
  Matrix.toLin'.injective (B.ext fun j => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

end ErrorEstimates

theorem torsion_reduction_rigidity_holds : TorsionReductionRigidity := by
  classical
  intro D 𝔱 x hmax
  obtain ⟨⟨hx, hsub, hxr⟩, hMaximal⟩ := hmax
  by_cases hn : D.n = 0
  · haveI : IsEmpty (Fin D.n) := by rw [hn]; exact Fin.isEmpty'
    have hVecUnique : ∀ (R : Type) (u v : Fin D.n → R), u = v := fun _ u v => funext fun i => isEmptyElim i
    have hMatrixUnique : ∀ (R : Type) (u v : SquareMatrix D.n R), u = v := fun _ u v => Matrix.ext fun i => isEmptyElim i
    refine ⟨1, ⟨⟨⟨fun a => hMatrixUnique _ _ _, fun y hy => by rwa [hVecUnique ℝ (_ *ᵥ y) y]⟩, by simp, fun a _ => hVecUnique _ _ _⟩,
      fun a _ => by rw [hVecUnique ℚ a 0]; exact 𝔱.zero_mem, ?_, by omega⟩,
      fun δ _ => ⟨0, hMatrixUnique _ _ _⟩, ⟨0, hMatrixUnique _ _ _⟩⟩
    exact separable_one.of_dvd (minpoly.dvd ℚ _ (hMatrixUnique _ _ _))
  have hxp : x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hx
  have hab : ∀ t ∈ 𝔱, ∀ u ∈ 𝔱, ad D.L ℚ t *ᵥ u = 0 := fun t ht u hu => (hMaximal u).1 hu t ht
  have ty : ∀ t ∈ 𝔱, ad D.L ℝ (countable_algebraicClosure_rat t) *ᵥ x = 0 := fun t u => PureShimura2.L.ad_mulVec_mem_of_generators (W := ⊥) (fun y v => by
    rw [PureShimura2.L.ad_cast_mulVec_cast, hab t u y v]; exact funext fun _ => Rat.cast_zero) x hxr
  have sk := fun t u (z : Vec2 D.n ℂ) (l : ℂ) =>
    PureShimura2.LT.fiberPerm (x := z) (l := l) hxp ((PureShimura2.L.ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← PureShimura2.LT.ratToComplex_eq_ofReal] at sk
  set H₀ : Submodule ℂ (Vec2 D.n ℂ) := Submodule.span ℂ (PureShimura2.LT.hLowBound3 D.n '' (𝔱 : Set (Vec2 D.n ℚ))) with hHeightEq
  have hc : ∀ z, z ∈ H₀ ↔ ∀ t ∈ 𝔱, ad D.L ℂ (PureShimura2.LT.hLowBound3 D.n t) *ᵥ z = 0 := fun z =>
    (PureShimura2.L.mem_span_iff_functionals (R := ℂ)).trans ⟨fun k t u => funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1
      fun φ => congrFun ((PureShimura2.LT.ad_ratToComplex (L := D.L) t ▸ PureShimura2.L.linearMap_comp_mulVec_map φ _ z :).trans ((hMaximal _).1 (k φ) t u)) i,
      fun k φ => (hMaximal _).2 fun t u => by
        rw [← PureShimura2.L.linearMap_comp_mulVec_map, ← PureShimura2.LT.ad_ratToComplex, k t u]; exact funext fun _ => φ.map_zero⟩
  have hAdAnnihilates : ∀ z, z ∈ H₀ → ∀ u ∈ H₀, ad D.L ℂ u *ᵥ z = 0 := by
    intro z hz u hu
    have k := (hc z).1 hz
    rw [hHeightEq] at hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨t, ht, rfl⟩ := hu; exact k t ht
    | zero => rw [PureShimura2.L.ad_zero, Matrix.zero_mulVec]
    | add u v _ _ hu hWitness => rw [PureShimura2.L.ad_add, Matrix.add_mulVec, hu, hWitness, add_zero]
    | smul c u _ hu => rw [PureShimura2.L.ad_smul, Matrix.smul_mulVec, hu, smul_zero]
  have hAdZeroOnH : ∀ u ∈ H₀, ∀ v ∈ H₀, ad D.L ℂ u *ᵥ v = 0 := fun u hu v hWitness => hAdAnnihilates v hWitness u hu
  have ha' : ∀ y, (∀ u ∈ H₀, ad D.L ℂ u *ᵥ (ad D.L ℂ u *ᵥ y) = 0) → y ∈ H₀ := fun y k =>
    (hc y).2 fun t u => (sk t u y 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩))
  have hxH : permutationTags x ∈ H₀ := (hc _).2 fun t u => by
    rw [PureShimura2.LT.ratToComplex_eq_ofReal, PureShimura2.L.ad_complexify, ← PureShimura2.L.complexify_mulVec2, ty t u]; exact funext fun _ => Complex.ofReal_zero
  have hCastEqZero : ∀ v : Vec2 D.n ℚ, PureShimura2.LT.hLowBound3 D.n v = 0 → v = 0 := fun v h => funext fun i => by
    have := congrFun h i; simpa [PureShimura2.LT.hLowBound3] using this
  have hFixesComplexSpan : ∀ δ : SquareMatrix D.n ℚ, (∀ t ∈ 𝔱, δ *ᵥ t = t) → ∀ z ∈ H₀, δ.map (algebraMap ℚ ℂ) *ᵥ z = z := by
    intro δ hδ z hz
    rw [hHeightEq] at hz
    induction hz using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨t, ht, rfl⟩ := hu
      calc _ = PureShimura2.LT.hLowBound3 D.n (δ *ᵥ t) := funext fun i => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ t i).symm
        _ = _ := by rw [hδ t ht]
    | zero => rw [Matrix.mulVec_zero]
    | add u v _ _ hu hWitness => rw [Matrix.mulVec_add, hu, hWitness]
    | smul c u _ hu => rw [Matrix.mulVec_smul, hu]
  letI := PureShimura2.LT.hModLoc D.L ℂ
  letI := PureShimura2.LT.la D.L ℂ
  haveI : LieAlgebra.IsKilling ℂ (Vec2 D.n ℂ) := PureShimura2.LT.isKilling_of_period D.L ℂ hxp
  let H : LieSubalgebra ℂ (Vec2 D.n ℂ) :=
    { toSubmodule := H₀
      lie_mem' := fun {u v} hu hWitness => by
        show ad D.L ℂ u *ᵥ v ∈ H₀
        rw [hAdZeroOnH u hu v hWitness]; exact H₀.zero_mem }
  haveI : IsLieAbelian H := ⟨fun u v => Subtype.ext (hAdZeroOnH _ u.2 _ v.2)⟩
  haveI : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => ha' y fun u k =>
    hAdZeroOnH u k _ ((LieSubalgebra.mem_normalizer_iff' H y).1 m u k)) H.le_normalizer⟩
  haveI : IsAddTorsionFree (Vec2 D.n ℂ) := .of_isTorsionFree ℂ _
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (LieAlgebra.Basis ι H) :=
    ⟨_, inferInstance, (LieAlgebra.exists_basis_of_base (LieAlgebra.IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  obtain ⟨I, _, B, w, W⟩ := PureShimura2.LT.exists_weightBasis b

  choose α hα using fun k => LinearMap.exists_extend (p := H.toSubmodule) (b.baseSupp k)
  replace hα : ∀ k (h : H), b.baseSupp k h = α k h := fun k h => (LinearMap.congr_fun (hα k) h).symm
  set V : Finset (ι → ℤ) := ((Finset.univ ×ˢ Finset.univ).image (fun p : I × I => w p.1 - w p.2) ∪
    Finset.univ.image w).filter (· ≠ 0) with hV
  let f : (ι → ℤ) → (Vec2 D.n ℂ →ₗ[ℂ] ℂ) := fun v => ∑ k, ((v k : ℤ) : ℂ) • α k
  let g : (ι → ℤ) → (𝔱 →ₗ[ℚ] ℂ) := fun v => ((f v).restrictScalars ℚ) ∘ₗ (PureShimura2.LT.hLowBound3 D.n) ∘ₗ 𝔱.subtype
  have hfv : ∀ v z, f v z = ∑ k, ((v k : ℤ) : ℂ) * α k z := fun v z => by
    simp [f, LinearMap.sum_apply]
  have hg : ∀ v ∈ V, LinearMap.ker (g v) ≠ ⊤ := by
    intro v hWitness htop
    have hvNe4 : v ≠ 0 := (Finset.mem_filter.1 hWitness).2
    obtain ⟨h, hh⟩ := PureShimura2.LT.exists_cartan_with_root_values b (fun k => ((v k : ℤ) : ℂ))
    have hFZeroOnH : ∀ z ∈ H₀, f v z = 0 := by
      intro z hz
      rw [hHeightEq] at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨t, ht, rfl⟩ := hz
        exact LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top : (⟨t, ht⟩ : 𝔱) ∈ LinearMap.ker (g v))
      | zero => exact map_zero _
      | add u v' _ _ hu hv' => rw [map_add, hu, hv', add_zero]
      | smul c u _ hu => rw [map_smul, hu, smul_zero]
    have e1 := hFZeroOnH h.1 h.2
    rw [hfv] at e1
    have e2 : ((∑ k, v k * v k : ℤ) : ℂ) = 0 := by
      rw [← e1]; push_cast; refine Finset.sum_congr rfl fun k _ => ?_; rw [← hα, hh]
    have e3 : ∑ k, v k * v k = 0 := by exact_mod_cast e2
    apply hvNe4; funext k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (v k))).1 e3 k (Finset.mem_univ _)
    simpa using this
  obtain ⟨a', -, ha'⟩ := Set.exists_of_ssubset (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt (K := ℚ) (M := 𝔱)
    (Finset.univ : Finset V) (fun v => LinearMap.ker (g v.1)) (fun v => hg v.1 v.2)
    (by rw [ENat.card_eq_top_of_infinite]; exact ENat.coe_lt_top _))
  have hfNe : ∀ v ∈ V, f v (PureShimura2.LT.hLowBound3 D.n a'.1) ≠ 0 := fun v hWitness h0 =>
    ha' (Set.mem_iUnion₂.2 ⟨⟨v, hWitness⟩, Finset.mem_univ _, (LinearMap.mem_ker.2 h0 : a' ∈ LinearMap.ker (g v))⟩)
  set a : Vec2 D.n ℚ := a'.1 with haDef
  have ha : a ∈ 𝔱 := a'.2
  set hA : H := ⟨PureShimura2.LT.hLowBound3 D.n a, Submodule.subset_span ⟨a, ha, rfl⟩⟩ with hhMem
  set lam : I → ℂ := fun j => ∑ k, ((w j k : ℤ) : ℂ) * b.baseSupp k hA with hLamDef3
  have hLamEq : ∀ j, lam j = f (w j) (PureShimura2.LT.hLowBound3 D.n a) := fun j => by
    rw [hfv]; exact Finset.sum_congr rfl fun k _ => by rw [hα]
  have hLamSeparatesWeights : ∀ j j', w j ≠ w j' → lam j ≠ lam j' := by
    intro j j' hNonzero heq
    have hWitness : w j - w j' ∈ V := Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, j'), by simp, rfl⟩),
      sub_ne_zero.2 hNonzero⟩
    apply hfNe _ hWitness
    have e : f (w j - w j') (PureShimura2.LT.hLowBound3 D.n a) = lam j - lam j' := by
      rw [hLamEq, hLamEq, hfv, hfv, hfv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.sub_apply, Int.cast_sub, sub_mul]
    rw [e, heq, sub_self]
  have hnz : ∀ j, w j ≠ 0 → lam j ≠ 0 := by
    intro j hNonzero heq
    have hWitness : w j ∈ V := Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩), hNonzero⟩
    exact hfNe _ hWitness (by rw [← hLamEq]; exact heq)
  have hAdBasisEigen : ∀ j, ad D.L ℂ (PureShimura2.LT.hLowBound3 D.n a) *ᵥ B j = lam j • B j := fun j => W.norm_charpoly_root_le hA j
  have hMapAd : (ad D.L ℚ a).map (algebraMap ℚ ℂ) = ad D.L ℂ (PureShimura2.LT.hLowBound3 D.n a) := (PureShimura2.LT.ad_ratToComplex a).symm
  have hMappedAdBasisEigen : ∀ j, (ad D.L ℚ a).map (algebraMap ℚ ℂ) *ᵥ B j = lam j • B j := fun j => by rw [hMapAd]; exact hAdBasisEigen j
  have hr : ∀ j, lam j ∈ minpolyRootSet (ad D.L ℚ a) := fun j => eigenvalue_mem_roots _ (B.ne_zero j) (hMappedAdBasisEigen j)

  set A := ad D.L ℚ a with hADef
  have hMinpolyNe := minpoly.ne_zero (isIntegral_rat_matrix A)
  obtain ⟨P, hPSpec, hP⟩ := PureShimura2.LinearGroup.RootMultiplicativeCharacters.ratIndicator (minpoly ℚ A) hMinpolyNe
  set δ₀ := aeval A P with hδ₀
  have hMapDeltaEval : δ₀.map (algebraMap ℚ ℂ) = aeval (A.map (algebraMap ℚ ℂ)) P := aeval_map_algebraMap5 A P
  have hDeltaBasisEigen : ∀ j, δ₀.map (algebraMap ℚ ℂ) *ᵥ B j = aeval (lam j) P • B j := fun j => by
    rw [hMapDeltaEval]; exact aeval_mulVec_eigen3 (hMappedAdBasisEigen j) P
  obtain ⟨t₀, ht₀, hTNeZero⟩ : ∃ t ∈ 𝔱, t ≠ 0 := by
    by_contra hcon; push_neg at hcon
    have i0 : Fin D.n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hm : (Pi.single i0 (1 : ℚ) : Vec2 D.n ℚ) ∈ 𝔱 := (hMaximal _).2 fun t ht => by
      rw [hcon t ht, PureShimura2.L.ad_zero, Matrix.zero_mulVec]
    have := congrFun (hcon _ hm) i0
    simp at this
  have hZeroMemSpectrum : (0 : ℂ) ∈ minpolyRootSet A := by
    refine eigenvalue_mem_roots A (z := PureShimura2.LT.hLowBound3 D.n t₀) (fun h => hTNeZero (hCastEqZero _ h)) ?_
    rw [hMapAd, ← PureShimura2.LT.ratToComplex_ad_mulVec, hab a ha t₀ ht₀, map_zero, zero_smul]
  have hP0 : aeval (0 : ℂ) P = 1 := by
    have := (hP 0 hZeroMemSpectrum).2 0 hZeroMemSpectrum (by rwa [add_zero])
    rw [add_zero] at this
    exact (mul_eq_left₀ (hP 0 hZeroMemSpectrum).1).1 this.symm
  have hEvalZero50 : aeval (0 : ℚ) P = 1 := by
    apply (algebraMap ℚ ℂ).injective
    rw [← aeval_algebraMap_apply, map_zero, hP0, map_one]
  have hDeltaIntertwinesAd : ∀ u, δ₀ * ad D.L ℚ u = ad D.L ℚ (δ₀ *ᵥ u) * δ₀ := by
    have hF : equivarianceDefect D.L (δ₀.map (algebraMap ℚ ℂ)) = 0 := by
      refine B.ext fun j => ?_
      rw [LinearMap.zero_apply]
      refine Matrix.toLin'.injective (B.ext fun j' => ?_)
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec, equivarianceDefect_apply, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDeltaBasisEigen, hDeltaBasisEigen, PureShimura2.L.ad_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
        smul_smul, sub_eq_zero]
      by_cases h0 : ad D.L ℂ (B j) *ᵥ B j' = 0
      · rw [h0, Matrix.mulVec_zero, smul_zero]
      have hb := ad_eigen_add D.L (hAdBasisEigen j) (hAdBasisEigen j')
      rw [← hMapAd] at hb
      rw [hMapDeltaEval, aeval_mulVec_eigen3 hb, (hP _ (hr j)).2 _ (hr j') (eigenvalue_mem_roots A h0 hb)]
    intro u
    have e := congrArg (fun F => F (fun i => algebraMap ℚ ℂ (u i))) hF
    simp only [equivarianceDefect_apply, LinearMap.zero_apply, sub_eq_zero] at e
    rw [← ad_map_ringHom2,
      show (δ₀.map (algebraMap ℚ ℂ)) *ᵥ (fun i => algebraMap ℚ ℂ (u i)) =
        fun i => algebraMap ℚ ℂ ((δ₀ *ᵥ u) i) from
        funext fun k => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ₀ u k).symm,
      ← ad_map_ringHom2, ← Matrix.map_mul, ← Matrix.map_mul] at e
    exact Matrix.map_injective (algebraMap ℚ ℂ).injective e
  have hDeltaDetNeZero : δ₀.det ≠ 0 := aeval_det_ne_zero_of_roots fun b hb => (hP b hb).1
  have hAx : A.map (algebraMap ℚ ℝ) *ᵥ x = 0 := by
    rw [ad_map_ringHom2]
    have : (fun i => algebraMap ℚ ℝ (a i)) = countable_algebraicClosure_rat a := funext fun i => by simp [countable_algebraicClosure_rat]
    rw [this]; exact ty a ha
  have hfx : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by rw [ratCast_map_eq_algebraMap]; exact aeval_fixes_kernel hEvalZero50 hAx
  have hDeltaFixesT2 : ∀ t ∈ 𝔱, δ₀ *ᵥ t = t := fun t ht => by
    have := aeval_fixes_kernel (R := ℚ) (w := t) hEvalZero50 (by simpa using hab a ha t ht)
    simpa using this
  have hDeltaMem : LatticeModel.isFixedTorusConjugate D 𝔱 δ₀ := ⟨(equivariant_basis_change_of_fixed D hx hDeltaIntertwinesAd hDeltaDetNeZero hfx).2.2, hDeltaDetNeZero, hDeltaFixesT2⟩
  have hMinpolySeparable : (minpoly ℚ δ₀).Separable := (fixing_endomorphism_properties_hold D x hx δ₀ hDeltaIntertwinesAd hDeltaDetNeZero hfx).2.1
  have hwl : ∀ j j', lam j = lam j' → w j = w j' := fun j j' h => by
    by_contra hNonzero; exact hLamSeparatesWeights j j' hNonzero h
  have hPl : ∀ j j', aeval (lam j) P = aeval (lam j') P → w j = w j' := fun j j' h => hwl j j' (hPSpec (hr j) (hr j') h)
  have hEvalMemSpectrum : ∀ j, aeval (lam j) P ∈ minpolyRootSet δ₀ := fun j => eigenvalue_mem_roots δ₀ (B.ne_zero j) (hDeltaBasisEigen j)
  have hFixedMemT : ∀ v, δ₀ *ᵥ v = v → v ∈ 𝔱 := by
    intro v hWitness
    have hvc : δ₀.map (algebraMap ℚ ℂ) *ᵥ PureShimura2.LT.hLowBound3 D.n v = (1 : ℂ) • PureShimura2.LT.hLowBound3 D.n v := by
      rw [one_smul]
      calc _ = PureShimura2.LT.hLowBound3 D.n (δ₀ *ᵥ v) := funext fun i => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ₀ v i).symm
        _ = _ := by rw [hWitness]
    have hFixedBasisCoeffs := eigenvalue_eq_of_repr_ne_zero2 B hDeltaBasisEigen hvc
    have hmem : PureShimura2.LT.hLowBound3 D.n v ∈ H₀ := by
      rw [← B.sum_repr (PureShimura2.LT.hLowBound3 D.n v)]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases h : B.repr (PureShimura2.LT.hLowBound3 D.n v) j = 0
      · rw [h, zero_smul]; exact H₀.zero_mem
      · have e1 : aeval (lam j) P = aeval (0 : ℂ) P := by rw [hFixedBasisCoeffs j h, hP0]
        have e2 : lam j = 0 := hPSpec (hr j) hZeroMemSpectrum e1
        have e3 : w j = 0 := by by_contra hw; exact hnz j hw e2
        exact H₀.smul_mem _ (W.tor j e3)
    refine (hMaximal v).2 fun t ht => hCastEqZero _ ?_
    rw [PureShimura2.LT.ratToComplex_ad_mulVec]; exact (hc _).1 hmem t ht
  have hDimLeDegreeAddRank : D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 := by
    have hI : Fintype.card I = D.n := by rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
    have hz := W.card
    have hrk := PureShimura2.LT.finrank_cartan_eq_card b
    have hle : Module.finrank ℂ H₀ ≤ Module.finrank ℚ 𝔱 := by
      set e := Module.finBasis ℚ 𝔱
      have hHLeSpan : H₀ ≤ Submodule.span ℂ (Set.range fun i => PureShimura2.LT.hLowBound3 D.n (e i : Vec2 D.n ℚ)) := by
        rw [hHeightEq, Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        have ht' : t = ∑ i, e.repr ⟨t, ht⟩ i • (e i : Vec2 D.n ℚ) := by
          have := congrArg Subtype.val (e.sum_repr ⟨t, ht⟩)
          simp only [Submodule.coe_sum, Submodule.coe_smul] at this
          exact this.symm
        rw [ht', map_sum]
        exact Submodule.sum_mem _ fun i _ => by
          rw [map_smul]; exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      calc Module.finrank ℂ H₀ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => PureShimura2.LT.hLowBound3 D.n (e i : Vec2 D.n ℚ))) :=
            Submodule.finrank_mono hHLeSpan
        _ ≤ Fintype.card (Fin (Module.finrank ℚ 𝔱)) := finrank_range_le_card _
        _ = _ := Fintype.card_fin _
    have hH : Module.finrank ℂ H.toSubmodule = Module.finrank ℂ H₀ := rfl
    have hCardPos : 0 < Fintype.card ι := by
      rw [← hrk, hH]
      exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, Submodule.subset_span ⟨t₀, ht₀, rfl⟩⟩,
        fun h => hTNeZero (hCastEqZero _ (congrArg Subtype.val h))⟩
    obtain ⟨j₀, hWeightZero⟩ : ∃ j, w j = 0 := by
      by_contra hcon; push_neg at hcon
      have : (Finset.univ.filter fun j => w j = 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun j _ => hcon j
      omega
    set T := Finset.univ.filter fun j => w j ≠ 0 with hT
    have hCardSumEqDim : T.card + Fintype.card ι = D.n := by
      rw [← hz, ← hI, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hinj : Set.InjOn (fun j => aeval (lam j) P) (insert j₀ T : Finset I) := by
      intro j hj j' hj' h
      have e := hPl j j' h
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, hT, Finset.mem_filter] at hj hj'
      by_cases hw : w j = 0
      · rcases hj with rfl | hj; rcases hj' with rfl | hj'
        · rfl
        · exact absurd (e.symm.trans hw) hj'.2
        · exact absurd hw hj.2
      · exact W.inj j j' e hw
    have hsub : (insert j₀ T).image (fun j => aeval (lam j) P) ⊆ ((minpoly ℚ δ₀).aroots ℂ).toFinset := by
      intro μ hμ
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hμ
      rw [Multiset.mem_toFinset, mem_aroots]
      exact ⟨minpoly.ne_zero (isIntegral_rat_matrix δ₀), (mem_rootSet.1 (hEvalMemSpectrum j)).2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem (by simp [hT, hWeightZero])] at h1
    have h2 : ((minpoly ℚ δ₀).aroots ℂ).toFinset.card ≤ (minpoly ℚ δ₀).natDegree :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le))
    omega

  have hExistsPolyRep : ∀ δ, LatticeModel.isFixedTorusConjugate D 𝔱 δ → ∃ Q : ℚ[X], δ = aeval δ₀ Q := by
    intro δ hδ
    obtain ⟨⟨hDeltaIntertwinesAd2, -⟩, -, hDeltaFixesT⟩ := hδ
    have hDeltaCommutesA : δ * A = A * δ := by rw [hADef, hDeltaIntertwinesAd2 a, hDeltaFixesT a ha]
    have hAdCommutesDelta : ∀ z, ad D.L ℂ (PureShimura2.LT.hLowBound3 D.n a) *ᵥ (δ.map (algebraMap ℚ ℂ) *ᵥ z) =
        δ.map (algebraMap ℚ ℂ) *ᵥ (ad D.L ℂ (PureShimura2.LT.hLowBound3 D.n a) *ᵥ z) := fun z => by
      rw [← hMapAd, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, hDeltaCommutesA]
    have hact : ∀ j, ∃ c : ℂ, δ.map (algebraMap ℚ ℂ) *ᵥ B j = c • B j ∧ (w j = 0 → c = 1) := by
      intro j
      by_cases hw : w j = 0
      · exact ⟨1, by rw [one_smul]; exact hFixesComplexSpan δ hDeltaFixesT (B j) (W.tor j hw), fun _ => rfl⟩
      · refine ⟨_, eigenvector_eq_repr_smul B hAdBasisEigen (fun k hk => W.inj k j (hwl k j hk) (by rw [hwl k j hk]; exact hw)) ?_,
          fun h => absurd h hw⟩
        rw [hAdCommutesDelta, hAdBasisEigen, Matrix.mulVec_smul]
    choose c hB3 hc1 using hact
    let F : ℂ → ℂ := fun μ => if h : ∃ j, aeval (lam j) P = μ then c h.choose else 0
    have hFc : ∀ j, F (aeval (lam j) P) = c j := by
      intro j
      have h : ∃ j', aeval (lam j') P = aeval (lam j) P := ⟨j, rfl⟩
      simp only [F, dif_pos h]
      have hw := hPl _ _ h.choose_spec
      by_cases h0 : w j = 0
      · rw [hc1 _ (hw.trans h0), hc1 _ h0]
      · rw [W.inj _ _ hw (by rwa [hw])]
    have hroots : ∀ μ ∈ minpolyRootSet δ₀, ∃ j, aeval (lam j) P = μ := by
      intro μ hμ
      obtain ⟨z, hZNeZero, hz⟩ := exists_eigenvector2 δ₀ hμ
      obtain ⟨j, hj⟩ : ∃ j, B.repr z j ≠ 0 := by
        by_contra hcon; push_neg at hcon; apply hZNeZero
        rw [← B.sum_repr z]; simp [hcon]
      exact ⟨j, eigenvalue_eq_of_repr_ne_zero2 B hDeltaBasisEigen hz j hj⟩
    have hequiv : ∀ σ : IsIntegralAutomorph, ∀ μ ∈ (minpoly ℚ δ₀).rootSet ℂ, σ (F μ) = F (σ μ) := by
      intro σ μ hμ
      obtain ⟨j, rfl⟩ := hroots μ hμ
      have hSigmaBasisEigen : A.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = σ (lam j) • (σ ∘ B j) := by
        rw [← ringEquiv_comp_mulVec, hMappedAdBasisEigen j, PureShimura2.LT.galois_smul]
      have hSigmaBasisNeZero : σ ∘ B j ≠ 0 := PureShimura2.LT.map_ne_zero3 σ (B.ne_zero j)
      obtain ⟨k, hk⟩ : ∃ k, B.repr (σ ∘ B j) k ≠ 0 := by
        by_contra hcon; push_neg at hcon; apply hSigmaBasisNeZero
        rw [← B.sum_repr (σ ∘ B j)]; simp [hcon]
      have hlk : lam k = σ (lam j) := eigenvalue_eq_of_repr_ne_zero2 B hMappedAdBasisEigen hSigmaBasisEigen k hk
      rw [map_aeval_eq_aeval, ← hlk, hFc, hFc]
      by_cases hwk : w k = 0
      · have hLamKZero : lam k = 0 := by simp [hLamDef3, hwk]
        have hlj : lam j = 0 := by rw   [hLamKZero] at hlk; exact (map_eq_zero σ).1 hlk.symm
        have hWeightJZero : w j = 0 := by by_contra hw; exact hnz j hw hlj
        rw [hc1 j hWeightJZero, hc1 k hwk, map_one]
      · have hSigmaBasisScalar := eigenvector_eq_repr_smul B hMappedAdBasisEigen (j := k)
          (fun k' hk' => W.inj k' k (hwl k' k hk') (by rw [hwl k' k hk']; exact hwk)) (z := σ ∘ B j) (by rw [hlk]; exact hSigmaBasisEigen)
        have e1 : δ.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = σ (c j) • (σ ∘ B j) := by
          rw [← ringEquiv_comp_mulVec, hB3, PureShimura2.LT.galois_smul]
        have e2 : δ.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = c k • (σ ∘ B j) := by
          conv_lhs => rw [hSigmaBasisScalar]
          rw [Matrix.mulVec_smul, hB3, smul_smul, mul_comm, ← smul_smul, ← hSigmaBasisScalar]
        exact smul_left_injective ℂ hSigmaBasisNeZero (e1.symm.trans e2)
    obtain ⟨Q, hQ⟩ := lagrangeInterpolant (minpoly ℚ δ₀) F hequiv
    refine ⟨Q, Matrix.map_injective (algebraMap ℚ ℂ).injective (matrix_eq_of_basis B fun j => ?_)⟩
    show δ.map (algebraMap ℚ ℂ) *ᵥ B j = (aeval δ₀ Q).map (algebraMap ℚ ℂ) *ᵥ B j
    rw [hB3, aeval_map_algebraMap5, aeval_mulVec_eigen3 (hDeltaBasisEigen j) Q, hQ _ (hEvalMemSpectrum j), hFc]
  have hAdCommutesAdX : ∀ z, ad D.L ℂ (PureShimura2.LT.hLowBound3 D.n a) *ᵥ (ad D.L ℂ (permutationTags x) *ᵥ z) =
      ad D.L ℂ (permutationTags x) *ᵥ (ad D.L ℂ (PureShimura2.LT.hLowBound3 D.n a) *ᵥ z) := fun z => by
    rw [PureShimura2.L.base_scale_input, (hc _).1 hxH a ha, PureShimura2.L.ad_zero, Matrix.zero_mulVec, zero_add]
  have hAdXBasisEigen : ∀ j, ∃ d : ℂ, ad D.L ℂ (permutationTags x) *ᵥ B j = d • B j ∧ (w j = 0 → d = 0) := by
    intro j
    by_cases hw : w j = 0
    · exact ⟨0, by rw [zero_smul]; exact hAdZeroOnH _ hxH _ (W.tor j hw), fun _ => rfl⟩
    · exact ⟨_, eigenvector_eq_repr_smul B hAdBasisEigen (fun k hk => W.inj k j (hwl k j hk) (by rw [hwl k j hk]; exact hw))
        (by rw [hAdCommutesAdX, hAdBasisEigen, Matrix.mulVec_smul]), fun h => absurd h hw⟩
  choose d hBBound2 hdNonneg using hAdXBasisEigen
  let G : ℂ → ℂ := fun μ => if h : ∃ j, aeval (lam j) P = μ then d h.choose else 0
  have hGEvalEq : ∀ j, G (aeval (lam j) P) = d j := by
    intro j
    have h : ∃ j', aeval (lam j') P = aeval (lam j) P := ⟨j, rfl⟩
    simp only [G, dif_pos h]
    have hw := hPl _ _ h.choose_spec
    by_cases h0 : w j = 0
    · rw [hdNonneg _ (hw.trans h0), hdNonneg _ h0]
    · rw [W.inj _ _ hw (by rwa [hw])]
  set S : Finset ℂ := Finset.univ.image fun j => aeval (lam j) P
  refine ⟨δ₀, ⟨hDeltaMem, hFixedMemT, hMinpolySeparable, hDimLeDegreeAddRank⟩, hExistsPolyRep, Lagrange.interpolate S id G, ?_⟩
  have hqc : normProduct.ratMatrixToComplex δ₀ = δ₀.map (algebraMap ℚ ℂ) := by
    ext i j; show (((δ₀ i j : ℚ) : ℝ) : ℂ) = algebraMap ℚ ℂ (δ₀ i j); simp
  rw [hqc]
  refine matrix_eq_of_basis B fun j => ?_
  show ad D.L ℂ (permutationTags x) *ᵥ B j = _
  have hInterpolateAtNode := Lagrange.eval_interpolate_at_node (s := S) (v := id) G (Set.injOn_id _)
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  simp only [id] at hInterpolateAtNode
  rw [hBBound2, aeval_mulVec_eigen5 (hDeltaBasisEigen j), Polynomial.coe_aeval_eq_eval, hInterpolateAtNode, hGEvalEq]

end PureShimura2.hasTranslationInvariantSize
