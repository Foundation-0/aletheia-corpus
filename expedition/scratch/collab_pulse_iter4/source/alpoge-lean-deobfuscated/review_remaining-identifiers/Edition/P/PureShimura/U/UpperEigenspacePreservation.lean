/- Reading edition
Defines matrices that preserve the upper eigenspaces at every domain point and shows that
this class is closed under commutators. Preservation follows from Zariski-dense idempotent
conditions.
-/

import P.PureShimura.S.SpecialPointTorsionIntegrality

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.LevelBoundAlgebraic
open Matrix Complex PureShimura2.L
open NormedSpace (exp)
variable {D : Datum2} {x : Vec2 D.n ℝ} {u u' : SquareMatrix D.n ℂ}

theorem hDist7 {𝔸 E : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (l : 𝔸 →ₗ[ℝ] E) (A u : 𝔸)
    (h : ∀ t : ℝ, l (exp (t • -A) * u * exp (t • A)) = 0) : l (u * A - A * u) = 0 := by
  have d := l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_exp_smul_const (-A) (0 : ℝ)).mul_const u).fun_mul (hasDerivAt_exp_smul_const A (0 : ℝ)))
  refine (congrArg l ?_).trans (d.unique ((hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq (.of_forall h)))
  simp only [zero_smul, NormedSpace.exp_zero]
  noncomm_ring
variable (D) in
def PreservesUpper (u : SquareMatrix D.n ℂ) : Prop := ∀ x ∈ D.X, ∀ v, Upper D.L (permutationTags x) v → Upper D.L (permutationTags x) (u *ᵥ v)
open scoped Matrix.Norms.Operator in
theorem preservesUpper_commutator (h : PreservesUpper D u) (Z : Vec2 D.n ℝ) : PreservesUpper D (u * ad D.L ℂ (permutationTags Z) - ad D.L ℂ (permutationTags Z) * u) := fun x m v a => by
  refine sub_eq_zero.1 (hDist7 ((((negProj (iSmulAd D.L (permutationTags x))).mulVecLin - .id) ∘ₗ (mulVecBilin ℂ ℂ).flip v).restrictScalars ℝ) _ u
    fun t => sub_eq_zero.2 ?_)
  have e : t • ad D.L ℂ (permutationTags Z) = ad D.L ℂ (permutationTags (t • Z)) := by
    rw [show permutationTags (t • Z) = (t : ℂ) • permutationTags Z from funext fun _ => ofReal_mul _ _, ad_smul, coe_smul]
  have c : exp (ad D.L ℂ (permutationTags (t • Z))) *ᵥ permutationTags x = permutationTags (exp (ad D.L ℝ (t • Z)) *ᵥ x) := by
    rw [complexify_mulVec2, ad_complexify]
    exact congrArg (· *ᵥ permutationTags x) (NormedSpace.map_exp (ofRealHom.mapMatrix : SquareMatrix D.n ℝ →+* SquareMatrix D.n ℂ)
      (continuous_id.matrix_map continuous_ofReal) _).symm
  have i := exp_mul_exp_neg (ad D.L ℂ (permutationTags (t • Z)))
  have g := exp_ad_intertwines_ad (L := D.L) (permutationTags (t • Z))
  have k := (g.inv2 i).up (mul_eq_one_comm.1 i) (h _ (exp_ad_mem_hermitianDomain (t • Z) m) _ (c ▸ g.up i a))
  rw [← c, mulVec_mulVec (permutationTags x), mul_eq_one_comm.1 i, one_mulVec, mulVec_mulVec, mulVec_mulVec] at k
  rw [smul_neg, e]
  exact k
theorem map_filter_compl {c : Vec2 D.n ℂ} (h : PreservesUpper D (ad D.L ℂ c)) (m : x ∈ D.X) : D.complexAdjoint x *ᵥ c = 0 := by
  let N : Submodule ℂ (Vec2 D.n ℂ) :=
    { carrier := {c | PreservesUpper D (ad D.L ℂ c)}
      add_mem' := fun a b x m v k => by rw [ad_add, add_mulVec]; exact (a x m v k).add (b x m v k)
      zero_mem' := fun x m v k => by rw [ad_zero, zero_mulVec]; exact mulVec_zero _
      smul_mem' := fun s c a x m v k => by
        rw [ad_smul, smul_mulVec]; exact (mulVec_smul _ _ _).trans (congrArg (s • ·) (a x m v k)) }
  have id : ∀ c ∈ N, ∀ z, ad D.L ℂ c *ᵥ z ∈ N := fun c a z => by
    rw [pi_eq_sum_univ' z, mulVec_sum]
    refine sum_mem fun i _ => ?_
    rw [mulVec_smul, show (Pi.single i 1 : Vec2 D.n ℂ) = permutationTags (Pi.single i 1) from funext fun k => by
      simp [permutationTags, Pi.single_apply, apply_ite ofReal]]
    exact N.smul_mem _ ((congrArg (PreservesUpper D) (ad_bracket_eq_commutator c _)).mpr (preservesUpper_commutator a _))
  have p : x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ m
  have finalCost := tripotent_of_mem_period p
  have hMulVecEqISmulAd : ∀ a, iSmulAd D.L (permutationTags x) *ᵥ a = I • ad D.L ℂ (permutationTags x) *ᵥ a := fun a => smul_mulVec _ _ _
  have sk : ∀ a b, a ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ iSmulAd D.L (permutationTags x) *ᵥ b = -((iSmulAd D.L (permutationTags x) *ᵥ a) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ b) := fun a b => by
    rw [hMulVecEqISmulAd, hMulVecEqISmulAd, smul_dotProduct, killing_ad_mulVec_left, mulVec_smul, dotProduct_smul, smul_neg, neg_neg]
  have hNegEigenOrthogonal : ∀ c ∈ N, ∀ v, iSmulAd D.L (permutationTags x) *ᵥ v = -v → v ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ c = 0 := fun c a v e => by
    have k := sk (ad D.L ℂ c *ᵥ v) (permutationTags x)
    rw [Upper.wt finalCost (a x m v (by
      simp only [Upper, negProj, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg]; module)), hMulVecEqISmulAd, ad_mulVec_self, smul_zero,
      mulVec_zero, dotProduct_zero, neg_dotProduct, neg_neg, killing_ad_mulVec_left, ad_mul_vec_antisymm, mulVec_neg, dotProduct_neg, neg_neg] at k
    rw [← neg_neg (v ⬝ᵥ _), ← neg_dotProduct, ← e, ← sk, hMulVecEqISmulAd, mulVec_smul, dotProduct_smul, ← k, smul_zero]
  have nd : ∀ q, (∀ z, z ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ q = 0) → q = 0 := fun q k => eq_zero_of_mulVec_eq_zero (killing_det_ne_zero p)
    (funext fun i => (single_one_dotProduct i _).symm.trans (k _))
  have d1 : iSmulAd D.L (permutationTags x) *ᵥ c ∈ N := by
    rw [hMulVecEqISmulAd, ad_mul_vec_antisymm]; exact N.smul_mem _ (neg_mem (id c h _))
  have d2 : iSmulAd D.L (permutationTags x) *ᵥ iSmulAd D.L (permutationTags x) *ᵥ c = -(iSmulAd D.L (permutationTags x) *ᵥ c) := eq_neg_of_add_eq_zero_left (nd _ fun z => by
    rw [mulVec_add, dotProduct_add, sk, sk, sk, neg_neg, ← sub_eq_add_neg, ← sub_dotProduct]
    exact hNegEigenOrthogonal c h _ (by rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, finalCost, neg_sub, mulVec_mulVec]))
  refine (smul_eq_zero.1 ((hMulVecEqISmulAd c).symm.trans (nd _ fun z => (killing_eq_trace_ad_mul _ _).trans (isNilpotent_trace_of_isNilpotent
    ⟨2, ext_iff_mulVec.2 fun q => ?_⟩).eq_zero))).resolve_left I_ne_zero
  have r := id _ (id _ d1 q) z
  generalize iSmulAd D.L (permutationTags x) *ᵥ c = d at d2 r
  rw [pow_two, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm z (_ *ᵥ q), mulVec_neg, ad_mul_vec_antisymm d (_ *ᵥ z),
    nd (ad D.L ℂ (_ *ᵥ z) *ᵥ d) fun t => by rw [← neg_eq_zero, ← killing_ad_mulVec_left, killing_symm, hNegEigenOrthogonal _ (id _ r t) d d2]]
  simp
theorem triv (a : harm D.L u) (e : u * u' = 1) (h : PreservesUpper D u) (Z : Vec2 D.n ℝ) (m : x ∈ D.X) :
    D.complexAdjoint x *ᵥ (u *ᵥ permutationTags Z - permutationTags Z) = 0 := map_filter_compl (fun z k v b => by
  obtain ⟨w, c, rfl⟩ := (Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 (h z k))
    (Submodule.equivMapOfInjective u.mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e))
      (LinearMap.eqLocus (negProj (iSmulAd D.L (permutationTags z))).mulVecLin .id)).finrank_eq.symm).ge b
  rw [mulVecLin_apply, mulVec_mulVec, ad_sub, sub_mul, ← a]
  exact preservesUpper_commutator h Z z k w c) m
theorem preservesUpper_of_dense_subset (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) {S : Set (Vec2 D.n ℝ)} (s : S ⊆ D.X) (d : ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ x ∈ S, MvPolynomial.eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.X, MvPolynomial.eval (D.co D.y₀ x) P = 0)
    (h : ∀ x ∈ S, (1 - D.bracket2 x) * u * D.bracket2 x = 0) : PreservesUpper D u := by
  have hBaseMemX : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have k : ∀ x ∈ D.X, (∀ v, Upper D.L (permutationTags x) v → Upper D.L (permutationTags D.y₀) (quadraticExp (-ad D.L ℂ (D.co D.y₀ x)) *ᵥ v)) ∧
      (∀ v, Upper D.L (permutationTags D.y₀) v → Upper D.L (permutationTags x) (quadraticExp (ad D.L ℂ (D.co D.y₀ x)) *ᵥ v)) ∧
      quadraticExp (ad D.L ℂ (D.co D.y₀ x)) * quadraticExp (-ad D.L ℂ (D.co D.y₀ x)) = 1 := fun x m => by
    obtain ⟨c1, c2, -⟩ := ((ch D).1 _ hBaseMemX).2 x m
    have hCSpec := ((idealUnit D).2.2 _ hBaseMemX).2.1 _ c1
    have g := isAut_exp_of_ad_cube_zero hCSpec
    have i := truncExp_mul_truncExp_neg hCSpec
    have t := Upper.target_matches (tripotent_of_mem_period (connectedComponentIn_subset _ _ m)) (g.finalCost i (tripotent_of_mem_period D.mem)) (by
      rw [Upper, ← upperProj_eq]; exact c2.2)
    refine ⟨fun v a => ?_, fun v a => (t _).2 (g.up i a), i⟩
    have := (g.inv2 i).up (mul_eq_one_comm.1 i) ((t v).1 a)
    rwa [mulVec_mulVec (permutationTags D.y₀), mul_eq_one_comm.1 i, one_mulVec] at this
  intro x m v a
  obtain ⟨w, hw⟩ : ∃ w, quadraticExp (-ad D.L ℂ (D.co D.y₀ x)) *ᵥ v = w := ⟨_, rfl⟩
  have b := hw ▸ (k x m).1 v a
  obtain ⟨P, hP⟩ : ∃ P : Vec2 D.n (MvPolynomial (Fin D.n) ℂ), ∀ ξ i, MvPolynomial.eval ξ (P i) =
      (((negProj (iSmulAd D.L (permutationTags D.y₀)) - 1) * quadraticExp (-ad D.L ℂ ξ) * u * quadraticExp (ad D.L ℂ ξ)) *ᵥ w) i :=
    ⟨((negProj (iSmulAd D.L (permutationTags D.y₀)) - 1).map MvPolynomial.C * quadraticExp (-ad D.L _ MvPolynomial.X) * u.map MvPolynomial.C *
      quadraticExp (ad D.L _ MvPolynomial.X)) *ᵥ (MvPolynomial.C ∘ w), fun ξ i => by
      have e1 : ∀ M : SquareMatrix D.n ℂ, (MvPolynomial.aeval ξ).mapMatrix (M.map MvPolynomial.C) = M :=
        fun M => Matrix.ext fun i j => MvPolynomial.aeval_C _ _
      have e2 : (MvPolynomial.aeval (R := ℂ) ξ).mapMatrix (ad D.L _ MvPolynomial.X) = ad D.L ℂ ξ :=
        (SpecialPointTorsion.ad_map_ringHom (MvPolynomial.eval ξ) _).trans (congrArg _ (funext fun i => MvPolynomial.eval_X i))
      refine ((MvPolynomial.eval ξ).map_mulVec _ _ i).trans (congrFun (congrArg₂ _ ?_
        (funext fun i => MvPolynomial.eval_C _)) i)
      change (MvPolynomial.aeval (R := ℂ) ξ).mapMatrix _ = _
      simp only [map_mul, quadraticExp, map_add, map_one, map_smul, map_pow, map_neg, e1, e2]⟩
  simp only [← mulVec_mulVec, sub_mulVec, one_mulVec] at hP
  have z := (k x m).2.1 _ (sub_eq_zero.1 (funext fun i => (hP _ i).symm.trans (d _ (fun z c => (hP _ i).trans
    (congrFun (sub_eq_zero.2 ((k z (s c)).1 _ ?_)) i)) x m)))
  · rwa [← hw, mulVec_mulVec v, mulVec_mulVec, (k x m).2.2, one_mulVec, one_mulVec] at z
  have q := (k z (s c)).2.1 w b
  rw [Upper, ← upperProj_eq] at q ⊢
  have r := congrArg (· *ᵥ quadraticExp (ad D.L ℂ (D.co D.y₀ z)) *ᵥ w) (h z c)
  simp only [← mulVec_mulVec, q, sub_mulVec, one_mulVec, zero_mulVec] at r
  exact (sub_eq_zero.1 r).symm

end PureShimura2.H.LevelBoundAlgebraic
