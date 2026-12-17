/- Reading edition
Studies i·ad(c) and shows that it is tripotent at period points. Expresses the domain
projectors through it and transports upper eigenspaces under automorphisms. Proves
exponentials of nilpotent elements give automorphisms.
-/

import P.PureShimura.T.TripotentProjectorsAndTruncatedExp
import P.PureShimura.P.PeriodDomainChartSpecifications

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura2.L
open Matrix Complex Finset
variable {n : ℕ} {L : LieLattice2 n} {c c' : Fin n → ℂ} {g g' : Matrix (Fin n) (Fin n) ℂ}

variable (L) in
def iSmulAd (c : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := I • ad L ℂ c
variable (L) in
def IsNilpotentCube (c : Fin n → ℂ) : Prop := iSmulAd L c * iSmulAd L c * iSmulAd L c = iSmulAd L c
variable (L) in
def Upper (c v : Fin n → ℂ) : Prop := negProj (iSmulAd L c) *ᵥ v = v

theorem tripotent_of_mem_period {y : Fin n → ℝ} (h : y ∈ periodPoints2 L) : IsNilpotentCube L (permutationTags y) := by
  rw [IsNilpotentCube, ← pow_three', iSmulAd, smul_pow, ad_complex_cube h, I_pow_three, neg_smul_neg]
theorem iad_sq_eq_neg_ad_sq (c : Fin n → ℂ) : iSmulAd L c * iSmulAd L c = -ad L ℂ c ^ 2 := by
  rw [iSmulAd, smul_mul_smul_comm, I_mul_I, neg_one_smul, pow_two]
theorem pm_eq_lowerProj (D : Datum2) (y : Vec2 D.n ℝ) : D.pm y = posProj (iSmulAd D.L (permutationTags y)) := by
  rw [posProj, iad_sq_eq_neg_ad_sq, ← sub_eq_add_neg]; rfl
theorem upperProj_eq (D : Datum2) (y : Vec2 D.n ℝ) : D.bracket2 y = negProj (iSmulAd D.L (permutationTags y)) := by
  rw [negProj, iad_sq_eq_neg_ad_sq, ← neg_add', smul_neg, add_comm]; rfl
theorem cancelsOnSteps_iff (D : Datum2) (v : SquareMatrix D.n ℂ) (y : Vec2 D.n ℝ) : D.PreservesPeriodFlag v y ↔ PrimeFieldClosure2 (iSmulAd D.L (permutationTags y)) v := by
  rw [Datum2.PreservesPeriodFlag, pm_eq_lowerProj, upperProj_eq]; rfl
theorem ad_iad_mulVec_commutator (c w : Fin n → ℂ) : ad L ℂ (iSmulAd L c *ᵥ w) = iSmulAd L c * ad L ℂ w - ad L ℂ w * iSmulAd L c := by
  rw [iSmulAd, smul_mulVec, ad_smul, ad_bracket_eq_commutator, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem Upper.wt (h : IsNilpotentCube L c) {v : Fin n → ℂ} (u : Upper L c v) : iSmulAd L c *ᵥ v = -v := by
  conv_lhs => rw [← u, mulVec_mulVec, mul_negProj h, neg_mulVec, u]
theorem Upper.add {v w : Fin n → ℂ} (u : Upper L c v) (u' : Upper L c w) : Upper L c (v + w) := by rw [Upper, mulVec_add, u, u']
theorem Upper.sub2 {v w : Fin n → ℂ} (u : Upper L c v) (u' : Upper L c w) : Upper L c (v - w) := by rw [Upper, mulVec_sub, u, u']
theorem Upper.rel (h : IsNilpotentCube L c) (u : Upper L c (c - c')) : iSmulAd L c * iSmulAd L c' - iSmulAd L c' * iSmulAd L c = iSmulAd L c - iSmulAd L c' := by
  have e := ad_iad_mulVec_commutator (L := L) c (c - c')
  rw [u.wt h, ad_neg, ad_sub] at e
  simp only [iSmulAd] at e ⊢
  linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) I • e
theorem Upper.target_matches (h : IsNilpotentCube L c) (h' : IsNilpotentCube L c') (u : Upper L c (c - c')) (v : Fin n → ℂ) : Upper L c v ↔ Upper L c' v :=
  ⟨fun k => by rw [Upper, ← k, mulVec_mulVec, (projection_relation h (u.rel h)).2],
    fun k => by rw [Upper, ← k, mulVec_mulVec, (projection_relation h' (swapLabel (u.rel h))).2]⟩
theorem harm.scaling_zero_iff_components (a : harm L g) (e : g * g' = 1) (c : Fin n → ℂ) : iSmulAd L (g *ᵥ c) = g * iSmulAd L c * g' := by
  rw [PureShimura2.L.iSmulAd, a.ad_mulVec_eq_conj e, PureShimura2.L.iSmulAd, mul_smul_comm, smul_mul_assoc]
theorem harm.finalCost (a : harm L g) (e : g * g' = 1) (h : IsNilpotentCube L c) : IsNilpotentCube L (g *ᵥ c) := by
  rw [IsNilpotentCube, a.scaling_zero_iff_components e]; exact conj_tripotent (mul_eq_one_comm.1 e) h
theorem harm.up (a : harm L g) (e : g * g' = 1) {v : Fin n → ℂ} (u : Upper L c v) : Upper L (g *ᵥ c) (g *ᵥ v) := by
  rw [Upper, a.scaling_zero_iff_components e, negProj_conj (mul_eq_one_comm.1 e), mulVec_mulVec, mul_assoc, mul_eq_one_comm.1 e, mul_one, ← mulVec_mulVec, u]
theorem isAut_exp_of_ad_cube_zero {Z : Fin n → ℂ} (h : ad L ℂ Z ^ 3 = 0) : harm L (quadraticExp (ad L ℂ Z)) := fun x => by
  have a := congrArg (fun M => ad L ℂ (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, zero_mulVec, ad_zero, ad_bracket_eq_commutator] at a
  rw [truncExp_mul_conj h a]
  simp only [quadraticExp, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_add, ad_smul, ad_bracket_eq_commutator]
theorem eq_zero_of_real_neg_eigen {y d : Fin n → ℝ} (h : iSmulAd L (permutationTags y) *ᵥ permutationTags d = -permutationTags d) : d = 0 := funext fun i => by
  rw [iSmulAd, smul_mulVec, ad_complexify, ← complexify_mulVec2] at h
  simpa [permutationTags] using congrArg re (congrFun h i)
theorem commute_of_real_projector {A v : Matrix (Fin n) (Fin n) ℝ} (k : PrimeFieldClosure2 (I • A.map ofReal) (v.map ofReal)) : v * A = A * v := by
  let σ : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) ℂ := (starRingEnd ℂ).mapMatrix
  have s1 : ∀ M, σ ((2 : ℂ)⁻¹ • M) = (2 : ℂ)⁻¹ • σ M := fun M => by ext; simp [σ, map_ofNat]
  have s2 : σ (I • A.map ofReal) = -(I • A.map ofReal) := by ext; simp [σ]
  have hSigmaFix : σ (v.map ofReal) = v.map ofReal := by ext; simp [σ]
  have hSigmaFirst := congrArg σ k.1
  have hSigmaSecond := congrArg σ k.2
  simp only [posProj, negProj, map_mul, map_sub, map_add, map_one, map_zero, s1, s2, hSigmaFix] at hSigmaFirst hSigmaSecond
  refine Matrix.map_injective ofReal_injective (smul_right_injective _ I_ne_zero ?_)
  have m : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, (X * Y).map ofReal = X.map ofReal * Y.map ofReal := fun X Y =>
    Matrix.map_mul (f := ofRealHom)
  simp only [m]
  rw [← mul_smul_comm, ← smul_mul_assoc]
  obtain ⟨hkFirst, hkSecond⟩ := k
  generalize I • A.map ofReal = H at *
  linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) hSigmaSecond - hkFirst + hSigmaFirst - hkSecond

theorem exp_nilpotent_add (D : Datum2) (a : D.NilpotentConeData) (z z' : Fin a.m → ℂ) : D.e2 (a.coordVal (z + z')) = D.e2 (a.coordVal z) * D.e2 (a.coordVal z') := by
  have mp : ∀ y : Fin D.n → ℤ, ad D.L ℂ (fun i => y i) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ y) := fun y => by
    ext p q
    simp only [ad, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ z, ad D.L ℂ (a.coordVal z) = ∑ j, z j • (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ (a.N j)) := fun z => by
    simp only [Datum2.NilpotentConeData.coordVal, ad_sum, ad_smul, mp]
  have t : ∀ z z' thirdVec, ad D.L ℂ (a.coordVal z) * ad D.L ℂ (a.coordVal z') * ad D.L ℂ (a.coordVal thirdVec) = 0 := fun z z' thirdVec => by
    simp only [e, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, (a.stabilizer_proj_eq_of_cond_indep _ _ _).2, map_zero, smul_zero,
      sum_const_zero]
  have k : Commute (ad D.L ℂ (a.coordVal z)) (ad D.L ℂ (a.coordVal z')) := by
    rw [e, e]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map ?_ _).smul_left _).smul_right _
    exact sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, (a.stabilizer_proj_eq_of_cond_indep i j i).1, ad_zero])
  show quadraticExp _ = quadraticExp _ * quadraticExp _
  rw [← truncExp_add_of_commute k (t _ _ _) (t _ _ _)]
  simp only [e, Pi.add_apply, add_smul, sum_add_distrib]

theorem domain_automorphism_properties3 : N.domainAutomorphismProperties := fun D => by
  have finalCost : ∀ {y}, y ∈ D.X → IsNilpotentCube D.L (permutationTags y) := fun h => tripotent_of_mem_period (connectedComponentIn_subset _ _ h)
  have tr : ∀ g x y, N.movesTo D g x y ↔ y ∈ D.X ∧ Upper D.L (permutationTags y) (permutationTags y - g *ᵥ permutationTags x) := fun g x y => by
    rw [N.movesTo, upperProj_eq]; rfl
  refine ⟨fun Z h => ⟨isUnit_det_of_right_inverse (truncExp_mul_truncExp_neg h), isAut_exp_of_ad_cube_zero h⟩, exp_nilpotent_add D, fun x hx => ?_⟩
  have hAdCube : ad D.L ℝ x ^ 3 = -ad D.L ℝ x := (connectedComponentIn_subset _ _ hx).1
  refine ⟨⟨isUnit_det_of_right_inverse (involution_mul_self hAdCube), isAut_involution hAdCube⟩, fun ξ h => ?_,
    fun v k => commute_of_real_projector (by rwa [cancelsOnSteps_iff, iSmulAd, ad_complexify] at k), fun g y a t => ?_⟩
  · have e := ad_iad_mulVec_commutator (L := D.L) (permutationTags x) ξ
    rw [show iSmulAd D.L (permutationTags x) *ᵥ ξ = ξ by conv_lhs => rw [← h, mulVec_mulVec, pm_eq_lowerProj, mul_posProj (finalCost hx), ← pm_eq_lowerProj, h]] at e
    have c : _ * _ * _ = _ := finalCost hx
    exact (weight_relations (H := -iSmulAd D.L (permutationTags x)) (by linear_combination (norm := noncomm_ring) -c)
      (by linear_combination (norm := noncomm_ring) e)).2.2
  simp only [tr] at t ⊢
  have e := mul_nonsing_inv g a.1
  have a2 : harm D.L g := a.2
  have c' := a2.finalCost e (finalCost hx)
  have u := (t.2.target_matches (finalCost t.1) c' _).1 t.2
  refine ⟨fun y' t' => ?_, fun g' y' a' => and_congr_right fun hy' => ?_, fun v => ?_⟩
  · have := (((t.2.target_matches (finalCost t.1) c' _).2 ((t'.2.target_matches (finalCost t'.1) c' _).1 t'.2)).sub2 t.2).wt (finalCost t.1)
    rw [sub_sub_sub_cancel_right, show permutationTags y' - permutationTags y = permutationTags (y' - y) from funext fun i => (ofReal_sub _ _).symm] at this
    exact sub_eq_zero.1 (eq_zero_of_real_neg_eigen this)
  · have e' := mul_nonsing_inv g' a'.1
    have a3 : harm D.L g' := a'.2
    rw [← mulVec_mulVec]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := k.add ((k.target_matches (finalCost hy') (a3.finalCost e' (finalCost t.1)) _).2 (a3.up e' t.2))
      rwa [mulVec_sub, sub_add_sub_cancel] at this
    · have := k.sub2 ((k.target_matches (finalCost hy') (a3.finalCost e' c') _).2 (a3.up e' u))
      rwa [mulVec_sub, sub_sub_sub_cancel_right] at this
  · rw [cancelsOnSteps_iff, cancelsOnSteps_iff, ← preserves_conj_iff (mul_eq_one_comm.1 e) e, ← a2.scaling_zero_iff_components e]
    exact ⟨PrimeFieldClosure2.translateWitt (finalCost t.1) c' (t.2.rel (finalCost t.1)), PrimeFieldClosure2.translateWitt c' (finalCost t.1) (swapLabel (t.2.rel (finalCost t.1)))⟩

end PureShimura2.L
