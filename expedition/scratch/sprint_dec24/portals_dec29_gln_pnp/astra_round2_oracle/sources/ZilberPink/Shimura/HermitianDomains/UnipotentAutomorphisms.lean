import ZilberPink.Shimura.HermitianDomains.GradingProjectors
import ZilberPink.Shimura.Counting.Statements

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Complex Finset
variable {n : ℕ} {L : LieLat n} {c c' : Fin n → ℂ} {g g' : Matrix (Fin n) (Fin n) ℂ}

variable (L) in
def hc (c : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := I • ad L ℂ c
variable (L) in
def IsCubeEqSelfElement (c : Fin n → ℂ) : Prop := hc L c * hc L c * hc L c = hc L c
variable (L) in
def Up (c v : Fin n → ℂ) : Prop := plH (hc L c) *ᵥ v = v

theorem isCubeEqSelfElement_of_mem_pts {y : Fin n → ℝ} (h : y ∈ pts L) : IsCubeEqSelfElement L (cc y) := by
  rw [IsCubeEqSelfElement, ← pow_three', hc, smul_pow, cube_c h, I_pow_three, neg_smul_neg]
theorem hc_sq (c : Fin n → ℂ) : hc L c * hc L c = -ad L ℂ c ^ 2 := by
  rw [hc, smul_mul_smul_comm, I_mul_I, neg_one_smul, pow_two]
theorem projMinus_eq_gradingProjector (D : LieLatticeDatum) (y : CoordVector D.n ℝ) : D.pm y = pmH (hc D.L (cc y)) := by
  rw [pmH, hc_sq, ← sub_eq_add_neg]; rfl
theorem pl_eq_plH_hc (D : LieLatticeDatum) (y : CoordVector D.n ℝ) : D.pl y = plH (hc D.L (cc y)) := by
  rw [plH, hc_sq, ← neg_add', smul_neg, add_comm]; rfl
theorem keeps_iff (D : LieLatticeDatum) (v : SquareMatrix₁₁ D.n ℂ) (y : CoordVector D.n ℝ) : D.Keeps v y ↔ GradingCondition (hc D.L (cc y)) v := by
  rw [LieLatticeDatum.Keeps, projMinus_eq_gradingProjector, pl_eq_plH_hc]; rfl
theorem ad_grading_mulVec_eq_commutator (c w : Fin n → ℂ) : ad L ℂ (hc L c *ᵥ w) = hc L c * ad L ℂ w - ad L ℂ w * hc L c := by
  rw [hc, smul_mulVec, ad_smul, ad_bracket_eq_commutator, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem Up.wt (h : IsCubeEqSelfElement L c) {v : Fin n → ℂ} (u : Up L c v) : hc L c *ᵥ v = -v := by
  conv_lhs => rw [← u, mulVec_mulVec, H_pl h, neg_mulVec, u]
theorem Up.add {v w : Fin n → ℂ} (u : Up L c v) (u' : Up L c w) : Up L c (v + w) := by rw [Up, mulVec_add, u, u']
theorem Up.sub {v w : Fin n → ℂ} (u : Up L c v) (u' : Up L c w) : Up L c (v - w) := by rw [Up, mulVec_sub, u, u']
theorem Up.rel (h : IsCubeEqSelfElement L c) (u : Up L c (c - c')) : hc L c * hc L c' - hc L c' * hc L c = hc L c - hc L c' := by
  have e := ad_grading_mulVec_eq_commutator (L := L) c (c - c')
  rw [u.wt h, ad_neg, ad_sub] at e
  simp only [hc] at e ⊢
  linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) I • e
theorem Up.same (h : IsCubeEqSelfElement L c) (h' : IsCubeEqSelfElement L c') (u : Up L c (c - c')) (v : Fin n → ℂ) : Up L c v ↔ Up L c' v :=
  ⟨fun k => by rw [Up, ← k, mulVec_mulVec, (fil h (u.rel h)).2],
    fun k => by rw [Up, ← k, mulVec_mulVec, (fil h' (commutator_eq_sub_swap (u.rel h))).2]⟩
theorem PreservesBracket₂.hc (a : PreservesBracket₂ L g) (e : g * g' = 1) (c : Fin n → ℂ) : hc L (g *ᵥ c) = g * hc L c * g' := by
  rw [ShimuraZilberPink.L.hc, a.ad_eq e, ShimuraZilberPink.L.hc, mul_smul_comm, smul_mul_assoc]
theorem PreservesBracket₂.cb (a : PreservesBracket₂ L g) (e : g * g' = 1) (h : IsCubeEqSelfElement L c) : IsCubeEqSelfElement L (g *ᵥ c) := by
  rw [IsCubeEqSelfElement, a.hc e]; exact conj_cube_eq (mul_eq_one_comm.1 e) h
theorem PreservesBracket₂.up (a : PreservesBracket₂ L g) (e : g * g' = 1) {v : Fin n → ℂ} (u : Up L c v) : Up L (g *ᵥ c) (g *ᵥ v) := by
  rw [Up, a.hc e, projPlus_conj (mul_eq_one_comm.1 e), mulVec_mulVec, mul_assoc, mul_eq_one_comm.1 e, mul_one, ← mulVec_mulVec, u]
theorem preservesBracket_truncatedExp {Z : Fin n → ℂ} (h : ad L ℂ Z ^ 3 = 0) : PreservesBracket₂ L (eq2 (ad L ℂ Z)) := fun x => by
  have a := congrArg (fun M => ad L ℂ (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, zero_mulVec, ad_0, ad_bracket_eq_commutator] at a
  rw [truncatedExp_mul_eq h a]
  simp only [eq2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_add, ad_smul, ad_bracket_eq_commutator]
theorem real_zero {y d : Fin n → ℝ} (h : hc L (cc y) *ᵥ cc d = -cc d) : d = 0 := funext fun i => by
  rw [hc, smul_mulVec, ad_cc, ← cc_mul] at h
  simpa [cc] using congrArg re (congrFun h i)
theorem comm_of_real_preserves_filtration {A v : Matrix (Fin n) (Fin n) ℝ} (k : GradingCondition (I • A.map ofReal) (v.map ofReal)) : v * A = A * v := by
  let σ : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) ℂ := (starRingEnd ℂ).mapMatrix
  have s1 : ∀ M, σ ((2 : ℂ)⁻¹ • M) = (2 : ℂ)⁻¹ • σ M := fun M => by ext; simp [σ, map_ofNat]
  have s2 : σ (I • A.map ofReal) = -(I • A.map ofReal) := by ext; simp [σ]
  have s3 : σ (v.map ofReal) = v.map ofReal := by ext; simp [σ]
  have k1 := congrArg σ k.1
  have k2 := congrArg σ k.2
  simp only [pmH, plH, map_mul, map_sub, map_add, map_one, map_zero, s1, s2, s3] at k1 k2
  refine Matrix.map_injective ofReal_injective (smul_right_injective _ I_ne_zero ?_)
  have m : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, (X * Y).map ofReal = X.map ofReal * Y.map ofReal := fun X Y =>
    Matrix.map_mul (f := ofRealHom)
  simp only [m]
  rw [← mul_smul_comm, ← smul_mul_assoc]
  obtain ⟨k3, k4⟩ := k
  generalize I • A.map ofReal = H at *
  linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) k2 - k3 + k1 - k4

theorem cusp_add (D : LieLatticeDatum) (a : D.Cusp) (z z' : Fin a.m → ℂ) : D.e2 (a.zN (z + z')) = D.e2 (a.zN z) * D.e2 (a.zN z') := by
  have mp : ∀ y : Fin D.n → ℤ, ad D.L ℂ (fun i => y i) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ y) := fun y => by
    ext p q
    simp only [ad, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ z, ad D.L ℂ (a.zN z) = ∑ j, z j • (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ (a.N j)) := fun z => by
    simp only [LieLatticeDatum.Cusp.zN, ad_sum, ad_smul, mp]
  have t : ∀ z z' z'', ad D.L ℂ (a.zN z) * ad D.L ℂ (a.zN z') * ad D.L ℂ (a.zN z'') = 0 := fun z z' z'' => by
    simp only [e, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, (a.adCommuteAndTripleEqZero _ _ _).2, map_zero, smul_zero,
      sum_const_zero]
  have k : Commute (ad D.L ℂ (a.zN z)) (ad D.L ℂ (a.zN z')) := by
    rw [e, e]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map ?_ _).smul_left _).smul_right _
    exact sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, (a.adCommuteAndTripleEqZero i j i).1, ad_0])
  show eq2 _ = eq2 _ * eq2 _
  rw [← eq2_add k (t _ _ _) (t _ _ _)]
  simp only [e, Pi.add_apply, add_smul, sum_add_distrib]

theorem aut_holds : N.ExponentialAutomorphisms := fun D => by
  have cb : ∀ {y}, y ∈ D.X → IsCubeEqSelfElement D.L (cc y) := fun h => isCubeEqSelfElement_of_mem_pts (connectedComponentIn_subset _ _ h)
  have tr : ∀ g x y, N.TrG D g x y ↔ y ∈ D.X ∧ Up D.L (cc y) (cc y - g *ᵥ cc x) := fun g x y => by
    rw [N.TrG, pl_eq_plH_hc]; rfl
  refine ⟨fun Z h => ⟨isUnit_det_of_right_inverse (eq2_inv h), preservesBracket_truncatedExp h⟩, cusp_add D, fun x hx => ?_⟩
  have cu : ad D.L ℝ x ^ 3 = -ad D.L ℝ x := (connectedComponentIn_subset _ _ hx).1
  refine ⟨⟨isUnit_det_of_right_inverse (involution_mul_involution_eq_one cu), Hm_involution cu⟩, fun ξ h => ?_,
    fun v k => comm_of_real_preserves_filtration (by rwa [keeps_iff, hc, ad_cc] at k), fun g y a t => ?_⟩
  · have e := ad_grading_mulVec_eq_commutator (L := D.L) (cc x) ξ
    rw [show hc D.L (cc x) *ᵥ ξ = ξ by conv_lhs => rw [← h, mulVec_mulVec, projMinus_eq_gradingProjector, mul_projMinus_eq_of_cube (cb hx), ← projMinus_eq_gradingProjector, h]] at e
    have c : _ * _ * _ = _ := cb hx
    exact (lower (H := -hc D.L (cc x)) (by linear_combination (norm := noncomm_ring) -c)
      (by linear_combination (norm := noncomm_ring) e)).2.2
  simp only [tr] at t ⊢
  have e := mul_nonsing_inv g a.1
  have a2 : PreservesBracket₂ D.L g := a.2
  have c' := a2.cb e (cb hx)
  have u := (t.2.same (cb t.1) c' _).1 t.2
  refine ⟨fun y' t' => ?_, fun g' y' a' => and_congr_right fun hy' => ?_, fun v => ?_⟩
  · have := (((t.2.same (cb t.1) c' _).2 ((t'.2.same (cb t'.1) c' _).1 t'.2)).sub t.2).wt (cb t.1)
    rw [sub_sub_sub_cancel_right, show cc y' - cc y = cc (y' - y) from funext fun i => (ofReal_sub _ _).symm] at this
    exact sub_eq_zero.1 (real_zero this)
  · have e' := mul_nonsing_inv g' a'.1
    have a3 : PreservesBracket₂ D.L g' := a'.2
    rw [← mulVec_mulVec]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := k.add ((k.same (cb hy') (a3.cb e' (cb t.1)) _).2 (a3.up e' t.2))
      rwa [mulVec_sub, sub_add_sub_cancel] at this
    · have := k.sub ((k.same (cb hy') (a3.cb e' c') _).2 (a3.up e' u))
      rwa [mulVec_sub, sub_sub_sub_cancel_right] at this
  · rw [keeps_iff, keeps_iff, ← preserves_filtration_conj_iff (mul_eq_one_comm.1 e) e, ← a2.hc e]
    exact ⟨GradingCondition.tr (cb t.1) c' (t.2.rel (cb t.1)), GradingCondition.tr c' (cb t.1) (commutator_eq_sub_swap (t.2.rel (cb t.1)))⟩

end ShimuraZilberPink.L
