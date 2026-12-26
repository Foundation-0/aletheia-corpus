/- Reading edition
Shows that matrix and vector maps along ring homomorphisms preserve Killing matrices,
centralizers, weight spaces and bounded-weight conditions, using polynomials ∏(X − i) to
characterize semisimple elements with weights in [−c, c].
-/

import P.PureShimura.L.LagrangeWeightProjectorBounds
import P.PureShimura.R.RootSystemBlocksAndLocalBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.CellAssignment
open Matrix Polynomial
open L (harm)

section
variable {R S φ : Type} [CommRing R] [CommRing S] [FunLike φ R S] [RingHomClass φ R S] (f : φ) {n : ℕ} {L : LieLattice2 n} {a b c : Type}
theorem modularAction [Fintype b] (A : Matrix a b R) (x : b → R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum]
theorem mul_supported [Fintype b] (A : Matrix a b R) (B : Matrix b c R) : (A * B).map f = A.map f * B.map f := Matrix.map_mul
theorem scaleFilter (x : Vec2 n R) : (ad L R x).map f = ad L S (f ∘ x) := by ext i j; simp [ad, Matrix.sum_apply, map_sum]
theorem killingMatrix_map : (killingMatrix2 L R).map f = killingMatrix2 L S := by ext i j; simp [killingMatrix2]
theorem matrix_map_sub (A B : Matrix a b R) : (A - B).map f = A.map f - B.map f := by ext i j; simp
theorem inverse_matching_holds : (0 : Matrix a b R).map f = 0 := by ext i j; simp
theorem cartan_eq_neg_one : (1 : SquareMatrix n R).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem comp_sub2 (x y : a → R) : f ∘ (x - y) = f ∘ x - f ∘ y := by ext i; simp
theorem comp_add2 (x y : a → R) : f ∘ (x + y) = f ∘ x + f ∘ y := by ext i; simp
theorem comp_smul4 (t : R) (x : a → R) : f ∘ (t • x) = f t • f ∘ x := by ext i; simp
theorem valuation_pointX_nonneg_of_torsion : f ∘ (0 : a → R) = 0 := by ext i; simp
theorem comp_single_one3 (i : Fin n) : f ∘ (Pi.single i 1 : Vec2 n R) = Pi.single i 1 := by
  ext j; by_cases h : j = i <;> simp [h]
theorem ratio_scalar_descends (P : Vec2 n R → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y)) (s : ∀ i (t : R), P (t • Pi.single i 1)) (x : Vec2 n R) :
    P x := by
  rw [pi_eq_sum_univ' x]; exact Finset.sum_induction _ P ad z fun i _ => s i _
theorem isHom_intMatrixToReal {g : SquareMatrix n R} (h : harm L g) : harm L (g.map f) := ratio_scalar_descends _ (by simp [PureShimura2.L.ad_zero]) (fun x y p q => by
    rw [mulVec_add, PureShimura2.L.ad_add, PureShimura2.L.ad_add, mul_add, add_mul, p, q]) fun i t => by
  rw [mulVec_smul, PureShimura2.L.ad_smul, PureShimura2.L.ad_smul, Matrix.mul_smul, Matrix.smul_mul, ← comp_single_one3 f, ← modularAction, ← scaleFilter, ← scaleFilter, ← mul_supported, ← mul_supported, h]
theorem slotDegree {𝕜 : Type} [CommRing 𝕜] [Algebra 𝕜 R] {m : ℕ} {A : Matrix (Fin m) (Fin n) R} {M : SquareMatrix n R} {N : SquareMatrix m R}
    (h : A * M = N * A) (p : 𝕜[X]) : A * aeval M p = aeval N p * A := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · simp [Algebra.algebraMap_eq_smul_one]
  · rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  · rw [pow_succ, ← mul_assoc, map_mul (aeval M), map_mul (aeval N), aeval_X, aeval_X, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h,
      Matrix.mul_assoc]
theorem act2 {A : SquareMatrix n R} {μ : R} {y : Vec2 n R} (hy : A *ᵥ y = μ • y) (p : R[X]) : aeval A p *ᵥ y = p.eval μ • y := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  · rw [map_add, eval_add, add_mulVec, hp, hq, add_smul]
  · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, hy, mulVec_smul, ih, eval_mul (q := X), eval_X, smul_smul, mul_comm]
theorem ext_of_mulVec2 [Fintype b] [DecidableEq b] {A B : Matrix a b R} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B := by
  ext i j; simpa using congrFun (h (Pi.single j 1)) i
end

section
variable {n : ℕ} {L : LieLattice2 n} {K K' φ : Type} [Field K] [Field K'] [FunLike φ K K'] [RingHomClass φ K K'] (f : φ) {v : Val K}
  {g : GL (Fin n) K} {a b : Type}
theorem comp_injective4 {x y : a → K} (h : f ∘ x = f ∘ y) : x = y := funext fun i => (f : K →+* K').injective (congrFun h i)
theorem matrix_map_injective {A B : Matrix a b K} (h : A.map f = B.map f) : A = B :=
  Matrix.ext fun i j => (f : K →+* K').injective (congrFun (congrFun h i) j)
theorem mem_centralizer_iff7 {S : Set (SquareMatrix n K)} : g ∈ genericFiberMap S ↔ ∀ z ∈ S, z * g.1 = g.1 * z := (Submonoid.mem_units_iff _ _).trans
  ⟨fun h => Submonoid.mem_centralizer_iff.1 h.1, fun h => ⟨Submonoid.mem_centralizer_iff.2 h,
    Submonoid.mem_centralizer_iff.2 fun z m => Commute.units_inv_right (h z m)⟩⟩
theorem mem_centralizer_singleton_iff2 {z : SquareMatrix n K} : g ∈ genericFiberMap {z} ↔ z * g.1 = g.1 * z := by simp [mem_centralizer_iff7]
theorem mem_stabilizer_iff3 {x : Vec2 n K} : g ∈ vecStabilizer x ↔ g.1 *ᵥ x = x := (Submonoid.mem_units_iff _ _).trans ⟨fun h => h.1, fun h => ⟨h, by
  change g⁻¹.1 *ᵥ x = x
  conv_lhs => rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩⟩
theorem mem_G_iff : g ∈ G L K ↔ harm L g.1 ∧ ∀ z ∈ lieCenter L K, z * g.1 = g.1 * z := Subgroup.mem_inf.trans (and_congr
  ((Submonoid.mem_units_iff _ _).trans ⟨fun h => h.1, fun h => ⟨h, h.inv2 g.mul_inv⟩⟩) mem_centralizer_iff7)
theorem lie_center_map_aut {z : SquareMatrix n K} (h : z ∈ lieCenter L K) : z.map f ∈ lieCenter L K' := ratio_scalar_descends _ (by simp [PureShimura2.L.ad_zero]) (fun x y p q => by
    rw [PureShimura2.L.ad_add, mul_add, add_mul, p, q]) fun i t => by
  rw [PureShimura2.L.ad_smul, Matrix.mul_smul, Matrix.smul_mul, ← comp_single_one3 f, ← scaleFilter, ← mul_supported, ← mul_supported, h]
theorem commutes_lieCenter_map (f : K →+* K') {A : SquareMatrix n K} (h : ∀ z ∈ lieCenter L K, z * A = A * z) : ∀ z ∈ lieCenter L K', z * A.map f = A.map f * z := by
  intro z m
  letI := f.toAlgebra
  have p (μ : K' →ₗ[K] K) (B : SquareMatrix n K) : (z * B.map f).map μ = z.map μ * B ∧ (B.map f * z).map μ = B * z.map μ := by
    have e (s : K) (t : K') : μ (f s * t) = s * μ t := μ.map_smul s t
    constructor <;> ext i j <;> simp only [map_apply, Matrix.mul_apply, map_sum]
    · exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, e, mul_comm]
    · exact Finset.sum_congr rfl fun k _ => e _ _
  ext i j
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun μ => ?_)
  have := h (z.map μ) fun x => by rw [← (p μ _).1, ← (p μ _).2, scaleFilter, m]
  rw [← (p μ _).1, ← (p μ _).2] at this
  rw [map_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
theorem map_mem_lieGroup2 (f : K →+* K') (h : g ∈ G L K) : GeneralLinearGroup.map f g ∈ G L K' :=
  mem_G_iff.2 ⟨isHom_intMatrixToReal f (mem_G_iff.1 h).1, commutes_lieCenter_map f (mem_G_iff.1 h).2⟩
theorem ad_mulVec_center_eq_mul {z : SquareMatrix n K} (hz : z ∈ lieCenter L K) (a : Vec2 n K) : ad L K (z *ᵥ a) = z * ad L K a := ext_of_mulVec2 fun y => by
  rw [PureShimura2.L.ad_mul_vec_antisymm, mulVec_mulVec, ← hz y, ← mulVec_mulVec, PureShimura2.L.ad_mul_vec_antisymm y a, mulVec_neg, neg_neg, mulVec_mulVec]
theorem lieCenter_transpose_killing {z : SquareMatrix n K} (hz : z ∈ lieCenter L K) : zᵀ * killingMatrix2 L K = killingMatrix2 L K * z := PureShimura2.L.matrix_ext_of_dot_mul_vec fun x y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, PureShimura2.L.killing_eq_trace_ad_mul, PureShimura2.L.killing_eq_trace_ad_mul, ad_mulVec_center_eq_mul hz, ad_mulVec_center_eq_mul hz, hz x, mul_assoc]
theorem mem_weightSpace_iff2 {h y : Vec2 n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]
theorem mem_lowerFilt_of_weight_le {h y : Vec2 n K} {i j : ℤ} (hj : j ≤ i) (hy : y ∈ wt L h j) : y ∈ lo L h i :=
  (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) hy
theorem weightSup_induction {h : Vec2 n K} {I : ℤ → Prop} (P : Vec2 n K → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y))
    (w : ∀ j, I j → ∀ y ∈ wt L h j, P y) {y : Vec2 n K} (m : y ∈ ⨆ j, ⨆ _ : I j, wt L h j) : P y :=
  Submodule.iSup_induction _ (motive := P) m (fun j x m => Submodule.iSup_induction _ (motive := P) m (w j) z ad) z ad
theorem weight_induction_of_bounded {c : ℕ} {h : Vec2 n K} (hz : residualTerm2 L c h) (P : Vec2 n K → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y))
    (w : ∀ j ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h j, P y) (y : Vec2 n K) : P y := weightSup_induction P z ad w (hz.ge Submodule.mem_top)
theorem exists_scaled_trace_projection {c : ℕ} {h : Vec2 n K} (hz : residualTerm2 L c h) {A B : Matrix a (Fin n) K}
    (e : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B :=
  ext_of_mulVec2 (weight_induction_of_bounded hz _ (by simp) (fun x y p q => by rw [mulVec_add, mulVec_add, p, q]) e)
theorem boundedWeights_mono {c c' : ℕ} {h : Vec2 n K} (hz : residualTerm2 L c h) (hc : c ≤ c') : residualTerm2 L c' h :=
  top_unique (hz.ge.trans (biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩))
theorem mem_weightSpace_map_iff {h y : Vec2 n K} {i : ℤ} : f ∘ y ∈ wt L (f ∘ h) i ↔ y ∈ wt L h i := by
  rw [mem_weightSpace_iff2, mem_weightSpace_iff2, ← scaleFilter, ← modularAction, ← map_intCast f, ← comp_smul4]; exact ⟨comp_injective4 f, congrArg _⟩
theorem mulVec_mem_lo_of_intertwine {h y : Vec2 n K} {i : ℤ} (m : y ∈ lo L h i) : f ∘ y ∈ lo L (f ∘ h) i :=
  weightSup_induction (f ∘ · ∈ lo L (f ∘ h) i) (by simp [valuation_pointX_nonneg_of_torsion]) (fun x y p q => by simpa only [comp_add2] using add_mem p q)
    (fun _ p _ q => mem_lowerFilt_of_weight_le p ((mem_weightSpace_map_iff f).2 q)) m
theorem mulVec_mem_weightSpace_of_intertwine {m : ℕ} {L' : LieLattice2 m} {A : Matrix (Fin m) (Fin n) K} {h y : Vec2 n K} {h' : Vec2 m K} (e : A * ad L K h = ad L' K h' * A)
    {i : ℤ} (p : y ∈ wt L h i) : A *ᵥ y ∈ wt L' h' i := by
  rw [mem_weightSpace_iff2] at *; rw [mulVec_mulVec, ← e, ← mulVec_mulVec, p, mulVec_smul]
theorem mulVec_mem_lowerFilt_of_intertwine {m : ℕ} {L' : LieLattice2 m} {A : Matrix (Fin m) (Fin n) K} {h y : Vec2 n K} {h' : Vec2 m K} (e : A * ad L K h = ad L' K h' * A)
    {i : ℤ} (p : y ∈ lo L h i) : A *ᵥ y ∈ lo L' h' i :=
  weightSup_induction (A *ᵥ · ∈ lo L' h' i) (by simp) (fun x y p q => by simpa only [mulVec_add] using add_mem p q)
    (fun _ p _ q => mem_lowerFilt_of_weight_le p (mulVec_mem_weightSpace_of_intertwine e q)) p
theorem ad_mem_weightSpace_add {h x y : Vec2 n K} {i j : ℤ} (p : x ∈ wt L h i) (q : y ∈ wt L h j) : ad L K x *ᵥ y ∈ wt L h (i + j) := by
  rw [mem_weightSpace_iff2] at *
  rw [mulVec_mulVec, eq_add_of_sub_eq (PureShimura2.L.ad_bracket_eq_commutator h x).symm, p, PureShimura2.L.ad_smul, add_mulVec, ← mulVec_mulVec, q, mulVec_smul, smul_mulVec,
    Int.cast_add, add_smul]
theorem nu_le_one_of_isIntegral2 {z : K} (h : IsIntegral ℤ z) : v.ν z ≤ 1 := by
  obtain ⟨p, m, e⟩ := h
  by_contra c
  rw [not_le] at c
  have c0 := one_pos.trans c
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_eq_neg] at e
  have := nu_sum_le (v := v) (r := v.ν z ^ p.natDegree / v.ν z) (f := fun i => algebraMap ℤ K (p.coeff i) * z ^ i)
    (Finset.range p.natDegree) (by positivity) fun i hi => by
      rw [map_mul, map_pow, le_div_iff₀ c0, mul_assoc, ← pow_succ]
      exact (mul_le_of_le_one_left (by positivity) (val_intCast_le_one v _)).trans (pow_le_pow_right₀ c.le (Finset.mem_range.1 hi))
  rw [e, AbsoluteValue.map_neg, map_pow] at this
  exact this.not_gt (div_lt_self (by positivity) c)

variable [CharZero K] [CharZero K']
def hBoxOrth (s : Finset ℤ) : ℚ[X] := ∏ i ∈ s, (X - C (i : ℚ))
theorem aeval_rootProduct (s : Finset ℤ) (μ : K) : aeval μ (hBoxOrth s) = ∏ i ∈ s, (μ - i) := by simp [hBoxOrth, map_prod]
theorem mem_weightSup_of_aeval_zero (h : Vec2 n K) (s : Finset ℤ) : ∀ y, aeval (ad L K h) (hBoxOrth s) *ᵥ y = 0 → y ∈ ⨆ i ∈ s, wt L h i := by
  induction s using Finset.induction_on with
  | empty => intro y e; simpa [hBoxOrth] using e
  | insert a s ha ih =>
    intro y e
    obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (a := (a : ℚ)) (p := hBoxOrth s)
    have n0 : (hBoxOrth s).eval (a : ℚ) ≠ 0 := by
      rw [← coe_aeval_eq_eval, aeval_rootProduct]
      exact Finset.prod_ne_zero_iff.2 fun i m z => ha (Int.cast_injective (sub_eq_zero.1 z) ▸ m)
    rw [show hBoxOrth (insert a s) = (X - C (a : ℚ)) * hBoxOrth s from Finset.prod_insert ha] at e
    rw [Finset.iSup_insert, ← Submodule.smul_mem_iff _ (Rat.cast_ne_zero.2 n0 : (_ : K) ≠ 0), Rat.cast_smul_eq_qsmul, show (hBoxOrth s).eval (a : ℚ) • y = aeval (ad L K h) (hBoxOrth s) *ᵥ y +
      -(aeval (ad L K h) ((X - C (a : ℚ)) * Q) *ᵥ y) by
        rw [← hQ, map_sub, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; abel]
    refine Submodule.add_mem_sup (mem_weightSpace_iff2.2 (sub_eq_zero.1 ?_)) (neg_mem (ih _ ?_))
    · rw [← e, map_mul, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
        Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    · rw [mulVec_mulVec, ← map_mul, show hBoxOrth s * ((X - C (a : ℚ)) * Q) = Q * ((X - C (a : ℚ)) * hBoxOrth s) by ring, map_mul,
        ← mulVec_mulVec, e, mulVec_zero]
theorem boundedWeights_iff_aeval_zero {c : ℕ} {h : Vec2 n K} : residualTerm2 L c h ↔ aeval (ad L K h) (hBoxOrth (Finset.Icc (-c) c)) = 0 :=
  ⟨fun z => exists_scaled_trace_projection z fun i m y p => by
    rw [aeval_mulVec_eigen4 (mem_weightSpace_iff2.1 p), aeval_rootProduct, Finset.prod_eq_zero (f := fun j : ℤ => (i : K) - j) (Finset.mem_Icc.2 m) (sub_self _), zero_smul, zero_mulVec],
  fun e => top_unique fun y _ => by simpa only [Finset.mem_Icc, Set.mem_Icc] using mem_weightSup_of_aeval_zero h _ y ((congrArg (· *ᵥ y) e).trans (zero_mulVec y))⟩
theorem aeval_map_ringHom3 (A : SquareMatrix n K) (p : ℚ[X]) : (aeval A p).map f = aeval (A.map f) p :=
  (aeval_algHom_apply ((f : K →+* K').mapMatrix : SquareMatrix n K →+* SquareMatrix n K').toRatAlgHom A p).symm
theorem boundedWeights_map_iff {c : ℕ} {h : Vec2 n K} : residualTerm2 L c (f ∘ h) ↔ residualTerm2 L c h := by
  rw [boundedWeights_iff_aeval_zero, boundedWeights_iff_aeval_zero, ← scaleFilter, ← aeval_map_ringHom3, ← inverse_matching_holds f]; exact ⟨matrix_map_injective f, congrArg (Matrix.map · f)⟩
theorem boundedWeights_zero (c : ℕ) : residualTerm2 L c (0 : Vec2 n K) := top_unique fun y _ =>
  le_biSup (s := Set.Icc (-c : ℤ) c) (wt L (0 : Vec2 n K)) (i := 0) (by simp) (mem_weightSpace_iff2.2 (by simp [PureShimura2.L.ad_zero]))
theorem lagrangeInterpolant {c : ℕ} {h : Vec2 n K} (z : residualTerm2 L c h) {M : SquareMatrix n K} {μ : ℤ → K} (e : ∀ i, ∀ y ∈ wt L h i, M *ᵥ y = μ i • y)
    (j : Set.InjOn μ (Set.Icc (-c) c)) (r : ℤ → K) : ∃ p : K[X], ∀ i, ∀ y ∈ wt L h i, aeval M p *ᵥ y = r i • y := by
  classical
  refine ⟨Lagrange.interpolate (Finset.Icc (-c : ℤ) c) μ r, fun i y m => ?_⟩
  by_cases hi : i ∈ Set.Icc (-c : ℤ) c
  · rw [act2 (e i y m), Lagrange.eval_interpolate_at_node _ (by rwa [Finset.coe_Icc]) (Finset.mem_Icc.2 hi)]
  · simp [eq_zero_of_weight_out_of_range L z hi m]
theorem tor {c : ℕ} {x : Vec2 n K} (z : residualTerm2 L c x) {u : K} (u0 : u ≠ 0) : ∃ t ∈ G L K, (∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = u ^ i • y) ∧
    ∀ M, M * ad L K x = ad L K x * M → M * t.1 = t.1 * M := by
  obtain ⟨p, hp⟩ := lagrangeInterpolant z (fun _ _ => mem_weightSpace_iff2.1) Int.cast_injective.injOn (u ^ ·)
  obtain ⟨q, hq⟩ := lagrangeInterpolant z (fun _ _ => mem_weightSpace_iff2.1) Int.cast_injective.injOn fun i => (u ^ i)⁻¹
  have e : aeval (ad L K x) p * aeval (ad L K x) q = 1 := exists_scaled_trace_projection z fun i _ y m => by
    rw [← mulVec_mulVec, hq i y m, mulVec_smul, hp i y m, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ u0), one_smul, one_mulVec]
  refine ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, mem_G_iff.2 ⟨show harm L (aeval (ad L K x) p) from weight_induction_of_bounded z _ (by simp [PureShimura2.L.ad_zero]) (fun x y p q => by
    rw [mulVec_add, PureShimura2.L.ad_add, PureShimura2.L.ad_add, mul_add, add_mul, p, q]) fun i _ a m => exists_scaled_trace_projection z fun j _ y m' => ?_,
    fun M m => slotDegree (m x) p⟩, hp, fun M m => slotDegree m p⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, hp _ _ (ad_mem_weightSpace_add m m'), hp i a m, hp j y m', PureShimura2.L.ad_smul, smul_mulVec, mulVec_smul, smul_smul,
    zpow_add₀ u0]
theorem bound_sq_of_mem_torus {T : Submodule K (Vec2 n K)} (R : RootDecomposition L T) {c c' : ℕ} {b : ℝ} (ok : withinBounds L v c b) (hπ : ∀ i, RationalPeriodMap v b (R.π i)) {a : Vec2 n K}
    (m : a ∈ T) (z : residualTerm2 L c' a) : logT v (b * b) a := by
  have hOneLe := one_pos.le.trans (bounds_of_withinBounds v L ok).1
  have e : ad L K a = ∑ i, R.α i a • R.π i := ext_of_mulVec2 fun y => by
    have := (R.norm_charpoly_root_le a m).1 _ (R.dec y).1
    rw [mulVec_sub, sub_eq_zero, mulVec_sum] at this
    rw [this, sum_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
    rw [smul_mulVec, ← ht, mulVec_smul, ((R.norm_charpoly_root_le a m).2 i).1, smul_comm]
  have p : RationalPeriodMap v b (ad L K a) := fun j k => by
    rw [e, Matrix.sum_apply]
    refine nu_sum_le _ hOneLe fun i _ => ?_
    have := aeval_mulVec_eigen4 ((R.norm_charpoly_root_le a m).2 i).1 (hBoxOrth (Finset.Icc (-c') c'))
    rw [boundedWeights_iff_aeval_zero.1 z, zero_mulVec, aeval_rootProduct, eq_comm, smul_eq_zero_iff_left (R.consequence_of_common_and_shared i).1, Finset.prod_eq_zero_iff] at this
    obtain ⟨t, -, ht⟩ := this
    rw [sub_eq_zero.1 ht, Matrix.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (v.ν.nonneg _) (val_intCast_le_one v t)).trans (hπ i j k)
  have q : logT v (1 * b) (killingMatrix2 L K *ᵥ a) := fun j => by
    rw [← single_one_dotProduct j (killingMatrix2 L K *ᵥ a), PureShimura2.L.killing_eq_trace_ad_mul]
    exact nu_sum_le _ (by positivity) fun i _ => (matBound_ad2 v L one_pos.le (x := Pi.single j 1) fun k => by
      by_cases h : k = j <;> simp [h]).mul p one_pos.le hOneLe i i
  have r : RationalPeriodMap v 1 (killingMatrix2 L K).adjugate := fun i j => by
    rw [← killingMatrix_map (Int.castRingHom K), ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; exact val_intCast_le_one v _
  intro i
  have s := r.mul_vec_eq_of_cm_fixed_torsion q one_pos.le (by positivity) i
  have o := ok.2
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, one_mul, one_mul] at s
  rw [map_mul] at o
  have o' := o.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (v.ν.nonneg _) (val_natCast_le_one5 v _)) hOneLe)
  exact (le_mul_of_one_le_left (v.ν.nonneg _) o').trans (mul_assoc b _ _ ▸ mul_le_mul_of_nonneg_left s hOneLe)
end

section
variable {l : ℕ} [Fact l.Prime]
theorem hPolar {q : ℕ} (h : 0 < q) : ‖(q : ℚ_[l])‖⁻¹ = (l : ℝ) ^ q.factorization l := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ Fact.out,
    _root_.zpow_neg, inv_inv, zpow_natCast]
theorem inv_nu_eq_pow (v : Place2 l) {q : ℕ} (h : 0 < q) : (v.ν q)⁻¹ = (l : ℝ) ^ q.factorization l := by rw [← map_natCast v.κ, v.nm, hPolar h]
theorem matBound_of_denominator_conj (v : Place2 l) {a b : Type} {q : ℕ} (h : 0 < q) {A : Matrix a b ℂ} (z : IsIntegralWithDenom q A) (σ : ℂ ≃+* ℂ) :
    RationalPeriodMap v.toVal (l ^ q.factorization l) (A.map σ) := fun i j => by
  have := nu_le_one_of_isIntegral2 (v := v.toVal) ((z i j).map (σ : ℂ →+* ℂ).toIntAlgHom)
  have p : 0 < v.ν q := v.ν.pos (Nat.cast_ne_zero.2 h.ne')
  rw [← inv_nu_eq_pow v h, ← mul_one (v.ν q)⁻¹, le_inv_mul_iff₀ p]
  simpa using this
end
end PureShimura2.PadicLevelBounds.CellAssignment
