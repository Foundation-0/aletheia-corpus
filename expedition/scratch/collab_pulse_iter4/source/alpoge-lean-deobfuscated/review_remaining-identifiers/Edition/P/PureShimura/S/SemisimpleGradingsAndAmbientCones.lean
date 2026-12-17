/- Reading edition
Develops nilpotent exponentials preserving brackets, eigenvalue functions as polynomials
in a matrix, Killing-orthogonal complements, and complex spans of rational subspaces to
build semisimple gradings with prescribed kernels.
-/

import P.PureShimura.A.AlgebraicGroupStructuralInputs
import P.PureShimura.K.KillingFormJacobsonMorozovTriples
import P.PureShimura.K.KillingOrthogonalityReductions
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TorusCentralizer
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra.evalSup Polynomial
open IsNilpotent (exp)
variable {n : ℕ} {L : LieLattice2 n}
section
variable {R : Type} [CommRing R]
theorem mapMatrix_ad2 {R' : Type} [CommRing R'] (φ : R →+* R') (y : Vec2 n R) : φ.mapMatrix (ad L R y) = ad L R' (φ ∘ y) := by
  ext a b; simp [PureShimura2.ad, Matrix.sum_apply]
theorem mapMatrix_mulVec_map {R' : Type} [CommRing R'] (φ : R →+* R') (g : SquareMatrix n R) (y : Vec2 n R) : φ.mapMatrix g *ᵥ (φ ∘ y) = φ ∘ (g *ᵥ y) :=
  funext fun i => (RingHom.map_mulVec φ g y i).symm
theorem mapMatrix3 {R' : Type} [CommRing R'] (φ : R →+* R') {g : SquareMatrix n R} (h : harm L g) : harm L (φ.mapMatrix g) := fun y => by
  rw [pi_eq_sum_univ' y, mulVec_sum, ad_sum, ad_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (Pi.single i 1 : Vec2 n R') = φ ∘ (Pi.single i 1 : Vec2 n R) from funext fun a => by by_cases e : a = i <;> simp [e],
    mulVec_smul, ad_smul, ad_smul, mul_smul_comm, smul_mul_assoc, mapMatrix_mulVec_map, ← mapMatrix_ad2, ← mapMatrix_ad2, ← map_mul, ← map_mul, h]
variable [Module ℚ R]
theorem hExp {y : Vec2 n R} (h : IsNilpotent (ad L R y)) : harm L (exp (ad L R y)) := fun x => by
  have hNilpL := (LinearMap.isNilpotent_mulLeft_iff R _).2 h
  have nR := (LinearMap.isNilpotent_mulRight_iff R _).2 h
  have c := LinearMap.commute_mulLeft_right (R := R) (ad L R y) (ad L R y)
  have hNilpSub := c.isNilpotent_sub hNilpL nR
  have e1 := LinearMap.congr_fun (Module.End.commute_exp_left_of_commute (g := adLinear L R) (h.map toLinAlgEquiv') hNilpSub
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, toLinAlgEquiv'_apply,
        ← ad_eq_ad_linear, ad_bracket_eq_commutator])) x
  have e2 := LinearMap.congr_fun (IsNilpotent.exp_add_of_commute (c.symm.sub_right rfl) nR hNilpSub) (ad L R x)
  rw [← h.map_exp, LinearMap.comp_apply, LinearMap.comp_apply, toLinAlgEquiv'_apply, ← ad_eq_ad_linear, ← ad_eq_ad_linear] at e1
  rw [add_sub_cancel, Module.End.mul_apply, e1] at e2
  generalize ad L R (exp (ad L R y) *ᵥ x) = B at e2 ⊢
  obtain ⟨k, z⟩ := h
  rw [IsNilpotent.exp_eq_sum (k := k) (by rw [LinearMap.pow_mulLeft, z, LinearMap.mulLeft_zero_eq_zero]),
    IsNilpotent.exp_eq_sum (k := k) (by rw [LinearMap.pow_mulRight, z, LinearMap.mulRight_zero_eq_zero])] at e2
  simpa only [IsNilpotent.exp_eq_sum z, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using e2
theorem lift {h w : Vec2 n R} {S : SquareMatrix n R} {ε : R} (a : ad L R w * (1 - ad L R h * S) = 0) (b : ad L R w *ᵥ h = 0) (j : ℕ) :
    ∀ k, ε ^ (k + j) = 0 → ∀ t v, ad L R w *ᵥ t = 0 → ∃ m, ad L R (h + ε • t + ε ^ (k + 1) • v) *ᵥ (w + ε • m) = 0 := by
  induction j with
  | zero => exact fun k z t v c => ⟨0, by
      rw [pow_succ, show ε ^ k = 0 from z, zero_mul, zero_smul, smul_zero, add_zero, add_zero, ad_mul_vec_antisymm, mulVec_add, mulVec_smul, b, c]; simp⟩
  | succ j ih =>
    intro k z t v c
    obtain ⟨Z, hAdEq⟩ : ∃ Z, ad L R (S *ᵥ v) = Z := ⟨_, rfl⟩
    have e : ad L R (ε ^ (k + 1) • S *ᵥ v) = ε ^ (k + 1) • Z := by rw [ad_smul, hAdEq]
    have nz : IsNilpotent (ε ^ (k + 1) • Z) := ⟨k + (j + 1), by rw [_root_.smul_pow, ← pow_mul, mul_comm, pow_mul, z, zero_pow k.succ_ne_zero, zero_smul]⟩
    have u := hExp (e ▸ nz)
    rw [e] at u
    obtain ⟨c1, e1, -⟩ := exp_mulVec_of_sq_nilpotent nz
    obtain ⟨c2, e2, -⟩ := exp_mulVec_of_sq_nilpotent nz.neg
    obtain ⟨x, hx⟩ : ∃ x, h + ε • t + ε ^ (k + 1) • v = x := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ := ih (k + 1) (by rw [← z]; congr 1; omega) (t + ε ^ k • (v + Z *ᵥ h)) (Z *ᵥ t + ε ^ k • Z *ᵥ v + ε ^ k • Z *ᵥ Z *ᵥ c1 *ᵥ x) (by
      have := congrArg (· *ᵥ v) a
      simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, zero_mulVec] at this
      rw [mulVec_add, c, mulVec_smul, ← hAdEq, ad_mul_vec_antisymm (S *ᵥ v), ← sub_eq_add_neg, this, smul_zero, add_zero])
    rw [show h + ε • (t + ε ^ k • (v + Z *ᵥ h)) + ε ^ (k + 1 + 1) • (Z *ᵥ t + ε ^ k • Z *ᵥ v + ε ^ k • Z *ᵥ Z *ᵥ c1 *ᵥ x) =
        exp (ε ^ (k + 1) • Z) *ᵥ x by
      simp only [e1, add_mulVec, one_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_smul]
      generalize Z *ᵥ Z *ᵥ c1 *ᵥ x = q
      simp only [← hx, mulVec_add, mulVec_smul]
      module] at hm
    have := (u.inv2 nz.exp_mul_exp_neg_self).monoElt (exp (ε ^ (k + 1) • Z) *ᵥ x) (w + ε • m)
    rw [hm, mulVec_zero, mulVec_mulVec x, nz.exp_neg_mul_exp_self, one_mulVec] at this
    refine ⟨m - ε ^ k • Z *ᵥ (w + ε • m) + (ε ^ k * ε ^ (k + 1)) • Z *ᵥ Z *ᵥ c2 *ᵥ (w + ε • m), ?_⟩
    rw [hx, this, e2]
    congr 1
    simp only [add_mulVec, one_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_smul, neg_mulVec, mulVec_neg]
    module
end
variable {K : Type} [Field K] [CharZero K] (u : (killingMatrix2 L K).det ≠ 0) {V : Submodule K (Vec2 n K)}
variable (L V) in
def weightAt (w : Vec2 n K) : Prop := ∀ x ∈ V, w ⬝ᵥ killingMatrix2 L K *ᵥ x = 0
include u
theorem eq_zero_of_mem_of_weight (s : ∀ a, ∃ b ∈ V, weightAt L V (a - b)) {w} (a : w ∈ V) (b : weightAt L V w) : w = 0 := auxNode u fun x => by
  obtain ⟨v, p, q⟩ := s x
  rw [← sub_add_cancel x v, add_dotProduct, q w a, killing_symm, b v p, add_zero]
theorem mem_of_ad_mulVec_eq_zero (s : ∀ a, ∃ b ∈ V, weightAt L V (a - b)) (sub : ∀ x ∈ V, ∀ y ∈ V, ad L K x *ᵥ y ∈ V) {a h z : Vec2 n K} {S : SquareMatrix n K} (a1 : a ∈ V)
    (a2 : ∀ b, ad L K a *ᵥ b = 0 → b ∈ V) (h1 : ∀ x ∈ V, ad L K h *ᵥ x ∈ V) (h2 : ad L K h * (1 - ad L K h * S) = 0)
    (h3 : ∀ x y, ad L K h *ᵥ x = 0 → ad L K h *ᵥ y = 0 → ad L K x *ᵥ y = 0) (hz : ad L K h *ᵥ z = 0) : z ∈ V := by
  have pp : ∀ x ∈ V, ∀ w, weightAt L V w → weightAt L V (ad L K x *ᵥ w) := fun x p w q y r => by rw [killing_ad_mulVec_left, q _ (sub x p y r), neg_zero]
  obtain ⟨P, p1, p2⟩ : ∃ P : SquareMatrix n K, (∀ x, x - P *ᵥ x ∈ V) ∧ ∀ x, weightAt L V (P *ᵥ x) := by
    choose b b1 b2 using fun i => s (Pi.single i 1)
    have c : ∀ i, (of b)ᵀ *ᵥ Pi.single i 1 = b i := fun i => mulVec_single_one _ i
    refine ⟨1 - (of b)ᵀ, fun x => ?_, fun x y q => ?_⟩
    · rw [sub_mulVec, one_mulVec, sub_sub_cancel, pi_eq_sum_univ' x, mulVec_sum]
      exact sum_mem fun i _ => by rw [mulVec_smul, c]; exact V.smul_mem _ (b1 i)
    · rw [pi_eq_sum_univ' x, mulVec_sum, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [mulVec_smul, sub_mulVec, one_mulVec, c, smul_dotProduct, b2 i y q, smul_zero]
  have hProjUnique : ∀ x w, x - w ∈ V → weightAt L V w → P *ᵥ x = w := fun x w p q => sub_eq_zero.1 (eq_zero_of_mem_of_weight u s
    (by convert sub_mem p (p1 x) using 1; abel) fun y r => by rw [sub_dotProduct, p2 x y r, q y r, sub_self])
  have hProjComm : ∀ x ∈ V, P * ad L K x = ad L K x * P := fun x p => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact hProjUnique _ _ (mulVec_sub (ad L K x) y _ ▸ sub x p _ (p1 y)) (pp x p _ (p2 y))
  have hProjIdem : P * P = P := ext_iff_mulVec.2 fun y => by rw [← mulVec_mulVec]; exact hProjUnique _ _ (by simp) (p2 y)
  have inj : ∀ x, ad L K a *ᵥ P *ᵥ x = 0 → P *ᵥ x = 0 := fun x e => eq_zero_of_mem_of_weight u s (a2 _ e) (p2 x)
  have hV : h ∈ V := by
    have := p1 h
    rwa [inj h (eq_zero_of_mem_of_weight u s (by
      convert sub_mem (neg_mem (h1 a a1)) (sub a a1 _ this) using 1; rw [← ad_mul_vec_antisymm, mulVec_sub, sub_sub_cancel]) (pp a a1 _ (p2 h))),
      sub_zero] at this
  obtain ⟨A, hA⟩ := (mulVec_injective_iff_isUnit.1 (show Function.Injective (ad L K a * P + (1 - P)).mulVecLin from
    (injective_iff_map_eq_zero _).2 fun x e => by
      have e : (ad L K a * P + (1 - P)) *ᵥ x = 0 := e
      have := congrArg (P *ᵥ ·) e
      simp only [mulVec_mulVec, mul_add, mul_sub, ← mul_assoc, hProjComm a a1, mul_one, hProjIdem, sub_self, add_zero, mulVec_zero, mul_assoc _ P P] at this
      rwa [add_mulVec, this, zero_add, sub_mulVec, inj x ((mulVec_mulVec _ _ _).trans this), one_mulVec, sub_zero] at e)).exists_left_inv
  have hA : A * ad L K a * P = P := by
    have := congrArg (· * P) hA
    simpa only [mul_assoc, add_mul, sub_mul, hProjIdem, one_mul, sub_self, add_zero] using this
  obtain ⟨j, C, hC⟩ : ∃ j C, C * (A * ad L K h) ^ (j + 1) = (A * ad L K h) ^ j := by
    obtain ⟨j, e⟩ := Filter.eventually_atTop.1 (LinearMap.eventually_iInf_range_pow_eq (LinearMap.mulRight K (A * ad L K h)))
    simpa only [LinearMap.pow_mulRight, LinearMap.mulRight_apply, one_mul] using (⟨j, ((e j le_rfl).symm.trans (e _ j.le_succ)).le ⟨1, rfl⟩⟩ :
      ∃ j C, (LinearMap.mulRight K (A * ad L K h) ^ (j + 1)) C = (LinearMap.mulRight K (A * ad L K h) ^ j) 1)
  have hAdProjZero : ad L K h *ᵥ P *ᵥ z = 0 := by rw [mulVec_mulVec, ← hProjComm h hV, ← mulVec_mulVec, hz, mulVec_zero]
  have hProjIdemVec : P *ᵥ P *ᵥ z = P *ᵥ z := by rw [mulVec_mulVec, hProjIdem]
  suffices P *ᵥ z = 0 by simpa [this] using p1 z
  generalize P *ᵥ z = w at hAdProjZero hProjIdemVec
  obtain ⟨R, _, _, φ, ε, e1, e2⟩ : ∃ (R : Type) (_ : CommRing R) (_ : Module ℚ R) (φ : K →+* R) (ε : R), ε ^ (j + 1) = 0 ∧
      ∀ c, ε ^ j * φ c = 0 → c = 0 := ⟨AdjoinRoot (X ^ (j + 1) : K[X]), inferInstance, inferInstance, AdjoinRoot.of _, AdjoinRoot.root _,
    by rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self], fun c e => by
      rw [← AdjoinRoot.mk_X, ← AdjoinRoot.mk_C, ← map_pow, ← map_mul, AdjoinRoot.mk_eq_zero, X_pow_dvd_iff] at e
      simpa using e j j.lt_succ_self⟩
  obtain ⟨m, hm⟩ := lift (L := L) (h := φ ∘ h) (w := φ ∘ w) (S := φ.mapMatrix S) (by
      rw [← mapMatrix_ad2, ← mapMatrix_ad2, ← map_mul, ← map_one φ.mapMatrix, ← map_sub, ← map_mul, show ad L K w * (1 - ad L K h * S) = 0 from ext_iff_mulVec.2 fun y => by
        rw [← mulVec_mulVec, zero_mulVec]; exact h3 _ _ hAdProjZero (by rw [mulVec_mulVec, h2, zero_mulVec]), map_zero])
    (by rw [← mapMatrix_ad2, mapMatrix_mulVec_map, ad_mul_vec_antisymm, hAdProjZero, neg_zero]; exact funext fun _ => map_zero φ) (j + 1) 0 (by rwa [zero_add]) 0 (φ ∘ a)
    (mulVec_zero _)
  have hMapEq := congrArg (φ.mapMatrix (A * P) *ᵥ ·) hm
  simp only [smul_zero, add_zero, zero_add, pow_one, ad_add, ad_smul, ← mapMatrix_ad2, mulVec_mulVec, mul_add, mul_smul_comm, ← map_mul,
    mul_assoc A P, hProjComm h hV, hProjComm a a1, mulVec_zero] at hMapEq
  rw [← mul_assoc, ← mul_assoc, hA, map_mul, add_mulVec, smul_mulVec, ← mulVec_mulVec, add_eq_zero_iff_eq_neg, ← neg_smul] at hMapEq
  have hPowAction : ∀ k, φ.mapMatrix ((A * ad L K h) ^ k) *ᵥ φ.mapMatrix P *ᵥ (φ ∘ w + ε • m) = (-ε) ^ k • φ.mapMatrix P *ᵥ (φ ∘ w + ε • m) :=
    fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, map_mul, ← mulVec_mulVec, hMapEq, mulVec_smul, ih, smul_smul, pow_succ']
  have hJEq := hPowAction j
  rw [← hC, map_mul, ← mulVec_mulVec, hPowAction, neg_pow, e1, mul_zero, zero_smul, mulVec_zero, mulVec_add, mapMatrix_mulVec_map, hProjIdemVec, mulVec_smul, smul_add,
    smul_smul, neg_pow, mul_assoc, ← pow_succ, e1, mul_zero, zero_smul, add_zero, mul_smul, eq_comm,
    (isUnit_one.neg.pow j).smul_eq_zero] at hJEq
  exact funext fun i => e2 _ (congrFun hJEq i)
omit u in
theorem hLamNonneg2 {R M ι : Type} [CommRing R] [IsDomain R] [Infinite R] [AddCommGroup M] [Module R M] [Finite ι] (v : ι → M)
    (h : ∀ i (c : R), c ≠ 0 → c • v i ≠ 0) : ∃ f : M →+ FractionRing R, ∀ i, f (v i) ≠ 0 := by
  haveI := Infinite.of_injective _ (IsFractionRing.injective R (FractionRing R))
  obtain ⟨φ, p⟩ := Module.exists_dual_forall_apply_ne_zero (K := FractionRing R)
    (fun i => LocalizedModule.mkLinearMap (nonZeroDivisors R) M (v i)) fun i z => by
      obtain ⟨c, e⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors R) _).1 z
      exact h i c.1 (nonZeroDivisors.coe_ne_zero c) e
  exact ⟨φ.toAddMonoidHom.comp (LocalizedModule.mkLinearMap (nonZeroDivisors R) M).toAddMonoidHom, p⟩
omit u in
theorem lam (s : Set Kˣ) (f : s.Finite) (t : ∀ a ∈ s, ∀ m : ℕ, 0 < m → a ^ m ≠ 1) :
    ∃ l : K → K, (∀ a b, a ≠ 0 → b ≠ 0 → l (a * b) = l a + l b) ∧ ∀ a ∈ s, l a ≠ 0 := by
  classical
  haveI := f.to_subtype
  obtain ⟨φ, p⟩ := hLamNonneg2 (R := ℤ) (fun a : s => Additive.ofMul a.1) fun a c z e =>
    t a.1 a.2 c.natAbs (Int.natAbs_pos.2 z) (pow_natAbs_eq_one.2 (congrArg Additive.toMul e))
  let ψ : FractionRing ℤ →+* K := IsFractionRing.lift (g := Int.castRingHom K) Int.cast_injective
  refine ⟨fun a => if h : a = 0 then 0 else ψ (φ (.ofMul (.mk0 a h))), fun a b p q => ?_, fun a q => ?_⟩
  · simp only [dif_neg p, dif_neg q, dif_neg (mul_ne_zero p q), Units.mk0_mul, ofMul_mul, map_add]
  · simpa only [dif_neg a.ne_zero, Units.mk0_val, _root_.map_ne_zero] using p ⟨a, q⟩
omit u in
theorem exists_polynomial_eigen_function (g : SquareMatrix n K) (f : K → K) : ∃ s ∈ Algebra.adjoin K {g}, ∀ μ w, g *ᵥ w = μ • w → s *ᵥ w = f μ • w := by
  classical
  have hEigenvalue := Module.End.finite_hasEigenvalue (toLinAlgEquiv' g)
  refine ⟨aeval g (Lagrange.interpolate hEigenvalue.toFinset id f), aeval_mem_adjoin_singleton K g, fun μ w m => ?_⟩
  by_cases z : w = 0
  · rw [z, mulVec_zero, smul_zero]
  have v : Module.End.HasEigenvector (toLinAlgEquiv' g) μ w := ⟨Module.End.mem_eigenspace_iff.2 ((toLinAlgEquiv'_apply _ _).trans m), z⟩
  rw [← toLinAlgEquiv'_apply, ← aeval_algHom_apply, Module.End.aeval_apply_of_hasEigenvector v]
  exact congrArg (· • w) (Lagrange.eval_interpolate_at_node f (Set.injOn_id _)
    (hEigenvalue.mem_toFinset.2 (Module.End.hasEigenvalue_of_hasEigenvector v)))
theorem exists_semisimple_grading [IsAlgClosed K] (s : ∀ a, ∃ b ∈ V, weightAt L V (a - b)) (hAdZero8 : ∀ x ∈ V, ∀ y ∈ V, ad L K x *ᵥ y = 0) {g : SquareMatrix n K} (g1 : Lie.isAutomorphismMatrix L g)
    (g2 : ∀ x ∈ V, g *ᵥ x = x) (hComp10 : ∀ m : ℕ, 0 < m → ∀ x, g ^ m *ᵥ x = x → x ∈ V) : ∃ h S, ad L K h ∈ Algebra.adjoin K {g} ∧
      ad L K h * (1 - ad L K h * S) = 0 ∧ ∀ x, ad L K h *ᵥ x = 0 ↔ x ∈ V := by
  obtain ⟨t, N, a1, a2, -, hTSpec, hNSpec, hASpec, a7⟩ := exists_jordan_decomposition g1
  obtain ⟨e, rfl⟩ := tripleUltrafilter u a7
  have e1 : e ∈ V := hComp10 1 one_pos e (sub_eq_zero.1 (eq_zero_of_ad_eq_zero2 u (by
    rw [pow_one, ad_sub, sub_eq_zero]
    exact g1.1.mul_right_cancel ((g1.2 e).symm.trans (hNSpec ▸ (hASpec.mul_left (commute_exp rfl).symm).eq)))))
  obtain rfl := eq_zero_of_mem_of_weight u s e1 fun x p => (killing_eq_trace_ad_mul _ _).trans (isNilpotent_trace_of_isNilpotent (hTSpec.imp fun k z => by
    rw [Commute.mul_pow (sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, hAdZero8 e e1 x p, ad_zero])), z, zero_mul])).eq_zero
  rw [ad_zero, IsNilpotent.exp_zero, mul_one] at hNSpec
  subst hNSpec
  have ex : ∀ {W : Type} [AddCommGroup W] [Module K W] (B C : Vec2 n K →ₗ[K] W), (∀ (μ : K) w, μ ≠ 0 → w ≠ 0 → g *ᵥ w = μ • w → B w = C w) →
      ∀ w, B w = C w := fun B C p w => (a2.iSup_eigenspace_eq_top.ge.trans (iSup_le (a := LinearMap.eqLocus B C) fun μ w q => by
    have q := (toLin'_apply _ _).symm.trans (Module.End.mem_eigenspace_iff.1 q)
    by_cases z : w = 0
    · rw [z]; exact zero_mem _
    exact p μ w (fun y => z (mulVec_injective_of_isUnit g1.1 (by rw [q, y, zero_smul, mulVec_zero]))) z q)) (x := w) trivial
  obtain ⟨l, l1, hLSpec⟩ := lam {μ : Kˣ | μ.1 ≠ 1 ∧ Module.End.HasEigenvalue (toLin' g) μ.1}
    (((Module.End.finite_hasEigenvalue _).preimage Units.val_injective.injOn).subset fun _ p => p.2) fun μ ⟨p, q⟩ m m0 z => by
      obtain ⟨w, q⟩ := q.exists_hasEigenvector
      have := q.pow_apply m
      rw [← toLin'_pow, toLin'_apply, ← Units.val_pow_eq_pow_val, z, Units.val_one, one_smul] at this
      exact p (smul_left_injective K q.2 (q.apply_eq_smul.symm.trans (((toLin'_apply _ _).trans (g2 w (hComp10 m m0 w this))).trans
        (one_smul K w).symm)))
  have hLOne : l 1 = 0 := by simpa using l1 1 1 one_ne_zero one_ne_zero
  obtain ⟨δ, d1, d2⟩ := exists_polynomial_eigen_function g l
  obtain ⟨S, -, d3⟩ := exists_polynomial_eigen_function g fun μ => (l μ)⁻¹
  obtain ⟨h, rfl⟩ := tripleUltrafilter u (δ := δ) (ex (adLinear L K ∘ₗ δ.mulVecLin) ((LinearMap.mulLeft K δ - LinearMap.mulRight K δ) ∘ₗ adLinear L K)
    fun μ x p _ q => show ad L K (δ *ᵥ x) = δ * ad L K x - ad L K x * δ from ext_iff_mulVec.2 (ex (mulVecLin _) (mulVecLin _) fun ν y r _ t => by
      rw [mulVecLin_apply, mulVecLin_apply, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, d2 μ x q, d2 ν y t, d2 (μ * ν) _ (by
        rw [harm.monoElt g1.2, q, t, ad_smul, smul_mulVec, mulVec_smul, smul_smul]), l1 μ ν p r, ad_smul, smul_mulVec, mulVec_smul, add_smul,
        add_sub_cancel_right]))
  refine ⟨h, S, d1, ext_iff_mulVec.2 (ex (mulVecLin _) (mulVecLin _) fun μ w _ _ q => ?_), fun x => ⟨fun z => hComp10 1 one_pos x ?_,
    fun p => by rw [d2 1 x (by rw [g2 x p, one_smul]), hLOne, zero_smul]⟩⟩
  · simp only [mulVecLin_apply, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub, d3 μ w q, mulVec_smul, d2 μ w q, smul_smul, zero_mulVec,
      inv_mul_mul_self, ← mul_assoc, sub_self]
  have := ex (mulVecLin (g * (1 - S * ad L K h))) (mulVecLin (1 - S * ad L K h)) (fun μ w p r q => by
    simp only [mulVecLin_apply, ← mulVec_mulVec, sub_mulVec, one_mulVec, d2 μ w q, mulVec_smul, d3 μ w q, smul_smul]
    by_cases y : μ = 1
    · rw [y, hLOne, zero_mul, zero_smul, sub_zero, q, y, one_smul]
    · rw [mul_inv_cancel₀ (a := l μ) (hLSpec (.mk0 μ p) ⟨y, Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2
        ((toLin'_apply _ _).trans q), r⟩⟩), one_smul, sub_self, mulVec_zero]) x
  simpa only [mulVecLin_apply, ← mulVec_mulVec, sub_mulVec, one_mulVec, z, mulVec_zero, sub_zero, pow_one] using this
omit u
variable {U : RationalSubspace n}
theorem ambientCone_le {W : Submodule K (Vec2 n K)} (h : ∀ x ∈ U, ratVecCast K x ∈ W) : ∀ x ∈ baseChangeSpan K U, x ∈ W :=
  fun _ p => Submodule.span_le.2 (by rintro _ ⟨x, q, rfl⟩; exact h x q) p
theorem coeff_mem_subring2 {x} (h : x ∈ U) : ratVecCast K x ∈ baseChangeSpan K U := Submodule.subset_span ⟨x, h, rfl⟩
theorem castMatrix_mulVec (g : SquareMatrix n ℚ) (x) : (Rat.castHom K).mapMatrix g *ᵥ ratVecCast K x = ratVecCast K (g *ᵥ x) := mapMatrix_mulVec_map _ g x
theorem ad_cast_mulVec2 (x y : Vec2 n ℚ) : ad L K (ratVecCast K x) *ᵥ ratVecCast K y = ratVecCast K (ad L ℚ x *ᵥ y) := (congrArg (· *ᵥ _) (mapMatrix_ad2 _ x).symm).trans (castMatrix_mulVec _ y)
theorem ad_cast (v : Vec2 n ℚ) : ad L K (ratVecCast K v) = (Rat.castHom K).mapMatrix (ad L ℚ v) := (mapMatrix_ad2 (Rat.castHom K) v).symm
theorem ad_mulVec_mem_of_ambientCone {W : Submodule K (Vec2 n K)} (h : ∀ x ∈ U, ∀ y ∈ U, ratVecCast K (ad L ℚ x *ᵥ y) ∈ W) : ∀ x ∈ baseChangeSpan K U, ∀ y ∈ baseChangeSpan K U, ad L K x *ᵥ y ∈ W :=
  fun x p => ambientCone_le (W := W.comap (ad L K x).mulVecLin) fun y q => show ad L K x *ᵥ _ ∈ W by
    rw [ad_mul_vec_antisymm]; exact neg_mem (ambientCone_le (W := W.comap (ad L K _).mulVecLin) (fun z r => show ad L K _ *ᵥ _ ∈ W from ad_cast_mulVec2 (L := L) (K := K) y z ▸ h y q z r) x p)
theorem mem_ambientCone_of_kernel {g : SquareMatrix n ℚ} (h : ∀ x, g *ᵥ x = 0 → x ∈ U) {y : Vec2 n K} (e : (Rat.castHom K).mapMatrix g *ᵥ y = 0) : y ∈ baseChangeSpan K U :=
  mem_span_iff_functionals.2 fun φ => h _ (funext fun i => by
    have := congrArg φ (congrFun e i)
    simpa only [mulVec, dotProduct, map_sum, RingHom.mapMatrix_apply, map_apply, Rat.coe_castHom, ← Rat.smul_def, map_smul, smul_eq_mul,
      Pi.zero_apply, map_zero, Function.comp_apply] using this)
theorem exists_orthogonal_complement_decomp {D : Datum2} {U : RationalSubspace D.n} {y} (h : D.TorsionMatrixCompatibility U y) (a : Vec2 D.n K) : ∃ b ∈ baseChangeSpan K U, weightAt D.L (baseChangeSpan K U) (a - b) := by
  choose b b1 b2 using fun i => LinearGroup.CoordinateAgreement.split h (Pi.single i 1)
  refine ⟨∑ i, a i • ratVecCast K (b i), sum_mem fun i _ => Submodule.smul_mem _ _ (coeff_mem_subring2 (b1 i)), fun x p =>
    (toBilin'_apply' _ _ _).symm.trans (LinearMap.mem_ker.1 (ambientCone_le (fun x p => ?_) x p))⟩
  rw [LinearMap.mem_ker, toBilin'_apply']
  conv_lhs => enter [1, 1]; rw [pi_eq_sum_univ' a]
  rw [← Finset.sum_sub_distrib, sum_dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← smul_sub, smul_dotProduct, show Pi.single i 1 - ratVecCast K (b i) = ratVecCast K (Pi.single i 1 - b i) from funext fun s => by
    by_cases e : s = i <;> simp [ratVecCast, e], killing_eq_trace_ad_mul, ad_cast, ad_cast,
    ← map_mul, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, ← killing_eq_trace_ad_mul, show (Pi.single i 1 - b i) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0 from b2 i x p, map_zero, smul_zero]

theorem inverseTransport_of_fixing : InverseTransportPreservesSpan := by
  rintro D U y 𝔱 x ρ ⟨hGenNeZero, u1, hLeMul⟩ ⟨a₀, b1, b2⟩ ⟨t1, t2⟩ ⟨r1, r2, hImageEq⟩ evalFour F _ _ a g a1 e k z hz
  obtain ⟨K, _, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K), Nonempty (Algebra F K) :=
    ⟨AlgebraicClosure F, _, inferInstance, inferInstance, ⟨inferInstance⟩⟩
  rename_i al
  obtain ⟨al⟩ := al
  have u := killing_det_ne_zero (R := K) D.mem
  let φ := algebraMap F K
  have cc : ∀ v : Vec2 D.n ℚ, ratVecCast K v = φ ∘ ratVecCast F v := fun v => funext fun i => (map_ratCast φ _).symm
  have hAdZero8 := ad_mulVec_mem_of_ambientCone (L := D.L) (K := K) (U := 𝔱) (W := ⊥) fun x p y q => by rw [(t2 y).1 q x p]; exact funext fun _ => Rat.cast_zero
  obtain ⟨h, S, h1, h2, h3⟩ := exists_semisimple_grading u (exists_orthogonal_complement_decomp (compatible_of_admissible t1)) hAdZero8 (g := (Rat.castHom K).mapMatrix ρ)
    ⟨((isUnit_iff_isUnit_det _).2 r2.isUnit).map _, mapMatrix3 _ r1.1⟩
    (ambientCone_le (W := LinearMap.eqLocus (mulVecLin _) LinearMap.id) fun v p => (castMatrix_mulVec ρ v).trans (congrArg _ (hImageEq v p)))
    fun m m0 v q => mem_ambientCone_of_kernel (g := ρ ^ m - 1) (fun w s => evalFour m m0 w (by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at s))
      (by rw [map_sub, map_pow, map_one, sub_mulVec, q, one_mulVec, sub_self])
  have i0 := mul_nonsing_inv a ((isUnit_iff_isUnit_det _).1 a1.1)
  obtain ⟨r, hr⟩ := (Algebra.linearMap F K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 φ.injective)
  suffices s : φ.mapMatrix a⁻¹ *ᵥ ratVecCast K z ∈ baseChangeSpan K U by
    rw [cc, mapMatrix_mulVec_map] at s
    refine mem_span_iff_functionals.2 fun ψ => ?_
    convert mem_span_iff_functionals.1 s (ψ ∘ₗ r.toAddMonoidHom.toRatLinearMap) using 1
    exact funext fun i => congrArg ψ (LinearMap.congr_fun hr _).symm
  have k : ∀ v ∈ baseChangeSpan K U, φ.mapMatrix g *ᵥ v ∈ baseChangeSpan K U := ambientCone_le (W := (baseChangeSpan K U).comap (mulVecLin _)) fun v p => by
    show φ.mapMatrix g *ᵥ ratVecCast K v ∈ baseChangeSpan K U
    rw [cc, mapMatrix_mulVec_map]
    exact mem_span_iff_functionals.2 fun ψ => mem_span_iff_functionals.1 (k v p) (ψ ∘ₗ φ.toAddMonoidHom.toRatLinearMap)
  have e := congrArg φ.mapMatrix e
  have i := congrArg φ.mapMatrix i0
  have a2 := mapMatrix3 φ a1.2
  rw [map_mul, map_mul, show φ.mapMatrix (ρ.map Rat.cast) = (Rat.castHom K).mapMatrix ρ from Matrix.ext fun _ _ => map_ratCast φ _] at e
  rw [map_mul, map_one] at i
  generalize φ.mapMatrix a = A, φ.mapMatrix a⁻¹ = A', φ.mapMatrix g = G, (Rat.castHom K).mapMatrix ρ = Q at *
  have i' := mul_eq_one_comm.1 i
  have hAdZero := (a2.inv2 i).ad_mulVec_eq_conj i' h
  have hAdKerIff : ∀ v, ad D.L K (A' *ᵥ h) *ᵥ v = 0 ↔ A *ᵥ v ∈ baseChangeSpan K 𝔱 := fun v => by
    rw [← h3, hAdZero, ← mulVec_mulVec, ← mulVec_mulVec]
    exact ⟨fun p => by rw [← one_mulVec (_ *ᵥ _), ← i, ← mulVec_mulVec, p, mulVec_zero], fun p => by rw [p, mulVec_zero]⟩
  refine mem_of_ad_mulVec_eq_zero u (exists_orthogonal_complement_decomp (compatible_of_admissible ⟨hGenNeZero, u1, hLeMul⟩)) (ad_mulVec_mem_of_ambientCone fun v p w q => coeff_mem_subring2 (u1 v p w q)) (h := A' *ᵥ h) (S := A' * S * A) (coeff_mem_subring2 b1)
    (fun b p => mem_ambientCone_of_kernel b2 (by rwa [mapMatrix_ad2])) ?_ ?_ (fun v w p q => ?_) ((hAdKerIff _).2 (by rw [mulVec_mulVec, i, one_mulVec]; exact coeff_mem_subring2 hz))
  · rw [hAdZero]
    exact Algebra.adjoin_induction (p := fun T _ => ∀ v ∈ baseChangeSpan K U, (A' * T * A) *ᵥ v ∈ baseChangeSpan K U)
      (by rintro _ rfl; rwa [mul_assoc, e, ← mul_assoc, i', one_mul]) (fun c v p => by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, i', smul_mulVec, one_mulVec]; exact Submodule.smul_mem _ c p)
      (fun _ _ _ _ p q v r => by rw [mul_add, add_mul, add_mulVec]; exact add_mem (p v r) (q v r)) (fun T T' _ _ p q v r => by
        convert p _ (q v r) using 1
        rw [mulVec_mulVec, mul_assoc (A' * T), ← mul_assoc A, ← mul_assoc A, i, one_mul, mul_assoc, mul_assoc, mul_assoc]) h1
  · have c : ∀ B, A * (A' * B) = B := fun B => by rw [← mul_assoc, i, one_mul]
    have := congrArg (A' * · * A) h2
    simpa only [hAdZero, mul_sub, sub_mul, mul_one, mul_assoc, c, mul_zero, zero_mul] using this
  · rw [← one_mulVec (_ *ᵥ w), ← i', ← mulVec_mulVec, a2.monoElt, (Submodule.mem_bot K).1 (hAdZero8 _ ((hAdKerIff v).1 p) _ ((hAdKerIff w).1 q)), mulVec_zero]

end PureShimura2.LatticeModel.TorusCentralizer
