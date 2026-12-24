/- Reading edition
Develops root projections, lower weight spaces and idempotent embedding pairs for integral
Lie lattices, and shows how their valuation bounds and Galois invariance transfer along
ring homomorphisms and field automorphisms.
-/

import P.PureShimura.A.ArithmeticMonodromyReductionSteps
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.Instances3
open Matrix NumberField
open L (harm ad_mul_vec_antisymm killing_eq_trace_ad_mul ad_transpose_killing killing_matrix_transpose ad_neg)
open E (ComplexSubfield)
open SubdataAndModularForms (hMem8)

section
variable {n m : ℕ} {L : LieLattice2 n} {L₁ : LieLattice2 m} {K K' : Type} [Field K] [Field K'] {v : Val K} {r s : ℝ} {ι κ μ : Type}
theorem ext_of_mulVec2 [Fintype κ] [DecidableEq κ] {A B : Matrix ι κ K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
section
variable {F : Type} [FunLike F K K'] [RingHomClass F K K'] (f : F)
theorem map_mul8 [Fintype κ] (A : Matrix ι κ K) (B : Matrix κ μ K) : (A * B).map f = A.map f * B.map f :=
  Matrix.ext fun i j => by simp [mul_apply, map_sum]
theorem comp_mulVec_eq_map_mulVec [Fintype κ] (A : Matrix ι κ K) (x : κ → K) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum]
theorem map_sub4 (A B : Matrix ι κ K) : (A - B).map f = A.map f - B.map f := Matrix.ext fun i j => by simp
theorem map_one10 [DecidableEq κ] : (1 : Matrix κ κ K).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem left_auxiliary_condition_proof (t : Finset μ) (A : μ → Matrix ι κ K) : (∑ i ∈ t, A i).map f = ∑ i ∈ t, (A i).map f :=
  Matrix.ext fun i j => by simp [Matrix.sum_apply, map_sum]
theorem map_trace2 [Fintype κ] (A : Matrix κ κ K) : f A.trace = (A.map f).trace := by simp [trace, map_sum]
theorem ad_map_eq_ad_comp (x : Vec2 n K) : (ad L K x).map f = ad L K' (f ∘ x) := Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, map_sum]
end
theorem map_mulVec_eq_zero_of_ker_le [Fintype κ] (f : K →+* K') {A : Matrix ι κ K} {C : Matrix μ κ K} (h : ∀ y, A *ᵥ y = 0 → C *ᵥ y = 0) {y : κ → K'}
    (a : A.map f *ᵥ y = 0) : C.map f *ᵥ y = 0 := by
  let _ := f.toAlgebra
  have e : ∀ (φ : K' →ₗ[K] K) (x : κ → K), φ ((f ∘ x) ⬝ᵥ y) = x ⬝ᵥ (φ ∘ y) := fun φ x => by
    rw [dotProduct, map_sum]; exact Finset.sum_congr rfl fun j _ => φ.map_smul (x j) (y j)
  exact funext fun i => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => (e φ (C i)).trans
    (congrFun (h (φ ∘ y) (funext fun k => (e φ (A k)).symm.trans ((congrArg φ (congrFun a k)).trans φ.map_zero))) i)
variable {h y : Vec2 n K} {i j : ℤ}
theorem mem_wt_iff : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by simp [wt, Module.End.mem_eigenspace_iff]
theorem mem_lowerFilt_of_weight_le (l : j ≤ i) (a : y ∈ wt L h j) : y ∈ lo L h i := le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j l a
theorem lo_le_of_wt_le (V : Submodule K (Vec2 n K)) (a : ∀ j ≤ i, ∀ y ∈ wt L h j, y ∈ V) : lo L h i ≤ V := iSup₂_le a
theorem mem_of_weightSpaces_le {c : ℕ} (z : residualTerm2 L c h) (V : Submodule K (Vec2 n K)) (a : ∀ j, ∀ y ∈ wt L h j, y ∈ V) (y : Vec2 n K) : y ∈ V :=
  (z.ge.trans (iSup₂_le fun j _ => a j)) trivial
theorem mulVec_mem_lo_of_intertwine {h₁ : Vec2 m K} {M : Matrix (Fin m) (Fin n) K} (e : M * ad L K h = ad L₁ K h₁ * M) (a : y ∈ lo L h i) :
    M *ᵥ y ∈ lo L₁ h₁ i := lo_le_of_wt_le ((lo L₁ h₁ i).comap M.mulVecLin) (fun j l y b => mem_lowerFilt_of_weight_le l (mem_wt_iff.2 (by
  rw [mulVecLin_apply, mulVec_mulVec, ← e, ← mulVec_mulVec, mem_wt_iff.1 b, mulVec_smul]))) a
theorem mem_lo_map_of_mem (f : K →+* K') (a : y ∈ lo L h i) : f ∘ y ∈ lo L (f ∘ h) i := by
  let V : Submodule K (Vec2 n K) := ⟨⟨⟨{y | f ∘ y ∈ lo L (f ∘ h) i}, fun {x y} a b =>
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_add (x k) (y k))).mpr (add_mem a b)⟩,
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_zero)).mpr (zero_mem _)⟩, fun c x a =>
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_mul c (x k))).mpr (Submodule.smul_mem _ (f c) a)⟩
  refine lo_le_of_wt_le V (fun j l y b => mem_lowerFilt_of_weight_le l (mem_wt_iff.2 ?_)) a
  rw [← ad_map_eq_ad_comp, ← comp_mulVec_eq_map_mulVec, mem_wt_iff.1 b]; exact funext fun k => by simp
theorem ad_mulVec_center_eq_mul {z : SquareMatrix n K} (hz : z ∈ lieCenter L K) (a : Vec2 n K) : ad L K (z *ᵥ a) = z * ad L K a := ext_of_mulVec2 fun y => by
  rw [ad_mul_vec_antisymm, mulVec_mulVec, ← hz, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm a, mulVec_neg]
theorem map_mem_lieCenter (σ : K ≃+* K) {z : SquareMatrix n K} (hz : z ∈ lieCenter L K) : z.map σ ∈ lieCenter L K := fun x => by
  rw [show x = σ ∘ σ.symm ∘ x from funext fun k => by simp, ← ad_map_eq_ad_comp, ← map_mul8, ← map_mul8, hz]
theorem spec {c : ℕ} (z : residualTerm2 L c h) {a : K} (m : a ∈ spectrum K (ad L K h)) : ∃ i : ℤ, a = i := by
  by_contra! e
  refine m (mulVec_surjective_iff_isUnit.1 (mem_of_weightSpaces_le z (LinearMap.range (mulVecLin _)) fun j y b => ⟨(a - j)⁻¹ • y, ?_⟩))
  rw [mulVecLin_apply, mulVec_smul, sub_mulVec, mem_wt_iff.1 b, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 (e j))]

structure IsLieEmbedding (L : LieLattice2 n) (L₁ : LieLattice2 m) (J : Matrix (Fin m) (Fin n) K) (J' : Matrix (Fin n) (Fin m) K) (ε : SquareMatrix n K) : Prop where
  a : J' * J = ε
  b : J * ε = J
  c : ε * J' = J'
  d : J * J' ∈ lieCenter L₁ K
  e : ε ∈ lieCenter L K
  f : ∀ a, ad L₁ K (J *ᵥ a) = J * ad L K a * J'
variable {J : Matrix (Fin m) (Fin n) K} {J' : Matrix (Fin n) (Fin m) K} {ε : SquareMatrix n K} (p : IsLieEmbedding L L₁ J J' ε)
include p
theorem IsLieEmbedding.embed_mul_ad_eq_ad_mul_embed (y : Vec2 m K) : J * ad L K (J' *ᵥ y) = ad L₁ K y * J := by
  have := congrArg (· * J) (p.f (J' *ᵥ y))
  simp only [mulVec_mulVec, ad_mulVec_center_eq_mul p.d, p.d y] at this
  rwa [Matrix.mul_assoc, Matrix.mul_assoc, p.a, p.b, Matrix.mul_assoc, p.a, Matrix.mul_assoc, ← p.e, ← Matrix.mul_assoc, p.b,
    eq_comm] at this
theorem IsLieEmbedding.retract_mul_ad_eq (y : Vec2 m K) : J' * ad L₁ K y = ad L K (J' *ᵥ y) * J' := by
  have := congrArg (J' * ·) (p.f (J' *ᵥ y))
  simp only [mulVec_mulVec, ad_mulVec_center_eq_mul p.d, ← Matrix.mul_assoc, p.a, p.c] at this
  rwa [p.e, Matrix.mul_assoc, p.c] at this
theorem IsLieEmbedding.killingMatrix2 : Jᵀ * killingMatrix2 L₁ K = killingMatrix2 L K * J' := ext_of_mulVec2 fun y => funext fun k => by
  have : ∀ a, a ⬝ᵥ (Jᵀ * PureShimura2.killingMatrix2 L₁ K) *ᵥ y = a ⬝ᵥ (PureShimura2.killingMatrix2 L K * J') *ᵥ y := fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, p.f, Matrix.mul_assoc, p.retract_mul_ad_eq,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, p.a, ← p.e, ← ad_mulVec_center_eq_mul p.e, mulVec_mulVec, p.c]
  simpa using this (Pi.single k 1)
theorem IsLieEmbedding.map (σ : K ≃+* K) : IsLieEmbedding L L₁ (J.map σ) (J'.map σ) (ε.map σ) :=
  ⟨by rw [← map_mul8, p.a], by rw [← map_mul8, p.b], by rw [← map_mul8, p.c], map_mul8 σ J J' ▸ map_mem_lieCenter σ p.d, map_mem_lieCenter σ p.e, fun x => by
    rw [show x = σ ∘ σ.symm ∘ x from funext fun k => by simp, ← comp_mulVec_eq_map_mulVec, ← ad_map_eq_ad_comp, ← ad_map_eq_ad_comp, ← map_mul8, ← map_mul8, p.f]⟩
omit p

variable {T : Submodule K (Vec2 n K)} (R : RootDecomposition L T) {a : Vec2 n K} (k : Fin R.m)
theorem exists_proj_eq_smul_rootVector (y : Vec2 n K) : ∃ c : K, c • R.z k = R.π k *ᵥ y := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
theorem ext_of_toral_and_roots {A B : Matrix ι (Fin n) K} (p : ∀ a ∈ T, A *ᵥ a = B *ᵥ a) (q : ∀ k, A *ᵥ R.z k = B *ᵥ R.z k) : A = B :=
  ext_of_mulVec2 fun y => by
    rw [← sub_add_cancel y (∑ k, R.π k *ᵥ y), mulVec_add, mulVec_add, p _ (R.dec y).1, mulVec_sum, mulVec_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => let ⟨c, e⟩ := exists_proj_eq_smul_rootVector R k y; by rw [← e, mulVec_smul, mulVec_smul, q])
theorem ad_mul_proj_eq_smul_proj (m : a ∈ T) : ad L K a * R.π k = R.α k a • R.π k := ext_of_mulVec2 fun y => by
  obtain ⟨c, e⟩ := exists_proj_eq_smul_rootVector R k y
  rw [← mulVec_mulVec, smul_mulVec, ← e, mulVec_smul, ((R.norm_charpoly_root_le a m).2 k).1, smul_comm]
theorem proj_mul_ad_eq_smul_proj (m : a ∈ T) : R.π k * ad L K a = R.α k a • R.π k := ext_of_toral_and_roots R
  (fun b q => by rw [← mulVec_mulVec, smul_mulVec, (R.norm_charpoly_root_le a m).1 b q, (R.consequence_of_common_and_shared k).2.2.2 b q, mulVec_zero, smul_zero]) fun j => by
    rw [← mulVec_mulVec, smul_mulVec, ((R.norm_charpoly_root_le a m).2 j).1, mulVec_smul]
    obtain rfl | e := eq_or_ne k j
    exacts [rfl, by rw [(R.consequence_of_common_and_shared j).2.2.1 k e, smul_zero, smul_zero]]
theorem proj_mul_self : R.π k * R.π k = R.π k := ext_of_mulVec2 fun y => by
  obtain ⟨c, e⟩ := exists_proj_eq_smul_rootVector R k y
  rw [← mulVec_mulVec, ← e, mulVec_smul, (R.consequence_of_common_and_shared k).2.1]
theorem compl_proj_mulVec_mem_torus (y : Vec2 n K) : (1 - ∑ k, R.π k) *ᵥ y ∈ T := by
  rw [sub_mulVec, one_mulVec, sum_mulVec]; exact (R.dec y).1
theorem compl_proj_fixes_torus (m : a ∈ T) : (1 - ∑ k, R.π k) *ᵥ a = a := by
  rw [sub_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_zero fun k _ => (R.consequence_of_common_and_shared k).2.2.2 a m, sub_zero]
theorem compl_proj_mul_proj_eq_zero : (1 - ∑ k, R.π k) * R.π k = 0 := ext_of_mulVec2 fun y => by
  obtain ⟨c, e⟩ := exists_proj_eq_smul_rootVector R k y
  rw [← mulVec_mulVec, ← e, mulVec_smul, sub_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_single k
    (fun j _ q => (R.consequence_of_common_and_shared k).2.2.1 j q) (by simp), (R.consequence_of_common_and_shared k).2.1, sub_self, smul_zero, zero_mulVec]
theorem proj_mulVec_eq_zero_of_weight_ne (m : a ∈ T) (b : y ∈ wt L a i) (e : R.α k a ≠ i) : R.π k *ᵥ y = 0 := by
  have := congrArg (· *ᵥ y) (proj_mul_ad_eq_smul_proj R k m)
  simp only [← mulVec_mulVec, mem_wt_iff.1 b, mulVec_smul, smul_mulVec] at this
  exact (smul_eq_zero.1 ((sub_smul _ _ _).trans (sub_eq_zero.2 this.symm))).resolve_left (sub_ne_zero.2 e)
theorem exists_int_root_value {c : ℕ} (m : a ∈ T) (z : residualTerm2 L c a) : ∃ i : ℤ, R.α k a = i := by
  by_contra! e
  exact (R.consequence_of_common_and_shared k).1 ((R.consequence_of_common_and_shared k).2.1.symm.trans (mem_of_weightSpaces_le z (LinearMap.ker (R.π k).mulVecLin) (fun j y b => proj_mulVec_eq_zero_of_weight_ne R k m b (e j)) _))
theorem root_opposite_opposite : R.conjIndex2 (R.conjIndex2 k) = k := R.inj _ _ fun a m => by rw [((R.norm_charpoly_root_le a m).2 (R.conjIndex2 k)).2, ((R.norm_charpoly_root_le a m).2 k).2, neg_neg]
variable [CharZero K]
theorem proj_mulVec_eq_zero_of_mem_lo_zero (m : a ∈ T) (z : R.z k ∈ lo L (-a) (-1)) (b : y ∈ lo L a 0) : R.π k *ᵥ y = 0 :=
  lo_le_of_wt_le (LinearMap.ker (R.π k).mulVecLin) (fun i l y b => proj_mulVec_eq_zero_of_weight_ne R k m b fun e => (R.consequence_of_common_and_shared k).1 ((R.consequence_of_common_and_shared k).2.1.symm.trans
    (lo_le_of_wt_le (LinearMap.ker (R.π k).mulVecLin) (fun j l' y b => proj_mulVec_eq_zero_of_weight_ne R k (neg_mem m) b fun e' => by
      rw [map_neg, e] at e'; norm_cast at e'; omega) z))) b
theorem eq_mul_proj_of_eigen {A : Matrix ι (Fin n) K} (p : ∀ a ∈ T, A * ad L K a = R.α k a • A) : A = A * R.π k := by
  have q : ∀ a ∈ T, ∀ y, A *ᵥ ad L K a *ᵥ y = R.α k a • A *ᵥ y := fun a m y => by rw [mulVec_mulVec, p a m, smul_mulVec]
  refine ext_of_toral_and_roots R (fun b m => ?_) fun j => ?_
  · have := q _ (R.co k).1 b
    rw [(R.norm_charpoly_root_le _ (R.co k).1).1 b m, ((R.co k).2.2 k).1, (R.co k).2.1, mulVec_zero, eq_comm, smul_eq_zero] at this
    rw [← mulVec_mulVec, (R.consequence_of_common_and_shared k).2.2.2 b m, mulVec_zero, this.resolve_left (by norm_num)]
  · obtain rfl | e := eq_or_ne k j
    · rw [← mulVec_mulVec, (R.consequence_of_common_and_shared k).2.1]
    · obtain ⟨a, m, w⟩ : ∃ a ∈ T, R.α j a - R.α k a ≠ 0 := by
        by_contra! w
        exact e (R.inj _ _ fun a m => (sub_eq_zero.1 (w a m)).symm)
      have := q a m (R.z j)
      rw [((R.norm_charpoly_root_le a m).2 j).1, mulVec_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at this
      rw [← mulVec_mulVec, (R.consequence_of_common_and_shared j).2.2.1 k e, mulVec_zero, this.resolve_left w]
theorem proj_opposite_transpose_killing : (R.π (R.conjIndex2 k))ᵀ * killingMatrix2 L K = killingMatrix2 L K * R.π k := by
  have p : ∀ k, (R.π (R.conjIndex2 k))ᵀ * killingMatrix2 L K = (R.π (R.conjIndex2 k))ᵀ * killingMatrix2 L K * R.π k := fun k => eq_mul_proj_of_eigen R k fun a m => by
    rw [Matrix.mul_assoc, ← neg_neg (killingMatrix2 L K * _), ← ad_transpose_killing, mul_neg, ← Matrix.mul_assoc, ← transpose_mul, ad_mul_proj_eq_smul_proj R _ m,
      ((R.norm_charpoly_root_le a m).2 k).2, transpose_smul, smul_mul_assoc, neg_smul, neg_neg]
  have := congrArg transpose (p (R.conjIndex2 k))
  simp only [root_opposite_opposite, transpose_mul, transpose_transpose, killing_matrix_transpose] at this
  rw [this, p k, Matrix.mul_assoc]
theorem proj_mul_central_mul_proj (z : ε ∈ lieCenter L K) : R.π k * ε * R.π k = R.π k * ε := (eq_mul_proj_of_eigen R k fun a m => by
  rw [Matrix.mul_assoc, z, ← Matrix.mul_assoc, proj_mul_ad_eq_smul_proj R k m, smul_mul_assoc]).symm
include R in
theorem mulVec_mem_toral_of_mem_center (z : ε ∈ lieCenter L K) (m : a ∈ T) : ε *ᵥ a ∈ T := by
  have := (R.dec (ε *ᵥ a)).1
  rwa [Finset.sum_eq_zero fun k _ => by
    rw [mulVec_mulVec, ← proj_mul_central_mul_proj R k z, ← mulVec_mulVec, (R.consequence_of_common_and_shared k).2.2.2 a m, mulVec_zero], sub_zero] at this

omit [CharZero K]
theorem mono45 {x : ι → K} (a : logT v r x) (l : r ≤ s) : logT v s x := fun i => (a i).trans l
theorem mono30 {A : Matrix ι κ K} (a : RationalPeriodMap v r A) (l : r ≤ s) : RationalPeriodMap v s A := fun i j => (a i j).trans l
theorem sub8 {x y : ι → K} (a : logT v r x) (b : logT v r y) : logT v r (x - y) := by
  rw [sub_eq_add_neg]; exact logT.add a fun i => by simpa using b i
theorem one_sub_sum_bounded [Fintype ι] {π : ι → SquareMatrix n K} (l : 1 ≤ r) (a : ∀ i, RationalPeriodMap v r (π i)) : RationalPeriodMap v r (1 - ∑ i, π i) := fun i =>
  sub8 (mono30 entryBound_one l i) fun j => by
    rw [Matrix.sum_apply]; exact nu_sum_le _ (one_pos.le.trans l) fun k _ => a k i j
theorem trace_val_le_of_entries {A : SquareMatrix n K} (a : RationalPeriodMap v r A) (l : 0 ≤ r) : v.ν A.trace ≤ r := nu_sum_le _ l fun i _ => a i i
end
theorem norm2 (l : pairConsistencyIndicator) {N : ℕ} (h : 0 < N) : ‖(N : ℚ_[l])‖ = ((l.1 : ℝ) ^ N.factorization l)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ l.2,
    _root_.zpow_neg, zpow_natCast]
theorem one_le_prime (l : pairConsistencyIndicator) : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.one_le
variable {ι κ : Type} {l : ℕ} [Fact l.Prime] (v : Place2 l) (σ : ℂ ≃+* ℂ)
theorem valuation_natCast_eq_padicNorm (N : ℕ) : v.ν N = ‖(N : ℚ_[l])‖ := by rw [← v.nm, map_natCast v.κ]
theorem bounded_map_padic_embedding {r : ℝ} {A : Matrix ι κ ℚ_[l]} (a : RationalPeriodMap (padicVal l) r A) : RationalPeriodMap v.toVal r (A.map v.κ) := fun i j => (v.nm _).trans_le (a i j)
theorem map_reindex_conj_eq_complexMatrix {n : ℕ} (g : FiniteGrowthAlgebra n) : (shiftedCoordEval l g).1.map v.κ = hMem8 g.1 := Matrix.ext fun i j => map_ratCast v.κ _
theorem complexMatrix_map_ringEquiv2 (A : Matrix ι κ ℚ) : (hMem8 A).map σ = hMem8 A := Matrix.ext fun i j => map_ratCast σ _
theorem map_eq_self_of_entries_fixed {F : ComplexSubfield} {A : Matrix ι κ ℂ} (a : entriesInField F A) (e : IsRelated2 F σ (.refl ℂ)) : A.map σ = A := Matrix.ext fun i j => e _ (a i j)
theorem bounded_map_of_scaled_integral (main_statement_of_inputs4 : BoundedSplitPrimeForPairs) (w : Val ℂ) {q q₁ : ℕ} {A : Matrix ι κ ℂ} (a : IsIntegralWithDenom q A) (d : q ∣ q₁) (p : 0 < q₁) :
    RationalPeriodMap w (w.ν q₁)⁻¹ (A.map σ) := fun i j => by
  obtain ⟨k, rfl⟩ := d
  have := (main_statement_of_inputs4 2).2.1 w _ (((a i j).nsmul k).map σ.toRingHom.toIntAlgHom)
  rw [inv_eq_one_div, le_div_iff₀ (w.ν.pos (Nat.cast_ne_zero.2 p.ne')), ← map_mul]
  convert this using 2
  simp; ring
theorem comp_mem_degreeBlock_of_ringEquiv {n : ℕ} {U : RationalSubspace n} {a : Vec2 n ℂ} (h : a ∈ degreeBlock U) : σ ∘ a ∈ degreeBlock U :=
  L.mem_rationalSpan_iff_forall_functional.2 fun φ => L.mem_rationalSpan_iff_forall_functional.1 h (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)
theorem embeddingPair_of_reduction {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q) (z : ε ∈ lieCenter D.L ℂ) : IsLieEmbedding D.L D₁.L b.J b.J' ε :=
  ⟨b.conj_mul_eq2.1, b.conj_mul_eq2.2.1, b.conj_mul_eq2.2.2.1, b.conj_mul_eq2.2.2.2.2.1, z, b.conj_mul_eq2.2.2.2.2.2.2⟩
theorem compl_proj_map_eq_self {D : Datum2} {x : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n} {δ : SquareMatrix D.n ℚ} {R : RootDecomposition D.L (degreeBlock 𝔱)} {F : ComplexSubfield} {q : ℕ} (r : firstRadius x δ R F q) :
    (1 - ∑ k, R.π k).map σ = 1 - ∑ k, R.π k := by
  have : (1 - ∑ k, R.π k) * (1 - ∑ k, R.π k).map σ = (1 - ∑ k, R.π k).map σ := ext_of_mulVec2 fun y => by
    rw [show y = σ ∘ σ.symm ∘ y from funext fun k => by simp, ← mulVec_mulVec, ← comp_mulVec_eq_map_mulVec, compl_proj_fixes_torus R (comp_mem_degreeBlock_of_ringEquiv σ (compl_proj_mulVec_mem_torus R _))]
  rw [← this, map_sub4, map_one10, left_auxiliary_condition_proof, mul_sub, mul_one, Finset.mul_sum, sub_eq_self]
  exact Finset.sum_eq_zero fun k _ => let ⟨j, e⟩ := (r.pr k).2.2.2.2.2 σ; by rw [e, compl_proj_mul_proj_eq_zero]
end PureShimura2.PadicLevelBounds.Instances3
