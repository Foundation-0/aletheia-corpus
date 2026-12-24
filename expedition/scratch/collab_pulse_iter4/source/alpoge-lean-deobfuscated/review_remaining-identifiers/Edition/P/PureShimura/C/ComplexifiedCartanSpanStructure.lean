/- Reading edition
Studies the complex span of a rational torus inside a structured Lie algebra, proving it
is abelian, Galois stable, and self-centralizing, and that conjugating structure constants
transforms the Killing matrix by congruence.
-/

import P.PureShimura.R.ReductiveStructureReductionStatements
import P.PureShimura.R.RootSpaceCubeNilpotency
import P.PureShimura.I.IntegralBasisAdaptedToCartan
import P.PureShimura.G.GaloisActionOnRationalTori
import P.PureShimura.G.GaloisTwistedSplitGadgets
import P.PureShimura.T.TensorPowerMatrixMinors
import P.PureShimura.S.StandardRootGradingFromStructureConstants

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.M
open Matrix PureShimura2.L PureShimura2.Lie PureShimura2.LT PureShimura2.LT.A Complex
variable {D : Datum2} {𝔱 : RationalSubspace D.n} {x : Vec2 D.n ℂ}

theorem finiteness_branch_of_auxiliary_results (y : Vec2 D.n ℂ) : B D.L (permutationTags D.y₀) (B D.L (permutationTags D.y₀) (B D.L (permutationTags D.y₀) y)) = -B D.L (permutationTags D.y₀) y := by
  simpa only [pow_three, ← mulVec_mulVec, neg_mulVec, bracket_apply] using congrArg (· *ᵥ y) (ad_complex_cube D.mem)
theorem mem_of_invariant2 (s : Top.IsVariableOrZero D) {W : Submodule ℂ (Vec2 D.n ℂ)} (w : Lie.Sub D.L W) (g : ∀ σ, ∀ x ∈ W, S σ x ∈ W)
    (p : ∀ y, B D.L (permutationTags D.y₀) y ∈ W) (x : Vec2 D.n ℂ) : x ∈ W := by
  obtain ⟨E, q, -⟩ := s
  obtain ⟨N, s, p', le⟩ : ∃ N : Submodule ℂ (Vec2 D.n ℂ), Lie.Sub D.L N ∧ (∀ y, B D.L (permutationTags D.y₀) y ∈ N) ∧
      ∀ W, Lie.Sub D.L W → (∀ y, B D.L (permutationTags D.y₀) y ∈ W) → N ≤ W :=
    ⟨sInf {W | Lie.Sub D.L W ∧ ∀ y, B D.L (permutationTags D.y₀) y ∈ W}, fun x a y b => Submodule.mem_sInf.2 fun W h =>
      h.1 x (Submodule.mem_sInf.1 a W h) y (Submodule.mem_sInf.1 b W h), fun y => Submodule.mem_sInf.2 fun W h => h.2 y,
      fun W a b => sInf_le ⟨a, b⟩⟩
  have i : ∀ y ∈ N, ∀ x, B D.L y x ∈ N := fun y m x => by
    have k : B D.L (x + B D.L (permutationTags D.y₀) (B D.L (permutationTags D.y₀) x)) y ∈ N := (le _ (shiftDerivation s s _) (fun y => ⟨p' y,
      show B D.L _ (B D.L (permutationTags D.y₀) y) ∈ N by
        rw [map_log_jacobian_det, bracket_antisymm _ (permutationTags D.y₀), map_add (B D.L (permutationTags D.y₀)) x, finiteness_branch_of_auxiliary_results, add_neg_cancel, neg_zero, map_zero, LinearMap.zero_apply, zero_add]
        exact p' _⟩) m).2
    rw [map_add, LinearMap.add_apply] at k
    rw [bracket_antisymm]
    exact neg_mem ((add_mem_cancel_right (s _ (p' _) y m)).1 k)
  have u : ⨆ j, q.U j ≤ (W.restrictScalars ℚ).comap (hLowBound3 D.n) := iSup_le fun j t m => by
    obtain ⟨-, hIndexProperty, -, σ, a⟩ := q.bounded_equiv_of_indep_specialization j
    obtain ⟨l, a⟩ := Function.ne_iff.1 a
    have all := (q.P j).isActiveSlot.1.con {i | S σ ((q.P j).e i) ∈ N} ⟨l, (N.smul_mem_iff (mul_ne_zero I_ne_zero
      (Int.cast_ne_zero.2 a))).1 ((congrArg (· ∈ N) ((q.P j).third_joint_of_generation_and_bounds σ l)).mp (p' _))⟩ fun l a k z => by
        have e : B D.L (B D.L ((q.P j).e l) ((q.P j).f l)) ((q.P j).e k) = _ := ((q.P j).rel k l).1
        have := i _ (i _ a (S σ ((q.P j).f l))) (S σ ((q.P j).e k))
        rw [← galoisMap_bracket, ← galoisMap_bracket, e, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ] at this
        exact (N.smul_mem_iff (Int.cast_ne_zero.2 fun e => z ((congrFun₂ hIndexProperty l k).symm.trans e))).1 this
    refine (q.P j).gen.2 ⟨w, fun τ l => ?_⟩ (Submodule.subset_span ⟨t, m, rfl⟩)
    have := g τ _ (g σ.symm _ (le W w p (all.ge trivial : l ∈ _)))
    rwa [galoisMap_symm_galoisMap] at this
  refine Submodule.span_le.2 ?_ ((mem_span_iff_functionals (U := ⊤) (y := x)).2 fun _ => trivial)
  rintro _ ⟨t, -, rfl⟩
  exact u (q.sum.1.ge (trivial : t ∈ ⊤))
theorem ker_bracket_isLieSub (x : Vec2 D.n ℂ) : Lie.Sub D.L (LinearMap.ker (B D.L x)) := fun y a z b => show B D.L x (B D.L y z) = 0 by
  rw [map_log_jacobian_det, a, b, map_zero, map_zero, LinearMap.zero_apply, add_zero]
theorem sourceSlot (s : Top.IsVariableOrZero D) : E.SourceSlot D := fun a h => by
  have r : ad D.L ℝ (countable_algebraicClosure_rat a) * ad D.L ℝ D.y₀ = 0 := matrix_ext_of_dot_mul_vec fun u v => by
    have := EntrywiseAnalyticAt.G.hasDerivAt_bilinear_exp_smul (ad D.L ℝ v) (u ᵥ* ad D.L ℝ (countable_algebraicClosure_rat a)) D.y₀ 0
    have := this.unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => by
      change _ ⬝ᵥ _ = (0 : ℝ)
      rw [← dotProduct_mulVec, ad_mul_vec_antisymm, ← ad_smul, h _ (exp_ad_mem_hermitianDomain (s • v) (mem_connectedComponentIn D.mem)), neg_zero,
        dotProduct_zero]))
    rw [zero_smul, NormedSpace.exp_zero, one_mulVec, ← dotProduct_mulVec] at this
    rw [← mulVec_mulVec, ad_mul_vec_antisymm D.y₀, mulVec_neg, dotProduct_neg, this, neg_zero, zero_mulVec, dotProduct_zero]
  have := eq_zero_of_ad_eq_zero D.mem (ext_iff_mulVec.2 fun x => (mem_of_invariant2 s (ker_bracket_isLieSub (hLowBound3 _ a)) (fun σ x m => ?_) (fun y => ?_) x).trans
    (zero_mulVec x).symm)
  · exact funext fun i => (algebraMap ℚ ℂ).injective ((congrFun this i).trans (map_zero _).symm)
  · change B D.L _ _ = 0
    rw [← show S σ (hLowBound3 _ a) = _ from galois_ratToComplex σ a, ← galoisMap_bracket, m, map_zero]
  · change ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ y = 0
    rw [ratToComplex_eq_ofReal, ad_complexify, ad_complexify, mulVec_mulVec, ← show _ = (ad D.L ℝ (countable_algebraicClosure_rat a)).map ofReal * (ad D.L ℝ D.y₀).map ofReal from
      Matrix.map_mul (f := ofRealHom), r, Matrix.map_zero _ (map_zero _), zero_mulVec]

theorem comp_mulVec_map2 {n : ℕ} (φ : ℂ →ₗ[ℚ] ℚ) (A : SquareMatrix n ℚ) (y : Vec2 n ℂ) : φ ∘ (A.map (algebraMap ℚ ℂ) *ᵥ y) = A *ᵥ (φ ∘ y) :=
  funext fun i => by
    simp only [mulVec, dotProduct, Function.comp_apply, map_sum, map_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem complexify_mem_span {t : Vec2 D.n ℚ} (m : t ∈ 𝔱) : hLowBound3 _ t ∈ degreeBlock 𝔱 := Submodule.subset_span ⟨t, m, (ratToComplex_eq_ofReal t).symm⟩
theorem degreeBlock_le2 {W : Submodule ℂ (Vec2 D.n ℂ)} (h : ∀ t ∈ 𝔱, hLowBound3 _ t ∈ W) : degreeBlock 𝔱 ≤ W :=
  Submodule.span_le.2 fun _ ⟨t, m, e⟩ => ((ratToComplex_eq_ofReal t).trans e : hLowBound3 _ t = _) ▸ h t m
theorem mem_degreeBlock {y : Vec2 D.n ℝ} (m : y ∈ project2 𝔱) : permutationTags y ∈ degreeBlock 𝔱 :=
  mem_rationalSpan_iff_forall_functional.2 fun φ => mem_real_span_iff_rho_add_central.1 m (φ.comp (ofRealAm.toLinearMap.restrictScalars ℚ))
theorem span_real_image_eq_complexSpan : Submodule.span ℂ (permutationTags '' (project2 𝔱 : Set (Vec2 D.n ℝ))) = degreeBlock 𝔱 :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨_, m, e⟩ => e ▸ mem_degreeBlock m) (Submodule.span_mono fun _ ⟨_, m, e⟩ => ⟨_, cast_mem_realSpan m, e⟩)
theorem complexSpan_galois_stable (σ : IsIntegralAutomorph) (m : x ∈ degreeBlock 𝔱) : S σ x ∈ degreeBlock 𝔱 :=
  mem_rationalSpan_iff_forall_functional.2 fun φ => mem_rationalSpan_iff_forall_functional.1 m (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
section
variable (b : normProduct.IsAdaptedSelfCentralizingSubspace D D.y₀ 𝔱)
include b
theorem complexSpan_bracket_eq_zero : ∀ x ∈ degreeBlock 𝔱, ∀ y ∈ degreeBlock 𝔱, B D.L x y = 0 := fun _ a y m => degreeBlock_le2 (W := LinearMap.ker ((B D.L).flip y))
  (fun t k => degreeBlock_le2 (W := LinearMap.ker (B D.L (hLowBound3 _ t))) (fun u l => (ratToComplex_ad_mulVec t u).symm.trans (by
    rw [(b.2.1 t).1 k u l, map_zero])) m) a
theorem mem_complexSpan_of_ad_sq_zero (h : ∀ t ∈ 𝔱, B D.L (hLowBound3 _ t) (B D.L (hLowBound3 _ t) x) = 0) : x ∈ degreeBlock 𝔱 := mem_rationalSpan_iff_forall_functional.2 fun φ => (b.2.1 _).2 fun t m => by
  have := (fiberPerm (x := x) (l := 0) D.mem (t := countable_algebraicClosure_rat t) (ofReal_injective2 ((ofReal_ad_mulVec _ _).trans
    ((complexSpan_bracket_eq_zero b _ (mem_degreeBlock b.1.2.2) _ (mem_degreeBlock (cast_mem_realSpan m))).trans (funext fun _ => ofReal_zero.symm))))).2 (ratToComplex_eq_ofReal t ▸ h t m :)
  rw [← ratToComplex_eq_ofReal, ad_ratToComplex] at this
  rw [ad_mul_vec_antisymm, ← comp_mulVec_map2, this]
  exact funext fun _ => neg_eq_zero.2 (map_zero φ)
theorem ad_cube_zero_of_weight_vector (s : Top.IsVariableOrZero D) (w : ∀ h ∈ degreeBlock 𝔱, ∃ c : ℂ, B D.L h x = c • x) (n : x ∉ degreeBlock 𝔱) (z : Vec2 D.n ℂ) :
    B D.L x (B D.L x (B D.L x z)) = 0 := by
  by_cases h : ∀ y σ, B D.L (S σ x) (B D.L (permutationTags D.y₀) y) = 0
  · have m : ∀ {y}, y ∈ ⨅ σ, LinearMap.ker (B D.L (S σ x)) ↔ ∀ σ, B D.L (S σ x) y = 0 := Submodule.mem_iInf _
    exact m.1 (mem_of_invariant2 s (fun y u z v => m.2 fun σ => ker_bracket_isLieSub _ y (m.1 u σ) z (m.1 v σ)) (fun σ y u => m.2 fun τ => by
      rw [← galoisMap_galoisMap_symm σ (S τ x), ← galoisMap_bracket, galoisMap_galoisMap, m.1 u, map_zero]) (fun y => m.2 (h y)) _) (.refl ℂ)
  obtain ⟨y, σ, d⟩ : ∃ y σ, B D.L (S σ x) (B D.L (permutationTags D.y₀) y) ≠ 0 := by simpa only [not_forall] using h
  refine by_contra fun k => galoisMap_ne_zero (σ := σ) k ?_
  rw [galoisMap_bracket, galoisMap_bracket, galoisMap_bracket]
  let := hModLoc D.L ℂ; let := la D.L ℂ
  have := isKilling_of_period D.L ℂ D.mem
  let H : LieSubalgebra ℂ (Vec2 D.n ℂ) := ⟨degreeBlock 𝔱, fun {x y} u v => (congrArg (· ∈ degreeBlock 𝔱) (complexSpan_bracket_eq_zero b x u y v)).mpr (zero_mem _)⟩
  have := isCartan (H := H) (complexSpan_bracket_eq_zero b) fun y k => mem_complexSpan_of_ad_sq_zero b fun t m => k _ (complexify_mem_span m)
  refine ResidueVector (H := H) (fun h m => ?_) (fun m => n (galoisMap_symm_galoisMap σ x ▸ complexSpan_galois_stable σ.symm m)) (mem_degreeBlock b.1.2.2) finiteness_branch_of_auxiliary_results d _
  obtain ⟨c, e⟩ := w _ (complexSpan_galois_stable σ.symm m)
  exact ⟨σ c, show B D.L h _ = _ by rw [← galoisMap_smul, ← e, galoisMap_bracket, galoisMap_galoisMap_symm]⟩
theorem right_independent_of_basis_change : ∃ (v : Fin D.n → Vec2 D.n ℂ) (c : Fin D.n → SquareMatrix D.n ℤ) (T : Set (Fin D.n)), IsUnit (of v)ᵀ ∧
    (∀ i j, IsAlgebraic ℚ (v i j)) ∧ (∀ i j, B D.L (v i) (v j) = ∑ k, (c i k j : ℂ) • v k) ∧
    (∀ i ∈ T, v i ∈ degreeBlock 𝔱 ∧ (c i).IsDiag) ∧ ∀ j, j ∈ T ↔ ∀ i ∈ T, c i j j = 0 := by
  obtain ⟨K, hKAlgClosed, hKAlgebraic⟩ : ∃ K : IntermediateField ℚ ℂ, IsAlgClosed K ∧ ∀ a ∈ K, IsAlgebraic ℚ a :=
    ⟨_, (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed, fun _ => mem_algebraicClosure_iff.1⟩
  let ι : Vec2 D.n K →ₗ[K] Vec2 D.n ℂ := (Algebra.linearMap K ℂ).compLeft _
  have hIotaAd : ∀ x y, ι (ad D.L K x *ᵥ y) = B D.L (ι x) (ι y) := fun x y =>
    ((congrArg (· *ᵥ ι y) (ad_algebraMap_comp (L := D.L) (R := ℂ) x)).trans (funext fun i => ((algebraMap K ℂ).map_mulVec _ y i).symm)).symm
  have hIotaReflectsZero : ∀ x, ι x = 0 → x = 0 := fun x e => funext fun i => Subtype.ext (congrFun e i)
  have hIotaRatCast : ∀ t : Vec2 D.n ℚ, ι (fun i => (t i : K)) = hLowBound3 _ t := fun t => funext fun i => map_ratCast (algebraMap K ℂ) (t i)
  let := hModLoc D.L K; let := la D.L K
  have := isKilling_of_period D.L K D.mem
  let H : LieSubalgebra K (Vec2 D.n K) := ⟨((degreeBlock 𝔱).restrictScalars K).comap ι, fun {x y} u v =>
    show ι (ad D.L K x *ᵥ y) ∈ degreeBlock 𝔱 by rw [hIotaAd, complexSpan_bracket_eq_zero b _ u _ v]; exact zero_mem _⟩
  obtain ⟨v, c, T, e, t1, t2⟩ := exists_integral_chevalley_basis (H := H) (fun x u y v => hIotaReflectsZero _ ((hIotaAd x y).trans (complexSpan_bracket_eq_zero b _ u _ v)))
    (fun y k => mem_complexSpan_of_ad_sq_zero b fun t m => by
      rw [← hIotaRatCast, ← hIotaAd, ← hIotaAd, show ad D.L K _ *ᵥ ad D.L K _ *ᵥ y = 0 from k _ (show ι _ ∈ degreeBlock 𝔱 from hIotaRatCast t ▸ complexify_mem_span m), map_zero])
    (Module.finrank_fin_fun K)
  refine ⟨fun i => ι (v i), c, T, (algebraMap K ℂ).mapMatrix.isUnit_map (a := (of v)ᵀ) (mulVec_surjective_iff_isUnit.1 fun y =>
    ⟨v.repr y, by rw [mulVec_transpose, vecMul_eq_sum]; exact v.sum_repr y⟩), fun i j => hKAlgebraic _ (v i j).2, fun i j => ?_, t1, t2⟩
  rw [← hIotaAd, show ad D.L K (v i) *ᵥ v j = _ from e i j]
  simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul]
end

section
variable {n : ℕ} {L L₀ : LieLattice2 n} {P : SquareMatrix n ℂ} (u : IsUnit P)
theorem intToComplex_matrix_injective : Function.Injective (Int.castRingHom ℂ).mapMatrix (α := SquareMatrix n ℤ) := Matrix.map_injective Int.cast_injective
theorem ad_single4 (R : Type) [CommRing R] (i : Fin n) : ad L R (Pi.single i 1) = (Int.castRingHom R).mapMatrix (L.c i) :=
  (Fintype.linearCombination_apply_single R _ i 1).trans (one_smul _ _)
include u
theorem exists_lieData_of_conj {c : Fin n → SquareMatrix n ℤ} (h : ∀ i, P * (Int.castRingHom ℂ).mapMatrix (c i) = ad L ℂ (Pᵀ i) * P) :
    ∃ L₀ : LieLattice2 n, L₀.c = c ∧ ∀ x, P * ad L₀ ℂ x = ad L ℂ (P *ᵥ x) * P := by
  have l : ∀ x : Vec2 n ℂ, P * ∑ i, x i • (Int.castRingHom ℂ).mapMatrix (c i) = ad L ℂ (P *ᵥ x) * P := fun x => by
    rw [show P *ᵥ x = ∑ i, x i • Pᵀ i by rw [← vecMul_transpose, vecMul_eq_sum], ad_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, h, ad_smul, smul_mul_assoc]
  have k : ∀ i j, P *ᵥ (fun k => (c i k j : ℂ)) = ad L ℂ (Pᵀ i) *ᵥ Pᵀ j := fun i j => funext fun k => congrFun₂ (h i) k j
  refine ⟨⟨c, fun i j k' => Int.cast_injective (α := ℂ) ?_, fun i j => intToComplex_matrix_injective (u.mul_left_cancel ?_)⟩, rfl, l⟩
  · have := mulVec_injective_iff_isUnit.2 u ((k i j).trans ((ad_mul_vec_antisymm _ _).trans
      ((congrArg (-·) (k j i).symm).trans (mulVec_neg _ _).symm)))
    exact (congrFun this k').trans (Int.cast_neg _).symm
  · have := l fun k => c i k j
    simp only [Int.cast_smul_eq_zsmul] at this
    simp only [map_sum, map_zsmul, this, k, ad_bracket_eq_commutator, map_sub, map_mul, mul_sub, sub_mul, ← mul_assoc, h]
    simp only [mul_assoc, h]
theorem killingMatrix_conj_eq (h : ∀ x, P * ad L₀ ℂ x = ad L ℂ (P *ᵥ x) * P) : killingMatrix2 L₀ ℂ = Pᵀ * killingMatrix2 L ℂ * P := matrix_ext_of_dot_mul_vec fun x y => by
  obtain ⟨Q, e⟩ := u.exists_right_inv
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Pᵀ, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, ← mul_one (ad L ℂ _ * _), ← e,
    ← mul_assoc, mul_assoc _ _ P, ← h, ← mul_assoc, ← h, trace_mul_comm _ Q, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
end

theorem model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain := fun D 𝔱 s b => ⟨sourceSlot s, by
  obtain ⟨v, c, T, u, al, e, t1, t2⟩ := right_independent_of_basis_change b
  have p : ∀ x, (of v)ᵀ *ᵥ x = ∑ j, x j • v j := fun x => by rw [mulVec_transpose, vecMul_eq_sum]; rfl
  obtain ⟨L₀, rfl, l⟩ := exists_lieData_of_conj (L := D.L) u (c := c) fun i => Matrix.ext fun k j => congrFun ((p _).trans (e i j).symm) k
  have p1 : ∀ i, (of v)ᵀ *ᵥ Pi.single i 1 = v i := fun i => mulVec_single_one _ i
  replace al : ∀ i j, IsAlgebraic ℚ ((of v)ᵀ i j) := fun i j => al j i
  generalize (of v)ᵀ = P at u p l p1 al
  have hPAd : ∀ x y, P *ᵥ ad L₀ ℂ x *ᵥ y = B D.L (P *ᵥ x) (P *ᵥ y) := fun x y => by rw [bracket_apply, mulVec_mulVec, mulVec_mulVec, l]
  have inj : ∀ x, P *ᵥ x = 0 → x = 0 := fun x z => mulVec_injective_iff_isUnit.2 u (z.trans (mulVec_zero P).symm)
  have ev : ∀ i ∈ T, ∀ j, B D.L (v i) (v j) = (L₀.c i j j : ℂ) • v j := fun i m j => (e i j).trans
    (Finset.sum_eq_single j (fun k _ d => by rw [(t1 i m).2 d, Int.cast_zero, zero_smul]) fun d => (d (Finset.mem_univ j)).elim)
  have sup : ∀ x, P *ᵥ x ∈ degreeBlock 𝔱 → ∀ j ∉ T, x j = 0 := fun x m j n => by_contra fun d => n ((t2 j).2 fun i k => by
    have := congrFun (inj (fun j => x j * L₀.c i j j) (by
      rw [← complexSpan_bracket_eq_zero b _ (t1 i k).1 _ m, p, p, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ev i k, mul_smul])) j
    exact Int.cast_eq_zero.1 ((mul_eq_zero.1 this).resolve_left d))
  obtain ⟨r, H, rfl, st⟩ := FiniteGrowthAlgebra.exists_std_root_grading _ L₀ ⟨T, fun i m => (t1 i m).2, t2⟩ (fun z => by
    have d := ((isUnit_iff_isUnit_det P).1 u).ne_zero
    have := (algebraMap ℚ ℂ).map_det (killingMatrix2 L₀ ℚ)
    rw [z, map_zero, show (algebraMap ℚ ℂ).mapMatrix (killingMatrix2 L₀ ℚ) = killingMatrix2 L₀ ℂ from Matrix.ext fun _ _ => map_intCast (algebraMap ℚ ℂ) _,
      killingMatrix_conj_eq u l, det_mul, det_mul, det_transpose] at this
    exact mul_ne_zero (mul_ne_zero d (killing_det_ne_zero D.mem)) d this.symm) fun j => (em (j ∈ T)).imp (fun m => (t1 j m).2) fun n =>
      intToComplex_matrix_injective (ext_iff_mulVec.2 fun z => by
        rw [map_pow, map_zero, zero_mulVec, ← ad_single4, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
        refine inj _ ?_
        rw [hPAd, hPAd, hPAd, p1]
        refine ad_cube_zero_of_weight_vector b s (fun h m => ?_) (fun m => by simpa using sup (Pi.single j 1) (p1 j ▸ m) j n) _
        obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u h
        refine ⟨∑ i, x i * L₀.c i j j, ?_⟩
        rw [p, map_sum, LinearMap.sum_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, LinearMap.smul_apply, mul_smul]
        exact (em (i ∈ T)).elim (fun k => by rw [ev i k]) fun k => by rw [sup x m i k, zero_smul, zero_smul])
  refine ⟨r, H, P, st, u, al, l, fun x m => ?_⟩
  rw [span_real_image_eq_complexSpan, p]
  refine sum_mem fun j _ => (eq_or_ne (H.wt j) 0).elim (fun z => Submodule.smul_mem _ _ (t1 j ((t2 j).2 fun i _ => ?_)).1)
    fun n => by rw [m j n, zero_smul]; exact zero_mem _
  have a := H.L.alt i j j
  obtain rfl | d := eq_or_ne j i
  · omega
  obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 (H.isCartan j i z)
  have := congrFun e j
  rw [ad_single4, mulVec_single_one, Pi.smul_apply, Pi.single_eq_of_ne d, smul_zero] at this
  exact a.trans (neg_eq_zero.2 this.symm)⟩

end PureShimura2.LatticeModel.M
