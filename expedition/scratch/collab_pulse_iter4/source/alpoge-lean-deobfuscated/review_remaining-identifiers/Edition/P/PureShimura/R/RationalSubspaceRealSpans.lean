/- Reading edition
Characterizes real spans of rational subspaces through ℚ-linear functionals. Proves
lattice operations, dimension equality, and closure under brackets and centralizers. Also
covers admissible subspaces and a dimension formula.
-/

import P.PureShimura.S.StructureConstantAdjointAlgebra
import P.PureShimura.L.LieDomainGeometryAndGaloisHypotheses
import P.PureShimura.L.LieLatticeHodgeSpecifications

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.L
open Matrix Module
variable {n n' : ℕ} {U V : RationalSubspace n} {y : Vec2 n ℝ}

theorem mem_span_iff_functionals {R : Type} [Field R] [CharZero R] {y : Vec2 n R} :
    y ∈ Submodule.span R ((fun x i => (x i : R)) '' (U : Set (Vec2 n ℚ))) ↔ ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast R _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Basis.ofVectorSpace ℚ R
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : R) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)
theorem mem_real_span_iff_rho_add_central : y ∈ project2 U ↔ ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := mem_span_iff_functionals
theorem mem_rationalSpan_iff_forall_functional {y : Vec2 n ℂ} : y ∈ degreeBlock U ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := mem_span_iff_functionals
theorem cast_mem_realSpan {x : Vec2 n ℚ} (h : x ∈ U) : countable_algebraicClosure_rat x ∈ project2 U := Submodule.subset_span ⟨x, h, rfl⟩
theorem cast_mem_realSpan_iff {x : Vec2 n ℚ} : countable_algebraicClosure_rat x ∈ project2 U ↔ x ∈ U := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  exact ⟨fun h => (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun e (x i))).mp (mem_real_span_iff_rho_add_central.1 h φ), cast_mem_realSpan⟩
theorem realSpan_le_iff {W : Submodule ℝ (Vec2 n ℝ)} : project2 U ≤ W ↔ ∀ x ∈ U, countable_algebraicClosure_rat x ∈ W := Submodule.span_le.trans Set.image_subset_iff
theorem realSpan_le_realSpan_iff : project2 U ≤ project2 V ↔ U ≤ V := realSpan_le_iff.trans (forall₂_congr fun _ _ => cast_mem_realSpan_iff)
theorem mem_realSpan_top : y ∈ project2 ⊤ := mem_real_span_iff_rho_add_central.2 fun _ => trivial
theorem realSpan_inf : project2 (U ⊓ V) = project2 U ⊓ project2 V := Submodule.ext fun _ => by
  simp only [mem_real_span_iff_rho_add_central, Submodule.mem_inf, forall_and]
theorem complexSpan_inf : degreeBlock (U ⊓ V) = degreeBlock U ⊓ degreeBlock V := Submodule.ext fun _ => by
  simp only [mem_rationalSpan_iff_forall_functional, Submodule.mem_inf, forall_and]
theorem mem_realSpan_sInf_iff {S : Set (RationalSubspace n)} : y ∈ project2 (sInf S) ↔ ∀ U ∈ S, y ∈ project2 U := by
  simp only [mem_real_span_iff_rho_add_central, Submodule.mem_sInf]
  exact ⟨fun h U a φ => h φ U a, fun h φ U a => h U a φ⟩
theorem ratCast_add (x x' : Vec2 n ℚ) : countable_algebraicClosure_rat (x + x') = countable_algebraicClosure_rat x + countable_algebraicClosure_rat x' := funext fun _ => Rat.cast_add _ _
theorem realSpan_sup : project2 (U ⊔ V) = project2 U ⊔ project2 V := by
  refine le_antisymm (realSpan_le_iff.2 fun x h => ?_) (sup_le (realSpan_le_realSpan_iff.2 le_sup_left) (realSpan_le_realSpan_iff.2 le_sup_right))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  exact ratCast_add a b ▸ Submodule.add_mem_sup (cast_mem_realSpan ha) (cast_mem_realSpan hb)
theorem realMatrix_mulVec_cast (α : Matrix (Fin n') (Fin n) ℚ) (x : Vec2 n ℚ) : realMatrix α *ᵥ countable_algebraicClosure_rat x = countable_algebraicClosure_rat (α *ᵥ x) :=
  funext fun i => ((Rat.castHom ℝ).map_mulVec α x i).symm
theorem ratMatrixToReal_mul {m : ℕ} (α : Matrix (Fin m) (Fin n') ℚ) (β : Matrix (Fin n') (Fin n) ℚ) : realMatrix (α * β) = realMatrix α * realMatrix β :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem realMatrix_one : realMatrix (1 : SquareMatrix n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem functional_comp_realMatrix_mulVec (φ : ℝ →ₗ[ℚ] ℚ) (α : Matrix (Fin n') (Fin n) ℚ) (y : Vec2 n ℝ) : φ ∘ (realMatrix α *ᵥ y) = α *ᵥ (φ ∘ y) :=
  funext fun i => by simp [realMatrix, mulVec, dotProduct, ← Rat.smul_def]
theorem mem_realSpan_comap_iff {α : Matrix (Fin n') (Fin n) ℚ} {U' : RationalSubspace n'} : y ∈ project2 (U'.comap α.mulVecLin) ↔ realMatrix α *ᵥ y ∈ project2 U' := by
  simp only [mem_real_span_iff_rho_add_central, functional_comp_realMatrix_mulVec, Submodule.mem_comap, mulVecLin_apply]
theorem map_real_span_mem (α : Matrix (Fin n') (Fin n) ℚ) : project2 (U.map α.mulVecLin) = (project2 U).map (realMatrix α).mulVecLin := by
  simp only [project2, Submodule.map_span, Submodule.map_coe, Set.image_image, mulVecLin_apply, realMatrix_mulVec_cast]
theorem finrank_realSpan : finrank ℝ (project2 U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have e : project2 U = Submodule.span ℝ (Set.range fun k => countable_algebraicClosure_rat (b k)) := le_antisymm (realSpan_le_iff.2 fun x h =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun k => b.repr ⟨x, h⟩ k, funext fun i => by
      simpa [countable_algebraicClosure_rat, -Basis.sum_repr] using congrArg (fun z : U => (z.1 i : ℝ)) (b.sum_repr ⟨x, h⟩)⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => cast_mem_realSpan (b k).2))
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  exact ((linearIndependent_algebraMap_comp_iff (S := ℝ)).2 (b.linearIndependent.map' U.subtype U.ker_subtype) :)

variable {L : LieLattice2 n}
theorem ad_rat_cast_real (x : Vec2 n ℚ) : ad L ℝ (countable_algebraicClosure_rat x) = realMatrix (ad L ℚ x) := Matrix.ext fun i j => by
  simp [ad, realMatrix, countable_algebraicClosure_rat, Matrix.sum_apply]
theorem ad_cast_mulVec_cast (x x' : Vec2 n ℚ) : ad L ℝ (countable_algebraicClosure_rat x) *ᵥ countable_algebraicClosure_rat x' = countable_algebraicClosure_rat (ad L ℚ x *ᵥ x') := by
  rw [ad_rat_cast_real, realMatrix_mulVec_cast]
theorem functional_comp_ad_mulVec (φ : ℝ →ₗ[ℚ] ℚ) (y : Vec2 n ℝ) (x : Vec2 n ℚ) : φ ∘ (ad L ℝ y *ᵥ countable_algebraicClosure_rat x) = ad L ℚ (φ ∘ y) *ᵥ x := by
  rw [ad_mul_vec_antisymm (φ ∘ y), ← functional_comp_realMatrix_mulVec, ← ad_rat_cast_real, ad_mul_vec_antisymm y]
  exact funext fun i => φ.map_neg _
theorem ad_mulVec_mem_of_generators {W : Submodule ℝ (Vec2 n ℝ)} (h : ∀ x ∈ U, ad L ℝ y *ᵥ countable_algebraicClosure_rat x ∈ W) : ∀ x ∈ project2 U, ad L ℝ y *ᵥ x ∈ W :=
  (realSpan_le_iff (W := W.comap (ad L ℝ y).mulVecLin)).2 h
theorem bracket_mem_of_generators {W : Submodule ℝ (Vec2 n ℝ)} (h : ∀ x ∈ U, ∀ x' ∈ V, countable_algebraicClosure_rat (ad L ℚ x *ᵥ x') ∈ W) :
    ∀ x ∈ project2 U, ∀ x' ∈ project2 V, ad L ℝ x *ᵥ x' ∈ W := by
  refine fun x a => ad_mulVec_mem_of_generators fun x' b => ?_
  rw [ad_mul_vec_antisymm]
  refine neg_mem (ad_mulVec_mem_of_generators (fun z c => ?_) x a)
  rw [ad_mul_vec_antisymm, ad_cast_mulVec_cast]
  exact neg_mem (h z c x' b)

variable {D : Datum2} {U V : RationalSubspace D.n} {x y : Vec2 D.n ℝ}
theorem realSpan_isSub (h : D.Sub U) : Lie.Sub D.L (project2 U) := bracket_mem_of_generators fun x a x' b => cast_mem_realSpan (h x a x' b)
theorem mem_centralizer_iff2 {z : Vec2 D.n ℚ} : z ∈ D.lieCenter U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z = 0 := by
  simp [Datum2.lieCenter]
theorem mem_realSpan_centralizer_iff : y ∈ project2 (D.lieCenter U) ↔ ∀ x ∈ project2 U, ad D.L ℝ x *ᵥ y = 0 := by
  refine ⟨fun h x a => bracket_mem_of_generators (W := ⊥) (fun x a z b => ?_) x a y h, fun h => mem_real_span_iff_rho_add_central.2 fun φ => mem_centralizer_iff2.2 fun x a => ?_⟩
  · rw [mem_centralizer_iff2.1 b x a]
    exact funext fun _ => Rat.cast_zero
  · rw [← functional_comp_realMatrix_mulVec, ← ad_rat_cast_real, h _ (cast_mem_realSpan a)]
    exact funext fun _ => φ.map_zero
theorem sInf_isSub {S : Set (RationalSubspace D.n)} (h : ∀ U ∈ S, D.Sub U) : D.Sub (sInf S) :=
  fun x a x' b => Submodule.mem_sInf.2 fun U c => h U c x (Submodule.mem_sInf.1 a U c) x' (Submodule.mem_sInf.1 b U c)
theorem admissible_minimal_subspace (h : y ∈ D.X) : D.IsAdmissibleExtension (D.partner y) y := ⟨h, sInf_isSub fun _ => And.left, mem_realSpan_sInf_iff.2 fun _ => And.right⟩
theorem compatible_of_admissible (h : D.IsAdmissibleExtension U y) : D.TorsionMatrixCompatibility U y := ⟨h.1, h.2.1, fun _ a => realSpan_isSub h.2.1 y h.2.2 _ (cast_mem_realSpan a)⟩
theorem compatible_inf (h : D.TorsionMatrixCompatibility U y) (h' : D.TorsionMatrixCompatibility V y) : D.TorsionMatrixCompatibility (U ⊓ V) y :=
  ⟨h.1, fun x a z b => ⟨h.2.1 x a.1 z b.1, h'.2.1 x a.2 z b.2⟩, fun x a => realSpan_inf.ge ⟨h.2.2 x a.1, h'.2.2 x a.2⟩⟩
theorem ad_sq_on_pp_eq_neg (h : y ∈ D.X) (a : x ∈ D.pp y) : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x = -x := by
  obtain ⟨z, rfl⟩ := a
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three', (connectedComponentIn_subset _ _ h).1, neg_mulVec]
theorem finrank_inf_pp_eq_two_mul (h : D.TorsionMatrixCompatibility U y) : finrank ℝ ↥(project2 U ⊓ D.pp y) = 2 * D.hFinMod U y := by
  let J := (ad D.L ℝ y).mulVecLin.restrict (p := project2 U ⊓ D.pp y) (q := project2 U ⊓ D.pp y) fun x a =>
    ⟨ad_mulVec_mem_of_generators h.2.2 x a.1, x, rfl⟩
  have e : J * J = (-1 : ℝ) • 1 := LinearMap.ext fun x => Subtype.ext ((ad_sq_on_pp_eq_neg h.1 x.2.2).trans (neg_one_smul ℝ _).symm)
  have k := mul_self_nonneg (LinearMap.det J)
  rw [← map_mul, e, LinearMap.det_smul, map_one, mul_one] at k
  exact (Nat.two_mul_div_two_of_even (Nat.not_odd_iff_even.1 fun o => (k.trans_eq o.neg_one_pow).not_gt
    neg_one_lt_zero)).symm
theorem exists_rep_mem_iff_invariant (hc : Lie.Comparison2) (co : Lie.PeriodDomainCompatibility) (h : y ∈ D.X) (h' : x ∈ D.X) : ∃ b ∈ D.pp y, ∀ W, Lie.Sub D.L W →
    (∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) → (x - y ∈ W ↔ b ∈ W) := by
  obtain ⟨hSurjOn, -, -, -, -, -, hYProp⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h)
  obtain ⟨b, hBMem, rfl⟩ := hSurjOn.surjOn ((co D y h).1.ge h')
  exact ⟨b, (co D y h).2.1.le hBMem.1, (hYProp b hBMem).2.2⟩

end PureShimura2.L
