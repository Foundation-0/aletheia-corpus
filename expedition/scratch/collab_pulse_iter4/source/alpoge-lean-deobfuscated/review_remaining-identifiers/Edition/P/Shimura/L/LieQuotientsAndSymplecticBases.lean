/- Reading edition
Builds rational Lie algebra quotients by invariant subspaces with compatible projections,
and shows a nondegenerate alternating form on a rational subspace admits a symplectic
basis matching the standard form J.
-/

import P.Shimura.T.ThreeStepGradingProjectors

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.S
open Matrix PureShimura2 PureShimura2.L
variable {n m : ℕ} {L : LieLattice2 n}

theorem exists_lie_lattice_of_integral_quotient {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} (e : α * β = 1)
    (h : ∀ x y, α *ᵥ y = 0 → α *ᵥ ad L ℚ x *ᵥ y = 0) (c : Fin m → SquareMatrix m ℤ)
    (hc : ∀ i, (c i).map (Int.cast : ℤ → ℚ) = α * ad L ℚ (β *ᵥ Pi.single i 1) * β) :
    ∃ L' : LieLattice2 m, ∀ x, α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α := by
  have k : ∀ y, α *ᵥ (y - β *ᵥ α *ᵥ y) = 0 := fun y => by rw [mulVec_sub, mulVec_mulVec (α *ᵥ y), e, one_mulVec, sub_self]
  have hAdConj : ∀ x, α * ad L ℚ x * β * α = α * ad L ℚ x := fun x => matrix_ext_of_mul_vec fun y => by
    have := h x _ (k y)
    rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
    simp only [← mulVec_mulVec, this.symm]
  have hAdConjVec : ∀ x, α * ad L ℚ (β *ᵥ α *ᵥ x) = α * ad L ℚ x := fun x => matrix_ext_of_mul_vec fun y => by
    have := h y _ (k x)
    rw [ad_mul_vec_antisymm, mulVec_neg, neg_eq_zero, ad_sub, sub_mulVec, mulVec_sub, sub_eq_zero] at this
    simp only [← mulVec_mulVec, this.symm]
  have hSumEq : ∀ u : Vec2 m ℚ, ∑ i, u i • (c i).map (Int.cast : ℤ → ℚ) = α * ad L ℚ (β *ᵥ u) * β := fun u => by
    conv_rhs => rw [pi_eq_sum_univ' u]
    simp only [hc, mulVec_sum, mulVec_smul, ad_sum, ad_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hCoeffEq : ∀ i j k, (c i k j : ℚ) = (α *ᵥ ad L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k := fun i j k => by
    rw [mulVec_mulVec, mulVec_mulVec, ← hc, mulVec_single_one]; rfl
  refine ⟨⟨c, fun i j k => Int.cast_injective (α := ℚ) ?_, fun i j => map_injective (Int.cast_injective (α := ℚ)) ?_⟩, fun x => ?_⟩
  · rw [Int.cast_neg, hCoeffEq, hCoeffEq, ad_mul_vec_antisymm, mulVec_neg, Pi.neg_apply]
  · have : (∑ k, c i k j • c k).map (Int.cast : ℤ → ℚ) = ∑ k, (c i k j : ℚ) • (c k).map (Int.cast : ℤ → ℚ) := by
      ext; simp [Matrix.sum_apply, -zsmul_eq_mul]
    refine Eq.trans ?_ this.symm
    change (Int.castRingHom ℚ).mapMatrix _ = _
    rw [map_sub, map_mul, map_mul, hSumEq, funext (hCoeffEq i j), hAdConjVec, ad_bracket_eq_commutator]
    change (c i).map Int.cast * (c j).map Int.cast - (c j).map Int.cast * (c i).map Int.cast = _
    simp only [hc, ← Matrix.mul_assoc, hAdConj, Matrix.mul_sub, Matrix.sub_mul]
  · exact ((congrArg (· * α) (hSumEq _)).trans ((hAdConj _).trans (hAdConjVec x))).symm
theorem exists_lie_lattice_quotient_of_ad_stable (K : RationalSubspace n) (h : ∀ x, ∀ y ∈ K, ad L ℚ x *ᵥ y ∈ K) : ∃ (m : ℕ) (L' : LieLattice2 m) (α : Matrix (Fin m) (Fin n) ℚ)
    (β : Matrix (Fin n) (Fin m) ℚ), α * β = 1 ∧ (∀ x, α *ᵥ x = 0 ↔ x ∈ K) ∧ ∀ x, α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α := by
  let e := (Module.finBasis ℚ (Vec2 n ℚ ⧸ K)).equivFun
  obtain ⟨g, hg⟩ := (e.toLinearMap ∘ₗ K.mkQ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (e.surjective.comp K.mkQ_surjective))
  have a : ∀ x, LinearMap.toMatrix' (e.toLinearMap ∘ₗ K.mkQ) *ᵥ x = 0 ↔ x ∈ K := fun x => by
    rw [LinearMap.toMatrix'_mulVec]; simp
  have b := congrArg LinearMap.toMatrix' hg
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at b
  generalize LinearMap.toMatrix' (e.toLinearMap ∘ₗ K.mkQ) = α, LinearMap.toMatrix' g = β at a b
  obtain ⟨⟨N, hN⟩, c⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : _ × _ × _ => (α * ad L ℚ (β *ᵥ Pi.single p.1 1) * β) p.2.1 p.2.2
  choose c hc using c
  have hNNeZero : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hN)
  have b' : ((N : ℚ)⁻¹ • α) * ((N : ℚ) • β) = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hNNeZero, b]
  have a' : ∀ x, ((N : ℚ)⁻¹ • α) *ᵥ x = 0 ↔ x ∈ K := fun x => by rw [smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero hNNeZero), a]
  obtain ⟨L', l⟩ := exists_lie_lattice_of_integral_quotient (L := L) b' (fun x y m => (a' _).2 (h x y ((a' y).1 m))) (fun i => of fun j k => c (i, j, k)) fun i => by
    rw [smul_mulVec, ad_smul, Matrix.smul_mul, Matrix.mul_smul α, inv_smul_smul₀ hNNeZero, Matrix.mul_smul]
    exact Matrix.ext fun j k => (hc (i, j, k)).trans (zsmul_eq_mul _ _)
  exact ⟨_, L', _, _, b', a', l⟩

theorem exists_symplectic_basis_of_nondegenerate2 {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (s : ∀ u v, B u v = -B v u)
    (U : Submodule ℚ V) (h : ∀ v ∈ U, (∀ u ∈ U, B u v = 0) → v = 0) : ∃ (g : ℕ) (b : Fin g ⊕ Fin g → V), (∀ i, b i ∈ U) ∧
      (∀ i j, B (b i) (b j) = J (Fin g) ℚ i j) ∧ ∀ v ∈ U, (∀ i, B (b i) v = 0) → v = 0 := by
  induction U using WellFoundedLT.induction with | _ U ih => ?_
  have s0 : ∀ u, B u u = 0 := fun u => by linarith [s u u]
  by_cases z : ∀ v ∈ U, v = 0
  · exact ⟨0, isEmptyElim, isEmptyElim, isEmptyElim, fun v m _ => z v m⟩
  push Not at z
  obtain ⟨x, hxMem, x0⟩ := z
  obtain ⟨y, my, e⟩ : ∃ y ∈ U, B y x = 1 := by
    by_contra! c
    refine x0 (h x hxMem fun u m => by_contra fun q => c _ (U.smul_mem (B u x)⁻¹ m) ?_)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ q]
  have e' : B x y = -1 := by rw [s, e]
  obtain ⟨g, b, hgProp, hbProp, hgbProp⟩ := ih (U ⊓ (LinearMap.ker (B x) ⊓ LinearMap.ker (B y)))
    (lt_of_le_of_ne inf_le_left fun q => one_ne_zero (e.symm.trans (q.ge hxMem).2.2)) fun v m q => h v m.1 fun u mu => by
      have := q (u + B x u • y - B y u • x) ⟨sub_mem (add_mem mu (U.smul_mem _ my)) (U.smul_mem _ hxMem), by simp [s0, e'], by simp [s0, e]⟩
      simpa [show B x v = 0 from m.2.1, show B y v = 0 from m.2.2] using this
  have c1 : ∀ i, B x (b i) = 0 := fun i => (hgProp i).2.1
  have c2 : ∀ i, B y (b i) = 0 := fun i => (hgProp i).2.2
  refine ⟨g + 1, Sum.elim (Fin.cons x fun i => b (.inl i)) (Fin.cons y fun i => b (.inr i)), ?_, ?_,
    fun v m q => hgbProp v ⟨m, q (.inl 0), q (.inr 0)⟩ ?_⟩
  · rintro (i | i) <;> refine Fin.cases ?_ (fun i => (hgProp _).1) i
    exacts [hxMem, my]
  · rintro (i | i) (j | j) <;> refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [J, s0, e, e', c1, c2, s (b _) x, s (b _) y, hbProp, one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  · rintro (i | i)
    exacts [q (.inl i.succ), q (.inr i.succ)]
end MixedShimura3.S
