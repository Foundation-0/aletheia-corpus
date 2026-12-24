/- Reading edition
Defines a determinant expression built from a truncated adjoint exponential, shows it
commutes with ring maps and stays in integral subrings, and uses it to prove integrality
of Hecke-type vectors.
-/

import P.PureShimura.P.PadicLiftRingsAndCongruence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hwLe.natSmulCancels
open Matrix PureShimura2.MatrixGroup PureShimura2.Lattice3 PureShimura2.L
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt DiagonalTorsion)

theorem compatible_of_cube_and_commutator {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H k k' : 𝔸} (h : H * H * H = H) (e : k' * k = 1)
    (r : H * (k * H * k') - k * H * k' * H = H - k * H * k') : L.PrimeFieldClosure2 H k ∧ L.PrimeFieldClosure2 H k' := by
  obtain ⟨a, b⟩ := projection_relation h r
  obtain ⟨a', b'⟩ := projection_relation (conj_tripotent e h) (swapLabel r)
  rw [posProj_conj e] at a a'
  rw [negProj_conj e] at b b'
  generalize hq : posProj H = q at *
  generalize hr : negProj H = s at *
  simp only [L.PrimeFieldClosure2, hq, hr]
  exact ⟨⟨by linear_combination (norm := noncomm_ring) q * k * q * e - a * k,
    by linear_combination (norm := noncomm_ring) s * k * s * e - k * s * e - b' * k⟩,
    by linear_combination (norm := noncomm_ring) e * q * k' * q - e * q * k' - k' * a',
    by linear_combination (norm := noncomm_ring) e * s * k' * s - k' * b⟩
def LatticeExpression {n : ℕ} (L : LieLattice2 n) {A : Type} [CommRing A] (t : A) (q a : SquareMatrix n A) (ξ : Vec2 n A) : A :=
  (q * (1 + ad L A (-ξ) + t • ad L A (-ξ) ^ 2) * a * q + (1 - q) * a * (1 - q)).det
theorem map_apply3 {n : ℕ} (L : LieLattice2 n) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t q a ξ) :
    f (LatticeExpression L t q a ξ) = LatticeExpression L (f t) (q.map f) (a.map f) (f ∘ ξ) := by
  have e : ∀ X : SquareMatrix n A, f.mapMatrix (t • X) = f t • f.mapMatrix X := fun X => Matrix.ext fun i j => map_mul f _ _
  simp only [LatticeExpression, f.map_det, map_add, map_mul, map_sub, map_one, e, map_pow, ad_neg, map_neg]
  simp only [RingHom.mapMatrix_apply, ad_map_ringHom]
theorem integral_exp_ad_of_integral {n : ℕ} {L : LieLattice2 n} {A : Type} [CommRing A] {S : Subring A} {t : A} {ξ} (h : t ∈ S) (x : relationArity S ξ) :
    MultiIndex2 S (1 + ad L A ξ + t • ad L A ξ ^ 2) := (MultiIndex2.one2.add (.ad x)).add (pow_two (ad L A ξ) ▸ ((MultiIndex2.ad x).mul (.ad x)).smul h)

variable {D : Datum2} {c : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n} {p d d' d'' : ℕ} {v : Place2 p} {g g' δ : SquareMatrix D.n ℚ} {ξ baseHom2 : Vec2 D.n ℂ}
variable (c) in
def residue_partition_sum_mem (g : SquareMatrix D.n ℚ) : Vec2 D.n ℂ := D.co c (translateWitt g c)
theorem finalCost (m : c ∈ D.X) : IsNilpotentCube D.L (permutationTags c) := tripotent_of_mem_period (connectedComponentIn_subset _ _ m)
theorem permutationTags_mulVec_fixed (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : iSmulAd D.L (permutationTags c) *ᵥ ξ = ξ := by
  conv_lhs => rw [← h, mulVec_mulVec, pm_eq_lowerProj, mul_posProj (finalCost m), ← pm_eq_lowerProj, h]
theorem ResidueVector (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : ad D.L ℂ ξ ^ 3 = 0 := ((domain_automorphism_properties3 D).2.2 c m).2.1 ξ h
theorem e2_mul_e2_neg2 (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : D.e2 ξ * D.e2 (-ξ) = 1 := by
  rw [Datum2.e2, Datum2.e2, ad_neg]; exact truncExp_mul_truncExp_neg (ResidueVector m h)
theorem e2_add (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) (h' : D.pm c *ᵥ baseHom2 = baseHom2) : D.e2 (ξ + baseHom2) = D.e2 ξ * D.e2 baseHom2 := by
  have k := congrArg (· *ᵥ baseHom2) (ad_iad_mulVec_commutator (L := D.L) (permutationTags c) ξ)
  simp only [sub_mulVec, ← mulVec_mulVec, permutationTags_mulVec_fixed m h, permutationTags_mulVec_fixed m h', eq_sub_iff_add_eq] at k
  have u := congrArg (· *ᵥ ad D.L ℂ ξ *ᵥ baseHom2) (finalCost m)
  simp only [← mulVec_mulVec, ← k, mulVec_add] at u
  have z : ad D.L ℂ ξ *ᵥ baseHom2 = 0 := by linear_combination (norm := module) (6 : ℂ)⁻¹ • u
  have s := ad_bracket_eq_commutator (L := D.L) ξ baseHom2
  rw [z, ad_zero, eq_comm, sub_eq_zero] at s
  have a := ResidueVector (ξ := ξ + baseHom2) m (by rw [mulVec_add, h, h'])
  have b := ResidueVector (ξ := ξ - baseHom2) m (by rw [mulVec_sub, h, h'])
  have a1 := ResidueVector m h
  have hStepM := ResidueVector m h'
  rw [ad_add] at a
  rw [ad_sub] at b
  rw [Datum2.e2, Datum2.e2, Datum2.e2, ad_add]
  generalize ad D.L ℂ ξ = A at *
  generalize ad D.L ℂ baseHom2 = B at *
  have t1 : (6 : ℤ) • (A * B * B) = 0 := by
    linear_combination (norm := noncomm_ring) a + b - 2 * a1 + 4 * s * B + 2 * B * s
  have t2 : (6 : ℤ) • (A * A * B) = 0 := by
    linear_combination (norm := noncomm_ring) a - b - 2 * hStepM + 4 * A * s + 2 * s * A
  exact truncExp_add_of_commute s (by linear_combination (norm := module) (6 : ℂ)⁻¹ • t1) (by linear_combination (norm := module) (6 : ℂ)⁻¹ • t2)
theorem interp (ch : N.BoundedFrobeniusPrime) (m : c ∈ D.X) (h : IsBoundedIsogeny D D d g) : D.pm c *ᵥ residue_partition_sum_mem c g = residue_partition_sum_mem c g ∧
    (L.PrimeFieldClosure2 (iSmulAd D.L (permutationTags c)) (ratMatrixToComplex g⁻¹ * D.e2 (residue_partition_sum_mem c g)) ∧ L.PrimeFieldClosure2 (iSmulAd D.L (permutationTags c)) (D.e2 (-residue_partition_sum_mem c g) * ratMatrixToComplex g)) ∧
    (D.pm c * ratMatrixToComplex g⁻¹) *ᵥ residue_partition_sum_mem c g = (D.pm c * ratMatrixToComplex g⁻¹) *ᵥ (Complex.I • permutationTags c) ∧ LatticeExpression D.L 2⁻¹ (D.pm c) (ratMatrixToComplex g⁻¹) 0 ≠ 0 := by
  obtain ⟨a, ⟨-, b⟩, e, -⟩ := ((ch D).1 c m).2 (translateWitt g c) (h.2.1.2 c m)
  change D.pm c *ᵥ residue_partition_sum_mem c g = residue_partition_sum_mem c g at a
  rw [upperProj_eq, complexify_action_mulVec] at b
  rw [pm_eq_lowerProj D (translateWitt g c), complexify_action_mulVec, (homogeneous_rep_of_height h).scaling_zero_iff_components (ratMatrix_mul_inv_of_isogeny h), posProj_conj (inv_mul_cancel_of_height h), ← pm_eq_lowerProj] at e
  have u := (homogeneous_rep_of_height (admissible_inv h)).up (inv_mul_cancel_of_height h) b
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, inv_mul_cancel_of_height h, one_mulVec] at u
  have i : ratMatrixToComplex g⁻¹ * D.e2 (residue_partition_sum_mem c g) * (D.e2 (-residue_partition_sum_mem c g) * ratMatrixToComplex g) = 1 := by
    rw [mul_assoc, ← mul_assoc (D.e2 _), e2_mul_e2_neg2 m a, one_mul, inv_mul_cancel_of_height h]
  have r := u.rel (finalCost m)
  rw [show iSmulAd D.L ((ratMatrixToComplex g⁻¹ * D.e2 (D.co c (translateWitt g c))) *ᵥ permutationTags c) = _ from ((homogeneous_rep_of_height (admissible_inv h)).mul (isAut_exp_of_ad_cube_zero (ResidueVector m a))).scaling_zero_iff_components i _] at r
  have k := compatible_of_cube_and_commutator (finalCost m) (mul_eq_one_comm.1 i) r
  refine ⟨a, k, ?_, fun z => e ?_⟩
  · have s := congrArg (· *ᵥ permutationTags c) k.1.1
    have w := permutationTags_mulVec_fixed m a
    rw [iSmulAd, smul_mulVec, ad_mul_vec_antisymm] at w
    have w' : ad D.L ℂ (residue_partition_sum_mem c g) *ᵥ permutationTags c = Complex.I • residue_partition_sum_mem c g := by
      conv_rhs => rw [← w, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    have z : D.pm c *ᵥ permutationTags c = 0 := by simp [pm_eq_lowerProj, posProj, iSmulAd, smul_mulVec, add_mulVec, ← mulVec_mulVec, ad_mulVec_self]
    simp only [← mulVec_mulVec, sub_mulVec, z, sub_zero, one_mulVec, Datum2.e2, add_mulVec, smul_mulVec, pow_two, w', mulVec_smul,
      ad_mulVec_self, smul_zero, add_zero, zero_mulVec, mulVec_add, ← pm_eq_lowerProj] at s ⊢
    rw [eq_neg_of_add_eq_zero_left s, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · have := congrArg ((ratMatrixToComplex g).det * ·) z
    simp only [LatticeExpression, neg_zero, ad_zero, ← det_mul, mul_zero] at this
    rw [← this]
    refine congrArg _ ?_
    simp only [pow_two, mul_zero, smul_zero, add_zero, mul_one]
    linear_combination (norm := noncomm_ring) -(ratMatrix_mul_inv_of_isogeny h * (1 - D.pm c))
theorem solve (hp : p.Prime) {T Y q : SquareMatrix D.n ℂ} (t : MultiIndex2 (IsRootOfBoundedPoly v) T) (y : MultiIndex2 (IsRootOfBoundedPoly v) Y) (r : MultiIndex2 (IsRootOfBoundedPoly v) q) (h : relationArity (IsRootOfBoundedPoly v) baseHom2)
    (a : q *ᵥ ξ = ξ) (e : T *ᵥ ξ = T *ᵥ baseHom2) (n : ¬ v.V.valuation (T * q + Y * (1 - q)).det < 1) : relationArity (IsRootOfBoundedPoly v) ξ := by
  have i := (t.mul r).add (y.mul (MultiIndex2.one2.sub2 r))
  have u := (valuation_aeval_le_one (lift_ring_le_valuation_subring i.det)).eq_of_not_lt n
  refine i.relationArity_of_mulVec (inv_mem_of_valuation_eq_one4 hp i.det u) (inv_mul_cancel₀ fun z => by simp [z] at u) ?_
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, a, one_mulVec, sub_self, mulVec_zero, add_zero, e]
  exact t.mul_vec_eq_of_cm_fixed_torsion h
theorem agreeOff (ch : N.BoundedFrobeniusPrime) (m : c ∈ D.X) (hp : p.Prime) (h : IsBoundedIsogeny D D d g) (h' : IsBoundedIsogeny D D d' g') (r : MultiIndex2 (IsRootOfBoundedPoly v) (D.pm c))
    (i : relationArity (IsRootOfBoundedPoly v) (Complex.I • permutationTags c)) (t : 2⁻¹ ∈ IsRootOfBoundedPoly v) (a : MultiIndex2 (IsRootOfBoundedPoly v) (ratMatrixToComplex g')) (x : relationArity (IsRootOfBoundedPoly v) (residue_partition_sum_mem c (g' * g)))
    (n : ¬ v.V.valuation (LatticeExpression D.L 2⁻¹ (D.pm c) (ratMatrixToComplex g') (residue_partition_sum_mem c (g' * g))) < 1) : relationArity (IsRootOfBoundedPoly v) (residue_partition_sum_mem c g) := by
  obtain ⟨b, -, e, -⟩ := interp ch m h
  have k := (interp ch m (isogeny_trans h' h)).2.1.2.1
  refine solve hp ((r.mul (integral_exp_ad_of_integral t fun i => neg_mem (x i))).mul a) ((MultiIndex2.one2.sub2 r).mul a) r i b ?_ n
  rw [← pm_eq_lowerProj, rat_cast_int_matrix_mulVec] at k
  have : D.pm c * D.e2 (-residue_partition_sum_mem c (g' * g)) * ratMatrixToComplex g' = D.pm c * D.e2 (-residue_partition_sum_mem c (g' * g)) * ratMatrixToComplex g' * ratMatrixToComplex g * (D.pm c * ratMatrixToComplex g⁻¹) := by
    linear_combination (norm := noncomm_ring) k * ratMatrixToComplex g⁻¹ - D.pm c * D.e2 (-residue_partition_sum_mem c (g' * g)) * ratMatrixToComplex g' * ratMatrix_mul_inv_of_isogeny h
  change (D.pm c * D.e2 (-residue_partition_sum_mem c (g' * g)) * ratMatrixToComplex g') *ᵥ _ = (D.pm c * D.e2 (-residue_partition_sum_mem c (g' * g)) * ratMatrixToComplex g') *ᵥ _
  rw [this, ← mulVec_mulVec, e, mulVec_mulVec]
theorem target_matches (ch : N.BoundedFrobeniusPrime) (m : c ∈ D.X) {S : Subring ℂ} (h : IsBoundedIsogeny D D d g) (h' : IsBoundedIsogeny D D d' g') (u : IsBoundedIsogeny D D d'' δ) (t : 2⁻¹ ∈ S)
    (k : ∀ k, MultiIndex2 S k → L.PrimeFieldClosure2 (iSmulAd D.L (permutationTags c)) k → MultiIndex2 S (ratMatrixToComplex δ⁻¹ * k * ratMatrixToComplex δ)) (a : MultiIndex2 S (ratMatrixToComplex g⁻¹)) (a' : MultiIndex2 S (ratMatrixToComplex g'))
    (x : relationArity S (residue_partition_sum_mem c g)) (x' : relationArity S (residue_partition_sum_mem c g')) (z : relationArity S (ratMatrixToComplex δ⁻¹ *ᵥ (-residue_partition_sum_mem c g + residue_partition_sum_mem c g'))) : MultiIndex2 S (ratMatrixToComplex (δ⁻¹ * (g⁻¹ * g') * δ)) := by
  obtain ⟨b, ⟨e, -⟩, -⟩ := interp ch m h
  obtain ⟨b', ⟨-, e'⟩, -⟩ := interp ch m h'
  have := ((k _ (a.mul (integral_exp_ad_of_integral t x)) e).mul (integral_exp_ad_of_integral (L := D.L) t z)).mul (k _ ((integral_exp_ad_of_integral t fun i => neg_mem (x' i)).mul a') e')
  have s : D.e2 (ratMatrixToComplex δ⁻¹ *ᵥ (-residue_partition_sum_mem c g + residue_partition_sum_mem c g')) = ratMatrixToComplex δ⁻¹ * (D.e2 (-residue_partition_sum_mem c g) * D.e2 (residue_partition_sum_mem c g')) * ratMatrixToComplex δ := by
    rw [← e2_add m (by rw [mulVec_neg, b]) b', Datum2.e2, Datum2.e2, (homogeneous_rep_of_height (admissible_inv u)).ad_mulVec_eq_conj (inv_mul_cancel_of_height u)]
    simp only [mul_add, add_mul, mul_one, inv_mul_cancel_of_height u, pow_two, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [← mul_assoc (ratMatrixToComplex δ), ratMatrix_mul_inv_of_isogeny u, one_mul]
  change MultiIndex2 S (ratMatrixToComplex δ⁻¹ * (ratMatrixToComplex g⁻¹ * D.e2 _) * ratMatrixToComplex δ * D.e2 _ * (ratMatrixToComplex δ⁻¹ * (D.e2 (-residue_partition_sum_mem c g') * ratMatrixToComplex g') * ratMatrixToComplex δ)) at this
  have l : ∀ {A B : SquareMatrix D.n ℂ}, A * B = 1 → ∀ X : SquareMatrix D.n ℂ, A * (B * X) = X := fun e X => by rw [← mul_assoc, e, one_mul]
  simpa only [s, rat_cast_int_matrix_mulVec, mul_assoc, l (ratMatrix_mul_inv_of_isogeny u), l (e2_mul_e2_neg2 m b), l (e2_mul_e2_neg2 m b')] using this

theorem split (progression2 : BoundedWeightEigenbasis) (b : IsAdaptedSelfCentralizingSubspace D c 𝔱) : ∃ (E E' : SquareMatrix D.n ℂ) (w : Fin D.n → ℤ), E' * E = 1 ∧ MultiIndex2 AlgNumbers.toSubalgebra.toSubring E ∧
    MultiIndex2 AlgNumbers.toSubalgebra.toSubring E' ∧ (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ iSmulAd D.L (permutationTags c) = E * diagonal (fun i => (w i : ℂ)) * E' ∧
    ∀ p (v : Place2 p) δ, IsPrimrecBoundedIndex v c 𝔱 δ → ∃ l : _ → ℂ, ratMatrixToComplex δ = E * diagonal l * E' ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i := by
  obtain ⟨-, -, e, al, k⟩ := progression2 D c 𝔱 b
  let E : SquareMatrix D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have dg : ∀ (X : SquareMatrix D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ e i = l i • e i) → X = E * diagonal l * e.toMatrix (Pi.basisFun ℂ _) := fun X l h => by
    rw [show E * diagonal l = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans (congrFun (h j) a).symm),
      mul_assoc, i', mul_one]
  have q : MultiIndex2 AlgNumbers.toSubalgebra.toSubring E := fun i j => mem_algebraicClosure_iff.2 (al j i)
  have wt : ∀ i, ∃ w : ℤ, (w = -1 ∨ w = 0 ∨ w = 1) ∧ iSmulAd D.L (permutationTags c) *ᵥ e i = (w : ℂ) • e i := fun i => by
    obtain ⟨l, h⟩ := (k i).1 (Complex.I • permutationTags c) (Submodule.smul_mem _ _ (mem_rationalSpan_iff_forall_functional.2 fun φ =>
      mem_real_span_iff_rho_add_central.1 b.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    rw [ad_smul, ← iSmulAd] at h
    have u := congrArg (· *ᵥ e i) (finalCost b.1.1)
    simp only [← mulVec_mulVec, h, mulVec_smul, smul_smul] at u
    have : (l - -1) * (l * (l - 1)) = 0 := by linear_combination smul_left_injective ℂ (e.ne_zero i) u
    simp only [mul_eq_zero, sub_eq_zero] at this
    rcases this with rfl | rfl | rfl
    exacts [⟨-1, by simp, by simpa using h⟩, ⟨0, by simp, by simpa using h⟩, ⟨1, by simp, by simpa using h⟩]
  choose w hWidthBound periodVector3 using wt
  refine ⟨E, _, w, i, q, fun a j => q.relationArity_of_mulVec (x := fun a => e.toMatrix (Pi.basisFun ℂ _) a j) (AlgNumbers.inv_mem q.det)
    (inv_mul_cancel₀ (det_ne_zero_of_left_inverse i)) (fun a => ?_) a, hWidthBound, dg _ _ periodVector3, fun p v δ ⟨⟨_, h⟩, f, _, t⟩ => ?_⟩
  · exact (i' ▸ MultiIndex2.one2 : MultiIndex2 _ (E * _)) a j
  choose l h' using fun i => (k i).2 _ (homogeneous_rep_of_height h) fun x m => (Submodule.span_le (p := LinearMap.eqLocus (ratMatrixToComplex δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (complexify_action_mulVec δ _).symm.trans (congrArg permutationTags ((realMatrix_mulVec_cast δ a).trans (congrArg countable_algebraicClosure_rat (f a m))))) m
  exact ⟨l, dg _ _ h', fun i => t _ _ _ (e.ne_zero i) (by rw [ad_smul]; exact periodVector3 i) (h' i)⟩
section
variable {E E' : SquareMatrix D.n ℂ} {w : Fin D.n → ℤ} (i : E' * E = 1) (hWidthBound : ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1)
  (e : iSmulAd D.L (permutationTags c) = E * diagonal (fun i => (w i : ℂ)) * E')
include i hWidthBound e
theorem branchSelector (m : c ∈ D.X) : ∃ (k : ℕ) (ε : Fin k → Fin D.n), k ≤ complexDimension2 D.L D.y₀ ∧ E.submatrix id ε * E'.submatrix ε id = D.pm c := by
  let ε := (Fintype.equivFin {i // w i = 1}).symm
  have q : E.submatrix id (ε ·) * E'.submatrix (ε ·) id = D.pm c := by
    rw [pm_eq_lowerProj, e, posProj_conj i, posProj, diagonal_mul_diagonal, diagonal_add, ← diagonal_smul]
    ext a b
    simp only [mul_apply (N := E'), mul_apply (N := submatrix _ _ _), mul_diagonal, submatrix_apply, id]
    rw [ε.sum_comp fun s => E a s * E' s b, ← Finset.sum_subtype (Finset.univ.filter (w · = 1)) (by simp) fun s => E a s * E' s b,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases hWidthBound s with r | r | r <;> norm_num [r]
  refine ⟨_, _, ?_, q⟩
  have n : ∀ y ∈ D.X, D.TorsionMatrixCompatibility ⊤ y := fun y a => ⟨a, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩
  have r : (D.pm c).rank ≤ complexDimension2 D.L D.y₀ := by
    refine ((Submodule.finrank_mono (le_inf (fun _ _ => mem_rationalSpan_iff_forall_functional.2 fun _ => Submodule.mem_top) le_rfl)).trans_eq (finrank_slice_eq_periodCoordinate (n c m))).trans
      ((periodCoordinate_le_of_compatible (n _ (mem_connectedComponentIn D.mem)) m).trans (Nat.div_le_div_right (Submodule.finrank_mono inf_le_right)))
  have o : E'.submatrix (ε ·) id * E.submatrix id (ε ·) = 1 := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, i]
    exact submatrix_one _ (Subtype.val_injective.comp ε.injective)
  refine le_trans ?_ ((rank_mul_le_left _ (E.submatrix id (ε ·))).trans ((rank_mul_le_right (E'.submatrix (ε ·) id) _).trans r))
  rw [← q, ← Matrix.mul_assoc, o, Matrix.one_mul, o, rank_one, Fintype.card_fin]
omit e in
theorem conj {H : SquareMatrix D.n ℂ} (e : H = E * diagonal (fun i => (w i : ℂ)) * E') (hp : p.Prime) (a : MultiIndex2 v.V.toSubring E) (a' : MultiIndex2 v.V.toSubring E') (h : IsBoundedIsogeny D D d δ) {l : _ → ℂ}
    (f : ratMatrixToComplex δ = E * diagonal l * E') (u : ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i) :
    MultiIndex2 v.V.toSubring ((p : ℂ) • ratMatrixToComplex δ) ∧ MultiIndex2 v.V.toSubring ((p : ℂ) • ratMatrixToComplex δ⁻¹) ∧
      ∀ k, MultiIndex2 v.V.toSubring k → L.PrimeFieldClosure2 H k → MultiIndex2 v.V.toSubring (ratMatrixToComplex δ⁻¹ * k * ratMatrixToComplex δ) := by
  have p0 : v.V.valuation p ≠ 0 := by simp [hp.ne_zero]
  have z : ∀ {x : ℂ} (k : ℤ), 0 ≤ k → v.V.valuation x = v.V.valuation p ^ k → x ∈ v.V := fun k o s =>
    mem_of_valuation_le_one2 (s.trans_le (zpow_le_one₀ (zero_lt_iff.2 p0) v.lt.le o))
  have f' : ratMatrixToComplex δ⁻¹ = E * diagonal (fun i => (l i)⁻¹) * E' := left_inv_eq_right_inv (inv_mul_cancel_of_height h) (by
    rw [f, mul_assoc, mul_assoc E (diagonal fun i => (l i)⁻¹), ← mul_assoc E', i, one_mul, mul_assoc, ← mul_assoc (diagonal l), diagonal_mul_diagonal,
      show (fun i => l i * (l i)⁻¹) = fun _ => 1 from funext fun i => mul_inv_cancel₀ fun o => zpow_ne_zero _ p0 (by rw [← u, o, map_zero]),
      diagonal_one, one_mul, mul_eq_one_comm.1 i])
  have dg : ∀ l : Fin D.n → ℂ, (∀ i, p * l i ∈ v.V) → MultiIndex2 v.V.toSubring ((p : ℂ) • (E * diagonal l * E')) := fun l s => by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    refine (a.mul fun x y => ?_).mul a'
    rw [diagonal_apply]; split_ifs; exacts [s x, zero_mem _]
  refine ⟨f ▸ dg _ fun x => z (1 + w x) (by have := hWidthBound x; omega) (by rw [map_mul, u, zpow_one_add₀ p0]),
    f' ▸ dg _ fun x => z (1 + -w x) (by have := hWidthBound x; omega) (by rw [map_mul, map_inv₀, u, zpow_one_add₀ p0, _root_.zpow_neg]), fun k s t => ?_⟩
  rw [e, preserves_conj_iff i (mul_eq_one_comm.1 i), L.PrimeFieldClosure2, posProj, negProj, diagonal_mul_diagonal, diagonal_add, diagonal_sub, ← diagonal_smul,
    ← diagonal_smul, ← diagonal_one, diagonal_sub, diagonal_sub] at t
  rw [show ratMatrixToComplex δ⁻¹ * k * ratMatrixToComplex δ = E * (diagonal (fun i => (l i)⁻¹) * (E' * k * E) * diagonal l) * E' by simp only [f, f', mul_assoc]]
  refine (a.mul fun x y => ?_).mul a'
  rw [mul_diagonal, diagonal_mul, mul_right_comm]
  by_cases o : w x ≤ w y
  · exact mul_mem (z (-w x + w y) (by omega) (by rw [map_mul, map_inv₀, u, u, zpow_add₀ p0, _root_.zpow_neg])) ((a'.mul s).mul a x y)
  have t1 := congrFun₂ t.1 x y
  have t2 := congrFun₂ t.2 x y
  rw [mul_diagonal, diagonal_mul] at t1 t2
  rw [show (E' * k * E) x y = 0 by
    rcases hWidthBound x with r | r | r <;> rcases hWidthBound y with r' | r' | r' <;> first | omega | simpa [r, r'] using t1 | simpa [r, r'] using t2, mul_zero]
  exact zero_mem _
end

theorem lattice_expression_mem {n : ℕ} {L : LieLattice2 n} {A : Type} [CommRing A] {S : Subring A} {t : A} {q a ξ} (h : t ∈ S) (r : MultiIndex2 S q) (b : MultiIndex2 S a)
    (x : relationArity S ξ) : LatticeExpression L t q a ξ ∈ S :=
  ((((r.mul (integral_exp_ad_of_integral h fun i => neg_mem (x i))).mul b).mul r).add (((MultiIndex2.one2.sub2 r).mul b).mul (MultiIndex2.one2.sub2 r))).det
theorem leadingCoefficientSpace (ch : N.BoundedFrobeniusPrime) (m : c ∈ D.X) (hp : p.Prime) {J : Type} [Fintype J] {a : J → SquareMatrix D.n ℚ} (ha : ∀ j, ∃ d, IsBoundedIsogeny D D d (a j))
    {t : J → ℚ} (h : IsBoundedIsogeny D D d g) (e : ∀ f : _ → _ × _, ∏ i : Fin D.n, g (f i).1 (f i).2 = ∑ j, t j * ∏ i, a j (f i).1 (f i).2)
    (l : ∀ j, (t j : ℂ) ∈ v.V) (r : MultiIndex2 (IsRootOfBoundedPoly v) (D.pm c)) (i : relationArity (IsRootOfBoundedPoly v) (Complex.I • permutationTags c)) (hZero5 : ∀ j, MultiIndex2 (IsRootOfBoundedPoly v) (ratMatrixToComplex (a j)))
    (hFlatRep : MultiIndex2 (IsRootOfBoundedPoly v) (ratMatrixToComplex g⁻¹)) : ∃ j, relationArity (IsRootOfBoundedPoly v) (residue_partition_sum_mem c ((a j)⁻¹ * g)) := by_contra fun n => by
  obtain ⟨κ, k⟩ := det_bilinear_expansion (D.pm c * ratMatrixToComplex g⁻¹) (D.pm c) ((1 - D.pm c) * ratMatrixToComplex g⁻¹) (1 - D.pm c)
  have s := v.V.valuation.map_sum_lt one_ne_zero (s := .univ) fun j _ => scaleChain (l j) (by_contra fun o => n ⟨j, by
    obtain ⟨_, hj⟩ := ha j
    obtain ⟨b, -, e, -⟩ := interp ch m (isogeny_trans (admissible_inv hj) h)
    rw [Matrix.mul_inv_rev, inv_inv_of_height hj, rat_cast_int_matrix_mulVec, ← mul_assoc] at e
    exact solve hp ((r.mul hFlatRep).mul (hZero5 j)) (((MultiIndex2.one2.sub2 r).mul hFlatRep).mul (hZero5 j)) r i b e o⟩ :
      v.V.valuation (D.pm c * ratMatrixToComplex g⁻¹ * ratMatrixToComplex (a j) * D.pm c + (1 - D.pm c) * ratMatrixToComplex g⁻¹ * ratMatrixToComplex (a j) * (1 - D.pm c)).det < 1)
  have o := k (ratMatrixToComplex g)
  rw [mul_assoc _ _ (ratMatrixToComplex g), mul_assoc _ _ (ratMatrixToComplex g), inv_mul_cancel_of_height h, show D.pm c * 1 * D.pm c + (1 - D.pm c) * 1 * (1 - D.pm c) = 1 by
    linear_combination (norm := noncomm_ring) 2 * (projections_idempotent m).1, det_one] at o
  refine s.ne (Eq.trans (congrArg _ (Eq.trans ?_ o.symm)) (map_one _))
  simp only [k, Finset.sum_mul, map_apply, ← Rat.cast_prod, e, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

open MvPolynomial IsLocalRing in
theorem hecke_coset_count_bound_holds : HeckeCosetBoundAssembly := fun ch tor progression2 t1 D c 𝔱 M b M0 hAssump => by
  classical
  have m : c ∈ D.X := b.1.1
  obtain ⟨E, E', w, i, hEProp, hEPrimeProp, hWidthBound, e, hδ⟩ := split progression2 b
  obtain ⟨k, ε, hEpsProp, f⟩ := branchSelector i hWidthBound e m
  obtain ⟨J, _, a, Λ, hLambdaSpec⟩ := exists_linear_reconstruction fun (y : {α // ∃ d, IsBoundedIsogeny D D d α}) (f : Fin D.n → Fin D.n × Fin D.n) => ∏ i, y.1 (f i).1 (f i).2
  have hSubmatrixAlg : ∀ {S : Subring ℂ}, MultiIndex2 S E → MultiIndex2 S E' → MultiIndex2 S (E.submatrix id ε) ∧ MultiIndex2 S (E'.submatrix ε id) ∧ MultiIndex2 S (D.pm c) := fun r r' =>
    ⟨fun _ _ => r _ _, fun _ _ => r' _ _, f ▸ MultiIndex2.mul (fun _ _ => r _ _) fun _ _ => r' _ _⟩
  generalize E.submatrix id ε = Ξ at *
  generalize E'.submatrix ε id = G at *
  let Q : J → MvPolynomial (Fin k) ℂ := fun j => LatticeExpression D.L (C 2⁻¹) ((D.pm c).map C) ((ratMatrixToComplex (a j).1⁻¹).map C) (Ξ.map C *ᵥ X)
  have ev : ∀ j u, eval u (Q j) = LatticeExpression D.L 2⁻¹ (D.pm c) (ratMatrixToComplex (a j).1⁻¹) (Ξ *ᵥ u) := fun j u => by
    rw [map_apply3]
    congr 1 <;> [simp; (ext; simp); (ext; simp); (ext; simp [mulVec, dotProduct])]
  have hHalfMem : (2 : ℂ)⁻¹ ∈ AlgNumbers := AlgNumbers.inv_mem (natCast_mem _ 2)
  have hDLAlg : MultiIndex2 AlgNumbers.toSubalgebra.toSubring (killingMatrix2 D.L ℂ) := fun _ _ => intCast_mem _ _
  have hIScaledAlg : relationArity AlgNumbers.toSubalgebra.toSubring (Complex.I • permutationTags c) := hDLAlg.relationArity_of_mulVec (AlgNumbers.inv_mem hDLAlg.det) (inv_mul_cancel₀ (killing_det_ne_zero D.mem)) fun x => by
    rw [← single_one_dotProduct x (_ *ᵥ _), killing_eq_trace_ad_mul, ad_smul, ← iSmulAd, e]
    refine sum_mem fun y _ => (MultiIndex2.ad fun z => ?_).mul ((hEProp.mul fun s t => ?_).mul hEPrimeProp) y y
    · rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    · rw [diagonal_apply]; split_ifs; exacts [intCast_mem _ _, zero_mem _]
  refine splitData_mono_imp (splitData_and (splitData_and (tor D c 𝔱 M b M0) (splitData_gt (M + Fintype.card J * Finset.univ.sup fun j => (Q j).totalDegree)))
    (splitData_and (splitData_and (splitData_and (eventually_entries_mem_lift_of_algebraic hEProp) (eventually_entries_mem_lift_of_algebraic hEPrimeProp)) (splitData_and (splitData_forall fun x => mem_reduction_domain (mem_algebraicClosure_iff.1 (hIScaledAlg x)))
      (splitData_and (mem_reduction_domain (mem_algebraicClosure_iff.1 hHalfMem)) (eventually_entries_mem_lift_of_algebraic (rat_matrix_entries_algebraic Λ))))) (splitData_forall fun j => splitData_and (splitData_and (eventually_entries_mem_lift_of_algebraic (rat_matrix_entries_algebraic (a j).1))
        (eventually_entries_mem_lift_of_algebraic (rat_matrix_entries_algebraic (a j).1⁻¹))) (eventually_valuation_eq_one_of_algebraic (mem_algebraicClosure_iff.1 (lattice_expression_mem hHalfMem (hSubmatrixAlg hEProp hEPrimeProp).2.2 (rat_matrix_entries_algebraic _) fun _ => zero_mem _))
          (interp ch m (a j).2.choose_spec).2.2.2)))) fun p v hp ⟨⟨T, hHundredLeLam⟩, ⟨⟨hEvenRename, hEntryBound⟩, hEntryAux, r2, hCoeffMem10⟩, hZero5⟩ δ ty => ?_
  obtain ⟨hThetaBase, hThetaPair, reindex⟩ := hSubmatrixAlg hEvenRename hEntryBound
  obtain ⟨l, fl, ul⟩ := hδ p v δ ty
  obtain ⟨j₀, hk⟩ := ty.1
  obtain ⟨c1, c2, hConj⟩ := conj i hWidthBound e hp (hEvenRename.le lift_ring_le_valuation_subring) (hEntryBound.le lift_ring_le_valuation_subring) hk fl ul
  have := Nat.le_of_dvd M0 hAssump
  refine ⟨⟨?_, ?_, 1, 1, 1, p.coprime_one_left, admissible_one2 one_pos, admissible_one2 one_pos, by simp⟩, ?_⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := absoluteHeight_iff.1 hk
    exact absoluteHeight_iff.2 ⟨hp.pos, h1, h2, h3, exists_int_matrix_eq_prime_smul hp hk c1, exists_int_matrix_eq_prime_smul hp (admissible_inv hk) c2⟩
  · obtain ⟨o, u⟩ := t1 D c 𝔱 b
    obtain ⟨δ', t⟩ := T _ o
    exact (u p v 3 _ _ δ δ' hp (by omega) o o ty ⟨t.1, t.2.1, eqv_of_dvd hAssump t.2.2.1, t.2.2.2⟩).2 dvd_rfl rfl ▸ t.2.2.1
  have := Fact.mk hp
  have := tailWittPolynomial (v := v) hp
  have cm : ∀ {x}, x ∈ IsRootOfBoundedPoly v → C x ∈ (MvPolynomial.map (σ := Fin k) v.V.subtype).range := fun h => ⟨C ⟨_, lift_ring_le_valuation_subring h⟩, map_C ..⟩
  choose Q' hQ using fun j => show Q j ∈ (MvPolynomial.map v.V.subtype).range from
    lattice_expression_mem (cm r2) (fun _ _ => cm (reindex _ _)) (fun _ _ => cm ((hZero5 j).1.2 _ _)) (MultiIndex2.mul_vec_eq_of_cm_fixed_torsion (fun _ _ => cm (hThetaBase _ _)) fun x => ⟨X x, map_X ..⟩)
  have hResidueEval : ∀ j u, eval (residue v.V ∘ u) (MvPolynomial.map (residue v.V) (Q' j)) = 0 ↔
      v.V.valuation (LatticeExpression D.L 2⁻¹ (D.pm c) (ratMatrixToComplex (a j).1⁻¹) (Ξ *ᵥ (v.V.subtype ∘ u))) < 1 := fun j u => by
    rw [← map_eval, residue_eq_zero_iff10, ← ev, ← hQ, ← map_eval]; rfl
  have cd : (Finset.univ.image (ZMod.castHom (dvd_refl p) (ResidueField v.V))).card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
  obtain ⟨Z, hZBound, hZSpec⟩ := count2 (Finset.univ.image (ZMod.castHom (dvd_refl p) _)) (fun j => MvPolynomial.map (residue v.V) (Q' j))
    (fun j o => by
      have := (hResidueEval j 0).1 (by rw [o, map_zero])
      rw [show v.V.subtype ∘ (0 : Fin k → _) = 0 from rfl, mulVec_zero] at this
      exact this.ne (hZero5 j).2)
    (d := Finset.univ.sup fun j => (Q j).totalDegree) (fun j => le_trans (by
      rw [← hQ]
      exact Finset.sup_mono ((support_map_subset ..).trans_eq (support_map_of_injective _ Subtype.val_injective).symm))
      (Finset.le_sup (f := fun j => (Q j).totalDegree) (Finset.mem_univ j))) (by omega)
  let a' : Option J → SquareMatrix D.n ℚ := fun o => o.elim 1 fun j => (a j).1⁻¹
  have ha : ∀ o, (∃ d, IsBoundedIsogeny D D d (a' o)) ∧ MultiIndex2 (IsRootOfBoundedPoly v) (ratMatrixToComplex (a' o)) ∧ MultiIndex2 (IsRootOfBoundedPoly v) (ratMatrixToComplex (a' o)⁻¹) := by
    rintro (_ | j)
    · exact ⟨⟨1, admissible_one2 one_pos⟩, entries_mem_lift_of_coprime hp p.coprime_one_left (admissible_one2 one_pos), entries_mem_lift_of_coprime hp p.coprime_one_left (admissible_inv (admissible_one2 one_pos))⟩
    · obtain ⟨_, h⟩ := (a j).2
      exact ⟨⟨_, admissible_inv h⟩, (hZero5 j).1.2, (inv_inv_of_height h).symm ▸ (hZero5 j).1.1⟩
  let u := fun {ξ} (x : relationArity (IsRootOfBoundedPoly v) ξ) y => (⟨_, lift_ring_le_valuation_subring (hThetaPair.mul_vec_eq_of_cm_fixed_torsion x y)⟩ : v.V)
  let isGoodPair := fun β (z : Option J × _) => β ∈ SquareMatrix3.coprimeIntertwinedIsogenySet D p M δ ∧ ∃ d η η', Nat.Coprime d p ∧ IsBoundedIsogeny D D d η ∧ IsBoundedIsogeny D D d η' ∧ β * η = η' * δ ∧
    ∃ x : relationArity (IsRootOfBoundedPoly v) (residue_partition_sum_mem c (a' z.1 * η')), residue v.V ∘ u x = z.2
  have A : ∀ β ∈ SquareMatrix3.coprimeIntertwinedIsogenySet D p M δ, ∃ z ∈ Z, isGoodPair β z := fun β hβ => by
    obtain ⟨d, η, η', o, h, h', s⟩ := hβ.2.2
    have hResidueZero := fun {ξ} (x : relationArity (IsRootOfBoundedPoly v) ξ) => hZSpec (residue v.V ∘ u x) fun y => by
      obtain ⟨n, t, t', r⟩ := hThetaPair.mul_vec_eq_of_cm_fixed_torsion x y
      refine Finset.mem_image.2 ⟨n, Finset.mem_univ _, Eq.symm ?_⟩
      rw [map_intCast, ← map_intCast (residue v.V), Function.comp, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff10]
      exact Eq.trans_lt (congrArg _ (sub_eq_of_eq_add' r)) (scaleChain t' v.lt)
    by_cases x : relationArity (IsRootOfBoundedPoly v) (residue_partition_sum_mem c (1 * η'))
    · exact ⟨_, (hResidueZero x).1, hβ, d, η, η', o, h, h', s, x, rfl⟩
    obtain ⟨j, y⟩ := leadingCoefficientSpace ch m hp (fun j => (a j).2) h' (fun f => (congrFun (hLambdaSpec ⟨η', d, h'⟩) f).trans (Finset.sum_apply ..)) (fun j => lift_ring_le_valuation_subring (by
      simp only [mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
      exact sum_mem fun f _ => mul_mem (hCoeffMem10 j f) (prod_mem fun _ _ => entries_mem_lift_of_coprime hp o h' _ _))) reindex hEntryAux (fun j => (hZero5 j).1.1) (entries_mem_lift_of_coprime hp o (admissible_inv h'))
    obtain ⟨⟨_, r⟩, -⟩ := ha (some j)
    refine ⟨_, (hResidueZero y).2 j ((hResidueEval j _).2 (by_contra fun n => x ?_)), hβ, d, η, η', o, h, h', s, y, rfl⟩
    rw [show v.V.subtype ∘ u y = G *ᵥ _ from rfl, mulVec_mulVec, f, show D.pm c *ᵥ residue_partition_sum_mem c ((a j).1⁻¹ * η') = _ from (interp ch m (isogeny_trans r h')).1] at n
    exact (one_mul η').symm ▸ agreeOff ch m hp h' r reindex hEntryAux r2 (hZero5 j).1.2 y n
  have B : ∀ β β' z, isGoodPair β z → isGoodPair β' z → MultiIndex2 v.V.toSubring (ratMatrixToComplex (β⁻¹ * β')) := by
    rintro β β' z ⟨hβ, d, η, θ, o, h, g, s, x, y⟩ ⟨-, d', η', θ', o', h', g', s', x', y'⟩
    obtain ⟨⟨_, r⟩, r1, hRProp⟩ := ha z.1
    choose t t1 t2 using fun n => exists_p_mul_of_valuation_lt_one hp (sub_mem (hThetaPair.mul_vec_eq_of_cm_fixed_torsion x' n) (hThetaPair.mul_vec_eq_of_cm_fixed_torsion x n)) ((residue_eq_zero_iff10 (u x' n - u x n)).1 (by
      rw [map_sub, sub_eq_zero]; exact congrFun (y'.trans y.symm) n))
    have := target_matches ch m (isogeny_trans r g) (isogeny_trans r g') hk (lift_ring_le_valuation_subring r2) hConj (by
      rw [Matrix.mul_inv_rev, rat_cast_int_matrix_mulVec]; exact ((entries_mem_lift_of_coprime hp o (admissible_inv g)).mul hRProp).le lift_ring_le_valuation_subring) (rat_cast_int_matrix_mulVec .. ▸ (r1.mul (entries_mem_lift_of_coprime hp o' g')).le lift_ring_le_valuation_subring)
      (fun n => lift_ring_le_valuation_subring (x n)) (fun n => lift_ring_le_valuation_subring (x' n)) (by
        rw [neg_add_eq_sub, ← (interp ch m (isogeny_trans r g)).1, ← (interp ch m (isogeny_trans r g')).1, ← f, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub,
          show G *ᵥ _ - G *ᵥ _ = (p : ℂ) • t from funext t2, mulVec_smul, mulVec_smul, ← smul_mulVec]
        exact c2.mul_vec_eq_of_cm_fixed_torsion ((hThetaBase.le lift_ring_le_valuation_subring).mul_vec_eq_of_cm_fixed_torsion t1))
    have := (((entries_mem_lift_of_coprime hp o h).le lift_ring_le_valuation_subring).mul this).mul ((entries_mem_lift_of_coprime hp o' (admissible_inv h')).le lift_ring_le_valuation_subring)
    rwa [← rat_cast_int_matrix_mulVec, ← rat_cast_int_matrix_mulVec, Matrix.mul_inv_rev, mul_assoc θ⁻¹, ← mul_assoc _ (a' _), admissible_inv_mul r, one_mul, mul_assoc δ⁻¹, mul_assoc θ⁻¹, ← s',
      ← mul_assoc δ⁻¹, ← Matrix.mul_inv_rev, ← s, Matrix.mul_inv_rev, ← mul_assoc η, ← mul_assoc η, admissible_mul_inv h, one_mul, mul_assoc, mul_assoc,
      admissible_mul_inv h', mul_one] at this
  choose! t ht using fun z (h : ∃ β, isGoodPair β z) => h
  refine ⟨Z.image t, Finset.card_image_le.trans_lt (hZBound.trans_le ?_), fun β hβ => ?_⟩
  · rw [cd]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos hEpsProp)
  obtain ⟨z, o, s⟩ := A β hβ
  have r := ht z ⟨β, s⟩
  exact ⟨_, Finset.mem_image_of_mem t o, r.1, exists_mem_principalCongruence_eq_mul hp (Nat.coprime_of_lt_prime M0.ne' (by omega) hp).symm (j := 1) (j' := 1)
    ((pow_one p).symm ▸ r.1.1) ((pow_one p).symm ▸ hβ.1) (eqv_trans r.1.2.1 (eqv_symm hβ.2.1)) (B _ _ z r s) (B _ _ z s r)⟩

end PureShimura2.hwLe.natSmulCancels
