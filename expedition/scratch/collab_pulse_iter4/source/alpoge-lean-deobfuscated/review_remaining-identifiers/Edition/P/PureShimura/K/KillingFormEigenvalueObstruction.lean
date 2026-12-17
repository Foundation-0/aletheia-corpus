/- Reading edition
Uses Killing form symmetry, algebraic eigenbases and small nondegenerate eigenspaces
modulo p to show a set of non-integral commuting similitudes is stable under inverses and
congruence elements yet contradictory.
-/

import P.PureShimura.L.LatticeDeterminantIntegrality
import P.PureShimura.C.CongruenceModuloLevelTransport
import P.PureShimura.I.IntegralAdjointCastsAndCommutation
import P.PureShimura.W.WeightBlockDecomposition

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hwLe.natSmulCancels
open Matrix PureShimura2.MatrixGroup PureShimura2.Lattice3 PureShimura2.L
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt DiagonalTorsion)
open PureShimura2.ModPFrobenius

section
variable {P Q : ∀ p, Place2 p → Prop} {a : ℂ}
theorem valData_mono_imp (h : HasBoundedProjectiveCoords P) (k : ∀ p v, p.Prime → P p v → Q p v) : HasBoundedProjectiveCoords Q :=
  h.imp fun _ a => ⟨a.1, fun p c d V l l' => k p _ c (a.2 p c d V l l')⟩
theorem valData_and (h : HasBoundedProjectiveCoords P) (k : HasBoundedProjectiveCoords Q) : HasBoundedProjectiveCoords fun p v => P p v ∧ Q p v :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l l' => ⟨b p i (mt (·.mul_right N) j) V l l', d p i (mt (·.mul_left M) j) V l l'⟩⟩
theorem large_primes_admissible (N : ℕ) : HasBoundedProjectiveCoords fun p _ => N < p := ⟨_, N.factorial_pos, fun _ c d _ _ _ => not_le.1 (mt c.dvd_factorial.2 d)⟩
theorem valData_forall {ι : Type} [Finite ι] {P : ι → ∀ p, Place2 p → Prop} (h : ∀ i, HasBoundedProjectiveCoords (P i)) : HasBoundedProjectiveCoords fun p v => ∀ i, P i p v := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l l' i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l l'⟩
theorem eventually_mem_of_algebraic_number (h : a ∈ AlgNumbers) : HasBoundedProjectiveCoords fun _ v => a ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 h)).exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V _ l => ?_⟩
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  have := valuation_aeval_le_one (v := ⟨V, l⟩) (show algebraMap V ℂ y ∈ V from y.2)
  rw [e, zsmul_eq_mul, map_mul, valuation_int_eq_one_of_not_dvd3 a (mt Int.natCast_dvd.1 b), one_mul] at this
  exact mem_of_valuation_le_one2 this
theorem valData_matrix_integral {l m : Type} [Finite l] [Finite m] {A : Matrix l m ℂ} (h : MultiIndex2 AlgNumbers.toSubalgebra.toSubring A) : HasBoundedProjectiveCoords fun _ v => MultiIndex2 v.V.toSubring A :=
  valData_forall fun i => valData_forall fun j => eventually_mem_of_algebraic_number (h i j)
theorem eventually_integral_of_span {n : ℕ} {S : Set (SquareMatrix n ℚ)} {X} (h : X ∈ Submodule.span ℚ S) : HasBoundedProjectiveCoords fun _ v => ∀ A B : SquareMatrix n ℂ,
    (∀ s ∈ S, MultiIndex2 v.V.toSubring (A * ratMatrixToComplex s * B)) → MultiIndex2 v.V.toSubring (A * ratMatrixToComplex X * B) := by
  induction h using Submodule.span_induction with
  | mem x m => exact valData_mono_imp (large_primes_admissible 0) fun _ _ _ _ _ _ k => k x m
  | zero => exact valData_mono_imp (large_primes_admissible 0) fun _ _ _ _ _ _ _ _ _ => by simp
  | add x y _ _ a b =>
    refine valData_mono_imp (valData_and a b) fun _ _ _ c A B k => ?_
    rw [show ratMatrixToComplex (x + y) = ratMatrixToComplex x + ratMatrixToComplex y from map_add (Rat.castHom ℂ).mapMatrix x y, mul_add, add_mul]
    exact (c.1 A B k).add (c.2 A B k)
  | smul t x _ a =>
    refine valData_mono_imp (valData_and a (eventually_mem_of_algebraic_number (SubfieldClass.ratCast_mem AlgNumbers t))) fun _ _ _ c A B k => ?_
    rw [show ratMatrixToComplex (t • x) = (t : ℂ) • ratMatrixToComplex x from Matrix.ext fun _ _ => Rat.cast_mul _ _, mul_smul_comm, smul_mul_assoc]
    exact (c.1 A B k).smul c.2
end

theorem exists_small_nondegenerate_subspace {n p : ℕ} [Fact p.Prime] {F : Type} [Field F] [DecidableEq F] (ι : ZMod p →+* F) {ω K : SquareMatrix n (ZMod p)} {E E' : SquareMatrix n F}
    {a : Fin n → F} (s : F) (i : E' * E = 1) (e : ω.map ι = E * diagonal a * E') (c : Fintype.card {j // a j = s} ≤ 3)
    (hyPolar : ωᵀ * K = K * ω) (k : K.det ≠ 0) : ∃ W : Submodule (ZMod p) (Vec2 n (ZMod p)), Module.finrank (ZMod p) W ≤ 3 ∧
      (∀ x ∈ W, (∀ y ∈ W, x ⬝ᵥ K *ᵥ y = 0) → x = 0) ∧ ∀ x, ι ∘ (ω *ᵥ x) = s • ι ∘ x → x ∈ W := by
  by_cases h : s ∈ ι.fieldRange
  swap
  · refine ⟨⊥, by simp, fun x m _ => m, fun x q => funext fun j => by_contra fun n => h ⟨(ω *ᵥ x) j / x j, ?_⟩⟩
    rw [map_div₀, div_eq_iff ((map_ne_zero ι).2 n)]
    exact congrFun q j
  obtain ⟨t, rfl⟩ := h
  have i' := mul_eq_one_comm.1 i
  have m : ∀ d d' : Fin n → F, E * diagonal d * E' * (E * diagonal d' * E') = E * diagonal (fun j => d j * d' j) * E' := fun d d' => by
    rw [← diagonal_mul_diagonal]; simp only [mul_assoc]; rw [← mul_assoc E', i, one_mul]
  have o : (ω - t • 1).map ι = E * diagonal (fun j => a j - ι t) * E' := by
    rw [← diagonal_sub, mul_sub, sub_mul, ← e, ← smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc, mul_one, i']
    ext x y; simp [one_apply, apply_ite ι]
  have pr : ∀ {l : Type} (X : Matrix (Fin n) l (ZMod p)), (ω - t • 1) * X = 0 →
      E * diagonal (fun j => if a j = ι t then 1 else 0) * E' * X.map ι = X.map ι := fun X z => by
    have := congrArg (fun Y : Matrix _ _ _ => (E * diagonal (fun j => (a j - ι t)⁻¹) * E' : Matrix _ _ _) * (Y.map ι : Matrix _ _ F)) z
    simp only [Matrix.map_mul, o, ← Matrix.mul_assoc _ _ (X.map ι), m, Matrix.map_zero _ (map_zero ι), Matrix.mul_zero] at this
    rw [← add_zero (_ * X.map ι), ← this, ← Matrix.add_mul, ← add_mul, ← mul_add, diagonal_add, show diagonal _ = 1 from congrArg _
      (funext fun j => by by_cases q : a j = ι t <;> simp [q, sub_eq_zero]), mul_one, i', Matrix.one_mul]
  refine ⟨LinearMap.ker (ω - t • 1).mulVecLin, ?_, fun x hx q => ?_, fun x q => ?_⟩
  · set W := LinearMap.ker (ω - t • 1).mulVecLin
    let b := Module.finBasis (ZMod p) W
    obtain ⟨g, r⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    have u := congrArg (fun f => (LinearMap.toMatrix b b f).map ι) r
    simp only [LinearMap.toMatrix_comp b (Pi.basisFun _ _) b, LinearMap.toMatrix_id, Matrix.map_mul, Matrix.map_one _ (map_zero ι) (map_one ι)] at u
    rw [← pr (LinearMap.toMatrix b _ W.subtype) (Matrix.ext fun x y => by
      simpa [mul_apply, LinearMap.toMatrix_apply, mulVec, dotProduct] using congrFun (show (ω - t • 1) *ᵥ _ = 0 from (b y).2) x)] at u
    have := congrArg rank u
    rw [rank_one, Fintype.card_fin] at this
    refine this ▸ (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)))
    simpa [rank_diagonal] using c
  · have d : LinearMap.ker (ω - t • 1).mulVecLin ⊔ LinearMap.range (ω - t • 1).mulVecLin = ⊤ :=
      Submodule.eq_top_of_disjoint _ _ ((add_comm _ _).trans (LinearMap.finrank_range_add_finrank_ker _)).ge (Submodule.disjoint_def.2 (by
        rintro _ z ⟨y, rfl⟩
        have := pr ((ω - t • 1) * replicateCol Unit y) (by
          rw [← replicateCol_mulVec, ← replicateCol_mulVec]; exact (congrArg _ z).trans replicateCol_zero)
        rw [Matrix.map_mul, ← Matrix.mul_assoc, congrArg (_ * ·) o, m, show diagonal _ = 0 from (congrArg _ (funext fun j => by
          by_cases q : a j = ι t <;> simp [q])).trans diagonal_zero, mul_zero, zero_mul, Matrix.zero_mul, ← Matrix.map_mul] at this
        exact funext fun j => ι.injective ((congrFun₂ this j ()).symm.trans (map_zero ι).symm)))
    refine eq_zero_of_vecMul_eq_zero k (dotProduct_eq_zero _ fun y => ?_)
    obtain ⟨w, hw, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (d.ge (Submodule.mem_top (x := y)))
    rw [← dotProduct_mulVec, mulVec_add, dotProduct_add, q w hw, zero_add, mulVecLin_apply, mulVec_mulVec,
      show K * (ω - t • 1) = (ω - t • 1)ᵀ * K by simp [mul_sub, sub_mul, hyPolar], ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      show (ω - t • 1) *ᵥ x = 0 from hx, zero_dotProduct]
  · exact funext fun j => ι.injective (by simpa [sub_mulVec, smul_mulVec, sub_eq_zero] using congrFun q j)

variable {D : Datum2} {𝔱 : RationalSubspace D.n} {ρ : firstRadius D 𝔱} {p M d : ℕ} {v : Place2 p} {σ : Fin ρ.r} {β β' δ : SquareMatrix D.n ℚ} {γ : IntGL D.n}
theorem killing_transpose_of_commutes {R : Type} [CommRing R] {z : SquareMatrix D.n R} (h : ∀ t, z * ad D.L R t = ad D.L R t * z) : zᵀ * killingMatrix2 D.L R = killingMatrix2 D.L R * z := by
  have e : ∀ t, ad D.L R (z *ᵥ t) = z * ad D.L R t := fun t => ext_iff_mulVec.2 fun w => by
    rw [ad_mul_vec_antisymm, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm t, mulVec_neg]
  exact matrix_ext_of_dot_mul_vec fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, e, e, h a, mul_assoc]
theorem killing_transpose_omega (ρ : firstRadius D 𝔱) (R : Type) [CommRing R] : (ρ.ω.map Int.cast)ᵀ * killingMatrix2 D.L R = killingMatrix2 D.L R * ρ.ω.map Int.cast := by
  have := congrArg (Int.castRingHom R).mapMatrix (killing_transpose_of_commutes ρ.lieCenter.2.1)
  rw [map_mul, map_mul] at this
  exact this
open LinearGroup.IntegralAdjointCasts in
theorem commute_of_mem_principalCongruence (hCombined3 : LinearGroup.IntegralScalingHeightBound) (d : 3 ∣ M) (h : γ ∈ D.level2 M) {z : SquareMatrix D.n ℤ} (c : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) : γ.1 * z = z * γ.1 := by
  obtain ⟨a, b⟩ := ((canonical_heights_holds3 D M).1 γ).1 h
  have k : ∀ z, ConsistentWithZero (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := eq_of_consistent hCombined3 (hodgeMetric_posDef2 D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => LinearGroup.congr_refl2) (fun _ _ => γ.mul_inv ▸ LinearGroup.congr_refl2) (LinearGroup.sameValueAt_of_dvd d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨transpose_hodge_commute (commute_ad_real_of_int c) _, _, fun x => ?_, k z⟩) z c _ (k z)
  · conv_rhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  · rw [mul_assoc, L.harm.inv2 a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
      mul_assoc _ _ z, mul_assoc]
theorem castMatrix_inv_eq2 (γ : IntGL D.n) : (queryKey γ.1)⁻¹ = queryKey γ⁻¹.1 := inv_eq_right_inv (cast_integral_matrix_inv_products γ).1
theorem congruence_mem_degree_one (h : γ ∈ D.level2 M) : IsBoundedIsogeny D D 1 (queryKey γ.1) := by
  have k : ∀ γ ∈ D.level2 M, D.Hom D (queryKey γ.1) := fun γ h => ((canonical_heights_holds3 D M).2 γ (((canonical_heights_holds3 D M).1 γ).1 h).1).2.2
  rw [absoluteHeight_iff, castMatrix_inv_eq2, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (cast_integral_matrix_inv_products γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem map_ratCast_intCast {n : ℕ} (A : SquareMatrix n ℤ) : ratMatrixToComplex (queryKey A) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem integral_castMatrix {n : ℕ} {S : Subring ℂ} (A : SquareMatrix n ℤ) : MultiIndex2 S (ratMatrixToComplex (queryKey A)) := map_ratCast_intCast A ▸ fun _ _ => intCast_mem S _
theorem mem_H_iff : β ∈ ρ.H v.V p M σ ↔ IsBoundedIsogeny D D p β ∧ Eqv p M β 1 ∧ Commute β (queryKey ρ.ω) ∧
    MultiIndex2 v.V.toSubring ((ρ.ω.map Int.cast - ρ.a σ • 1) * ratMatrixToComplex β) ∧ ¬ MultiIndex2 v.V.toSubring (ratMatrixToComplex β) := by
  simp only [MultiIndex2, not_forall]; rfl
theorem shifted_omega_commutes (h : Commute β (queryKey ρ.ω)) : (ρ.ω.map Int.cast - ρ.a σ • 1) * ratMatrixToComplex β = ratMatrixToComplex β * (ρ.ω.map Int.cast - ρ.a σ • 1) := by
  rw [← map_ratCast_intCast, sub_mul, mul_sub, ← rat_cast_int_matrix_mulVec, ← rat_cast_int_matrix_mulVec, h.eq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
theorem commute_inv_of_commute (h : IsBoundedIsogeny D D d β) {z} (c : Commute β z) : Commute β⁻¹ z := show β⁻¹ * z = z * β⁻¹ by
  linear_combination (norm := noncomm_ring) admissible_inv_mul h * z * β⁻¹ - β⁻¹ * z * admissible_mul_inv h - β⁻¹ * c.eq * β⁻¹
theorem killing_mul_inv_eq_transpose (h : IsBoundedIsogeny D D d β) : killingMatrix2 D.L ℂ * ratMatrixToComplex β⁻¹ = (ratMatrixToComplex β)ᵀ * killingMatrix2 D.L ℂ := by
  conv_lhs => rw [← (homogeneous_rep_of_height h).killingMatrix2 (ratMatrix_mul_inv_of_isogeny h), mul_assoc, ratMatrix_mul_inv_of_isogeny h, mul_one]
theorem integralMatrix_killingMatrix {S : Subring ℂ} : MultiIndex2 S (killingMatrix2 D.L ℂ) := fun _ _ => intCast_mem _ _
section
variable (k : (killingMatrix2 D.L ℂ).det⁻¹ ∈ v.V)
include k
theorem hcAux7 {X : SquareMatrix D.n ℂ} (h : MultiIndex2 v.V.toSubring (killingMatrix2 D.L ℂ * X)) : MultiIndex2 v.V.toSubring X := fun i j =>
  integralMatrix_killingMatrix.relationArity_of_mulVec (x := fun i => X i j) k (inv_mul_cancel₀ (killing_det_ne_zero D.mem)) (fun i => h i j) i
theorem inv_mem_bad_set (h : β ∈ ρ.H v.V p M σ) : β⁻¹ ∈ ρ.H v.V p M σ := by
  obtain ⟨a, b, c, e, n⟩ := mem_H_iff.1 h
  refine mem_H_iff.2 ⟨admissible_inv a, eqv_symm ?_, commute_inv_of_commute a c, hcAux7 k ?_, fun m => n (hcAux7 k ?_)⟩
  · have := eqv_mul_left (j := 1) ((pow_one p).symm ▸ (absoluteHeight_iff.1 a).2.2.2.2.2) b
    rwa [admissible_inv_mul a, mul_one] at this
  · rw [shifted_omega_commutes (commute_inv_of_commute a c), ← mul_assoc, killing_mul_inv_eq_transpose a, mul_assoc, show killingMatrix2 D.L ℂ * (ρ.ω.map Int.cast - ρ.a σ • 1) =
      (ρ.ω.map Int.cast - ρ.a σ • 1)ᵀ * killingMatrix2 D.L ℂ by simp [mul_sub, sub_mul, killing_transpose_omega], ← mul_assoc, ← transpose_mul]
    exact MultiIndex2.mul (fun i j => e j i) integralMatrix_killingMatrix
  · rw [← inv_inv_of_height a, killing_mul_inv_eq_transpose (admissible_inv a)]
    exact MultiIndex2.mul (fun i j => m j i) integralMatrix_killingMatrix
theorem bad_set_not_ad_integral (h : β ∈ ρ.H v.V p M σ) (m : ∀ i, MultiIndex2 v.V.toSubring (ratMatrixToComplex β⁻¹ * ratMatrixToComplex (ad D.L ℚ (Pi.single i 1)) * ratMatrixToComplex β)) : False := by
  refine (mem_H_iff.1 (inv_mem_bad_set k h)).2.2.2.2 (hcAux7 k fun i j => ?_)
  have e := m j
  rw [show ratMatrixToComplex (ad D.L ℚ _) = _ from ad_map_ringHom (Rat.castHom ℂ) _, ← (homogeneous_rep_of_height (admissible_inv h.1)).ad_mulVec_eq_conj (inv_mul_cancel_of_height h.1),
    show Rat.castHom ℂ ∘ Pi.single j 1 = Pi.single j 1 from funext fun a => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]] at e
  rw [show (killingMatrix2 D.L ℂ * ratMatrixToComplex β⁻¹) i j = Pi.single i 1 ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ ratMatrixToComplex β⁻¹ *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply], killing_eq_trace_ad_mul]
  refine sum_mem fun y _ => (MultiIndex2.ad fun z => ?_).mul e y y
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
end
theorem congruence_mul_mem_bad_set (hCombined3 : LinearGroup.IntegralScalingHeightBound) (d : 3 ∣ M) (g : γ ∈ D.level2 M) (h : β ∈ ρ.H v.V p M σ) : queryKey γ.1 * β ∈ ρ.H v.V p M σ := by
  obtain ⟨a, b, c, e, n⟩ := mem_H_iff.1 h
  have o : Commute (queryKey γ.1) (queryKey ρ.ω) := (intMatrixToRat_mul ..).symm.trans ((congrArg queryKey (commute_of_mem_principalCongruence hCombined3 d g ρ.lieCenter.2.1)).trans (intMatrixToRat_mul ..))
  refine mem_H_iff.2 ⟨one_mul p ▸ isogeny_trans (congruence_mem_degree_one g) a, eqv_trans ?_ b, o.mul_left c, ?_, fun m => n ?_⟩
  · simpa only [castMatrix_one3, one_mul] using eqv_mul_right (j := 1) ((pow_one p).symm ▸ (absoluteHeight_iff.1 a).2.2.2.2.1) (eqv_of_same_value (((canonical_heights_holds3 D M).1 γ).1 g).2)
  · rw [rat_cast_int_matrix_mulVec, ← mul_assoc, shifted_omega_commutes o, mul_assoc]; exact (integral_castMatrix _).mul e
  · simpa only [← rat_cast_int_matrix_mulVec, ← mul_assoc, ← castMatrix_inv_eq2, admissible_inv_mul (congruence_mem_degree_one g), one_mul] using (integral_castMatrix γ⁻¹.1).mul m
theorem exists_algebraic_eigenbasis (ρ : firstRadius D 𝔱) : ∃ (E E' : SquareMatrix D.n ℂ) (t : Fin D.n ≃ Fin ρ.r × Fin 3), E' * E = 1 ∧ MultiIndex2 AlgNumbers.toSubalgebra.toSubring E ∧
    MultiIndex2 AlgNumbers.toSubalgebra.toSubring E' ∧ (∀ i j, E i j = ρ.e (t j) i) ∧
      ∀ (X : SquareMatrix D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ ρ.e i = l i • ρ.e i) → X = E * diagonal (l ∘ t) * E' := by
  let t := (Pi.basisFun ℂ (Fin D.n)).indexEquiv ρ.e
  let e := ρ.e.reindex t.symm
  let E : SquareMatrix D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have r : ∀ j, e j = ρ.e (t j) := ρ.e.reindex_apply _
  have q : MultiIndex2 AlgNumbers.toSubalgebra.toSubring E := fun i j => mem_algebraicClosure_iff.2 (show IsAlgebraic ℚ (e j i) from r j ▸ ρ.alg _ i)
  refine ⟨E, _, t, i, q, fun a j => q.relationArity_of_mulVec (x := fun a => e.toMatrix (Pi.basisFun ℂ _) a j) (AlgNumbers.inv_mem q.det)
    (inv_mul_cancel₀ (det_ne_zero_of_left_inverse i)) (fun a => (i' ▸ MultiIndex2.one2 : MultiIndex2 _ (E * _)) a j) a, fun a j => congrFun (r j) a, fun X l h => ?_⟩
  rw [show E * diagonal (l ∘ t) = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans
    (congrFun (show X *ᵥ e j = l (t j) • e j from r j ▸ h _) a).symm), mul_assoc, i', mul_one]
theorem diagonal_conj_integral_iff {S : Subring ℂ} {E E' : SquareMatrix D.n ℂ} (i : E' * E = 1) (a : MultiIndex2 S E) (a' : MultiIndex2 S E') {l : Fin D.n → ℂ} :
    MultiIndex2 S (E * diagonal l * E') ↔ ∀ j, l j ∈ S := by
  refine ⟨fun h j => ?_, fun h => (a.mul fun x y => ?_).mul a'⟩
  · simpa only [← mul_assoc, i, one_mul, mul_assoc _ E' E, mul_one, diagonal_apply_eq] using (a'.mul h).mul a j j
  · rw [diagonal_apply]; split_ifs; exacts [h x, zero_mem _]

open IsLocalRing in
theorem repSubgroupConjAndIndex_of_eigenbasis (hCombined3 : LinearGroup.IntegralScalingHeightBound) (main_statement_of_theta_inputs : AdjointBasisCongruenceSpan) (hkLe3 : isotropic_rank_one_pair_orthogonal_mod_sq) (finiteness_branch_of_auxiliary_results : isotropic_lines_card_le_succ) : RepSubgroupConjAndIndex := fun D 𝔱 ρ M M0 hMSpec hRhoSpec => by
  classical
  obtain ⟨E, E', t, i, hESpec, hEPrimeSpec, -, dg⟩ := exists_algebraic_eigenbasis ρ
  have hDiagRho := dg _ _ ρ.lieCenter.2.2
  have am : ∀ {S : Subring ℂ}, MultiIndex2 S E → MultiIndex2 S E' → ∀ σ, ρ.a σ ∈ S := fun a a' σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (diagonal_conj_integral_iff i a a').1 (hDiagRho ▸ map_ratCast_intCast ρ.ω ▸ integral_castMatrix ρ.ω) _
    rwa [t.apply_symm_apply] at this
  obtain ⟨N, hNPos, H⟩ := valData_and (valData_and (large_primes_admissible M) (valData_and (valData_matrix_integral hESpec) (valData_matrix_integral hEPrimeSpec))) (valData_and (valData_and (eventually_mem_of_algebraic_number (AlgNumbers.inv_mem (integralMatrix_killingMatrix (D := D) (S := AlgNumbers.toSubalgebra.toSubring)).det))
    (valData_forall fun σ => valData_forall fun τ => eventually_mem_of_algebraic_number (AlgNumbers.inv_mem (AlgNumbers.sub_mem (am hESpec hEPrimeSpec σ) (am hESpec hEPrimeSpec τ)))))
      (valData_forall fun j => eventually_integral_of_span (main_statement_of_theta_inputs D M M0 hMSpec hRhoSpec (Pi.single j 1))))
  refine ⟨N, hNPos, fun p hp d V l σ => ?_⟩
  obtain ⟨⟨hMVal, a, a'⟩, ⟨k, u⟩, sp⟩ := H p hp d V l l
  obtain ⟨v, rfl⟩ : ∃ v : Place2 p, v.V = V := ⟨⟨V, l⟩, rfl⟩
  have := Nat.le_of_dvd M0 hMSpec
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using scaleChain m h
  refine ⟨fun G _ μ Γ g r => ?_, fun _ d η η' δ co h e c ⟨⟨j, hk⟩, f, q, w⟩ => ?_⟩
  · have hMuInv : ∀ g, μ g⁻¹ = (μ g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
    refine ⟨fun β h => ⟨Set.mem_preimage.2 (hMuInv β ▸ inv_mem_bad_set k h), fun γ m => ?_, by_contra fun n => bad_set_not_ad_integral k h fun j => sp j _ _ ?_⟩, ?_⟩
    · obtain ⟨γ', b, e⟩ := (g γ).1 m
      exact Set.mem_preimage.2 (by rw [map_mul, e]; exact congruence_mul_mem_bad_set hCombined3 hMSpec b h)
    · rintro _ ⟨γ, m, rfl⟩
      obtain ⟨x, e⟩ := r γ m
      obtain ⟨γ', -, b⟩ := (g _).1 (by_contra fun o => n ⟨x, (g x).2 ⟨γ, m, e⟩, o⟩)
      rw [map_mul, map_mul, hMuInv, e] at b
      rw [← rat_cast_int_matrix_mulVec, ← rat_cast_int_matrix_mulVec]
      exact (congrArg (fun X => MultiIndex2 _ (ratMatrixToComplex X)) b).mpr (integral_castMatrix _)
    have := Fact.mk hp
    have := tailWittPolynomial (v := v) hp
    let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
    let a₀ := fun τ => (⟨_, am a a' τ⟩ : v.V)
    let E₀ : SquareMatrix D.n v.V := of fun x y => ⟨_, a x y⟩
    let E₁ : SquareMatrix D.n v.V := of fun x y => ⟨_, a' x y⟩
    have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
    have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
    have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (hDiagRho.trans (by
      simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
    have hKillingDetCast : ∀ (R : Type) [CommRing R], (killingMatrix2 D.L R).det = (killingMatrix2 D.L ℤ).det := fun R _ => (Int.cast_det _).symm
    obtain ⟨W, hWBound, hWSpec, hMemWOfEq⟩ := exists_small_nondegenerate_subspace ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
      (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
      (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
      ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
        have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
          nu (sub_ne_zero.2 (ρ.lieCenter.1.ne n)) (u _ _) ((residue_eq_zero_iff10 (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
        exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
      (killing_transpose_omega ρ _) (fun z => nu (killing_det_ne_zero D.mem) k (by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((hKillingDetCast _).symm.trans z)
        rw [hKillingDetCast, e, Int.cast_mul, Int.cast_natCast]; exact scaleChain (intCast_mem _ m) l))
    obtain ⟨ln, S, s1, s2⟩ := finiteness_branch_of_auxiliary_results _ p _ W (by omega) killing_matrix_transpose hWBound hWSpec
    have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hKillingProductCast : ∀ {B B' : SquareMatrix D.n ℤ} {β β'}, queryKey B = (p : ℚ) • β → queryKey B' = (p : ℚ) • β' → queryKey (Bᵀ * killingMatrix2 D.L ℤ * B') = (p ^ 2 : ℚ) • (βᵀ * killingMatrix2 D.L ℚ * β') :=
      fun {B B' β β'} e e' => by
        rw [intMatrixToRat_mul, intMatrixToRat_mul, show queryKey Bᵀ = (queryKey B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, pow_two]; rfl
    let liftCondition := fun β s => μ β ∈ ρ.H v.V p M σ ∧ ∃ B, queryKey B = (p : ℚ) • μ β ∧ sameValueAt (p ^ 2) (Bᵀ * killingMatrix2 D.L ℤ * B) 0 ∧
      ∃ u : Vec2 D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u
    have A : ∀ β, μ β ∈ ρ.H v.V p M σ → ∃ s ∈ S, liftCondition β s := fun β h => by
      obtain ⟨b, -, -, e, n⟩ := mem_H_iff.1 h
      obtain ⟨-, hBetaSpec, hBetaAux, -, ⟨B, eB⟩, -⟩ := absoluteHeight_iff.1 b
      have o : Bᵀ * killingMatrix2 D.L ℤ * B = (p : ℤ) ^ 2 • killingMatrix2 D.L ℤ := intMatrixToRat_injective (by rw [hKillingProductCast eB eB, L.harm.killingMatrix2 hBetaAux.1 hBetaSpec, castMatrix_zsmul]; push_cast; rfl)
      let x := fun j i => (B i j : ZMod p)
      have x0 : ∀ j j', x j ⬝ᵥ killingMatrix2 D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
        simpa [mul_apply, mulVec, dotProduct, killingMatrix2, x, -zsmul_eq_mul] using congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
      have hCastBEq : B.map Int.cast = (p : ℂ) • ratMatrixToComplex (μ β) := (map_ratCast_intCast B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp)
      have hXMemW : ∀ j, x j ∈ W := fun j => hMemWOfEq _ (funext fun y => by
        have := (residue_eq_zero_iff10 ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
          have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : SquareMatrix D.n ℂ) =
              (p : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * ratMatrixToComplex (μ β) : SquareMatrix D.n ℂ) := by
            rw [← mul_smul_comm, ← hCastBEq, sub_mul, smul_mul_assoc, one_mul]
          simpa [mul_apply, a₀] using congrFun₂ this y j)) (scaleChain (e y j) l))
        simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
      obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
        rw [← mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * ratMatrixToComplex (μ β) y j by simpa [e] using congrFun₂ hCastBEq y j)]
        exact intCast_mem _ _
      obtain ⟨s, m, c, e⟩ := s2 _ (hXMemW j) (x0 j j) x1
      choose c' e' using fun j' => ln _ (hXMemW j) _ (hXMemW j') x1 (x0 j j) (x0 j j') (x0 j' j')
      have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      exact ⟨s, m, h, B, eB, fun y y' => ⟨killingMatrix2 D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
        fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
    have B : ∀ β β' s, liftCondition β s → liftCondition β' s → MultiIndex2 v.V.toSubring (ratMatrixToComplex ((μ β)⁻¹ * μ β')) := by
      rintro β β' s ⟨h, B, e, b⟩ ⟨-, B', e', b'⟩
      choose Z z using hkLe3 _ p _ B B' s hp (by omega) killing_matrix_transpose (by rintro _ (rfl | rfl); exacts [b, b'])
      have o : queryKey (of Z) = (μ β)ᵀ * killingMatrix2 D.L ℚ * μ β' := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
        simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (hKillingProductCast e e') x y))
      refine hcAux7 k ?_
      have := integral_castMatrix (S := v.V.toSubring) (of Z)
      rwa [o, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, show ratMatrixToComplex (killingMatrix2 D.L ℚ) = killingMatrix2 D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
        show ratMatrixToComplex (μ β)ᵀ = (ratMatrixToComplex (μ β))ᵀ from rfl, ← killing_mul_inv_eq_transpose h.1, mul_assoc, ← rat_cast_int_matrix_mulVec] at this
    choose! y hy using fun s (h : ∃ β, liftCondition β s) => h
    refine ⟨S.image y, Finset.card_image_le.trans s1, fun β h => ?_⟩
    obtain ⟨s, m, c⟩ := A β h
    have c' := hy s ⟨β, c⟩
    obtain ⟨γ, b, e⟩ := exists_mem_principalCongruence_eq_mul hp (Nat.coprime_of_lt_prime M0.ne' hMVal hp).symm (j := 1) (j' := 1) ((pow_one p).symm ▸ c'.1.1)
      ((pow_one p).symm ▸ h.1) (eqv_trans c'.1.2.1 (eqv_symm h.2.1)) (B _ _ s c' c) (B _ _ s c c')
    exact ⟨_, Finset.mem_image_of_mem y m, (g _).2 ⟨γ, b, by rw [map_mul, hMuInv, e, ← mul_assoc, admissible_inv_mul c'.1.1, one_mul]⟩⟩
  obtain rfl := inv_eq_right_inv e
  choose x hx using IsIntegralAutomorph.automorph_fixing_middle_diagonal ρ.wt (homogeneous_rep_of_height hk) fun τ => (Submodule.span_le (p := LinearMap.eqLocus (ratMatrixToComplex δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (complexify_action_mulVec δ _).symm.trans (congrArg permutationTags ((realMatrix_mulVec_cast δ a).trans (congrArg countable_algebraicClosure_rat (f a m))))) (ρ.tor τ)
  have hDiagX := dg _ _ hx
  have hXValuation : ∀ j, v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) := fun j =>
    w _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (hx j)
  obtain ⟨c1, c2, -⟩ := conj i (w := fun j => if σ = (t j).1 then 1 - ((t j).2.1 : ℤ) else 0) (fun j => by
    have := (t j).2.2
    split_ifs <;> omega) rfl hp a a' hk hDiagX fun j => hXValuation _
  obtain ⟨-, h1, h2, h3, -⟩ := absoluteHeight_iff.1 hk
  have q' := eqv_conj_of_denominators (show Eqv p (M * d * d) δ 1 by rwa [mul_assoc, ← pow_two]) (absoluteHeight_iff.1 h).2.2.2.2.1.choose_spec (absoluteHeight_iff.1 h).2.2.2.2.2.choose_spec
  rw [mul_one, e] at q'
  have r := (entries_mem_lift_of_coprime (v := v) hp co h).le lift_ring_le_valuation_subring
  have r' := (entries_mem_lift_of_coprime (v := v) hp co (admissible_inv h)).le lift_ring_le_valuation_subring
  refine mem_H_iff.2 ⟨height_of_eqv_product hp v co h (admissible_inv h) (absoluteHeight_iff.2 ⟨hp.pos, h1, h2, h3, exists_int_matrix_eq_prime_smul hp hk c1, exists_int_matrix_eq_prime_smul hp (admissible_inv hk) c2⟩) (castMatrix_one3.symm ▸ q'), q',
    (c.mul_left ?_).mul_left (commute_inv_of_commute h c), ?_, fun m => ?_⟩
  · refine Matrix.map_injective (f := (Rat.cast : ℚ → ℂ)) Rat.cast_injective ((rat_cast_int_matrix_mulVec ..).trans (Eq.trans ?_ (rat_cast_int_matrix_mulVec ..).symm))
    exact IsIntegralAutomorph.matrix_ext_of_basis_mulVec ρ.e fun j => by simp only [map_ratCast_intCast, ← mulVec_mulVec, ρ.lieCenter.2.2, hx, mulVec_smul, smul_smul, mul_comm]
  · rw [rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, ← mul_assoc, ← mul_assoc, shifted_omega_commutes c, mul_assoc (ratMatrixToComplex η), dg (_ * ratMatrixToComplex δ) (fun j => x j * (ρ.a j.1 - ρ.a σ)) fun j => by
      simp only [← mulVec_mulVec, hx, mulVec_smul, sub_mulVec, ρ.lieCenter.2.2, smul_mulVec, one_mulVec, ← sub_smul, smul_smul]]
    refine (r.mul ((diagonal_conj_integral_iff i a a').2 fun j => ?_)).mul r'
    by_cases o : σ = (t j).1
    · simp [o]
    · exact mul_mem (mem_of_valuation_le_one2 (by simp [hXValuation, o])) (sub_mem (am a a' _) (am a a' _))
  · have := (r'.mul m).mul r
    rw [← rat_cast_int_matrix_mulVec, ← rat_cast_int_matrix_mulVec, mul_assoc, mul_assoc, admissible_inv_mul h, mul_one, ← mul_assoc, admissible_inv_mul h, one_mul, hDiagX, diagonal_conj_integral_iff i a a'] at this
    refine nu (Nat.cast_ne_zero.2 hp.ne_zero) (mem_of_valuation_le_one2 ?_) l
    simpa [hXValuation] using valuation_aeval_le_one (this (t.symm (σ, 2)))

end PureShimura2.hwLe.natSmulCancels
