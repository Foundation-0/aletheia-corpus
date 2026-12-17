/- Reading edition
Proves that specializing multihomogeneous forms lands in the coefficient span, commutes
with ring maps, and translates derivation-based identity reconstruction into a dual basis
condition, giving unit determinants over local rings.
-/

import P.Varieties.M.MultihomogeneousComponentRepackaging

set_option autoImplicit false
noncomputable section
open MvPolynomial SmoothHypersurfaces2 Set
namespace ProjectiveVarieties2.E.SpecializedFormCriteria
variable {s N d c : ℕ} {A B J : Type} [CommRing A] [CommRing B]
theorem det_mul_mem_of_minors_mem {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ] (I : Ideal A) (w : n → κ → A) (v : κ → n → A) (h : ∀ ι : n → κ, (Matrix.of fun a => v (ι a)).det ∈ I) :
    (Matrix.of fun a b => ∑ β, w a β * v β b).det ∈ I := by
  have e : (Matrix.of fun a b => ∑ β, w a β * v β b).det = (Matrix.detRowAlternating (n := n) (R := A)).toMultilinearMap fun a => ∑ β, w a β • v β :=
    congrArg Matrix.det (Matrix.ext fun a b => (Finset.sum_apply b _ fun β => w a β • v β).symm)
  rw [e, MultilinearMap.map_sum]
  refine sum_mem fun ι _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact I.mul_mem_left _ (h ι)
def specializeForm2 (F : MultiForm s N A) (z : CoordIndex s N → A) : Poly2 N A := aeval (fun q => if q.1 = 0 then X q.2 else C (z q)) F
def withJacobianMinors2 (c : ℕ) (G : J → Poly2 N A) : J ⊕ (Fin c → J) × (Fin c → Fin N) → Poly2 N A := Sum.elim G fun u => jacobianMinor G u.1 u.2
def infinitesimalAction3 (F : MultiForm s N A) (r : Fin N × Fin N) : MultiForm s N A := ∑ l, X (l, r.2) * pderiv (l, r.1) F
theorem specialize_mem_span {F : MultiForm s N A} (h : IsMultihomogeneous d F) (z : CoordIndex s N → A) : specializeForm2 F z ∈ Submodule.span A (range (components3 d F)) := by
  have e : ∀ F : MultiForm s N A, specializeForm2 F z = eval (fun q => C (z (q.1.succ, q.2))) (Coordinates6.sliceExpand F) := fun F => by
    unfold specializeForm2
    induction F using MvPolynomial.induction_on with
    | C a => simp [Coordinates6.twisted_C]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p q hp =>
      obtain ⟨l, i⟩ := q
      simp only [map_mul, hp]
      refine congrArg _ (Fin.cases ?_ (fun l => ?_) l) <;> simp [Coordinates6.twisted_X_zero, Coordinates6.slice_X_succ]
  rw [e, eval_eq']
  refine sum_mem fun β _ => ?_
  simp only [← map_pow, ← map_prod]
  rw [mul_comm, C_mul']
  exact Submodule.smul_mem _ _ (Coordinates6.coeff_mem_span_range (Coordinates6.hom h) (AlgHom.id _ _) β)
variable (ψ : A →+* B)
theorem map_specialize2 (F : MultiForm s N A) (z : CoordIndex s N → A) : map ψ (specializeForm2 F z) = specializeForm2 (map ψ F) (ψ ∘ z) := by
  unfold specializeForm2
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q hp => simp only [map_mul, hp, map_X, aeval_X, apply_ite (map ψ), map_C, Function.comp_apply]
theorem map_augmented_family (G : J → Poly2 N A) (u : J ⊕ (Fin c → J) × (Fin c → Fin N)) : map ψ (withJacobianMinors2 c G u) = withJacobianMinors2 c (fun j => map ψ (G j)) u := by
  obtain u | u := u
  · rfl
  · exact (RingHom.map_det _ _).trans (congrArg Matrix.det (Matrix.ext fun _ _ => pderiv_map.symm))
theorem eval_map_derivation_form (F : MultiForm s N A) (z : CoordIndex s N → A) (r : Fin N × Fin N) : eval (ψ ∘ z) (infinitesimalAction3 (map ψ F) r) = ψ (eval z (infinitesimalAction3 F r)) := by
  rw [show infinitesimalAction3 (map ψ F) r = map ψ (infinitesimalAction3 F r) by simp only [infinitesimalAction3, map_sum, map_mul, map_X, pderiv_map], eval_map, eval₂_comp]
variable [Fintype J] {F : MultiForm s N A} {z : J → CoordIndex s N → A} {m : Fin N × Fin N → J → A}
theorem reconstruction_iff_dual_basis : (∀ (Y : Matrix (Fin N) (Fin N) A) u, ∑ t, m u t * eval (z t) (matrixAction2 Y F) = Y u.1 u.2) ↔ ∀ u r, ∑ t, m u t * eval (z t) (infinitesimalAction3 F r) = if u = r then 1 else 0 := by
  have e : ∀ Y : Matrix (Fin N) (Fin N) A, matrixAction2 Y F = ∑ r : Fin N × Fin N, C (Y r.1 r.2) * infinitesimalAction3 F r := fun Y => by
    simp only [matrixAction2, infinitesimalAction3, Finset.mul_sum, ← Fintype.sum_prod_type']
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [e, map_sum, map_mul, eval_C]
  refine ⟨fun h u r => ?_, fun h Y u => ?_⟩
  · simpa using h (fun i j => if (i, j) = r then 1 else 0) u
  · simp only [Finset.mul_sum, mul_left_comm (m u _)]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, h]
theorem dual_basis_map_iff (u r : Fin N × Fin N) : (∑ t, ψ (m u t) * eval (ψ ∘ z t) (infinitesimalAction3 (map ψ F) r) = if u = r then 1 else 0) ↔ ψ (∑ t, m u t * eval (z t) (infinitesimalAction3 F r)) = ψ (if u = r then 1 else 0) := by
  simp only [eval_map_derivation_form, map_sum, map_mul, apply_ite ψ, map_one, map_zero]
theorem pow_representation_map_iff (l : Fin N) (e : ℕ) (q : J ⊕ (Fin c → J) × (Fin c → Fin N) → Poly2 N A) : X l ^ e = ∑ j, map ψ (q j) * withJacobianMinors2 c (fun t => specializeForm2 (map ψ F) (ψ ∘ z t)) j ↔
    map ψ (X l ^ e) = map ψ (∑ j, q j * withJacobianMinors2 c (fun t => specializeForm2 F (z t)) j) := by
  simp only [map_pow, map_X, map_sum, map_mul, map_augmented_family, map_specialize2]
theorem isLocalCompleteIntersection_of_pow_mem (h : IsMultihomogeneous d F) {e : ℕ} (H : ∀ l, ∃ q : _ → Poly2 N A, X l ^ e = ∑ j, q j * withJacobianMinors2 c (fun t => specializeForm2 F (z t)) j) : MinorsNonvanishing c (components3 d F) := fun k _ φ x o => by
  by_contra! n
  obtain ⟨l, xl⟩ := Function.ne_iff.1 o.1
  obtain ⟨q, H⟩ := H l
  choose w hw using fun t => (Submodule.mem_span_range_iff_exists_fun A).1 (specialize_mem_span h (z t))
  have : X l ^ e ∈ RingHom.ker (eval₂Hom φ x) := H ▸ sum_mem fun j _ => Ideal.mul_mem_left _ _ (by
    obtain t | u := j
    · exact o.2 _ (Submodule.span_le_restrictScalars A _ _ (specialize_mem_span h (z t)))
    · have := det_mul_mem_of_minors_mem (RingHom.ker (eval₂Hom φ x)) (fun a β => C (w (u.1 a) β)) (fun β b => pderiv (u.2 b) (components3 d F β)) fun ι => n ι u.2
      simp only [C_mul', ← Derivation.map_smul, ← map_sum, hw] at this
      exact this)
  rw [RingHom.mem_ker, map_pow, eval₂Hom_X'] at this
  exact pow_ne_zero e xl this
theorem exists_unit_det_of_dual_basis [IsLocalRing A] (H : ∀ u r, ∑ t, m u t * eval (z t) (infinitesimalAction3 F r) = if u = r then 1 else 0) : ∃ I, IsUnit (jacobianCoeffMatrix I F).det := by
  classical
  by_contra! n
  let S := Finset.univ.biUnion fun r => (infinitesimalAction3 F r).support
  have := det_mul_mem_of_minors_mem (IsLocalRing.maximalIdeal A) (fun u (α : S) => ∑ t, m u t * ∏ i, z t i ^ α.1 i) (fun α r => (infinitesimalAction3 F r).coeff α.1) fun ι => n fun u => ι u
  refine this (Eq.subst (motive := IsUnit) (Matrix.det_one.symm.trans (congrArg Matrix.det (Matrix.ext fun u r => (H u r).symm.trans ?_))) isUnit_one)
  simp only [Matrix.of_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, eval_eq', Finset.sum_coe_sort S fun α => (∏ i, z t i ^ α i) * (infinitesimalAction3 F r).coeff α,
    Finset.sum_subset (Finset.subset_biUnion_of_mem (fun r => (infinitesimalAction3 F r).support) (Finset.mem_univ r)) fun α _ q => by rw [notMem_support_iff.1 q, zero_mul]]
  simp only [mul_comm]
  rfl
omit [Fintype J] in
theorem exists_map_eq_of_coeff_mem_range6 {P : MvPolynomial J B} (h : ∀ α, P.coeff α ∈ range ψ) : ∃ Q, map ψ Q = P := by
  choose a ha using h
  exact ⟨∑ α ∈ P.support, monomial α (a α), by simp only [map_sum, map_monomial, ha, ← P.as_sum]⟩
end ProjectiveVarieties2.E.SpecializedFormCriteria
