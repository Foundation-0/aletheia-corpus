/- Reading edition
Proves casting, reduction and conjugation properties of infinitesimally symplectic integer
matrices of size 2g, and integrality of rational linear functionals, enabling lifts of
reduced symplectic congruences to rational subspace conditions.
-/

import P.Siegel.M.MatrixCongruenceAndThetaOrbitLemmas

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace CongruenceAndGaloisLifting

theorem exists_denom_bound {ι : Type} [Fintype ι] (q : ι → ℚ) : ∃ F : ℕ, 0 < F ∧ ∃ r : ι → ℤ, ∀ i, (F : ℚ) * q i = r i := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ r : ℤ, ((∏ i, (q i).den : ℕ) : ℚ) * q i = r := fun i => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨k * (q i).num, ?_⟩
    rw [hk]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  choose r hr using this
  exact ⟨r, hr⟩
theorem exists_clear_denominators11 (A : MatrixFamily g ℚ) : ∃ D : ℕ, 0 < D ∧ ∃ B : MatrixFamily g ℤ, intToRat B = (D : ℚ) • A := by
  obtain ⟨F, hF, r, hr⟩ := exists_denom_bound fun p : SymplecticIndex g × SymplecticIndex g => A p.1 p.2
  exact ⟨F, hF, Matrix.of fun i j => r (i, j), by ext i j; exact (hr (i, j)).symm⟩
theorem intToRat_injective {A B : MatrixFamily g ℤ} (h : intToRat A = intToRat B) : A = B := by
  ext i j; exact Int.cast_injective (α := ℚ) (congrFun (congrFun h i) j)
theorem castRat_add (A B : MatrixFamily g ℤ) : intToRat (A + B) = intToRat A + intToRat B := by ext i j; simp [intToRat]
theorem intToRat_sub (A B : MatrixFamily g ℤ) : intToRat (A - B) = intToRat A - intToRat B := by ext i j; simp [intToRat]
theorem intToRat_smul (n : ℤ) (A : MatrixFamily g ℤ) : intToRat (n • A) = (n : ℚ) • intToRat A := by
  ext i j; simp only [intToRat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem intCast_matrix_sum {ι : Type} (s : Finset ι) (A : ι → MatrixFamily g ℤ) : intToRat (∑ i ∈ s, A i) = ∑ i ∈ s, intToRat (A i) := by
  ext i j; simp [intToRat, Matrix.sum_apply]
theorem exists_diff_of_congr {N : ℕ} {A B : MatrixFamily g ℤ} (h : CongruentMod N A B) : ∃ Z : MatrixFamily g ℤ, intToRat A - (N : ℚ) • intToRat Z = intToRat B := by
  choose z hz using h
  refine ⟨Matrix.of z, ?_⟩
  ext i j
  have := congrArg (Int.cast : ℤ → ℚ) (hz i j)
  simp only [Matrix.sub_apply] at this
  push_cast at this
  simp only [intToRat, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  linarith
theorem dual_scaled_integer_form (φ : Module.Dual ℚ (MatrixFamily g ℚ)) : ∃ F : ℕ, 0 < F ∧ ∃ r : SymplecticIndex g × SymplecticIndex g → ℤ,
    ∀ Z : MatrixFamily g ℤ, (F : ℚ) * φ (intToRat Z) = (∑ p, r p * Z p.1 p.2 : ℤ) := by
  obtain ⟨F, hF, r, hr⟩ := exists_denom_bound fun p : SymplecticIndex g × SymplecticIndex g => φ (Matrix.single p.1 p.2 1)
  refine ⟨F, hF, r, fun Z => ?_⟩
  have : intToRat Z = ∑ p : SymplecticIndex g × SymplecticIndex g, (Z p.1 p.2 : ℚ) • Matrix.single p.1 p.2 (1 : ℚ) := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (intToRat Z)]
    simp [intToRat]
  rw [this, map_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, ← hr p, smul_eq_mul]; ring

theorem controlled_approx_of_same_point (integral_kernel_lifting2 : IntegralKernelLifting) (PP : Set ((MatrixFamily g ℚ →ₗ[ℚ] MatrixFamily g ℚ) × Submodule ℚ (MatrixFamily g ℚ))) (a : ℕ → MatrixFamily g ℤ)
    (h : ∀ p ∈ PP, ∃ E : ℕ, 0 < E ∧ ∀ N : ℕ, 0 < N → ∃ Z : MatrixFamily g ℤ,
      (E : ℚ) • p.1 (intToRat (a N)) - (N : ℚ) • intToRat Z ∈ p.2) :
    ∃ D : ℕ, 0 < D ∧ ∀ N, 0 < N → ∃ B, (∀ p ∈ PP, p.1 (intToRat B) ∈ p.2) ∧ CongruentMod N (a (D * N)) B := by
  let Φ : Set (Module.Dual ℚ (MatrixFamily g ℚ)) := {φ | ∃ p ∈ PP, ∃ l ∈ p.2.dualAnnihilator, φ = l ∘ₗ p.1}
  obtain ⟨T, hT, eT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Φ).1
    (IsNoetherian.noetherian (Submodule.span ℚ Φ))
  have row : ∀ φ : T, ∃ F : ℕ, 0 < F ∧ ∃ r : SymplecticIndex g × SymplecticIndex g → ℤ,
      (∀ Z : MatrixFamily g ℤ, (F : ℚ) * φ.1 (intToRat Z) = (∑ p, r p * Z p.1 p.2 : ℤ)) ∧
      ∀ N : ℕ, 0 < N → (N : ℤ) ∣ ∑ p, r p * a N p.1 p.2 := by
    intro φ
    obtain ⟨p, hp, l, hl, e⟩ := hT φ.2
    obtain ⟨E, hE, hDataZ⟩ := h p hp
    obtain ⟨F, hF, r, hr⟩ := dual_scaled_integer_form φ.1
    obtain ⟨F', hF', r', hr'⟩ := dual_scaled_integer_form l
    have k : ∀ Z : MatrixFamily g ℤ, ((E * F' * F : ℕ) : ℚ) * φ.1 (intToRat Z) =
        (∑ p, ((E * F' : ℕ) * r p) * Z p.1 p.2 : ℤ) := fun Z => by
      simp only [mul_assoc ((E * F' : ℕ) : ℤ), ← Finset.mul_sum]
      rw [Int.cast_mul, ← hr Z]; push_cast; ring
    refine ⟨E * F' * F, by positivity, fun p => (E * F' : ℕ) * r p, k, fun N hN => ?_⟩
    obtain ⟨Z, hDataZ⟩ := hDataZ N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ hDataZ
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at z
    refine ⟨F * ∑ p, r' p * Z p.1 p.2, Int.cast_injective (α := ℚ) ?_⟩
    rw [← k, Int.cast_mul, Int.cast_mul, ← hr' Z, e, LinearMap.comp_apply]
    push_cast
    linear_combination ((F' : ℚ) * F) * z
  choose F hF r hr hd using row
  obtain ⟨D, hD, hy⟩ := integral_kernel_lifting2 (SymplecticIndex g × SymplecticIndex g) T (Matrix.of r)
  refine ⟨D, hD, fun N hN => ?_⟩
  obtain ⟨y, hGenNeZero, hyProp⟩ := hy N (fun p => a (D * N) p.1 p.2) fun i => hd i (D * N) (Nat.mul_pos hD hN)
  refine ⟨Matrix.of fun i j => y (i, j), fun p hp => ?_, fun i j => hyProp (i, j)⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff p.2 _).1 fun l hl => ?_
  have m : l ∘ₗ p.1 ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (MatrixFamily g ℚ))) :=
    eT ▸ Submodule.subset_span ⟨p, hp, l, hl, rfl⟩
  have : ∀ φ ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (MatrixFamily g ℚ))),
      φ (intToRat (Matrix.of fun i j => y (i, j))) = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      have e := hr ⟨φ, hφ⟩ (Matrix.of fun i j => y (i, j))
      have e0 : (∑ p, r ⟨φ, hφ⟩ p * y p : ℤ) = 0 := congrFun hGenNeZero ⟨φ, hφ⟩
      simp only [Matrix.of_apply, Prod.mk.eta, e0, Int.cast_zero] at e
      exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (hF _).ne')
    | zero => rfl
    | add _ _ _ _ a b => rw [LinearMap.add_apply, a, b, add_zero]
    | smul _ _ _ a => rw [LinearMap.smul_apply, a, smul_zero]
  exact this _ m

theorem mapMatrix_symplecticForm {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : f.mapMatrix (J (Fin g) R) = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite f]
theorem map_compatibility {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : MatrixFamily g R) :
    f.mapMatrix (Aᵀ * J (Fin g) R + J (Fin g) R * A) =
      (f.mapMatrix A)ᵀ * J (Fin g) S + J (Fin g) S * f.mapMatrix A := by
  rw [map_add, map_mul, map_mul, mapMatrix_symplecticForm]; rfl
theorem isInfSymplectic_cast_iff {A : MatrixFamily g ℤ} : IsInfinitesimallySymplectic (intToRat A) ↔ IsInfinitesimallySymplectic A := by
  have := map_compatibility (Int.castRingHom ℚ) A
  constructor
  · intro h; exact intToRat_injective (this.trans (h.trans (by ext i j; simp [intToRat])))
  · intro h; unfold IsInfinitesimallySymplectic at h; rw [h, map_zero] at this; exact this.symm
theorem isInfSymplectic_reduce (N : ℕ) {A : MatrixFamily g ℤ} (h : IsInfinitesimallySymplectic A) : IsInfinitesimallySymplectic (gatherAt N A) := by
  have := map_compatibility (Int.castRingHom (ZMod N)) A
  unfold IsInfinitesimallySymplectic at h; rw [h, map_zero] at this; exact this.symm
theorem isInfSymplectic_conj2 {R : Type} [CommRing R] {u v A : MatrixFamily g R} {k : ℤ} (h : u * v = 1)
    (hu : uᵀ * J (Fin g) R * u = k • J (Fin g) R) (hA : IsInfinitesimallySymplectic A) : IsInfinitesimallySymplectic (u * A * v) := by
  have h' : vᵀ * uᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have : (u * A * v)ᵀ * J (Fin g) R + J (Fin g) R * (u * A * v) =
      vᵀ * (Aᵀ * (uᵀ * J (Fin g) R * u) + uᵀ * J (Fin g) R * u * A) * v := by
    simp only [transpose_mul, mul_add, add_mul, mul_assoc, h, mul_one]
    rw [← mul_assoc vᵀ uᵀ, h', one_mul]
  unfold IsInfinitesimallySymplectic at *
  rw [this, hu, mul_smul_comm, smul_mul_assoc, ← smul_add, hA, smul_zero, mul_zero, zero_mul]
theorem isInfSymplectic_reduce_conj {ρ : ℂ ≃+* ℂ} {a b : CoordinateFamily g} {u : ℕ → MatrixFamily g ℤ} (m : GaloisCompatibleData ρ a b u) {N : ℕ} (hN : 0 < N)
    {v A : MatrixFamily g ℤ} (h : CongruentMod N (u N * v) 1) (hA : IsInfinitesimallySymplectic A) : IsInfinitesimallySymplectic (gatherAt N (u N * A * v)) := by
  obtain ⟨k, -, c⟩ := m.mul N hN
  have e := matrix_congr_iff_exists_smul.1 c
  have e' := matrix_congr_iff_exists_smul.1 h
  have j : gatherAt N (J (Fin g) ℤ) = J (Fin g) (ZMod N) := mapMatrix_symplecticForm _
  rw [map_mul, map_mul, map_zsmul, j] at e
  rw [map_mul, map_one] at e'
  rw [map_mul, map_mul]
  exact isInfSymplectic_conj2 e' e (isInfSymplectic_reduce N hA)
theorem isInfSymplectic_add_J_transpose {R : Type} [CommRing R] (W : MatrixFamily g R) : IsInfinitesimallySymplectic (W + J (Fin g) R * Wᵀ * J (Fin g) R) := by
  unfold IsInfinitesimallySymplectic
  simp only [transpose_add, transpose_mul, transpose_transpose, J_transpose, add_mul, mul_add, neg_mul, mul_neg,
    neg_neg, mul_assoc, J_squared, mul_one]
  rw [← mul_assoc (J (Fin g) R) (J (Fin g) R), J_squared]; simp
theorem J_transpose_J_of_isInfSymplectic {R : Type} [CommRing R] {W : MatrixFamily g R} (h : IsInfinitesimallySymplectic W) : J (Fin g) R * Wᵀ * J (Fin g) R = W := by
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h, mul_neg, ← mul_assoc, J_squared]; simp
def monoElt (Y : MatrixFamily g ℚ) : MatrixFamily g ℚ →ₗ[ℚ] MatrixFamily g ℚ := LinearMap.mulRight ℚ Y - LinearMap.mulLeft ℚ Y
def symplecticMap (g : ℕ) : MatrixFamily g ℚ →ₗ[ℚ] MatrixFamily g ℚ :=
  LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin g) ℚ)
theorem commutatorMap_apply (Y A : MatrixFamily g ℚ) : monoElt Y A = A * Y - Y * A := rfl
theorem symplecticDefectMap_apply (A : MatrixFamily g ℚ) : symplecticMap g A = Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A := rfl
theorem exists_lift_of_reduced_symplectic {N : ℕ} {A : MatrixFamily g ℤ} (h : IsInfinitesimallySymplectic (gatherAt N A)) :
    ∃ Z : MatrixFamily g ℤ, ((1 : ℕ) : ℚ) • symplecticMap g (intToRat A) - (N : ℚ) • intToRat Z ∈ (⊥ : Submodule ℚ (MatrixFamily g ℚ)) := by
  have : CongruentMod N (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) 0 :=
    matrix_congr_iff_exists_smul.2 ((map_compatibility (Int.castRingHom (ZMod N)) A).trans (h.trans (map_zero _).symm))
  obtain ⟨Z, hDataZ⟩ := exists_diff_of_congr this
  have e : intToRat (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) = symplecticMap g (intToRat A) := map_compatibility (Int.castRingHom ℚ) A
  refine ⟨Z, ?_⟩
  rw [Nat.cast_one, one_smul, ← e, hDataZ, Submodule.mem_bot]
  ext i j; simp [intToRat]

end CongruenceAndGaloisLifting
end Siegel2
