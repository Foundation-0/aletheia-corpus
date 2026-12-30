import ZilberPink.Siegel.GaloisConjugation.Basic

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace P1

theorem den_ex {ι : Type} [Fintype ι] (q : ι → ℚ) : ∃ F : ℕ, 0 < F ∧ ∃ r : ι → ℤ, ∀ i, (F : ℚ) * q i = r i := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ r : ℤ, ((∏ i, (q i).den : ℕ) : ℚ) * q i = r := fun i => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨k * (q i).num, ?_⟩
    rw [hk]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  choose r hr using this
  exact ⟨r, hr⟩
theorem int_mul (A : Mat g ℚ) : ∃ D : ℕ, 0 < D ∧ ∃ B : Mat g ℤ, toQ B = (D : ℚ) • A := by
  obtain ⟨F, hF, r, hr⟩ := den_ex fun p : SymplecticIndex g × SymplecticIndex g => A p.1 p.2
  exact ⟨F, hF, Matrix.of fun i j => r (i, j), by ext i j; exact (hr (i, j)).symm⟩
theorem toQ_inj {A B : Mat g ℤ} (h : toQ A = toQ B) : A = B := by
  ext i j; exact Int.cast_injective (α := ℚ) (congrFun (congrFun h i) j)
theorem toQ_add (A B : Mat g ℤ) : toQ (A + B) = toQ A + toQ B := by ext i j; simp [toQ]
theorem toQ_sub (A B : Mat g ℤ) : toQ (A - B) = toQ A - toQ B := by ext i j; simp [toQ]
theorem toQ_smul (n : ℤ) (A : Mat g ℤ) : toQ (n • A) = (n : ℚ) • toQ A := by
  ext i j; simp only [toQ, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem toQ_sum {ι : Type} (s : Finset ι) (A : ι → Mat g ℤ) : toQ (∑ i ∈ s, A i) = ∑ i ∈ s, toQ (A i) := by
  ext i j; simp [toQ, Matrix.sum_apply]
theorem cong_ex {N : ℕ} {A B : Mat g ℤ} (h : Cong N A B) : ∃ Z : Mat g ℤ, toQ A - (N : ℚ) • toQ Z = toQ B := by
  choose z hz using h
  refine ⟨Matrix.of z, ?_⟩
  ext i j
  have := congrArg (Int.cast : ℤ → ℚ) (hz i j)
  simp only [Matrix.sub_apply] at this
  push_cast at this
  simp only [toQ, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  linarith
theorem int_fun (φ : Module.Dual ℚ (Mat g ℚ)) : ∃ F : ℕ, 0 < F ∧ ∃ r : SymplecticIndex g × SymplecticIndex g → ℤ,
    ∀ Z : Mat g ℤ, (F : ℚ) * φ (toQ Z) = (∑ p, r p * Z p.1 p.2 : ℤ) := by
  obtain ⟨F, hF, r, hr⟩ := den_ex fun p : SymplecticIndex g × SymplecticIndex g => φ (Matrix.single p.1 p.2 1)
  refine ⟨F, hF, r, fun Z => ?_⟩
  have : toQ Z = ∑ p : SymplecticIndex g × SymplecticIndex g, (Z p.1 p.2 : ℚ) • Matrix.single p.1 p.2 (1 : ℚ) := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (toQ Z)]
    simp [toQ]
  rw [this, map_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, ← hr p, smul_eq_mul]; ring

theorem near (c3a : C3a) (PP : Set ((Mat g ℚ →ₗ[ℚ] Mat g ℚ) × Submodule ℚ (Mat g ℚ))) (a : ℕ → Mat g ℤ)
    (h : ∀ p ∈ PP, ∃ E : ℕ, 0 < E ∧ ∀ N : ℕ, 0 < N → ∃ Z : Mat g ℤ,
      (E : ℚ) • p.1 (toQ (a N)) - (N : ℚ) • toQ Z ∈ p.2) :
    ∃ D : ℕ, 0 < D ∧ ∀ N, 0 < N → ∃ B, (∀ p ∈ PP, p.1 (toQ B) ∈ p.2) ∧ Cong N (a (D * N)) B := by
  let Φ : Set (Module.Dual ℚ (Mat g ℚ)) := {φ | ∃ p ∈ PP, ∃ l ∈ p.2.dualAnnihilator, φ = l ∘ₗ p.1}
  obtain ⟨T, hT, eT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Φ).1
    (IsNoetherian.noetherian (Submodule.span ℚ Φ))
  have row : ∀ φ : T, ∃ F : ℕ, 0 < F ∧ ∃ r : SymplecticIndex g × SymplecticIndex g → ℤ,
      (∀ Z : Mat g ℤ, (F : ℚ) * φ.1 (toQ Z) = (∑ p, r p * Z p.1 p.2 : ℤ)) ∧
      ∀ N : ℕ, 0 < N → (N : ℤ) ∣ ∑ p, r p * a N p.1 p.2 := by
    intro φ
    obtain ⟨p, hp, l, hl, e⟩ := hT φ.2
    obtain ⟨E, hE, hZ⟩ := h p hp
    obtain ⟨F, hF, r, hr⟩ := int_fun φ.1
    obtain ⟨F', hF', r', hr'⟩ := int_fun l
    have k : ∀ Z : Mat g ℤ, ((E * F' * F : ℕ) : ℚ) * φ.1 (toQ Z) =
        (∑ p, ((E * F' : ℕ) * r p) * Z p.1 p.2 : ℤ) := fun Z => by
      simp only [mul_assoc ((E * F' : ℕ) : ℤ), ← Finset.mul_sum]
      rw [Int.cast_mul, ← hr Z]; push_cast; ring
    refine ⟨E * F' * F, by positivity, fun p => (E * F' : ℕ) * r p, k, fun N hN => ?_⟩
    obtain ⟨Z, hZ⟩ := hZ N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ hZ
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at z
    refine ⟨F * ∑ p, r' p * Z p.1 p.2, Int.cast_injective (α := ℚ) ?_⟩
    rw [← k, Int.cast_mul, Int.cast_mul, ← hr' Z, e, LinearMap.comp_apply]
    push_cast
    linear_combination ((F' : ℚ) * F) * z
  choose F hF r hr hd using row
  obtain ⟨D, hD, hy⟩ := c3a (SymplecticIndex g × SymplecticIndex g) T (Matrix.of r)
  refine ⟨D, hD, fun N hN => ?_⟩
  obtain ⟨y, y0, yc⟩ := hy N (fun p => a (D * N) p.1 p.2) fun i => hd i (D * N) (Nat.mul_pos hD hN)
  refine ⟨Matrix.of fun i j => y (i, j), fun p hp => ?_, fun i j => yc (i, j)⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff p.2 _).1 fun l hl => ?_
  have m : l ∘ₗ p.1 ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (Mat g ℚ))) :=
    eT ▸ Submodule.subset_span ⟨p, hp, l, hl, rfl⟩
  have : ∀ φ ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (Mat g ℚ))),
      φ (toQ (Matrix.of fun i j => y (i, j))) = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      have e := hr ⟨φ, hφ⟩ (Matrix.of fun i j => y (i, j))
      have e0 : (∑ p, r ⟨φ, hφ⟩ p * y p : ℤ) = 0 := congrFun y0 ⟨φ, hφ⟩
      simp only [Matrix.of_apply, Prod.mk.eta, e0, Int.cast_zero] at e
      exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (hF _).ne')
    | zero => rfl
    | add _ _ _ _ a b => rw [LinearMap.add_apply, a, b, add_zero]
    | smul _ _ _ a => rw [LinearMap.smul_apply, a, smul_zero]
  exact this _ m

theorem map_J {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : f.mapMatrix (J (Fin g) R) = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite f]
theorem mapMatrix_transpose_mul_J_add_J_mul {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Mat g R) :
    f.mapMatrix (Aᵀ * J (Fin g) R + J (Fin g) R * A) =
      (f.mapMatrix A)ᵀ * J (Fin g) S + J (Fin g) S * f.mapMatrix A := by
  rw [map_add, map_mul, map_mul, map_J]; rfl
theorem isSymplecticLie_toQ_iff {A : Mat g ℤ} : IsSymplecticLie (toQ A) ↔ IsSymplecticLie A := by
  have := mapMatrix_transpose_mul_J_add_J_mul (Int.castRingHom ℚ) A
  constructor
  · intro h; exact toQ_inj (this.trans (h.trans (by ext i j; simp [toQ])))
  · intro h; unfold IsSymplecticLie at h; rw [h, map_zero] at this; exact this.symm
theorem isSymplecticLie_rd (N : ℕ) {A : Mat g ℤ} (h : IsSymplecticLie A) : IsSymplecticLie (rd N A) := by
  have := mapMatrix_transpose_mul_J_add_J_mul (Int.castRingHom (ZMod N)) A
  unfold IsSymplecticLie at h; rw [h, map_zero] at this; exact this.symm
theorem isSymplecticLie_conj_of_similitude {R : Type} [CommRing R] {u v A : Mat g R} {k : ℤ} (h : u * v = 1)
    (hu : uᵀ * J (Fin g) R * u = k • J (Fin g) R) (hA : IsSymplecticLie A) : IsSymplecticLie (u * A * v) := by
  have h' : vᵀ * uᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have : (u * A * v)ᵀ * J (Fin g) R + J (Fin g) R * (u * A * v) =
      vᵀ * (Aᵀ * (uᵀ * J (Fin g) R * u) + uᵀ * J (Fin g) R * u * A) * v := by
    simp only [transpose_mul, mul_add, add_mul, mul_assoc, h, mul_one]
    rw [← mul_assoc vᵀ uᵀ, h', one_mul]
  unfold IsSymplecticLie at *
  rw [this, hu, mul_smul_comm, smul_mul_assoc, ← smul_add, hA, smul_zero, mul_zero, zero_mul]
theorem isSymplecticLie_rd_conj_of_mark {ρ : ℂ ≃+* ℂ} {a b : Pt g} {u : ℕ → Mat g ℤ} (m : Mark ρ a b u) {N : ℕ} (hN : 0 < N)
    {v A : Mat g ℤ} (h : Cong N (u N * v) 1) (hA : IsSymplecticLie A) : IsSymplecticLie (rd N (u N * A * v)) := by
  obtain ⟨k, -, c⟩ := m.mul N hN
  have e := cong_iff.1 c
  have e' := cong_iff.1 h
  have j : rd N (J (Fin g) ℤ) = J (Fin g) (ZMod N) := map_J _
  rw [map_mul, map_mul, map_zsmul, j] at e
  rw [map_mul, map_one] at e'
  rw [map_mul, map_mul]
  exact isSymplecticLie_conj_of_similitude e' e (isSymplecticLie_rd N hA)
theorem isSymplecticLie_add_J_mul_transpose_mul_J {R : Type} [CommRing R] (W : Mat g R) : IsSymplecticLie (W + J (Fin g) R * Wᵀ * J (Fin g) R) := by
  unfold IsSymplecticLie
  simp only [transpose_add, transpose_mul, transpose_transpose, J_transpose, add_mul, mul_add, neg_mul, mul_neg,
    neg_neg, mul_assoc, J_squared, mul_one]
  rw [← mul_assoc (J (Fin g) R) (J (Fin g) R), J_squared]; simp
theorem J_mul_transpose_mul_J_of_isSymplecticLie {R : Type} [CommRing R] {W : Mat g R} (h : IsSymplecticLie W) : J (Fin g) R * Wᵀ * J (Fin g) R = W := by
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h, mul_neg, ← mul_assoc, J_squared]; simp
def br (Y : Mat g ℚ) : Mat g ℚ →ₗ[ℚ] Mat g ℚ := LinearMap.mulRight ℚ Y - LinearMap.mulLeft ℚ Y
def symplecticDefectMap (g : ℕ) : Mat g ℚ →ₗ[ℚ] Mat g ℚ :=
  LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin g) ℚ)
theorem bracketMap_apply (Y A : Mat g ℚ) : br Y A = A * Y - Y * A := rfl
theorem symplecticDefectMap_apply (A : Mat g ℚ) : symplecticDefectMap g A = Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A := rfl
theorem exists_spm_toQ_sub_smul_mem_bot {N : ℕ} {A : Mat g ℤ} (h : IsSymplecticLie (rd N A)) :
    ∃ Z : Mat g ℤ, ((1 : ℕ) : ℚ) • symplecticDefectMap g (toQ A) - (N : ℚ) • toQ Z ∈ (⊥ : Submodule ℚ (Mat g ℚ)) := by
  have : Cong N (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) 0 :=
    cong_iff.2 ((mapMatrix_transpose_mul_J_add_J_mul (Int.castRingHom (ZMod N)) A).trans (h.trans (map_zero _).symm))
  obtain ⟨Z, hZ⟩ := cong_ex this
  have e : toQ (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) = symplecticDefectMap g (toQ A) := mapMatrix_transpose_mul_J_add_J_mul (Int.castRingHom ℚ) A
  refine ⟨Z, ?_⟩
  rw [Nat.cast_one, one_smul, ← e, hZ, Submodule.mem_bot]
  ext i j; simp [toQ]

end P1
end SiegelZilberPink
