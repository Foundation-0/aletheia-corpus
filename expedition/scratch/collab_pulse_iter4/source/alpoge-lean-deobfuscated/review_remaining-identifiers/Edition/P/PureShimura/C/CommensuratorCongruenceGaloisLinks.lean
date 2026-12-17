/- Reading edition
Shows that invertible rational matrices with bounded denominators preserve the domain,
normalize principal congruence subgroups, and act compatibly with Galois-linked point
pairs under level-three congruence composition.
-/

import P.PureShimura.R.ReductionModPFrameworkForThetaCoordinates
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie
open Matrix Datum2
open L (cast_integral_matrix_mul cast_integral_matrix_inv_products cast_integral_matrix_one)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex queryKey)
variable {D : Datum2} {d d' M n : ℕ} {α β : SquareMatrix D.n ℚ}
theorem cast_mul3 (A B : SquareMatrix n ℤ) : queryKey (A * B) = queryKey A * queryKey B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem translate_mul (α β : SquareMatrix D.n ℚ) (y : Vec2 D.n ℝ) : translateWitt (D' := D) (α * β) y = translateWitt (D := D) α (translateWitt β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem translate_one (y : Vec2 D.n ℝ) : translateWitt (D' := D) 1 y = y := (congrArg (· *ᵥ y) (map_one (Rat.castHom ℝ).mapMatrix)).trans (one_mulVec y)
theorem hom_one : D.Hom D 1 := ⟨by simp, fun y hy => (congrArg (· ∈ D.X) (translate_one y)).mpr hy⟩
theorem hom_mul (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) :=
  ⟨fun x => by rw [mul_assoc, h'.1, ← mul_assoc, h.1, mul_assoc, mulVec_mulVec], fun y m => (congrArg (· ∈ D.X) (translate_mul α β y)).mpr (h.2 _ (h'.2 y m))⟩
theorem den_eq_one_iff_exists_cast {α : SquareMatrix n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, queryKey A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem absoluteHeight_iff : IsBoundedIsogeny D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, queryKey A = (d : ℚ) • α) ∧
    ∃ A, queryKey A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨den_eq_one_iff_exists_cast.2 h4 i j, den_eq_one_iff_exists_cast.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, den_eq_one_iff_exists_cast.1 fun i j => (h4 i j).1, den_eq_one_iff_exists_cast.1 fun i j => (h4 j i).2⟩
theorem rationalAut_mul_inv (h : IsBoundedIsogeny D D d α) : α * α⁻¹ = 1 := (absoluteHeight_iff.1 h).2.1
theorem rationalAut_inv_mul (h : IsBoundedIsogeny D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (rationalAut_mul_inv h)
theorem rationalAut_inv (h : IsBoundedIsogeny D D d α) : IsBoundedIsogeny D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := absoluteHeight_iff.1 h
  exact ⟨h0, h3, _, h2, h1, rationalAut_inv_mul h, fun i j => ⟨den_eq_one_iff_exists_cast.2 h5 i j, den_eq_one_iff_exists_cast.2 h4 j i⟩⟩
theorem rationalAut_mul (h : IsBoundedIsogeny D D d α) (h' : IsBoundedIsogeny D D d' β) : IsBoundedIsogeny D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := absoluteHeight_iff.1 h
  obtain ⟨hRegular, g1, g2, hComp, ⟨A', hCompA⟩, B', hSizeBound⟩ := absoluteHeight_iff.1 h'
  rw [absoluteHeight_iff, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 hRegular, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], hom_mul h2 g2, hom_mul hComp h3,
    ⟨A * A', by rw [cast_mul3, h4, hCompA, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [cast_mul3, h5, hSizeBound, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem rationalAut_one (h : 0 < d) : IsBoundedIsogeny D D d 1 := ⟨h, hom_one, 1, hom_one, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem mem_congruenceSubgroup_iff2 {γ : IntGL D.n} : γ ∈ D.level2 M ↔ IsAut2 D.L D.y₀ γ ∧ sameValueAt M γ.1 1 := (L.canonical_heights_holds3 D M).1 γ
theorem cast_mul_val (γ δ : IntGL n) : queryKey (γ * δ).1 = queryKey γ.1 * queryKey δ.1 := cast_integral_matrix_mul γ δ
theorem cast_inv2 (γ : IntGL n) : (queryKey γ.1)⁻¹ = queryKey γ⁻¹.1 := inv_eq_right_inv (cast_integral_matrix_inv_products γ).1
theorem mulVec_castInt_eq (γ : IntGL D.n) (y : Vec2 D.n ℝ) : translateWitt (queryKey γ.1) y = act2 γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem complexCast_intCast (γ : IntGL n) : ratMatrixToComplex (queryKey γ.1) = γ.1.map (Int.cast : ℤ → ℂ) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem complexCast_mul (α β : SquareMatrix n ℚ) : ratMatrixToComplex (α * β) = ratMatrixToComplex α * ratMatrixToComplex β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem complexCast_one : ratMatrixToComplex (1 : SquareMatrix n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem rationalAut_of_mem_congruenceSubgroup {γ : IntGL D.n} (h : γ ∈ D.level2 M) : IsBoundedIsogeny D D 1 (queryKey γ.1) := by
  have k : ∀ γ ∈ D.level2 M, D.Hom D (queryKey γ.1) := fun γ h => ((L.canonical_heights_holds3 D M).2 γ (mem_congruenceSubgroup_iff2.1 h).1).2.2
  rw [absoluteHeight_iff, cast_inv2, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (cast_integral_matrix_inv_products γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem roundedWeight_le_scaled {M' : ℕ} (h : M ∣ M') : D.level2 M' ≤ D.level2 M := fun _ u =>
  mem_congruenceSubgroup_iff2.2 ⟨(mem_congruenceSubgroup_iff2.1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((mem_congruenceSubgroup_iff2.1 u).2 i j)⟩
theorem cast_injective2 : Function.Injective (queryKey : SquareMatrix n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem cast_one2 : queryKey (1 : SquareMatrix n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem exists_aut_of_integral_inverse (h : IsBoundedIsogeny D D d α) {A B : SquareMatrix D.n ℤ} (e : queryKey A = α) (e' : queryKey B = α⁻¹) : ∃ γ, IsAut2 D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := absoluteHeight_iff.1 h
  have i : A * B = 1 := cast_injective2 (by rw [cast_mul3, e, e', h1, cast_one2])
  let γ : IntGL D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, act2 γ y = translateWitt α y := fun y => e ▸ (mulVec_castInt_eq γ y).symm
  have z : ∀ x, queryKey (ad D.L ℤ x) = ad D.L ℚ (matrixCentralizer x) := fun x => by
    ext i j; simp [queryKey, ad, matrixCentralizer, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, ⟨fun x => cast_injective2 ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((translate_mul _ _ y).symm.trans (by rw [h1, translate_one]))⟩⟩, rfl⟩
  rw [cast_mul3, cast_mul3, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem exists_conj_mem_congruenceSubgroup (h : IsBoundedIsogeny D D d α) {δ : IntGL D.n} (u : δ ∈ D.level2 (M * d ^ 2)) : ∃ γ ∈ D.level2 M, queryKey γ.1 = α⁻¹ * queryKey δ.1 * α := by
  obtain ⟨-, h1, -, -, ⟨A, h4⟩, B, h5⟩ := absoluteHeight_iff.1 h
  have k : ∀ δ ∈ D.level2 (M * d ^ 2), ∃ Z : SquareMatrix D.n ℤ, queryKey (1 + (M : ℤ) • Z) = α⁻¹ * queryKey δ.1 * α := fun δ u => by
    choose Z hDataZ using (mem_congruenceSubgroup_iff2.1 u).2
    have e : queryKey δ.1 = 1 + ((M : ℚ) * d ^ 2) • queryKey (of Z) := Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (hDataZ i j)
      rw [← cast_one2]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, queryKey, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this
    refine ⟨B * of Z * A, (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, map_mul, e, mul_add, add_mul, mul_one, rationalAut_inv_mul h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (queryKey B * queryKey (of Z) * queryKey A) = _
    simp only [h4, h5, smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast, pow_two]
  obtain ⟨Z, e⟩ := k δ u
  obtain ⟨Z', e'⟩ := k _ (inv_mem u)
  obtain ⟨γ, g1, g2⟩ := exists_aut_of_integral_inverse (rationalAut_mul (rationalAut_mul (rationalAut_inv h) (rationalAut_of_mem_congruenceSubgroup u)) h) e (e'.trans (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, cast_inv2, inv_eq_left_inv h1, mul_assoc]))
  exact ⟨γ, mem_congruenceSubgroup_iff2.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, (congrArg queryKey g2).trans e⟩

theorem absoluteHeight_self : IsBoundedIsogeny D D 1 1 := rationalAut_one one_pos
theorem translate_mem_domain (h : IsBoundedIsogeny D D d α) {y : Vec2 D.n ℝ} (m : y ∈ D.X) : translateWitt α y ∈ D.X := h.2.1.2 y m
theorem arithmeticAction_mem_of_terms {γ : IntGL D.n} (h : γ ∈ D.level2 M) {y : Vec2 D.n ℝ} (m : y ∈ D.X) : act2 γ y ∈ D.X := mulVec_castInt_eq γ y ▸ translate_mem_domain (rationalAut_of_mem_congruenceSubgroup h) m
theorem arithmeticAction_mul_apply (γ δ : IntGL D.n) (y : Vec2 D.n ℝ) : act2 (γ * δ) y = act2 γ (act2 δ y) := by rw [← mulVec_castInt_eq, ← mulVec_castInt_eq, ← mulVec_castInt_eq, cast_mul_val, translate_mul]
theorem arithmeticAction_one_apply (y : Vec2 D.n ℝ) : act2 1 y = y := by rw [← mulVec_castInt_eq, Units.val_one, cast_one2, translate_one]
theorem exists_congruence_conj_mul (h : IsBoundedIsogeny D D d α) {δ : IntGL D.n} (u : δ ∈ D.level2 (M * d ^ 2)) : ∃ γ ∈ D.level2 M, α * queryKey δ.1 = queryKey γ.1 * α := by
  obtain ⟨γ, m, e⟩ := exists_conj_mem_congruenceSubgroup (rationalAut_inv h) u
  exact ⟨γ, m, by rw [e, inv_eq_left_inv (rationalAut_mul_inv h), mul_assoc, rationalAut_inv_mul h, mul_one]⟩
section
variable {A B E : SquareMatrix n ℤ}
theorem sameValueAt_refl : sameValueAt M A A := fun _ _ => by simp
theorem sameValueAt_symm (h : sameValueAt M A B) : sameValueAt M B A := fun i j => by simpa using (h i j).neg_right
theorem sameValueAt_trans (h : sameValueAt M A B) (h' : sameValueAt M B E) : sameValueAt M A E := fun i j => by simpa using (h i j).add (h' i j)
theorem sameValueAt_of_dvd {M' : ℕ} (l : M' ∣ M) (h : sameValueAt M A B) : sameValueAt M' A B := fun i j => (Int.natCast_dvd_natCast.2 l).trans (h i j)
theorem sameValueAt_mul {A' B' : SquareMatrix n ℤ} (h : sameValueAt M A B) (h' : sameValueAt M A' B') : sameValueAt M (A * A') (B * B') := fun i j => by
  rw [show A * A' - B * B' = (A - B) * A' + B * (A' - B') by rw [sub_mul, mul_sub, sub_add_sub_cancel], Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply]
  exact (Finset.dvd_sum fun k _ => (h i k).mul_right _).add (Finset.dvd_sum fun k _ => (h' k j).mul_left _)
end
variable {C : D.ThetaFamilyData} {σ : ℂ ≃+* ℂ} {y y' : Vec2 D.n ℝ} {u : ℕ → SquareMatrix D.n ℤ}
theorem galoisLink_refl_of_congruence {γ : IntGL D.n} (h : γ ∈ D.level2 3) (m : y ∈ D.X) : C.GaloisCompatibleData (.refl ℂ) y (act2 γ y) fun _ => γ.1 :=
  (C.one y m _ _).2 ⟨γ, h, rfl, fun _ _ => sameValueAt_refl⟩
theorem galoisLink_congruence_left (h : C.GaloisCompatibleData σ y y' u) {γ : IntGL D.n} (m : γ ∈ D.level2 3) : C.GaloisCompatibleData σ y (act2 γ y') fun N => γ.1 * u N :=
  C.mul σ (.refl ℂ) _ _ _ _ _ h (galoisLink_refl_of_congruence m (C.wf _ _ _ _ h).2.1)
theorem galoisLink_congruence_right {γ : IntGL D.n} (h : C.GaloisCompatibleData σ (act2 γ y) y' u) (m : γ ∈ D.level2 3) (k : y ∈ D.X) : C.GaloisCompatibleData σ y y' fun N => u N * γ.1 :=
  C.mul (.refl ℂ) σ _ _ _ _ _ (galoisLink_refl_of_congruence m k) h
theorem exists_congr_relating_targets {y'' u'} (h : C.GaloisCompatibleData σ y y' u) (h' : C.GaloisCompatibleData σ y y'' u') :
    ∃ γ ∈ D.level2 3, y'' = act2 γ y' ∧ ∀ N, 0 < N → sameValueAt N (u' N) (γ.1 * u N) := by
  obtain ⟨w, a, b⟩ := C.inv _ _ _ _ h
  have k := C.mul _ _ _ _ _ _ _ a h'
  rw [RingEquiv.symm_trans_self] at k
  obtain ⟨γ, m, e, c⟩ := (C.one y' (C.wf _ _ _ _ h).2.1 _ _).1 k
  exact ⟨γ, m, e, fun N n => sameValueAt_trans (by simpa only [mul_one, mul_assoc] using sameValueAt_mul (sameValueAt_refl (A := u' N)) (sameValueAt_symm (b N n)))
    (sameValueAt_mul (c N n) sameValueAt_refl)⟩
theorem exists_galoisLink_congruent (h : C.GaloisCompatibleData σ y y' u) (m : 0 < M) (m' : 3 ∣ M) {x : Vec2 D.n ℝ} (k : x ∈ D.X) : ∃ x' w, C.GaloisCompatibleData σ x x' w ∧ sameValueAt M (w M) (u M) :=
  let ⟨_, _, a⟩ := C.lin M σ y y' u m m' h; (a x k).1
theorem galoisLink_compatible_of_dvd (h : C.GaloisCompatibleData σ y y' u) {M' : ℕ} (m : 0 < M) (l : M' ∣ M) : sameValueAt M' (u M') (u M) := (C.wf _ _ _ _ h).2.2.2.1 M' M m l

end PureShimura2.extendLie
