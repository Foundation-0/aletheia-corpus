/- Reading edition
Develops congruence lemmas for integer matrices modulo N, including scaling, commutation
of inverses, and lifting rational solutions to integer ones, and defines the rational
commutant of the complex structure at a point.
-/

import P.Siegel.L.LieDiagramSubmoduleClosure

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace CongruenceAndGaloisLifting

theorem exists_smul_of_congr_zero {D : ℕ} {B : MatrixFamily g ℤ} (h : CongruentMod D B 0) : ∃ B' : MatrixFamily g ℤ, B = (D : ℤ) • B' := by
  choose z hz using h
  exact ⟨Matrix.of z, by ext i j; simpa using hz i j⟩
theorem congr_of_smul_congr {D N : ℕ} (hD : 0 < D) {A B : MatrixFamily g ℤ} (h : CongruentMod (D * N) ((D : ℤ) • A) ((D : ℤ) • B)) :
    CongruentMod N A B := fun i j => by
  have := h i j
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
  exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.2 hD.ne') this
theorem smul_congr_zero (D : ℕ) (A : MatrixFamily g ℤ) : CongruentMod D ((D : ℤ) • A) 0 := fun i j => by
  rw [sub_zero, Matrix.smul_apply, smul_eq_mul]; exact Dvd.intro _ rfl
theorem mul_comm_congr_one {N : ℕ} {u v : MatrixFamily g ℤ} (h : CongruentMod N (v * u) 1) : CongruentMod N (u * v) 1 := by
  rw [matrix_congr_iff_exists_smul, map_mul, map_one] at *
  exact mul_eq_one_comm.1 h
theorem exists_div_of_congr_mul {D N : ℕ} (hD : 0 < D) {u₁ secondSeq v A C : MatrixFamily g ℤ} (hWitness : CongruentMod D (u₁ * v) 1)
    (h : CongruentMod (D * N) (secondSeq * ((D : ℤ) • A)) (C * u₁)) : ∃ B, C = (D : ℤ) • B ∧ CongruentMod N (secondSeq * A) (B * u₁) := by
  have a := congrMod_mul (matrix_congr_of_dvd (Dvd.intro N rfl) h) (matrix_congr_refl D v)
  have b := congrMod_mul (matrix_congr_refl D C) hWitness
  rw [mul_one, ← mul_assoc] at b
  rw [mul_smul_comm, smul_mul_assoc] at a
  obtain ⟨B, rfl⟩ := exists_smul_of_congr_zero (matrix_congr_trans (matrix_congr_symm b) (matrix_congr_trans (matrix_congr_symm a) (smul_congr_zero _ _)))
  rw [mul_smul_comm, smul_mul_assoc] at h
  exact ⟨B, rfl, congr_of_smul_congr hD h⟩
theorem exists_integral_lift_of_compatible {u₁ secondSeq : ℕ → MatrixFamily g ℤ} (c₁ : ∀ N N', 0 < N' → N ∣ N' → CongruentMod N (u₁ N) (u₁ N'))
    (c₂ : ∀ N N', 0 < N' → N ∣ N' → CongruentMod N (secondSeq N) (secondSeq N')) (i₁ : ∀ N, 0 < N → ∃ v, CongruentMod N (u₁ N * v) 1)
    {A : MatrixFamily g ℤ} {β : MatrixFamily g ℚ} (h : IsRationallyIntertwined u₁ secondSeq (intToRat A) β) :
    ∃ B, intToRat B = β ∧ ∀ N, 0 < N → CongruentMod N (secondSeq N * A) (B * u₁ N) := by
  obtain ⟨D, A', C, hD, eA, hC, c⟩ := h
  obtain rfl : A' = (D : ℤ) • A := intToRat_injective (by rw [eA, intToRat_smul, Int.cast_natCast])
  have k : ∀ N, 0 < N → ∃ B, intToRat B = β ∧ CongruentMod N (secondSeq N * A) (B * u₁ N) := fun N hN => by
    have p := Nat.mul_pos hD hN
    obtain ⟨v, hWitness⟩ := i₁ _ p
    obtain ⟨B, rfl, hB⟩ := exists_div_of_congr_mul hD (matrix_congr_of_dvd (Dvd.intro N rfl) hWitness) (c _ p)
    rw [intToRat_smul, Int.cast_natCast] at hC
    exact ⟨B, smul_right_injective _ (Nat.cast_ne_zero.2 hD.ne') hC,
      matrix_congr_trans (congrMod_mul (c₂ N _ p (Dvd.intro_left D rfl)) (matrix_congr_refl _ _))
        (matrix_congr_trans hB (congrMod_mul (matrix_congr_refl _ _) (matrix_congr_symm (c₁ N _ p (Dvd.intro_left D rfl)))))⟩
  obtain ⟨B, hB, -⟩ := k 1 one_pos
  refine ⟨B, hB, fun N hN => ?_⟩
  obtain ⟨B', hB', h⟩ := k N hN
  rwa [intToRat_injective (hB.trans hB'.symm)]

theorem coe_coeff_ne_zero (h2 : GramDeterminantBounds) (g2 : GaloisSymplecticActionTransport) (hComp10 : GaloisInverseAndCommutantTransport) : ArithmeticComputability := by
  have eq_symm_mul_of_eq : ∀ g σ (u u' : ℕ → MatrixFamily g ℤ) N, 0 < N → CongruentMod N (u N * u' N) 1 → ∀ x x', IsConjugateAtLevel σ u N x x' →
      IsConjugateAtLevel σ.symm u' N x' x := by
    rintro g σ u u' N hN c x x' ⟨v, mv, hv⟩
    obtain ⟨v', hvMem, hvEq⟩ := (hComp10 g σ x x' v mv).1
    refine ⟨v', hvMem, ?_⟩
    have a := congrMod_mul (matrix_congr_refl N (v' N)) (matrix_congr_trans (congrMod_mul hv (matrix_congr_refl N (u' N))) c)
    have b := congrMod_mul (hvEq N hN) (matrix_congr_refl N (u' N))
    rw [mul_one, ← mul_assoc] at a
    rw [one_mul] at b
    exact matrix_congr_trans (matrix_congr_symm a) b
  intro g σ τ τ' u mk
  obtain ⟨u', mk', c⟩ := (hComp10 g σ τ τ' u mk).1
  refine ⟨⟨u', mk', fun N hN => ⟨c N hN, mul_comm_congr_one (c N hN), fun x x' =>
    ⟨eq_symm_mul_of_eq g σ u u' N hN (mul_comm_congr_one (c N hN)) x x', eq_symm_mul_of_eq g σ.symm u' u N hN (c N hN) x' x⟩⟩⟩, fun γ τ'' u'' m => ?_⟩
  rw [arithmetic_action_of_mem h2] at m
  obtain ⟨β, hβ, hIgnore, e⟩ := g2 g σ τ τ' τ'' u u'' _ ((h2 g).2.1 γ).1 mk m
  obtain ⟨B, rfl, hB⟩ := exists_integral_lift_of_compatible mk.action_entry_compatible m.action_entry_compatible (fun N hN => ⟨u' N, mul_comm_congr_one (c N hN)⟩) hIgnore
  have j : intToRat (J (Fin g) ℤ) = J (Fin g) ℚ := mapMatrix_symplecticForm (Int.castRingHom ℚ)
  refine ⟨⟨B, SymplecticGroup.mem_iff.2 (intToRat_injective ?_)⟩, by rw [arithmetic_action_of_mem h2]; exact e, hB⟩
  rw [rat_matrix_mul, rat_matrix_mul, j]
  exact SymplecticGroup.mem_iff.1 hβ

theorem integral_kernel_lifting2 : IntegralKernelLifting := by
  intro κ κ' _ _ L
  classical
  let f : (κ → ℚ) →ₗ[ℚ] κ' → ℚ := (L.map (Int.cast : ℤ → ℚ)).mulVecLin
  obtain ⟨s₁, h₁⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨s₂, h₂⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hs : ∀ x, f (s₁ (s₂ (f x))) = f x := fun x => by
    have a : s₂ (f x) = f.rangeRestrict x := LinearMap.congr_fun h₂ (f.rangeRestrict x)
    rw [a]; exact congrArg Subtype.val (LinearMap.congr_fun h₁ (f.rangeRestrict x))
  have cf : ∀ x : κ → ℤ, f (fun j => x j) = fun i => (((L *ᵥ x) i : ℤ) : ℚ) := fun x => by
    funext i; simp [f, Matrix.mulVec, dotProduct]
  obtain ⟨D, hD, r, hr⟩ := exists_denom_bound fun p : κ × κ' => s₁ (s₂ (Pi.single p.2 1)) p.1
  refine ⟨D, hD, fun N x hx => ?_⟩
  choose w hw using hx
  refine ⟨fun j => x j - N * ∑ i, r (j, i) * w i, ?_, fun j => by simp⟩
  have e : f (fun j => x j) = ∑ i, ((N : ℚ) * w i * D) • Pi.single i 1 := by
    rw [cf]; funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hw i]
    push_cast; ring
  have e' : (fun j => ((x j - N * ∑ i, r (j, i) * w i : ℤ) : ℚ)) = (fun j => (x j : ℚ)) - s₁ (s₂ (f fun j => x j)) := by
    funext j
    rw [e, map_sum, map_sum, Pi.sub_apply, Finset.sum_apply]
    push_cast
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← hr]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have z := cf fun j => x j - N * ∑ i, r (j, i) * w i
  rw [e', map_sub, hs, sub_self] at z
  funext i
  exact Int.cast_eq_zero.1 (congrFun z i).symm

theorem exists_conj_mem_of_congr {U : Submodule ℚ (MatrixFamily g ℚ)} {N : ℕ} {u v A B : MatrixFamily g ℤ} (hWitness : CongruentMod N (u * v) 1)
    (hB : intToRat B ∈ U) (c : CongruentMod N (u * A) (B * u)) :
    ∃ Z : MatrixFamily g ℤ, ((1 : ℕ) : ℚ) • LinearMap.id (R := ℚ) (intToRat (u * A * v)) - (N : ℚ) • intToRat Z ∈ U := by
  have b := congrMod_mul (matrix_congr_refl N B) hWitness
  rw [mul_one, ← mul_assoc] at b
  obtain ⟨Z, hDataZ⟩ := exists_diff_of_congr (matrix_congr_trans (congrMod_mul c (matrix_congr_refl N v)) b)
  exact ⟨Z, by rw [Nat.cast_one, one_smul, LinearMap.id_apply, hDataZ]; exact hB⟩
theorem eq_of_comp_equiv_symm_eq {u : ℕ → MatrixFamily g ℤ} (action_entry_compatible : ∀ N N', 0 < N' → N ∣ N' → CongruentMod N (u N) (u N')) {N N' : ℕ} (p : 0 < N')
    (d : N ∣ N') {v A C : MatrixFamily g ℤ} (hWitness : CongruentMod N' (u N' * v) 1) (c : CongruentMod N (u N' * A * v) C) :
    CongruentMod N (u N * A) (C * u N) := by
  have a := congrMod_mul (congrMod_mul (matrix_congr_symm (action_entry_compatible N _ p d)) (matrix_congr_refl N A)) (matrix_congr_of_dvd d (mul_comm_congr_one hWitness))
  rw [mul_one, ← mul_assoc] at a
  exact matrix_congr_trans (matrix_congr_symm a) (congrMod_mul c (matrix_congr_symm (action_entry_compatible N _ p d)))
theorem mem_of_approx_by_int_multiples {U : Submodule ℚ (MatrixFamily g ℚ)} {A : MatrixFamily g ℚ}
    (h : ∀ N : ℕ, 0 < N → ∃ Z : MatrixFamily g ℤ, A - (N : ℚ) • intToRat Z ∈ U) : A ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 fun l hl => ?_
  obtain ⟨F, hF, r, hr⟩ := dual_scaled_integer_form l
  have k : ∀ N : ℕ, 0 < N → ∃ z : ℤ, (F : ℚ) * l A = N * z := fun N hN => by
    obtain ⟨Z, hDataZ⟩ := h N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ hDataZ
    rw [map_sub, map_smul, smul_eq_mul] at z
    exact ⟨_, by rw [← hr Z]; linear_combination (F : ℚ) * z⟩
  obtain ⟨z, hz⟩ := k 1 one_pos
  obtain ⟨w, hw⟩ := k (z.natAbs + 1) (by omega)
  have : z = ((z.natAbs + 1 : ℕ) : ℤ) * w := Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, Int.cast_natCast, ← hw, hz, Nat.cast_one, one_mul])
  have z0 : z = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨w, this⟩ (by simp only [Int.natAbs_natCast]; omega)
  rw [z0, Int.cast_zero, mul_zero] at hz
  exact (mul_eq_zero.1 hz).resolve_left (Nat.cast_ne_zero.2 hF.ne')

def complexStructureCommutant (τ : CoordinateFamily g) : Submodule ℚ (MatrixFamily g ℚ) where
  carrier := {A | hcLe2 τ * toR A = toR A * hcLe2 τ}
  add_mem' := fun {A B} a b => by
    have : toR (A + B) = toR A + toR B := by ext i j; simp [toR]
    simp only [Set.mem_ofPred_eq] at *
    rw [this, mul_add, add_mul, a, b]
  zero_mem' := by
    have : toR (0 : MatrixFamily g ℚ) = 0 := by ext i j; simp [toR]
    simp [this]
  smul_mem' := fun c A a => by
    have : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
    simp only [Set.mem_ofPred_eq] at *
    rw [this, mul_smul_comm, smul_mul_assoc, a]

theorem inertia_of_inputs (hComp10 : GaloisInverseAndCommutantTransport) (c0 : ArithmeticComputability) (integral_kernel_lifting2 : IntegralKernelLifting) : InertiaFiniteness := by
  rintro g σ τ τ' u mk ⟨-, t, st, ht⟩
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  have hIgnore : ∀ A : MatrixFamily g ℤ, intToRat A ∈ complexStructureCommutant τ → ∃ B, intToRat B ∈ complexStructureCommutant τ' ∧ ∀ N, 0 < N → CongruentMod N (u N * A * u' N) B := by
    intro A hA
    obtain ⟨φ, l, hφ⟩ := (hComp10 g σ τ τ' u mk).2 _ hA
    obtain ⟨B, rfl, hB⟩ := exists_integral_lift_of_compatible mk.action_entry_compatible mk.action_entry_compatible (exists_right_inverse_mod c0 mk) l
    refine ⟨B, hφ, fun N hN => ?_⟩
    have b := congrMod_mul (matrix_congr_refl N B) (hu' N hN).2.1
    rw [mul_one, ← mul_assoc] at b
    exact matrix_congr_trans (congrMod_mul (hB N hN) (matrix_congr_refl _ _)) b
  have comp_smul2 : ∀ {D : ℕ} {A : MatrixFamily g ℚ} {T : MatrixFamily g ℤ}, intToRat T = (D : ℚ) • A → IsInfinitesimallySymplectic A → IsInfinitesimallySymplectic T := fun {D A T} e h => by
    have : symplecticMap g (intToRat T) = 0 := by rw [e, map_smul, show symplecticMap g A = 0 from h, smul_zero]
    exact isInfSymplectic_cast_iff.1 this
  obtain ⟨D, hD, T, eT⟩ := exists_clear_denominators11 t
  obtain ⟨T', -, hT⟩ := hIgnore T (eT ▸ (complexStructureCommutant τ).smul_mem _ (ht t st rfl))
  refine ⟨mk.tgt, intToRat T', ?_, fun A hA2 hAScale => ?_⟩
  · refine mem_of_approx_by_int_multiples (U := ⊥) (A := symplecticMap g (intToRat T')) fun N hN => ?_
    have := exists_lift_of_reduced_symplectic (matrix_congr_iff_exists_smul.1 (hT N hN) ▸ isInfSymplectic_reduce_conj mk hN (hu' N hN).2.1 (comp_smul2 eT st))
    rwa [Nat.cast_one, one_smul] at this
  · obtain ⟨E, hE, A₀, eA⟩ := exists_clear_denominators11 A
    have hCommute12 : A₀ * T' = T' * A₀ := intToRat_injective (by rw [rat_matrix_mul, rat_matrix_mul, eA, mul_smul_comm, smul_mul_assoc, hAScale])
    obtain ⟨F, hF, h⟩ := controlled_approx_of_same_point integral_kernel_lifting2 {(symplecticMap g, ⊥), (monoElt (intToRat T), ⊥)} (fun K => u' K * A₀ * u K) (by
      rintro _ (rfl | rfl)
      · exact ⟨1, one_pos, fun K hK => exists_lift_of_reduced_symplectic (isInfSymplectic_reduce_conj mk' hK (hu' K hK).1 (comp_smul2 eA hA2))⟩
      · refine ⟨1, one_pos, fun K hK => ?_⟩
        have : CongruentMod K (u' K * A₀ * u K * T - T * (u' K * A₀ * u K)) 0 := by
          have e1 := matrix_congr_iff_exists_smul.1 (hT K hK)
          have e2 := matrix_congr_iff_exists_smul.1 (hu' K hK).1
          have hConj := congrArg (fun z => gatherAt K (u' K) * gatherAt K z * gatherAt K (u K)) hCommute12
          rw [matrix_congr_iff_exists_smul]
          simp only [map_mul, map_one, map_sub, map_zero] at *
          have hCancel : ∀ z, gatherAt K (u' K) * (gatherAt K (u K) * z) = z := fun z => by rw [← mul_assoc, e2, one_mul]
          simp only [← e1, mul_assoc, e2, hCancel, mul_one] at hConj
          simp only [mul_assoc, hConj, sub_self]
        obtain ⟨Z, hDataZ⟩ := exists_diff_of_congr this
        refine ⟨Z, ?_⟩
        rw [intToRat_sub, rat_matrix_mul _ T, rat_matrix_mul T] at hDataZ
        rw [Nat.cast_one, one_smul, commutatorMap_apply, hDataZ, Submodule.mem_bot]
        ext i j; simp [intToRat])
    refine hScale12 (U := complexStructureCommutant τ') hE (eA ▸ mem_of_approx_by_int_multiples fun N hN => ?_)
    obtain ⟨B, hB, hBSpec⟩ := h N hN
    have hBProp : IsInfinitesimallySymplectic (intToRat B) := hB _ (Or.inl rfl)
    have hMonoZero : monoElt (intToRat T) (intToRat B) = 0 := hB _ (Or.inr rfl)
    rw [commutatorMap_apply, eT, mul_smul_comm, smul_mul_assoc, ← smul_sub] at hMonoZero
    obtain ⟨B', hB', hBPrimeEq⟩ := hIgnore B (ht _ hBProp (sub_eq_zero.1
      ((smul_eq_zero.1 hMonoZero).resolve_left (Nat.cast_ne_zero.2 hD.ne'))))
    have a := congrMod_mul (matrix_congr_refl N (u N)) (eq_of_comp_equiv_symm_eq mk'.action_entry_compatible (Nat.mul_pos hF hN) (Dvd.intro_left F rfl)
      (hu' _ (Nat.mul_pos hF hN)).1 hBSpec)
    have b := congrMod_mul (hu' N hN).2.1 (matrix_congr_refl N A₀)
    rw [← mul_assoc, ← mul_assoc] at a
    rw [one_mul] at b
    obtain ⟨Z, hDataZ⟩ := exists_diff_of_congr (matrix_congr_trans (matrix_congr_symm b) (matrix_congr_trans a (hBPrimeEq N hN)))
    exact ⟨Z, hDataZ ▸ hB'⟩

end CongruenceAndGaloisLifting
end Siegel2
