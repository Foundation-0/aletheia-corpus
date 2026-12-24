/- Reading edition
Proves integral kernel basis bounds for bounded integer relations, giving small spanning
kernel vectors and a bounded multiplier for lattice correction.
-/

import P.PureShimura.B.BoundedIntegralKernelBasis
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.C.CellAssignmentAndKernelStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix
theorem integral_kernel_basis_bounds_holds : IntegralKernelBasisBounds := by
  intro n
  refine ⟨(8 * n ^ 2 + 15 * n + 5) * (n + 2), fun B R hR => ?_⟩
  classical
  set L : ℤ := (B : ℤ) + 2 with hL
  set X : ℤ := ((n : ℤ) + 1) * L with hXDef15
  have hL2 : 2 ≤ L := by rw [hL]; have : (0 : ℤ) ≤ B := by positivity
                         linarith
  have hX2 : 2 ≤ X := by rw [hXDef15]; nlinarith
  have hX1 : 1 ≤ X := by linarith
  have hXNonneg : 0 ≤ X := by linarith
  have hNLeX : (n : ℤ) ≤ X := by rw [hXDef15]; nlinarith
  have hBX : (B : ℤ) ≤ X := by rw [hXDef15]; nlinarith
  have hXLePow : X ≤ L ^ (n + 2) := by
    have h1 : (n : ℤ) + 1 ≤ L ^ (n + 1) := by
      have a : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have b : ((2 : ℤ)) ^ (n + 1) ≤ L ^ (n + 1) := pow_le_pow_left₀ (by norm_num) hL2 _
      have a' : ((n : ℤ) + 1) < 2 ^ (n + 1) := by exact_mod_cast a
      linarith
    rw [hXDef15, pow_succ]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have hPowLe : ∀ e, e ≤ 8 * n ^ 2 + 15 * n + 5 → X ^ e ≤ ((B + 2 : ℕ) : ℤ) ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by
    intro e he
    have : ((B + 2 : ℕ) : ℤ) = L := by rw [hL]; push_cast; ring
    rw [this]
    calc X ^ e ≤ X ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_right₀ hX1 he
      _ ≤ (L ^ (n + 2)) ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_left₀ hXNonneg hXLePow _
      _ = L ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by rw [← pow_mul, mul_comm]
  clear_value X L
  have hRFinite : R.Finite := by
    apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-(B : ℤ)) B)
      (fun _ => Set.finite_Icc _ _))
    intro r hr
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i
    exact abs_le.mp (hR r hr i)
  haveI : Finite R := hRFinite.to_subtype
  obtain ⟨κ, a, ha, hSpan, hli⟩ := exists_linearIndependent' ℚ (fun r : R => matrixCentralizer (r : Vec2 n ℤ))
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  set rr : κ → Vec2 n ℤ := fun k => ((a k : R) : Vec2 n ℤ) with hrSq
  have hrrMem : ∀ k, rr k ∈ R := fun k => (a k).2
  have hLinIndep : LinearIndependent ℚ (fun k => matrixCentralizer (rr k)) := hli
  have hCardLe : Fintype.card κ ≤ n := by
    have := hLinIndep.fintype_card_le_finrank
    simpa using this
  have hCardLeX : ((Fintype.card κ : ℕ) : ℤ) ≤ X := (by exact_mod_cast hCardLe : ((Fintype.card κ : ℕ) : ℤ) ≤ n).trans hNLeX
  set A : Matrix κ (Fin n) ℤ := Matrix.of fun k i => rr k i with hA
  set H : Matrix κ κ ℤ := A * Aᵀ with hH
  set d : ℤ := H.det with hd
  have hDNeZero : d ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      rw [← gram_quadratic_eq_dot2 A y]
      have : y ⬝ᵥ (H *ᵥ y) = 0 := by rw [hy, dotProduct_zero]
      exact this
    have h2 : Aᵀ *ᵥ y = 0 := dotProduct_self_eq_zero.mp h1
    apply hy0
    apply eq_zero_of_linIndep_comb rr hLinIndep y
    intro i
    have := congrFun h2 i
    simpa [Matrix.mulVec, dotProduct, hA] using this
  set Pm : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun _ => d) - Aᵀ * H.adjugate * A with hPm
  set v : Fin n → Vec2 n ℤ := fun j i => Pm i j with hWitness
  have hAPm : A * Pm = 0 := mul_projector_eq_zero2 A
  have hOrth2 : ∀ k j, rr k ⬝ᵥ v j = 0 := by
    intro k j
    have := congrFun (congrFun hAPm k) j
    simpa [Matrix.mul_apply, dotProduct, hA, hWitness] using this
  have hOrth : ∀ r ∈ R, ∀ j, r ⬝ᵥ v j = 0 := by
    intro r hr j
    have hmem : matrixCentralizer r ∈ Submodule.span ℚ (Set.range (fun k => matrixCentralizer (rr k))) := by
      have h := Submodule.subset_span (R := ℚ) (s := Set.range (fun r : R => matrixCentralizer (r : Vec2 n ℤ))) ⟨⟨r, hr⟩, rfl⟩
      rw [← hSpan] at h
      exact h
    rw [dotProduct_comm]
    exact dot_eq_zero_of_mem_span rr r (v j) hmem (fun k => by rw [dotProduct_comm]; exact hOrth2 k j)
  have hAbsLe : ∀ k i, |A k i| ≤ X := fun k i => (hR _ (hrrMem k) i).trans (by exact_mod_cast hBX)
  have hTransAbsLe : ∀ i k, |Aᵀ i k| ≤ X := fun i k => hAbsLe k i
  have hHAbsLe : ∀ k l, |H k l| ≤ X ^ 3 := by
    intro k l
    calc |H k l| ≤ (n : ℤ) * (X * X) := by
          have := abs_mul_entry_le6 A Aᵀ X X hAbsLe hTransAbsLe k l
          simpa using this
      _ ≤ X * (X * X) := by gcongr
      _ = X ^ 3 := by ring
  have hOneLeCube : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have hPowMulLe : ∀ e, X ^ e * (X ^ 3) ^ Fintype.card κ ≤ X ^ (e + 3 * n) := by
    intro e
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hX1 (by omega)
  have hadj : ∀ k l, |H.adjugate k l| ≤ X ^ (4 * n) := by
    intro k l
    calc |H.adjugate k l| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ :=
          abs_adjugate_le4 H _ hOneLeCube hHAbsLe k l
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact factorial_le_pow2 hCardLe hNLeX hX1
      _ ≤ X ^ (n + 3 * n) := hPowMulLe n
      _ = X ^ (4 * n) := by ring_nf
  have hdb : |d| ≤ X ^ (4 * n) := by
    calc |d| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ := abs_det_le_factorial_pow H _ hHAbsLe
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact factorial_le_pow2 hCardLe hNLeX hX1
      _ ≤ X ^ (n + 3 * n) := hPowMulLe n
      _ = X ^ (4 * n) := by ring_nf
  have hM1 : ∀ i l, |(Aᵀ * H.adjugate) i l| ≤ X ^ (4 * n + 2) := by
    intro i l
    calc |(Aᵀ * H.adjugate) i l| ≤ (Fintype.card κ : ℤ) * (X * X ^ (4 * n)) :=
          abs_mul_entry_le6 _ _ _ _ hTransAbsLe hadj i l
      _ ≤ X * (X * X ^ (4 * n)) := by gcongr
      _ = X ^ (4 * n + 2) := by ring
  have hM2 : ∀ i j, |(Aᵀ * H.adjugate * A) i j| ≤ X ^ (4 * n + 4) := by
    intro i j
    calc |(Aᵀ * H.adjugate * A) i j| ≤ (Fintype.card κ : ℤ) * (X ^ (4 * n + 2) * X) :=
          abs_mul_entry_le6 _ _ _ _ hM1 hAbsLe i j
      _ ≤ X * (X ^ (4 * n + 2) * X) := by gcongr
      _ = X ^ (4 * n + 4) := by ring
  have hPb : ∀ i j, |Pm i j| ≤ X ^ (4 * n + 5) := by
    intro i j
    have hdiag : |Matrix.diagonal (fun _ : Fin n => d) i j| ≤ X ^ (4 * n + 4) := by
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        exact hdb.trans (pow_le_pow_right₀ hX1 (by omega))
      · simp only [Matrix.diagonal_apply_ne _ hij, abs_zero]; positivity
    calc |Pm i j| ≤ |Matrix.diagonal (fun _ : Fin n => d) i j| + |(Aᵀ * H.adjugate * A) i j| := by
          rw [hPm, Matrix.sub_apply]; exact abs_sub _ _
      _ ≤ X ^ (4 * n + 4) + X ^ (4 * n + 4) := add_le_add hdiag (hM2 i j)
      _ ≤ X * X ^ (4 * n + 4) := by nlinarith [pow_nonneg hXNonneg (4 * n + 4)]
      _ = X ^ (4 * n + 5) := by ring
  have hvb : ∀ j i, |v j i| ≤ X ^ (4 * n + 5) := fun j i => hPb i j
  refine ⟨v, fun j => ⟨fun i => ?_, fun r hr => hOrth r hr j⟩, ?_, ?_⟩
  ·
    have := (hvb j i).trans (hPowLe (4 * n + 5) (by nlinarith))
    rw [hL]
    exact_mod_cast this
  ·
    intro x hx
    set f := Int.castRingHom ℝ
    have hAx : (A.map f) *ᵥ x = 0 := by
      ext k
      have := hx (rr k) (hrrMem k)
      simpa [Matrix.mulVec, dotProduct, hA, realCast_apply, f] using this
    have hPx : (Pm.map f) *ᵥ x = (d : ℝ) • x := projector_mulVec_of_kernel2 A x hAx
    have hsum : ∑ j, x j • frameZeroSet (v j) = (Pm.map f) *ᵥ x := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, realCast_apply, hWitness, f, mul_comm]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hDNeZero
    have : x = (d : ℝ)⁻¹ • ∑ j, x j • frameZeroSet (v j) := by
      rw [hsum, hPx, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · intro K hKSub hK hnd
    obtain ⟨N, hNPos, hNBound2, hNSpec⟩ := exists_bounded_denominator3 R v hOrth K hK hnd (X ^ (4 * n + 5)) X (by positivity) hXNonneg
      hvb (fun i j => (hKSub i j).trans hBX)
    refine ⟨N, hNPos, ?_, hNSpec⟩
    have hfin := factorial_bound_le_pow n X hX2 hNLeX
    have := (hNBound2.trans hfin).trans (hPowLe (8 * n ^ 2 + 15 * n) (by omega))
    exact_mod_cast this
end PureShimura2.SubdataAndModularForms
