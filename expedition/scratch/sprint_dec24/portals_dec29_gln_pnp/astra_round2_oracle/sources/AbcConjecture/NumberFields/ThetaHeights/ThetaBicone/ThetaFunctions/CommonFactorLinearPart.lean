module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.CommonFactor
import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.StabilizerOrbits
import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFactorQuadratic
import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.NowhereZeroQuasiPeriodic
import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionDifferentiable
import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaQuasiPeriodic
import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.SiegelFixedFiniteOrder
import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.MinkowskiFiniteOrderLemma
import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.SiegelActionProduct
import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.SiegelActionIdentity
import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.SiegelActionPreservesSpace

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private lemma matrix_ext_single {X Y : Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ j, X *ᵥ Pi.single j 1 = Y *ᵥ Pi.single j 1) : X = Y := by
  ext i j
  have := congrFun (h j) i
  simpa [mulVec_single_one] using this

private lemma int_matrix_eq {X Y : Matrix (Fin g) (Fin g) ℤ}
    (h : X.map (Int.cast : ℤ → ℂ) = Y.map Int.cast) : X = Y :=
  Matrix.map_injective Int.cast_injective h

private lemma cast_mul (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast * Y.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma cast_sub (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X - Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast - Y.map Int.cast := by
  ext; simp

private lemma cast_one : (1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

private lemma symplectic_of_relations (τ τ' R B : Matrix (Fin g) (Fin g) ℂ)
    (P Q S T : Matrix (Fin g) (Fin g) ℤ) (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hB : B.IsSymm)
    (hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)))
    (hBP : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ))
    (hRτ : R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ))
    (hR : R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ)) :
    fromBlocks T (-Q) (-S) P ∈ symplecticGroup (Fin g) ℤ ∧
      τ' = siegelAction (fromBlocks T (-Q) (-S) P) τ ∧
      Rᵀ * (P.map (Int.cast : ℤ → ℂ) - S.map (Int.cast : ℤ → ℂ) * τ) = 1 := by
  set Pc := P.map (Int.cast : ℤ → ℂ) with hPc
  set Qc := Q.map (Int.cast : ℤ → ℂ) with hQc
  set Sc := S.map (Int.cast : ℤ → ℂ) with hSc
  set Tc := T.map (Int.cast : ℤ → ℂ) with hTc
  have hRt : Rᵀ = Scᵀ * τ' + Tcᵀ := by rw [hR, transpose_add, transpose_mul, hτ'.eq]
  have e1 : Rᵀ * Sc = Scᵀ * R := by
    have h := congrArg transpose hBS
    rw [hB.eq, transpose_neg, transpose_mul, transpose_transpose, hBS] at h
    exact neg_inj.mp h
  have h1 : Tcᵀ * Sc = Scᵀ * Tc := by
    rw [hRt, hR, add_mul, mul_add, Matrix.mul_assoc] at e1
    exact add_left_cancel e1
  have h2 : Rᵀ * (Pc - Sc * τ) = 1 := by
    rw [hBS, neg_mul, neg_eq_iff_eq_neg, neg_sub] at hBP
    rw [mul_sub, ← Matrix.mul_assoc, hBP, sub_sub_cancel]
  have h3 : τ' * (Pc - Sc * τ) = Tc * τ - Qc := by
    rw [mul_sub, ← Matrix.mul_assoc, eq_sub_of_add_eq hRτ.symm, eq_sub_of_add_eq hR.symm, sub_mul]
    abel
  have h4 : Tcᵀ * Pc - Scᵀ * Qc = 1 := by
    calc Tcᵀ * Pc - Scᵀ * Qc = Scᵀ * (Tc * τ - Qc) + Tcᵀ * (Pc - Sc * τ) := by
          rw [mul_sub, mul_sub, ← Matrix.mul_assoc Tcᵀ Sc τ, h1, ← Matrix.mul_assoc]
          abel
      _ = Rᵀ * (Pc - Sc * τ) := by rw [← h3, hRt, add_mul, Matrix.mul_assoc]
      _ = 1 := h2
  have h4' : Pcᵀ * Tc - Qcᵀ * Sc = 1 := by
    have := congrArg transpose h4
    rwa [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      transpose_one] at this
  have hsym : (Pc - Sc * τ)ᵀ * (Tc * τ - Qc) = (Tc * τ - Qc)ᵀ * (Pc - Sc * τ) := by
    rw [← h3, transpose_mul, hτ'.eq, Matrix.mul_assoc]
  have hexp : (Pc - Sc * τ)ᵀ * (Tc * τ - Qc) - (Tc * τ - Qc)ᵀ * (Pc - Sc * τ) =
      (Qcᵀ * Pc - Pcᵀ * Qc) + (Pcᵀ * Tc - Qcᵀ * Sc - 1) * τ - τ * (Tcᵀ * Pc - Scᵀ * Qc - 1) -
        τ * (Scᵀ * Tc - Tcᵀ * Sc) * τ := by
    rw [transpose_sub, transpose_sub, transpose_mul, transpose_mul, hτ.eq]
    noncomm_ring
  rw [hsym, h4, h4', h1] at hexp
  simp only [sub_self, zero_mul, mul_zero, add_zero, sub_zero] at hexp
  rw [eq_comm, sub_eq_zero] at hexp
  have z1 : Tᵀ * S = Sᵀ * T := int_matrix_eq (by
    rw [cast_mul, cast_mul, transpose_map, transpose_map]; exact h1)
  have z4 : Tᵀ * P - Sᵀ * Q = 1 := int_matrix_eq (by
    rw [cast_sub, cast_mul, cast_mul, transpose_map, transpose_map, cast_one]; exact h4)
  have z5 : Qᵀ * P = Pᵀ * Q := int_matrix_eq (by
    rw [cast_mul, cast_mul, transpose_map, transpose_map]; exact hexp)
  refine ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨?_, ?_, ?_⟩, ?_, h2⟩
  · simp [transpose_neg, z1]
  · simp [transpose_neg, z5]
  · simpa [transpose_neg] using z4
  · have hXR : (Pc - Sc * τ) * Rᵀ = 1 := mul_eq_one_comm.mp h2
    simp only [siegelAction, siegelActionDenom, fromBlocks_map, toBlocks_fromBlocks₁₁,
      toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
      intro X; ext; simp
    rw [hn, hn, neg_mul, neg_add_eq_sub, ← hPc, ← hSc, ← hQc, ← hTc, ← sub_eq_add_neg,
      inv_eq_right_inv hXR, ← h3, Matrix.mul_assoc, hXR, mul_one]

private lemma castVec_add (p r : Fin g → ℤ) :
    (fun j => (((p + r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) + fun j => (r j : ℂ) := by
  ext; simp

private lemma castVec_smul (k : ℤ) (p : Fin g → ℤ) :
    (fun j => (((k • p) j : ℤ) : ℂ)) = (k : ℂ) • fun j => (p j : ℂ) := by
  ext; simp

private lemma castVec_single (j : Fin g) :
    (fun i => (((Pi.single j (1 : ℤ) : Fin g → ℤ) i : ℤ) : ℂ)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private lemma castVec_zero : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
  ext; simp

private lemma latticePoint_add (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    latticePoint τ (p + r) (q + s) = latticePoint τ p q + latticePoint τ r s := by
  simp only [latticePoint, castVec_add, mulVec_add]
  abel

private lemma latticePoint_smul (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    latticePoint τ (k • p) (k • q) = (k : ℂ) • latticePoint τ p q := by
  simp only [latticePoint, castVec_smul, mulVec_smul, smul_add]


private def columnMatrix (v : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => v j i

private lemma columnMatrix_mulVec_single (v : Fin g → Fin g → ℤ) (j : Fin g) :
    (columnMatrix v).map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (v j i : ℂ) := by
  ext i; simp [columnMatrix]


private lemma cast_mulVec_single (X : Matrix (Fin g) (Fin g) ℤ) (j : Fin g) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (X i j : ℂ) := by
  ext i; simp

private lemma quasi_mul (hq : ThetaQuasiPeriodic) {N : ℕ} (hN : N ≠ 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : Characteristic g N) :
    thetaFunction N τ (z + (N : ℂ) • latticePoint τ p q) c =
      exp (-(Real.pi * I * ((N : ℂ) ^ 2 * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ)))) -
        2 * Real.pi * I * ((N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z))) * thetaFunction N τ z c := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have h := hq g N τ z ((N : ℤ) • p) ((N : ℤ) • q) c hτ
  rw [latticePoint_smul, Int.cast_natCast, castVec_smul, castVec_smul, Int.cast_natCast] at h
  rw [h]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(∑ j, p j * ((c.2 j : ℕ) : ℤ)) + ∑ j, ((c.1 j : ℕ) : ℤ) * q j, ?_⟩
  have key1 : ((N : ℂ) • fun j => (p j : ℂ)) ⬝ᵥ (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      (N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z) + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have key2 : (fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ ((N : ℂ) • fun j => (q j : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [key1, key2, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

private lemma slope_eq_zero {a C : ℂ} (h : ∀ t : ℂ, exp (t * a + C) = 1) : a = 0 := by
  by_contra ha
  have h0 := h 0
  have h1 := h (Real.pi * I / a)
  rw [zero_mul, zero_add] at h0
  rw [exp_add, h0, mul_one, div_mul_cancel₀ _ ha, exp_pi_mul_I] at h1
  norm_num at h1

private lemma linear_part (hq : ThetaQuasiPeriodic) (hnz : ThetaVectorNonzero) {N : ℕ}
    (hN : 2 ≤ N) {τ τ' R A : Matrix (Fin g) (Fin g) ℂ} {b l : Fin g → ℂ} {c0 : ℂ}
    (hτ : Siegel τ) (hτ' : Siegel τ')
    (hF : ∀ z, thetaFunctionVector N τ' (R *ᵥ z + b) =
      exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0) • thetaFunctionVector N τ z)
    (p q p' q' : Fin g → ℤ) (hl : R *ᵥ latticePoint τ p q = latticePoint τ' p' q') :
    ((2 * Real.pi * I)⁻¹ • (A + Aᵀ)) *ᵥ latticePoint τ p q =
      (fun j => (p j : ℂ)) - Rᵀ *ᵥ fun j => (p' j : ℂ) := by
  have hN0 : N ≠ 0 := by omega
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  set pc' : Fin g → ℂ := fun j => (p' j : ℂ) with hpc'
  set lam : Fin g → ℂ := (N : ℂ) • latticePoint τ p q with hlam
  let F : (Fin g → ℂ) → ℂ := fun z => z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0
  let E : (Fin g → ℂ) → ℂ := fun z =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (pc ⬝ᵥ τ *ᵥ pc))) - 2 * Real.pi * I * ((N : ℂ) * (pc ⬝ᵥ z))
  let E' : (Fin g → ℂ) → ℂ := fun w =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (pc' ⬝ᵥ τ' *ᵥ pc'))) - 2 * Real.pi * I * ((N : ℂ) * (pc' ⬝ᵥ w))
  have step1 : ∀ z, exp (F (z + lam) + E z - (E' (R *ᵥ z + b) + F z)) = 1 := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g N τ z hN hτ)
    have e1 := congrFun (hF (z + lam)) c
    have e2 := congrFun (hF z) c
    have hRl : R *ᵥ (z + lam) + b = (R *ᵥ z + b) + (N : ℂ) • latticePoint τ' p' q' := by
      rw [mulVec_add, hlam, mulVec_smul, hl]
      abel
    simp only [thetaFunctionVector, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 hc
    rw [hRl, quasi_mul hq hN0 τ' hτ'.1, e2, hlam, quasi_mul hq hN0 τ hτ.1] at e1
    have key : exp (F (z + lam)) * exp (E z) = exp (E' (R *ᵥ z + b)) * exp (F z) := by
      apply mul_right_cancel₀ hc
      simp only [F, E, E', hlam, hpc, hpc']
      linear_combination (-1 : ℂ) * e1
    rw [exp_sub, div_eq_one_iff_eq (exp_ne_zero _), exp_add (F (z + lam)) (E z),
      exp_add (E' (R *ᵥ z + b)) (F z), key]
  have step2 : ∀ (v : Fin g → ℂ) (t : ℂ),
      F (t • v + lam) + E (t • v) - (E' (R *ᵥ (t • v) + b) + F (t • v)) =
        t * (v ⬝ᵥ A *ᵥ lam + lam ⬝ᵥ A *ᵥ v - 2 * Real.pi * I * N * (pc ⬝ᵥ v) +
          2 * Real.pi * I * N * (pc' ⬝ᵥ R *ᵥ v)) +
        (F lam + E 0 - (E' (R *ᵥ 0 + b) + F 0)) := by
    intro v t
    simp only [F, E, E', mulVec_add, mulVec_smul, mulVec_zero, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_add]
    ring
  have hW : ∀ v : Fin g → ℂ, v ⬝ᵥ ((A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ pc')) = 0 := by
    intro v
    have h := slope_eq_zero fun t => by rw [← step2 v t]; exact step1 (t • v)
    rw [← h, dotProduct_add, dotProduct_sub, add_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, mulVec_transpose, mulVec_transpose,
      dotProduct_comm v (lam ᵥ* A), ← dotProduct_mulVec, dotProduct_comm v (pc' ᵥ* R),
      ← dotProduct_mulVec, dotProduct_comm v pc]
  have hW0 : (A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ pc') = 0 := by
    funext j
    simpa using hW (Pi.single j 1)
  rw [hlam, mulVec_smul] at hW0
  rw [smul_mulVec]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  funext j
  have h := congrFun hW0 j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
  have hX : ((A + Aᵀ) *ᵥ latticePoint τ p q) j =
      2 * Real.pi * I * (pc j - (Rᵀ *ᵥ pc') j) := by
    apply mul_left_cancel₀ hN'
    linear_combination h
  rw [hX]
  field_simp


private lemma exp_sub_add (U V W : ℂ) : exp (U - V + W) = exp U * exp (W - V) := by
  rw [← exp_add]
  ring_nf

private lemma lattice_of_transform (hInj : ThetaMapInjective) {M : ℕ} (hM : 2 ≤ M)
    {τ τ' R : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (hτ' : Siegel τ')
    (hprop : ∀ z, ThetaProportional M τ τ' z (R *ᵥ z)) (p q : Fin g → ℤ) :
    ∃ p'' q'' : Fin g → ℤ, R *ᵥ latticePoint τ p q =
      latticePoint τ' (p + (M : ℤ) • p'') (q + (M : ℤ) • q'') := by
  obtain ⟨κ, hκ, hκe⟩ := hprop (latticePoint τ p q)
  obtain ⟨κ₀, hκ₀, hκ₀e⟩ := hprop 0
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  have key : ThetaProportional M τ' τ' (latticePoint τ' p q) (R *ᵥ latticePoint τ p q) := by
    refine ⟨κ * exp (-(Real.pi * I * (pc ⬝ᵥ τ *ᵥ pc))) /
      (κ₀ * exp (-(Real.pi * I * (pc ⬝ᵥ τ' *ᵥ pc)))),
      div_ne_zero (mul_ne_zero hκ (exp_ne_zero _)) (mul_ne_zero hκ₀ (exp_ne_zero _)), ?_⟩
    funext c
    have e1 := congrFun hκe c
    have e0 := congrFun hκ₀e c
    have q1 := thetaQuasiPeriodic_holds g M τ 0 p q c hτ.1
    have q2 := thetaQuasiPeriodic_holds g M τ' 0 p q c hτ'.1
    simp only [thetaFunctionVector, Pi.smul_apply, smul_eq_mul, mulVec_zero, zero_add] at e1 e0 q1 q2 ⊢
    rw [exp_sub_add] at q1 q2
    rw [e1, q1, q2, e0, hpc]
    field_simp
  obtain ⟨p'', q'', he⟩ := hInj g M τ' _ _ hM hτ' key
  refine ⟨p'', q'', ?_⟩
  rw [he, latticePoint_add, latticePoint_smul]
  push_cast
  rfl

private lemma integer_matrices_of_transform (hInj : ThetaMapInjective) {M : ℕ} (hM : 2 ≤ M)
    {τ τ' R : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (hτ' : Siegel τ')
    (hprop : ∀ z, ThetaProportional M τ τ' z (R *ᵥ z)) :
    ∃ P Q S T : Matrix (Fin g) (Fin g) ℤ, CongruentOne M (fromBlocks T (-Q) (-S) P) ∧
      R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ) ∧
      R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ) := by
  choose fp fq hf using lattice_of_transform hInj hM hτ hτ' hprop
  refine ⟨columnMatrix fun j => Pi.single j 1 + (M : ℤ) • fp (Pi.single j 1) 0,
    columnMatrix fun j => 0 + (M : ℤ) • fq (Pi.single j 1) 0,
    columnMatrix fun j => 0 + (M : ℤ) • fp 0 (Pi.single j 1),
    columnMatrix fun j => Pi.single j 1 + (M : ℤ) • fq 0 (Pi.single j 1), ?_, ?_, ?_⟩
  · intro i j
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [h, columnMatrix, Pi.single_apply, one_apply, fromBlocks, Matrix.sub_apply]
  · refine matrix_ext_single fun j => ?_
    rw [← mulVec_mulVec, add_mulVec, ← mulVec_mulVec, columnMatrix_mulVec_single,
      columnMatrix_mulVec_single]
    have := hf (Pi.single j 1) 0
    unfold latticePoint at this
    rw [castVec_single, castVec_zero, add_zero] at this
    exact this
  · refine matrix_ext_single fun j => ?_
    rw [add_mulVec, ← mulVec_mulVec, columnMatrix_mulVec_single, columnMatrix_mulVec_single]
    have := hf 0 (Pi.single j 1)
    unfold latticePoint at this
    rw [castVec_single, castVec_zero, mulVec_zero, zero_add] at this
    exact this

private lemma eq_of_siegelAction_eq {M : ℕ} (hM : 3 ≤ M)
    {γ γ' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ) (hc : CongruentOne M γ) (hc' : CongruentOne M γ')
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (he : siegelAction γ' τ = siegelAction γ τ) :
    γ' = γ := by
  let G : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
  set Gi : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) with hGi
  have hGis : Gi ∈ symplecticGroup (Fin g) ℤ := (G⁻¹).2
  have hl : Gi * γ = 1 := by
    have := congrArg Subtype.val (inv_mul_cancel G)
    rwa [Submonoid.coe_mul, Submonoid.coe_one] at this
  have hr : γ * Gi = 1 := by
    have := congrArg Subtype.val (mul_inv_cancel G)
    rwa [Submonoid.coe_mul, Submonoid.coe_one] at this
  set δ := Gi * γ' with hδ
  have hδs : δ ∈ symplecticGroup (Fin g) ℤ := Submonoid.mul_mem _ hGis hγ'
  have hfix : siegelAction δ τ = τ := by
    have hδτ : Siegel (siegelAction δ τ) := (siegelActionSiegel_holds g δ τ hδs hτ).2
    have h1 : siegelAction γ (siegelAction δ τ) = siegelAction γ τ := by
      rw [← (siegelActionMul_holds g γ δ τ hγ hδs hτ).1, hδ, ← Matrix.mul_assoc, hr,
        Matrix.one_mul, he]
    have h2 := congrArg (siegelAction Gi) h1
    rw [← (siegelActionMul_holds g Gi γ _ hGis hγ hδτ).1,
      ← (siegelActionMul_holds g Gi γ τ hGis hγ hτ).1, hl, siegelActionOne_holds,
      siegelActionOne_holds] at h2
    exact h2
  obtain ⟨k, hk, hpow⟩ := siegelFixedFiniteOrder_holds g δ τ hδs hτ hfix
  have hδc : CongruentOne M δ := by
    intro i j
    have hsub : δ - 1 = Gi * ((γ' - 1) - (γ - 1)) := by
      rw [hδ, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, hl, Matrix.mul_one]
      abel
    rw [hsub, Matrix.mul_apply]
    exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left (by
      rw [Matrix.sub_apply]; exact dvd_sub (hc' l j) (hc l j)) _
  have h1 := finiteOrderCongruentOne_holds (Fin g ⊕ Fin g) δ M k hM hk hpow hδc
  calc γ' = γ * δ := by rw [hδ, ← Matrix.mul_assoc, hr, Matrix.one_mul]
    _ = γ := by rw [h1, Matrix.mul_one]

private lemma linear_eq_denom_inv_transpose (hInj : ThetaMapInjective)
    (hnz : ThetaVectorNonzero) {M : ℕ} (hM : 3 ≤ M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hcong : CongruentOne M γ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    {A : Matrix (Fin g) (Fin g) ℂ} {h : (Fin g → ℂ) → ℂ}
    (hθ : ∀ z c, thetaFunction M (siegelAction γ τ) (A *ᵥ z) c = h z * thetaFunction M τ z c) :
    A = (siegelActionDenom γ τ)⁻¹ᵀ := by
  have hM2 : 2 ≤ M := by omega
  have hτ' : Siegel (siegelAction γ τ) := (siegelActionSiegel_holds g γ τ hγ hτ).2
  have hprop : ∀ z, ThetaProportional M τ (siegelAction γ τ) z (A *ᵥ z) := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g M (siegelAction γ τ) (A *ᵥ z) hM2 hτ')
    have hz : h z ≠ 0 := by
      intro h0
      apply hc
      simp only [thetaFunctionVector, Pi.zero_apply]
      rw [hθ z c, h0, zero_mul]
    refine ⟨h z, hz, funext fun c => ?_⟩
    simp only [thetaFunctionVector, Pi.smul_apply, smul_eq_mul]
    exact hθ z c
  obtain ⟨Aq, l, c0, hF⟩ := thetaFactorQuadraticOf_holds thetaFunctionDifferentiable_holds hnz
    hInj thetaQuasiPeriodic_holds nowhereZeroExpQuadratic_holds g M τ (siegelAction γ τ) A 0 hM2
    hτ hτ' (by simpa only [add_zero] using hprop)
  obtain ⟨P, Q, S, T, hcong'', hRτ, hR⟩ := integer_matrices_of_transform hInj hM2 hτ hτ' hprop
  set B : Matrix (Fin g) (Fin g) ℂ := (2 * Real.pi * I)⁻¹ • (Aq + Aqᵀ) with hBdef
  have hBsym : B.IsSymm := by
    rw [IsSymm, hBdef, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hlin := linear_part thetaQuasiPeriodic_holds hnz hM2 hτ hτ' hF
  have hlat1 : ∀ j, latticePoint τ (Pi.single j 1) 0 = τ *ᵥ Pi.single j 1 := by
    intro j; rw [latticePoint, castVec_single, castVec_zero, add_zero]
  have hlat2 : ∀ j, latticePoint τ 0 (Pi.single j 1) = Pi.single j 1 := by
    intro j; rw [latticePoint, castVec_single, castVec_zero, mulVec_zero, zero_add]
  have hBP : B * τ = 1 - Aᵀ * P.map (Int.cast : ℤ → ℂ) := by
    refine matrix_ext_single fun j => ?_
    have h := hlin (Pi.single j 1) 0 (fun i => P i j) (fun i => Q i j) (by
      rw [hlat1, mulVec_mulVec, hRτ, add_mulVec, ← mulVec_mulVec, cast_mulVec_single,
        cast_mulVec_single]
      rfl)
    rw [hlat1, mulVec_mulVec, castVec_single] at h
    rw [h, sub_mulVec, one_mulVec, ← mulVec_mulVec, cast_mulVec_single]
  have hBS : B = -(Aᵀ * S.map (Int.cast : ℤ → ℂ)) := by
    refine matrix_ext_single fun j => ?_
    have h := hlin 0 (Pi.single j 1) (fun i => S i j) (fun i => T i j) (by
      rw [hlat2, hR, add_mulVec, ← mulVec_mulVec, cast_mulVec_single, cast_mulVec_single]
      rfl)
    rw [hlat2, castVec_zero, zero_sub] at h
    rw [h, neg_mulVec, ← mulVec_mulVec, cast_mulVec_single]
  obtain ⟨hsymp, hact, hinv⟩ :=
    symplectic_of_relations τ (siegelAction γ τ) A B P Q S T hτ.1 hτ'.1 hBsym hBS hBP hRτ hR
  have heq := eq_of_siegelAction_eq hM hγ hsymp hcong hcong'' hτ hact.symm
  have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
    intro X; ext; simp
  have hden : siegelActionDenom (fromBlocks T (-Q) (-S) P) τ =
      P.map (Int.cast : ℤ → ℂ) - S.map (Int.cast : ℤ → ℂ) * τ := by
    simp only [siegelActionDenom, fromBlocks_map, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    rw [hn, neg_mul, neg_add_eq_sub]
  have hAt : Aᵀ = (siegelActionDenom γ τ)⁻¹ := by
    rw [← heq, hden]
    exact (inv_eq_left_inv hinv).symm
  rw [← hAt, transpose_transpose]

theorem thetaCommonFactorLinear_of_stages (hInj : ThetaMapInjective)
    (hnz : ThetaVectorNonzero) : ThetaCommonFactorLinear := by
  intro g
  refine ⟨3, by norm_num, fun M hM hK γ hγ hcong τ hτ A h hθ => ⟨?_, ?_⟩⟩
  · exact isUnit_iff_ne_zero.2 (siegelActionSiegel_holds g γ τ hγ hτ).1
  · exact linear_eq_denom_inv_transpose hInj hnz (Nat.le_of_dvd hM hK) hγ hcong hτ hθ

end AbcNumberFields.ThetaHeights
