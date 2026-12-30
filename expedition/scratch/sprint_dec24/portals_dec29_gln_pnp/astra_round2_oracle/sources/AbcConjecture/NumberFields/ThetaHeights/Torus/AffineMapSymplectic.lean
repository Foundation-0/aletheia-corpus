module
public import AbcConjecture.NumberFields.ThetaHeights.Torus.Statement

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
      τ' = siegelAction (fromBlocks T (-Q) (-S) P) τ := by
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
  refine ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩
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

private lemma castVec_sub (p r : Fin g → ℤ) :
    (fun j => (((p - r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) - fun j => (r j : ℂ) := by
  ext; simp

private lemma castVec_single (j : Fin g) :
    (fun i => (((Pi.single j (1 : ℤ) : Fin g → ℤ) i : ℤ) : ℂ)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private lemma castVec_zero : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
  ext; simp

private lemma latticePoint_zero (τ : Matrix (Fin g) (Fin g) ℂ) : latticePoint τ 0 0 = 0 := by
  rw [latticePoint, castVec_zero, mulVec_zero, add_zero]

private lemma latticePoint_add (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    latticePoint τ (p + r) (q + s) = latticePoint τ p q + latticePoint τ r s := by
  simp only [latticePoint, castVec_add, mulVec_add]
  abel

private lemma latticePoint_sub (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    latticePoint τ (p - r) (q - s) = latticePoint τ p q - latticePoint τ r s := by
  simp only [latticePoint, castVec_sub, mulVec_sub]
  abel

private lemma latticePoint_smul (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    latticePoint τ (k • p) (k • q) = (k : ℂ) • latticePoint τ p q := by
  simp only [latticePoint, castVec_smul, mulVec_smul, smul_add]

private lemma lattice_of_torsion {N M : ℕ} (hM : 0 < M) (τ τ' R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ)
    (htors : ∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ torsionPoint τ M p q + b = torsionPoint τ' M p q + (N : ℂ) • latticePoint τ' p' q')
    (p q : Fin g → ℤ) : ∃ p'' q'' : Fin g → ℤ, R *ᵥ latticePoint τ p q =
      latticePoint τ' (p + ((M : ℤ) * N) • p'') (q + ((M : ℤ) * N) • q'') := by
  obtain ⟨p0, q0, h0⟩ := htors 0 0
  have hb : b = (N : ℂ) • latticePoint τ' p0 q0 := by
    rwa [torsionPoint, torsionPoint, latticePoint_zero, latticePoint_zero, smul_zero, mulVec_zero,
      zero_add, zero_add] at h0
  obtain ⟨p', q', h⟩ := htors p q
  refine ⟨p' - p0, q' - q0, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [torsionPoint, mulVec_smul, hb] at h
  have h' : (M : ℂ)⁻¹ • (R *ᵥ latticePoint τ p q) = (M : ℂ)⁻¹ • latticePoint τ' p q +
      (N : ℂ) • (latticePoint τ' p' q' - latticePoint τ' p0 q0) := by
    rw [eq_sub_of_add_eq h, smul_sub]
    abel
  have h'' := congrArg (fun v => (M : ℂ) • v) h'
  simp only [smul_add, smul_smul, mul_inv_cancel₀ hM', one_smul] at h''
  rw [h'', latticePoint_add, latticePoint_smul, latticePoint_sub]
  push_cast
  rfl

private def columnMatrix (v : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => v j i

private lemma columnMatrix_mulVec_single (v : Fin g → Fin g → ℤ) (j : Fin g) :
    (columnMatrix v).map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (v j i : ℂ) := by
  ext i; simp [columnMatrix]

private lemma integer_matrices_of_torsion {N M : ℕ} (hM : 0 < M)
    (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ)
    (htors : ∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ torsionPoint τ M p q + b = torsionPoint τ' M p q + (N : ℂ) • latticePoint τ' p' q') :
    ∃ P Q S T : Matrix (Fin g) (Fin g) ℤ, CongruentOne (M * N) (fromBlocks T (-Q) (-S) P) ∧
      R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ) ∧
      R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ) := by
  choose fp fq hf using lattice_of_torsion hM τ τ' R b htors
  set k : ℤ := (M : ℤ) * N with hk
  refine ⟨columnMatrix fun j => Pi.single j 1 + k • fp (Pi.single j 1) 0,
    columnMatrix fun j => 0 + k • fq (Pi.single j 1) 0,
    columnMatrix fun j => 0 + k • fp 0 (Pi.single j 1),
    columnMatrix fun j => Pi.single j 1 + k • fq 0 (Pi.single j 1), ?_, ?_, ?_⟩
  · have hdvd : ((M * N : ℕ) : ℤ) = k := by rw [hk]; push_cast; rfl
    intro i j
    rw [hdvd]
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

private lemma linear_part (hq : ThetaQuasiPeriodic) (hnz : ThetaVectorNonzeroEven) {N : ℕ}
    (hN : 0 < N) (hN2 : 2 ∣ N) {τ τ' R A : Matrix (Fin g) (Fin g) ℂ} {b l : Fin g → ℂ} {c0 : ℂ}
    (hτ : Siegel τ) (hτ' : Siegel τ')
    (hF : ∀ z, thetaFunctionVector N τ' (R *ᵥ z + b) =
      exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0) • thetaFunctionVector N τ z)
    (p q p' q' : Fin g → ℤ) (hl : R *ᵥ latticePoint τ p q = latticePoint τ' p' q') :
    ((2 * Real.pi * I)⁻¹ • (A + Aᵀ)) *ᵥ latticePoint τ p q =
      (fun j => (p j : ℂ)) - Rᵀ *ᵥ fun j => (p' j : ℂ) := by
  have hN0 : N ≠ 0 := hN.ne'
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
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g N τ z hN hN2 hτ)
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

theorem affineTorusMapSymplecticTwoOf_holds : AffineTorusMapSymplecticTwoOf := by
  intro hq hnz hfac g M τ τ' R b hM _ hτ hτ' hprop htors
  obtain ⟨A, l, c0, hF⟩ := hfac g τ τ' R b hτ hτ' hprop
  obtain ⟨P, Q, S, T, hcong, hRτ, hR⟩ := integer_matrices_of_torsion hM τ τ' R b htors
  set B : Matrix (Fin g) (Fin g) ℂ := (2 * Real.pi * I)⁻¹ • (A + Aᵀ) with hBdef
  have hBsym : B.IsSymm := by
    rw [IsSymm, hBdef, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hlin := linear_part hq hnz two_pos (dvd_refl 2) hτ hτ' hF
  have hlat1 : ∀ j, latticePoint τ (Pi.single j 1) 0 = τ *ᵥ Pi.single j 1 := by
    intro j; rw [latticePoint, castVec_single, castVec_zero, add_zero]
  have hlat2 : ∀ j, latticePoint τ 0 (Pi.single j 1) = Pi.single j 1 := by
    intro j; rw [latticePoint, castVec_single, castVec_zero, mulVec_zero, zero_add]
  have hBP : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ) := by
    refine matrix_ext_single fun j => ?_
    have h := hlin (Pi.single j 1) 0 (fun i => P i j) (fun i => Q i j) (by
      rw [hlat1, mulVec_mulVec, hRτ, add_mulVec, ← mulVec_mulVec, cast_mulVec_single,
        cast_mulVec_single]
      rfl)
    rw [hlat1, mulVec_mulVec, castVec_single] at h
    rw [h, sub_mulVec, one_mulVec, ← mulVec_mulVec, cast_mulVec_single]
  have hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)) := by
    refine matrix_ext_single fun j => ?_
    have h := hlin 0 (Pi.single j 1) (fun i => S i j) (fun i => T i j) (by
      rw [hlat2, hR, add_mulVec, ← mulVec_mulVec, cast_mulVec_single, cast_mulVec_single]
      rfl)
    rw [hlat2, castVec_zero, zero_sub] at h
    rw [h, neg_mulVec, ← mulVec_mulVec, cast_mulVec_single]
  obtain ⟨hsymp, hact⟩ :=
    symplectic_of_relations τ τ' R B P Q S T hτ.1 hτ'.1 hBsym hBS hBP hRτ hR
  exact ⟨_, hsymp, hcong, hact⟩

end AbcNumberFields.ThetaHeights

