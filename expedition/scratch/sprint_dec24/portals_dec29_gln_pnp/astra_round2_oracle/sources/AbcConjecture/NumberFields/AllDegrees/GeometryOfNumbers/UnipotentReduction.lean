import AbcConjecture.NumberFields.AllDegrees.Lattice

namespace AbcNumberFields.DegreeFree
open Matrix

private lemma abs_mul_apply_le {m n o : Type} [Fintype n] {P : Matrix m n ℝ} {Q : Matrix n o ℝ} {c₁ c₂ : ℝ}
    (hP : ∀ i l, |P i l| ≤ c₁) (hQ : ∀ l j, |Q l j| ≤ c₂) (i : m) (j : o) :
    |(P * Q) i j| ≤ Fintype.card n * (c₁ * c₂) := by
  rw [Matrix.mul_apply]
  calc |∑ l, P i l * Q l j| ≤ ∑ l, |P i l * Q l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : n, c₁ * c₂ := by
        gcongr with l
        rw [abs_mul]
        exact mul_le_mul (hP i l) (hQ l j) (abs_nonneg _) ((abs_nonneg _).trans (hP i l))
    _ = Fintype.card n * (c₁ * c₂) := by simp

private lemma det_eq_one_of_isUnitriangular {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ} (h : IsUnitriangular N) :
    N.det = 1 := by
  rw [det_of_isLowerTriangular N (fun i j hij => h.2 i j (by simpa using hij))]
  simp [h.1]

private lemma isUnitriangular_map_intCast {d : ℕ} {U : Matrix (Fin d) (Fin d) ℤ} (h : IsUnitriangular U) :
    IsUnitriangular (U.map (Int.cast : ℤ → ℝ)) :=
  ⟨fun i => by simp [h.1 i], fun i j hij => by simp [h.2 i j hij]⟩

private lemma isUnitriangular_one {d : ℕ} : IsUnitriangular (1 : Matrix (Fin d) (Fin d) ℤ) :=
  ⟨fun i => one_apply_eq i, fun _ _ hij => one_apply_ne hij.ne⟩

private lemma unipotentReduction_of_le_two_pow (k : ℕ) : ∀ d : ℕ, d ≤ 2 ^ k →
    ∀ N : Matrix (Fin d) (Fin d) ℝ, IsUnitriangular N → ∃ U : Matrix (Fin d) (Fin d) ℤ, IsUnitriangular U ∧
      ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ k ∧
        |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ k := by
  induction k with
  | zero =>
    intro d hd N hN
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact ⟨1, isUnitriangular_one, fun i => i.elim0⟩
    obtain rfl : d = 1 := by simp at hd; omega
    have hN1 : N = 1 := by
      ext i j
      rw [Subsingleton.elim i j, hN.1 j, one_apply_eq]
    subst hN1
    refine ⟨1, isUnitriangular_one, fun i j => ?_⟩
    rw [Subsingleton.elim i j]
    simp
  | succ k ih =>
    intro d hd N hN
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact ⟨1, isUnitriangular_one, fun i => i.elim0⟩
    obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, d = a + b ∧ a ≤ 2 ^ k ∧ b ≤ 2 ^ k := by
      rw [pow_succ] at hd
      exact ⟨(d + 1) / 2, d / 2, by omega, by omega, by omega⟩
    obtain ⟨A, hAdef⟩ : ∃ A : Matrix (Fin a) (Fin a) ℝ, A = N.submatrix (Fin.castAdd b) (Fin.castAdd b) := ⟨_, rfl⟩
    obtain ⟨B, hBdef⟩ : ∃ B : Matrix (Fin b) (Fin b) ℝ, B = N.submatrix (Fin.natAdd a) (Fin.natAdd a) := ⟨_, rfl⟩
    obtain ⟨C, hCdef⟩ : ∃ C : Matrix (Fin b) (Fin a) ℝ, C = N.submatrix (Fin.natAdd a) (Fin.castAdd b) := ⟨_, rfl⟩
    have hA : IsUnitriangular A := by
      subst hAdef
      exact ⟨fun i => hN.1 _, fun i j hij => hN.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)⟩
    have hB : IsUnitriangular B := by
      subst hBdef
      exact ⟨fun i => hN.1 _, fun i j hij => hN.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)⟩
    have hNblocks : N = (fromBlocks A 0 C B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      have h : fromBlocks A 0 C B = N.submatrix finSumFinEquiv finSumFinEquiv := by
        ext (p | p) (q | q)
        · simp [hAdef]
        · have := p.isLt
          simp only [fromBlocks_apply₁₂, Matrix.zero_apply, submatrix_apply, finSumFinEquiv_apply_left,
            finSumFinEquiv_apply_right]
          exact (hN.2 _ _ (by rw [Fin.lt_def]; simp; omega)).symm
        · simp [hCdef]
        · simp [hBdef]
      rw [h, submatrix_submatrix]
      simp
    obtain ⟨U₁, hU₁, hT₁⟩ := ih a ha A hA
    obtain ⟨U₂, hU₂, hT₂⟩ := ih b hb B hB
    obtain ⟨T₁, hT₁def⟩ : ∃ T, T = U₁.map (Int.cast : ℤ → ℝ) * A := ⟨_, rfl⟩
    obtain ⟨T₂, hT₂def⟩ : ∃ T, T = U₂.map (Int.cast : ℤ → ℝ) * B := ⟨_, rfl⟩
    rw [← hT₁def] at hT₁
    rw [← hT₂def] at hT₂
    have hdet₁ : IsUnit T₁.det := by
      rw [hT₁def, det_mul, det_eq_one_of_isUnitriangular (isUnitriangular_map_intCast hU₁),
        det_eq_one_of_isUnitriangular hA]
      simp
    have hdet₂ : IsUnit T₂.det := by
      rw [hT₂def, det_mul, det_eq_one_of_isUnitriangular (isUnitriangular_map_intCast hU₂),
        det_eq_one_of_isUnitriangular hB]
      simp
    obtain ⟨Y, hYdef⟩ : ∃ Y, Y = U₂.map (Int.cast : ℤ → ℝ) * C * T₁⁻¹ := ⟨_, rfl⟩
    obtain ⟨W, hWdef⟩ : ∃ W : Matrix (Fin b) (Fin a) ℤ, W = Matrix.of fun i j => round (-Y i j) := ⟨_, rfl⟩
    obtain ⟨Z, hZdef⟩ : ∃ Z, Z = W.map (Int.cast : ℤ → ℝ) + Y := ⟨_, rfl⟩
    have hZ : ∀ i j, |Z i j| ≤ 1 := by
      intro i j
      have h := abs_sub_round (-Y i j)
      rw [abs_sub_comm] at h
      have h' : Z i j = (round (-Y i j) : ℝ) - -Y i j := by
        simp [hZdef, hWdef]
      rw [h']
      linarith
    obtain ⟨V, hVdef⟩ : ∃ V : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ, V = fromBlocks U₁ 0 (W * U₁) U₂ :=
      ⟨_, rfl⟩
    have hWU : (W * U₁).map (Int.cast : ℤ → ℝ) = W.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp [Matrix.mul_apply]
    have hcorner : W.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) * A + U₂.map (Int.cast : ℤ → ℝ) * C = Z * T₁ := by
      rw [hZdef, Matrix.add_mul, hYdef, Matrix.mul_assoc (U₂.map Int.cast * C), nonsing_inv_mul _ hdet₁,
        Matrix.mul_one, hT₁def, Matrix.mul_assoc]
    have hT : V.map (Int.cast : ℤ → ℝ) * fromBlocks A 0 C B = fromBlocks T₁ 0 (Z * T₁) T₂ := by
      rw [hVdef, fromBlocks_map, hWU, fromBlocks_multiply, hcorner, hT₁def, hT₂def]
      simp
    obtain ⟨X, hXdef⟩ : ∃ X, X = fromBlocks T₁⁻¹ 0 (-(T₂⁻¹ * Z)) T₂⁻¹ := ⟨_, rfl⟩
    have hX : X * fromBlocks T₁ 0 (Z * T₁) T₂ = 1 := by
      rw [hXdef, fromBlocks_multiply, nonsing_inv_mul _ hdet₁, nonsing_inv_mul _ hdet₂, Matrix.neg_mul,
        Matrix.mul_assoc]
      simp
    have hd1 : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hd0
    have hle : ∀ c : ℕ, c ≤ a + b → ((c : ℝ) ^ k ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        (Fintype.card (Fin c) : ℝ) * ((c : ℝ) ^ k * 1) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        (Fintype.card (Fin c) : ℝ) * (1 * (c : ℝ) ^ k) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1)) := by
      intro c hc
      have hc' : (c : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hc
      have hpow : (c : ℝ) ^ (k + 1) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hc' _
      refine ⟨(pow_le_pow_left₀ (by positivity) hc' k).trans (pow_le_pow_right₀ hd1 (Nat.le_succ k)), ?_, ?_⟩
      · rw [Fintype.card_fin, mul_one, ← pow_succ']
        exact hpow
      · rw [Fintype.card_fin, one_mul, ← pow_succ']
        exact hpow
    obtain ⟨hla, hla', hla''⟩ := hle a (Nat.le_add_right a b)
    obtain ⟨hlb, hlb', hlb''⟩ := hle b (Nat.le_add_left b a)
    have hbound : ∀ x y, |fromBlocks T₁ 0 (Z * T₁) T₂ x y| ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        |X x y| ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) := by
      rintro (p | p) (q | q)
      · exact ⟨(hT₁ p q).1.trans hla, by simpa [hXdef] using (hT₁ p q).2.trans hla⟩
      · simpa [hXdef] using (by positivity : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1))
      · refine ⟨(abs_mul_apply_le hZ (fun l j => (hT₁ l j).1) p q).trans hla'', ?_⟩
        simp only [hXdef, fromBlocks_apply₂₁, Matrix.neg_apply, abs_neg]
        exact (abs_mul_apply_le (fun i l => (hT₂ i l).2) hZ p q).trans hlb'
      · exact ⟨(hT₂ p q).1.trans hlb, by simpa [hXdef] using (hT₂ p q).2.trans hlb⟩
    refine ⟨V.submatrix finSumFinEquiv.symm finSumFinEquiv.symm, ?_, fun i j => ?_⟩
    · have hdiag : ∀ x, V x x = 1 := by
        rintro (p | p)
        · simp [hVdef, hU₁.1 p]
        · simp [hVdef, hU₂.1 p]
      have hupper : ∀ x y, finSumFinEquiv x < finSumFinEquiv y → V x y = 0 := by
        rintro (p | p) (q | q) h <;> simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h
        · simp [hVdef, hU₁.2 p q (Fin.lt_def.mpr h)]
        · simp [hVdef]
        · have := q.isLt
          omega
        · simp [hVdef, hU₂.2 p q (Fin.lt_def.mpr (by omega))]
      refine ⟨fun i => hdiag _, fun i j hij => hupper _ _ (by simpa using hij)⟩
    · rw [← submatrix_map, hNblocks, submatrix_mul_equiv, hT, inv_submatrix_equiv, inv_eq_left_inv hX]
      exact hbound _ _

theorem unipotentReduction : UnipotentReduction := fun d N hN =>
  unipotentReduction_of_le_two_pow (Nat.clog 2 d) d (Nat.le_pow_clog (by norm_num) d) N hN

end AbcNumberFields.DegreeFree
