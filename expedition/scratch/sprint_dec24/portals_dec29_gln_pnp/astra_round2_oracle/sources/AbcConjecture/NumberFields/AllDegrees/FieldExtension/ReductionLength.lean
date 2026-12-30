import AbcConjecture.NumberFields.AllDegrees.FieldExtension.ReductionLength.UnramifiedElements
import AbcConjecture.NumberFields.AllDegrees.FieldExtension.ReductionLength.RegularMatrixFactor
import AbcConjecture.NumberFields.AllDegrees.FieldExtension.ReductionLength.CharacterBlocks

open scoped Kronecker
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module Matrix RedLength

namespace RedLengthProof

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))

theorem castMatrix_regular_smul_one {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝓞 𝔽) :
    intCastMatrix₂ K (regular ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) = (1 : Matrix ι ι K) ⊗ₖ rhoBar ω c := by
  ext ⟨k, a⟩ ⟨i, j⟩
  by_cases h : k = i
  · subst h
    simp [regular, intCastMatrix₂, rhoBar, Matrix.one_apply]
  · simp [regular, intCastMatrix₂, rhoBar, Matrix.one_apply, h]

theorem regular_toField {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) {ι κ : Type} [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : regular b (toField t) = intCastMatrix₂ ℚ (regular ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [regular, toField, intCastMatrix₂, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, hb, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

theorem res_eq_sum {K : Type} [Field K] (τ : 𝓞 𝔽 →+* K) (x : 𝓞 𝔽) :
    τ x = ∑ l, ((ω.repr x l : ℤ) : K) * τ (ω l) := by
  conv_lhs => rw [← ω.sum_repr x]
  simp [map_sum, zsmul_eq_mul]

theorem charRows_mul_rhoBar {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P] (τ : 𝓞 𝔽 →+* K) (f : ℕ)
    (c : 𝓞 𝔽) : charRows P ω τ f * rhoBar (K := K) ω c =
      diagonal (fun i : Fin f => τ c ^ P ^ (i : ℕ)) * charRows P ω τ f := by
  refine Matrix.ext fun i j => ?_
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [charRows, rhoBar, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← mul_pow, ← map_mul, res_eq_sum ω τ (c * ω j)]
  rw [← iterateFrobenius_def (R := K) (p := P), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RingHom.map_mul (iterateFrobenius K P i), map_intCast, iterateFrobenius_def, mul_comm]

end RedLengthProof

open RedLengthProof in
theorem redLengthOf : RedLengthOf := by
  intro hprime hsc A 𝔽 _ _ ω E hfrob π ι _ S
  classical
  obtain ⟨P, τw⟩ := π
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set τ : 𝓞 𝔽 →+* Kbar P := Pair.res ⟨P, τw⟩ with hτ
  have hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2 := (hprime 𝔽 P).1 τw
  obtain ⟨f, hf0, hf⟩ := exists_card_quot_ker (P : ℕ) τ
  obtain ⟨a, b, ha0, hb0, hτa, hva, hvb, hbker⟩ := exists_cut_elements (P : ℕ) τ hf hP
  obtain ⟨C, hC⟩ := exists_rhoBar_eq_mul (P : ℕ) ω τ hf hbker
  set V := charRows (P : ℕ) ω τ f with hV
  set X := A.red P (E.st.e ι S) with hX
  have smul_le : ∀ c : 𝓞 𝔽, S.map (toField (c • (1 : Matrix ι ι (𝓞 𝔽)))) ≤ S := by
    intro c
    rintro _ ⟨x, hx, rfl⟩
    have e : toField (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [toField, h]
    rw [e, act_smul, act_one]
    exact Submodule.smul_mem _ _ hx
  have smul_eq : ∀ c : 𝓞 𝔽, c ≠ 0 → S.map (toField (c • (1 : Matrix ι ι (𝓞 𝔽)))) = S := by
    intro c hc
    refine le_antisymm (smul_le c) fun x hx => ?_
    have hc' : algebraMap (𝓞 𝔽) 𝔽 c ≠ 0 := by simpa using hc
    have e : toField (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [toField, h]
    refine ⟨(algebraMap (𝓞 𝔽) 𝔽 c)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [e, act_smul, act_one, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have red_img : ∀ c : 𝓞 𝔽, A.red P ((E.st.e ι S).map (intCastMatrix₂ ℚ (regular ω (c • (1 : Matrix ι ι (𝓞 𝔽)))))) =
      A.red P (E.st.e ι (S.map (toField (c • (1 : Matrix ι ι (𝓞 𝔽)))))) := by
    intro c
    rw [E.st.map, regular_toField ω E.b_eq]
  have hstab : ∀ c, Stable X (rhoBar ω c) := by
    intro c
    rw [Stable, ← castMatrix_regular_smul_one]
    refine (A.red_map P _ _).1.trans ?_
    rw [red_img]
    exact (A.red P).monotone (OrderHomClass.mono (E.st.e ι) (smul_le c))
  have colen : ∀ c : 𝓞 𝔽, c ≠ 0 → FiniteLengthSystem.lg X - FiniteLengthSystem.lg (X.map ((1 : Matrix ι ι (Kbar P)) ⊗ₖ rhoBar ω c)) ≤
      (padicValInt P (Algebra.norm ℤ c) : ℝ) * FiniteLengthSystem.lg S := by
    intro c hc
    have h2 := (A.red_map P (regular ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S)).2
    rw [red_img, smul_eq c hc, castMatrix_regular_smul_one] at h2
    have hidx := hsc A 𝔽 ω E P ι S c trivial hc
    have h3 : (A.res P).M.rel X (X.map ((1 : Matrix ι ι (Kbar P)) ⊗ₖ rhoBar ω c)) ≤
        ENNReal.ofReal ((padicValInt P (Algebra.norm ℤ c) : ℝ) * FiniteLengthSystem.lg S) := h2.trans hidx.le
    have hsplit := (A.res P).M.rel_add (A := X) (B := X.map ((1 : Matrix ι ι (Kbar P)) ⊗ₖ rhoBar ω c))
      (C := ⊥) bot_le (hstab c)
    have hlg : FiniteLengthSystem.lg X = ((A.res P).M.rel X (X.map ((1 : Matrix ι ι (Kbar P)) ⊗ₖ rhoBar ω c))).toReal +
        FiniteLengthSystem.lg (X.map ((1 : Matrix ι ι (Kbar P)) ⊗ₖ rhoBar ω c)) := by
      rw [FiniteLengthSystem.lg, hsplit, ENNReal.toReal_add (FiniteLengthSystem.rel_ne_top _ _) (FiniteLengthSystem.rel_ne_top _ _)]
      rfl
    have hnn : 0 ≤ (padicValInt P (Algebra.norm ℤ c) : ℝ) * FiniteLengthSystem.lg S :=
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_le_of_le_ofReal hnn h3]
  have hlgX : FiniteLengthSystem.lg X = (finrank ℚ 𝔽 : ℝ) * FiniteLengthSystem.lg S := by
    rw [hX, A.reduction_length, E.st.lg, Fintype.card_fin]
  have hlgS : 0 ≤ FiniteLengthSystem.lg S := ENNReal.toReal_nonneg
  have hrow : ∀ i : ℕ, FiniteLengthSystem.lg (X.map (rowMat ι (fun j => τ (ω j) ^ (P : ℕ) ^ i))) =
      FiniteLengthSystem.lg (X.map (pairRow ω ⟨P, τw⟩ ι)) := by
    intro i
    induction i with
    | zero =>
      congr 2
      ext k p
      simp [rowMat, pairRow, hτ]
    | succ i ih =>
      rw [← ih, ← hfrob P (rowMat ι (fun j => τ (ω j) ^ (P : ℕ) ^ i)) (E.st.e ι S)]
      congr 2
      ext k p
      simp only [rowMat, Matrix.of_apply, Matrix.map_apply]
      split_ifs <;> simp [pow_succ, pow_mul, (Fact.out : (P : ℕ).Prime).ne_zero]
  set L := FiniteLengthSystem.lg (X.map (pairRow ω ⟨P, τw⟩ ι)) with hL
  let c : Fin f → Fin f → 𝓞 𝔽 := fun i j =>
    if h : i ≠ j then Classical.choose (exists_pow_ne (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h)) else 0
  have hc : ∀ i j, i ≠ j → τ (c i j) ^ (P : ℕ) ^ (i : ℕ) ≠ τ (c i j) ^ (P : ℕ) ^ (j : ℕ) := by
    intro i j h
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (exists_pow_ne (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h))
  have hsum := length_map_kronecker_eq_sum (rhoBar (K := Kbar P) ω) V (fun i r => τ r ^ (P : ℕ) ^ (i : ℕ)) c X hstab
    (charRows_mul_rhoBar ω (P : ℕ) τ f) hc
  have hrows : ∀ i : Fin f, FiniteLengthSystem.lg (X.map (rowMat ι (V i))) = L := fun i => hrow i
  rw [Finset.sum_congr rfl fun i _ => hrows i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hVa : V * rhoBar (K := Kbar P) ω a = 0 := by
    rw [hV, charRows_mul_rhoBar, hτa]
    refine Matrix.ext fun i j => ?_
    simp [zero_pow (pow_ne_zero _ (Fact.out : (P : ℕ).Prime).ne_zero)]
  have hup := length_map_kronecker_add_le V X hVa (hstab a)
  have hca := colen a ha0
  have hlow := length_map_kronecker_le X C V hC
  have hcb := colen b hb0
  have hva' : (padicValInt P (Algebra.norm ℤ a) : ℝ) ≤ f := by exact_mod_cast hva
  have hvb' : (padicValInt P (Algebra.norm ℤ b) : ℝ) + f ≤ finrank ℚ 𝔽 := by exact_mod_cast hvb
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf0
  show FiniteLengthSystem.lg (X.map (pairRow ω ⟨P, τw⟩ ι)) = FiniteLengthSystem.lg S
  rw [← hL]
  have h1 : (f : ℝ) * L ≤ f * FiniteLengthSystem.lg S := by nlinarith
  have h2 : (f : ℝ) * FiniteLengthSystem.lg S ≤ f * L := by nlinarith
  exact le_antisymm (le_of_mul_le_mul_left h1 hf') (le_of_mul_le_mul_left h2 hf')

end AbcNumberFields.DegreeFree
