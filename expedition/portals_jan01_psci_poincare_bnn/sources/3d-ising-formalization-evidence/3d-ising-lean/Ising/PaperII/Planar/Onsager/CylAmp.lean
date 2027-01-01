import Ising.PaperII.Planar.Onsager.Definitions

set_option autoImplicit false

/-!
# Onsager's formula: the transfer matrix of the cylinder in the flip basis (stage P2U)

The partition function of the cylinder is written as an iterated sum over the rows
(`p2U_rowIter`, `p2U_Zcyl_eq_sum`). A row function is expanded in the characters
`χ_A(S) = (-1)^{|A ∩ S|}` of the group of subsets of `Fin n` (`p2U_chi`, `p2U_ft`). In this basis

* the row weight `exp(K₁ Σ_j σ_j σ_{j+1})` acts as the matrix `p2U_D` (`p2U_ft_D`);
* the link `exp(K₂ Σ_j σ_j σ'_j)` acts as `(2 cosh K₂)^n p2U_T` (`p2U_ft_link`);
* the sum over a free end selects the coefficient of `χ_∅` (`p2U_sum_ft`).

The result is `p2U_cyl_amp_aux`.
-/

open Finset Matrix

namespace Ising3D

noncomputable section

/-! ### The sum over the rows -/

/-- The partial partition functions of the cylinder: the sum over the configurations of `m` rows
attached to a row with the fixed configuration `S`, the weight of that row included. -/
def p2U_rowIter (n : ℕ) [NeZero n] (K₁ K₂ : ℝ) : ℕ → Finset (Fin n) → ℝ
  | 0, S => Real.exp (K₁ * p2U_row n S)
  | m + 1, S => Real.exp (K₁ * p2U_row n S) *
      ∑ S', Real.exp (K₂ * p2U_link n S S') * p2U_rowIter n K₁ K₂ m S'

/-- Summation of the weight of the cylinder over all rows but the first. -/
theorem p2U_sum_rows (n : ℕ) [NeZero n] (K₁ K₂ : ℝ) (m : ℕ) (g : Finset (Fin n) → ℝ) :
    ∑ S : Fin (m + 1) → Finset (Fin n), g (S 0) *
        Real.exp (K₁ * ∑ y, p2U_row n (S y) +
          K₂ * ∑ y : Fin m, p2U_link n (S y.castSucc) (S y.succ)) =
      ∑ S, g S * p2U_rowIter n K₁ K₂ m S := by
  induction m generalizing g with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) (Finset (Fin n))).symm.sum_comp]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp [p2U_rowIter]
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ : Fin (m + 2) ↦ Finset (Fin n)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [p2U_rowIter, ← ih fun S' ↦ Real.exp (K₂ * p2U_link n a S'), ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hr : ∑ y : Fin (m + 2), p2U_row n (Fin.cons (α := fun _ ↦ Finset (Fin n)) a S y) =
        p2U_row n a + ∑ y, p2U_row n (S y) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    have hl : ∑ y : Fin (m + 1), p2U_link n
          (Fin.cons (α := fun _ ↦ Finset (Fin n)) a S y.castSucc)
          (Fin.cons (α := fun _ ↦ Finset (Fin n)) a S y.succ) =
        p2U_link n a (S 0) + ∑ y : Fin m, p2U_link n (S y.castSucc) (S y.succ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, ← Fin.succ_castSucc]
    rw [Fin.consEquiv_apply, Fin.cons_zero, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    refine congrArg (fun x ↦ g a * Real.exp x) ?_
    refine (congrArg₂ (fun x y ↦ K₁ * x + K₂ * y) hr hl).trans ?_
    ring

/-- The partition function of the cylinder as the sum over the first row. -/
theorem p2U_Zcyl_eq_sum (n m : ℕ) [NeZero n] (K₁ K₂ : ℝ) :
    p2U_Zcyl n m K₁ K₂ = ∑ S, p2U_rowIter n K₁ K₂ m S := by
  have h := p2U_sum_rows n K₁ K₂ m fun _ ↦ 1
  simp only [one_mul] at h
  exact h

/-! ### The characters -/

/-- The character `χ_A(S) = (-1)^{|A ∩ S|} = ∏_{i ∈ A} σ_i(S)`, written as the product over the
minus spins of `S`. -/
def p2U_chi (n : ℕ) (A S : Finset (Fin n)) : ℂ := ∏ i ∈ S, (spin A i : ℂ)

/-- `χ_∅ = 1`. -/
theorem p2U_chi_empty (n : ℕ) (S : Finset (Fin n)) : p2U_chi n ∅ S = 1 := by
  simp [p2U_chi, spin]

/-- `χ_{A ∆ {i}}(S) = σ_i(S) χ_A(S)`. -/
theorem p2U_chi_symmDiff (n : ℕ) (A S : Finset (Fin n)) (i : Fin n) :
    p2U_chi n (symmDiff A {i}) S = (spin S i : ℂ) * p2U_chi n A S := by
  have h : ∏ j ∈ S, (spin ({i} : Finset (Fin n)) j : ℂ) = (spin S i : ℂ) := by
    simp only [spin, Finset.mem_singleton]
    by_cases hi : i ∈ S
    · rw [Finset.prod_eq_single_of_mem i hi fun j _ hj ↦ by simp [hj]]
      simp [hi]
    · rw [Finset.prod_eq_one fun j hj ↦ by
        have : j ≠ i := fun e ↦ hi (e ▸ hj)
        simp [this]]
      simp [hi]
  simp only [p2U_chi, spin_symmDiff, Complex.ofReal_mul, Finset.prod_mul_distrib, h]
  ring

/-- The sum over all subsets of a product over the sites factorizes. -/
theorem p2U_sum_subsets (n : ℕ) (f g : Fin n → ℂ) :
    ∑ S : Finset (Fin n), ∏ i, (if i ∈ S then f i else g i) = ∏ i, (f i + g i) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_ite]
  congr 1
  · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext i
    simp
  · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext i
    simp

/-- The character as a product over all sites. -/
theorem p2U_chi_eq_prod (n : ℕ) (A S : Finset (Fin n)) :
    p2U_chi n A S = ∏ i, if i ∈ S then (spin A i : ℂ) else 1 := by
  rw [p2U_chi, Finset.prod_ite_mem, Finset.univ_inter]

/-- Orthogonality to the constants: `Σ_S χ_A(S) = 2^n δ_{A, ∅}`. -/
theorem p2U_sum_chi (n : ℕ) (A : Finset (Fin n)) :
    ∑ S, p2U_chi n A S = if A = ∅ then 2 ^ n else 0 := by
  simp only [p2U_chi_eq_prod]
  rw [p2U_sum_subsets]
  split_ifs with h
  · subst h
    simp [spin, one_add_one_eq_two]
  · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [spin, hi]

/-- The link between two rows in the basis of characters:
`Σ_{S'} exp(K₂ Σ_j σ_j σ'_j) χ_A(S') = (2 cosh K₂)^n tanh(K₂)^{|A|} χ_A(S)`. -/
theorem p2U_sum_link_chi (n : ℕ) (K₂ : ℝ) (A S : Finset (Fin n)) :
    ∑ S', (Real.exp (K₂ * p2U_link n S S') : ℂ) * p2U_chi n A S' =
      (2 * (Real.cosh K₂ : ℂ)) ^ n * ((Real.tanh K₂ : ℂ) ^ A.card * p2U_chi n A S) := by
  have h1 : ∀ S' : Finset (Fin n), (Real.exp (K₂ * p2U_link n S S') : ℂ) * p2U_chi n A S' =
      ∏ i, if i ∈ S' then (Real.exp (-(K₂ * spin S i)) : ℂ) * (spin A i : ℂ)
        else (Real.exp (K₂ * spin S i) : ℂ) := by
    intro S'
    rw [p2U_chi_eq_prod, p2U_link, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S'
    · simp [hi, spin]
    · simp [hi, spin]
  have h2 : (Real.tanh K₂ : ℂ) ^ A.card = ∏ i, if i ∈ A then (Real.tanh K₂ : ℂ) else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have h3 : (2 * (Real.cosh K₂ : ℂ)) ^ n = ∏ _i : Fin n, 2 * (Real.cosh K₂ : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun S' _ ↦ h1 S', p2U_sum_subsets, h2, h3, p2U_chi_eq_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hc : Real.cosh K₂ ≠ 0 := (Real.cosh_pos K₂).ne'
  have ht : Real.cosh K₂ * Real.tanh K₂ = Real.sinh K₂ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  have e1 := Real.cosh_add_sinh K₂
  have e2 := Real.cosh_sub_sinh K₂
  by_cases hA : i ∈ A <;> by_cases hS : i ∈ S <;>
    simp only [spin, hA, hS, ↓reduceIte, mul_neg, mul_one, neg_neg] <;> norm_cast <;> push_cast
  · linear_combination e1 - e2 + 2 * ht
  · linear_combination e2 - e1 - 2 * ht
  · linear_combination -e1 - e2
  · linear_combination -e1 - e2

/-! ### The expansion in characters -/

/-- The row function with the coefficients `M_{A, ∅}`: `S ↦ Σ_A M_{A, ∅} χ_A(S)`. -/
def p2U_ft (n : ℕ) (M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ) (S : Finset (Fin n)) : ℂ :=
  ∑ A, M A ∅ * p2U_chi n A S

/-- The unit matrix gives the constant function `1`. -/
theorem p2U_ft_one (n : ℕ) (S : Finset (Fin n)) : p2U_ft n 1 S = 1 := by
  simp [p2U_ft, Matrix.one_apply, p2U_chi_empty]

/-- The operator `X_i` is the multiplication by `σ_i`. -/
theorem p2U_ft_X (n : ℕ) (i : Fin n) (M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ)
    (S : Finset (Fin n)) : p2U_ft n (cubAT_X ℂ n i * M) S = (spin S i : ℂ) * p2U_ft n M S := by
  have hinv : Function.Involutive fun A : Finset (Fin n) ↦ symmDiff A {i} := fun A ↦
    symmDiff_symmDiff_cancel_right _ _
  have h : ∀ A, (cubAT_X ℂ n i * M) A ∅ = M (symmDiff A {i}) ∅ := by
    intro A
    rw [Matrix.mul_apply, Finset.sum_eq_single (symmDiff A {i})]
    · simp [cubAT_X, symmDiff_symmDiff_cancel_right]
    · intro B _ hB
      have : A ≠ symmDiff B {i} := fun e ↦ hB (by rw [e, symmDiff_symmDiff_cancel_right])
      simp [cubAT_X, this]
    · simp
  rw [p2U_ft, ← Equiv.sum_comp hinv.toPerm, p2U_ft, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Function.Involutive.coe_toPerm, h, symmDiff_symmDiff_cancel_right, p2U_chi_symmDiff]
  ring

/-- The bond factor `cosh K₁ + sinh K₁ X_j X_{j+1}` is the multiplication by
`exp(K₁ σ_j σ_{j+1})`. -/
theorem p2U_ft_bond (n : ℕ) [NeZero n] (K₁ : ℝ) (j : Fin n)
    (M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ) (S : Finset (Fin n)) :
    p2U_ft n (((Real.cosh K₁ : ℂ) • (1 : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ) +
        (Real.sinh K₁ : ℂ) • p2U_J n j) * M) S =
      (Real.exp (K₁ * (spin S j * spin S (j + 1))) : ℂ) * p2U_ft n M S := by
  have h1 : p2U_ft n (((Real.cosh K₁ : ℂ) • (1 : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ) +
        (Real.sinh K₁ : ℂ) • p2U_J n j) * M) S =
      (Real.cosh K₁ : ℂ) * p2U_ft n M S + (Real.sinh K₁ : ℂ) * p2U_ft n (p2U_J n j * M) S := by
    simp only [p2U_ft, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [h1, p2U_J, Matrix.mul_assoc, p2U_ft_X, p2U_ft_X]
  have e1 := Real.cosh_add_sinh K₁
  have e2 := Real.cosh_sub_sinh K₁
  have h2 : Real.exp (K₁ * (spin S j * spin S (j + 1))) =
      Real.cosh K₁ + Real.sinh K₁ * (spin S j * spin S (j + 1)) := by
    rcases spin_eq_one_or_neg_one S j with h | h <;>
      rcases spin_eq_one_or_neg_one S (j + 1) with h' | h' <;> rw [h, h'] <;> norm_num <;>
      linarith
  rw [h2]
  push_cast
  ring

/-- The matrix `D` is the multiplication by the row weight `exp(K₁ Σ_j σ_j σ_{j+1})`. -/
theorem p2U_ft_D (n : ℕ) [NeZero n] (K₁ : ℝ) (M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ)
    (S : Finset (Fin n)) :
    p2U_ft n (p2U_D n K₁ * M) S = (Real.exp (K₁ * p2U_row n S) : ℂ) * p2U_ft n M S := by
  have h : ∀ l : List (Fin n), p2U_ft n ((l.map fun j ↦
      (Real.cosh K₁ : ℂ) • (1 : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ) +
        (Real.sinh K₁ : ℂ) • p2U_J n j).prod * M) S =
      (Real.exp (K₁ * (l.map fun j ↦ spin S j * spin S (j + 1)).sum) : ℂ) * p2U_ft n M S := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, p2U_ft_bond, ih, List.map_cons,
        List.sum_cons, mul_add, Real.exp_add, Complex.ofReal_mul, mul_assoc]
  rw [p2U_D, h, p2U_row, ← List.ofFn_eq_map, List.sum_ofFn]

/-- The link between two rows is `(2 cosh K₂)^n T`. -/
theorem p2U_ft_link (n : ℕ) (K₂ : ℝ) (M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ)
    (S : Finset (Fin n)) :
    ∑ S', (Real.exp (K₂ * p2U_link n S S') : ℂ) * p2U_ft n M S' =
      (2 * (Real.cosh K₂ : ℂ)) ^ n * p2U_ft n (p2U_T n K₂ * M) S := by
  simp only [p2U_ft, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [p2U_T, cubAT_cPowN, Matrix.diagonal_mul]
  have h := p2U_sum_link_chi n K₂ A S
  calc ∑ S', (Real.exp (K₂ * p2U_link n S S') : ℂ) * (M A ∅ * p2U_chi n A S') =
      M A ∅ * ∑ S', (Real.exp (K₂ * p2U_link n S S') : ℂ) * p2U_chi n A S' := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S' _ ↦ by ring
    _ = _ := by
        rw [h]
        ring

/-- A free end: `Σ_S Σ_A M_{A, ∅} χ_A(S) = 2^n M_{∅, ∅}`. -/
theorem p2U_sum_ft (n : ℕ) (M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ) :
    ∑ S, p2U_ft n M S = 2 ^ n * M ∅ ∅ := by
  simp only [p2U_ft]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, p2U_sum_chi, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  ring

/-- The partial partition functions in the basis of characters. -/
theorem p2U_rowIter_eq (n : ℕ) [NeZero n] (K₁ K₂ : ℝ) (m : ℕ) (S : Finset (Fin n)) :
    (p2U_rowIter n K₁ K₂ m S : ℂ) = (2 * (Real.cosh K₂ : ℂ)) ^ (n * m) *
      p2U_ft n (p2U_D n K₁ * (p2U_T n K₂ * p2U_D n K₁) ^ m) S := by
  induction m generalizing S with
  | zero => rw [p2U_rowIter, p2U_ft_D, pow_zero, p2U_ft_one, mul_zero, pow_zero, one_mul, mul_one]
  | succ m ih =>
    rw [p2U_rowIter, p2U_ft_D, pow_succ', Matrix.mul_assoc, Complex.ofReal_mul,
      Complex.ofReal_sum]
    have h : ∑ S', ((Real.exp (K₂ * p2U_link n S S') * p2U_rowIter n K₁ K₂ m S' : ℝ) : ℂ) =
        (2 * (Real.cosh K₂ : ℂ)) ^ (n * m) * ((2 * (Real.cosh K₂ : ℂ)) ^ n *
          p2U_ft n (p2U_T n K₂ * (p2U_D n K₁ * (p2U_T n K₂ * p2U_D n K₁) ^ m)) S) := by
      rw [← p2U_ft_link, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S' _ ↦ ?_
      rw [Complex.ofReal_mul, ih]
      ring
    rw [h, mul_add, mul_one, pow_add]
    ring

/-- `Z_cyl = 2^n (2 cosh K₂)^{nm} ⟨∅| D (T D)^m |∅⟩`. -/
theorem p2U_cyl_amp_aux (n m : ℕ) [NeZero n] (K₁ K₂ : ℝ) :
    (p2U_Zcyl n m K₁ K₂ : ℂ) =
      2 ^ n * (2 * (Real.cosh K₂ : ℂ)) ^ (n * m) * p2U_amp n m K₁ K₂ := by
  rw [p2U_Zcyl_eq_sum, Complex.ofReal_sum, Finset.sum_congr rfl fun S _ ↦
    p2U_rowIter_eq n K₁ K₂ m S, ← Finset.mul_sum, p2U_sum_ft, p2U_amp]
  ring

end

end Ising3D
