/- Reading edition
Constructs a two-sided polynomial inverse through any prescribed degree by iterating the
nonlinear correction while controlling coefficient growth in a multiplicative filtration.
-/

import P.Arithmetic.W.WittSubstitutionInterfaceStatements

noncomputable section

namespace ArithmeticCore.FixedDegree2

open MvPolynomial
open scoped Pointwise

variable {A ι : Type} [CommRing A]

private def degreeIdeal (n : ℕ) : Ideal (MvPolynomial ι A) where
  carrier := {p | ∀ a ∈ p.support, n ≤ a.degree}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq a ha
    classical
    rcases Finset.mem_union.1 (support_add ha) with h | h
    exacts [hp a h, hq a h]
  smul_mem' := by
    intro r p hp a ha
    classical
    obtain ⟨b, -, d, hd, rfl⟩ := Finset.mem_add.1 (support_mul r p ha)
    rw [map_add]
    exact (hp d hd).trans (Nat.le_add_left _ _)

private theorem mem_degreeIdeal_zero (p : MvPolynomial ι A) : p ∈ degreeIdeal 0 :=
  fun _ _ => Nat.zero_le _

private theorem degreeIdeal_antitone {m n : ℕ} (h : m ≤ n) :
    (degreeIdeal n : Ideal (MvPolynomial ι A)) ≤ degreeIdeal m :=
  fun _ hp a ha => h.trans (hp a ha)

private theorem mul_mem_degreeIdeal {m n : ℕ} {p q : MvPolynomial ι A} (hp : p ∈ degreeIdeal m)
    (hq : q ∈ degreeIdeal n) : p * q ∈ degreeIdeal (m + n) := by
  intro a ha
  classical
  obtain ⟨b, hb, d, hd, rfl⟩ := Finset.mem_add.1 (support_mul p q ha)
  rw [map_add]
  exact Nat.add_le_add (hp b hb) (hq d hd)

private theorem X_mem_degreeIdeal_one (j : ι) : (X j : MvPolynomial ι A) ∈ degreeIdeal 1 := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  · rw [← h, Finsupp.degree_single]
  · exact absurd rfl ha

private theorem coeff_eq_zero_of_mem_degreeIdeal {n : ℕ} {p : MvPolynomial ι A}
    (hp : p ∈ degreeIdeal n) {a : ι →₀ ℕ} (ha : a.degree < n) : p.coeff a = 0 :=
  notMem_support_iff.1 fun h => absurd (hp a h) (by omega)

private theorem mul_sub_mul_mem_degreeIdeal {n α β : ℕ} {x x' y y' : MvPolynomial ι A}
    (hy : y ∈ degreeIdeal β) (hx' : x' ∈ degreeIdeal α) (hx : x - x' ∈ degreeIdeal (n + α - 1))
    (hy' : y - y' ∈ degreeIdeal (n + β - 1)) : x * y - x' * y' ∈ degreeIdeal (n + (α + β) - 1) := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine add_mem (degreeIdeal_antitone ?_ (mul_mem_degreeIdeal hx hy))
    (degreeIdeal_antitone ?_ (mul_mem_degreeIdeal hx' hy')) <;> omega

private theorem pow_mem_degreeIdeal {x : MvPolynomial ι A} (hx : x ∈ degreeIdeal 1) (e : ℕ) :
    x ^ e ∈ degreeIdeal e := by
  induction e with
  | zero => exact mem_degreeIdeal_zero _
  | succ e ih => rw [pow_succ]; exact mul_mem_degreeIdeal ih hx

private theorem pow_sub_pow_mem_degreeIdeal {n : ℕ} {x y : MvPolynomial ι A} (hx : x ∈ degreeIdeal 1)
    (hy : y ∈ degreeIdeal 1) (hxy : x - y ∈ degreeIdeal n) (e : ℕ) :
    x ^ e - y ^ e ∈ degreeIdeal (n + e - 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact mul_sub_mul_mem_degreeIdeal (α := e) (β := 1) hx (pow_mem_degreeIdeal hy e) ih (by simpa using hxy)

private theorem prod_pow_sub_mem_degreeIdeal {n : ℕ} {u v : ι → MvPolynomial ι A} (hu : ∀ i, u i ∈ degreeIdeal 1)
    (hWitness : ∀ i, v i ∈ degreeIdeal 1) (huv : ∀ i, u i - v i ∈ degreeIdeal n) (e : ι → ℕ)
    (s : Finset ι) : (∏ i ∈ s, u i ^ e i) ∈ degreeIdeal (∑ i ∈ s, e i) ∧
      (∏ i ∈ s, u i ^ e i) - ∏ i ∈ s, v i ^ e i ∈ degreeIdeal (n + ∑ i ∈ s, e i - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using mem_degreeIdeal_zero 1, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨mul_mem_degreeIdeal (pow_mem_degreeIdeal (hu i) _) ih.1,
      mul_sub_mul_mem_degreeIdeal ih.1 (pow_mem_degreeIdeal (hWitness i) _) (pow_sub_pow_mem_degreeIdeal (hu i) (hWitness i) (huv i) _)
        ih.2⟩

private theorem aeval_eq_sum_monomials (u : ι → MvPolynomial ι A) (p : MvPolynomial ι A) :
    aeval u p = ∑ a ∈ p.support, C (p.coeff a) * ∏ i ∈ a.support, u i ^ a i := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]

private theorem aeval_mem_degreeIdeal {k : ℕ} {u : ι → MvPolynomial ι A} (hu : ∀ i, u i ∈ degreeIdeal 1)
    {p : MvPolynomial ι A} (hp : p ∈ degreeIdeal k) : aeval u p ∈ degreeIdeal k := by
  rw [aeval_eq_sum_monomials]
  refine Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _ ?_
  have := (prod_pow_sub_mem_degreeIdeal (n := 0) hu hu (fun i => by simp) a a.support).1
  rw [← Finsupp.degree_apply] at this
  exact degreeIdeal_antitone (hp a ha) this

private theorem aeval_sub_aeval_mem_degreeIdeal {n k : ℕ} {u v : ι → MvPolynomial ι A}
    (hu : ∀ i, u i ∈ degreeIdeal 1) (hWitness : ∀ i, v i ∈ degreeIdeal 1) (huv : ∀ i, u i - v i ∈ degreeIdeal n)
    {p : MvPolynomial ι A} (hp : p ∈ degreeIdeal k) :
    aeval u p - aeval v p ∈ degreeIdeal (n + k - 1) := by
  rw [aeval_eq_sum_monomials, aeval_eq_sum_monomials, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [← mul_sub]
  refine Ideal.mul_mem_left _ _ (degreeIdeal_antitone ?_ (prod_pow_sub_mem_degreeIdeal hu hWitness huv a a.support).2)
  have := hp a ha
  rw [Finsupp.degree_apply] at this
  omega

private theorem aeval_aeval_comp (u v : ι → MvPolynomial ι A) (p : MvPolynomial ι A) :
    aeval u (aeval v p) = aeval (fun j => aeval u (v j)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

section Matrix

variable [Fintype ι]

private def linearSubst (M : Matrix ι ι A) (y : ι → MvPolynomial ι A) (i : ι) :
    MvPolynomial ι A :=
  ∑ j, C (M i j) * y j

private theorem linearSubst_comp (M N : Matrix ι ι A) (y : ι → MvPolynomial ι A) (i : ι) :
    linearSubst M (linearSubst N y) i = linearSubst (M * N) y i := by
  simp only [linearSubst, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

private theorem linearSubst_one [DecidableEq ι] (y : ι → MvPolynomial ι A) (i : ι) :
    linearSubst 1 y i = y i := by
  simp [linearSubst, Matrix.one_apply]

private theorem linearSubst_sub (M : Matrix ι ι A) (y z : ι → MvPolynomial ι A) (i : ι) :
    linearSubst M y i - linearSubst M z i = linearSubst M (fun j => y j - z j) i := by
  simp [linearSubst, mul_sub, Finset.sum_sub_distrib]

private theorem linearSubst_mem_ideal {I : Ideal (MvPolynomial ι A)} (M : Matrix ι ι A)
    {y : ι → MvPolynomial ι A} (hy : ∀ j, y j ∈ I) (i : ι) : linearSubst M y i ∈ I :=
  Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hy j)

private theorem aeval_linearSubst_X (M : Matrix ι ι A) (g : ι → MvPolynomial ι A) (i : ι) :
    aeval g (linearSubst M X i) = linearSubst M g i := by
  simp [linearSubst, algebraMap_eq]

private theorem linearSubst_X_coeff_single (M : Matrix ι ι A) (i j : ι) :
    (linearSubst M X i).coeff (Finsupp.single j 1) = M i j := by
  classical
  simp [linearSubst, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]

private theorem linearSubst_X_coeff_of_degree_ne_one (M : Matrix ι ι A) (i : ι) {a : ι →₀ ℕ}
    (ha : a.degree ≠ 1) : (linearSubst M X i).coeff a = 0 := by
  classical
  simp only [linearSubst, coeff_sum, coeff_C_mul, coeff_X]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl : Finsupp.single l 1 ≠ a := fun e => ha (by rw [← e, Finsupp.degree_single])
  simp [hl]

private def linearPart (h : ι → MvPolynomial ι A) : Matrix ι ι A :=
  Matrix.of fun i j => (h i).coeff (Finsupp.single j 1)

private def nonlinearPart (h : ι → MvPolynomial ι A) (i : ι) : MvPolynomial ι A :=
  h i - linearSubst (linearPart h) X i

private theorem eq_linear_add_nonlinear (h : ι → MvPolynomial ι A) (i : ι) :
    h i = linearSubst (linearPart h) X i + nonlinearPart h i := by
  simp [nonlinearPart]

private theorem nonlinearPart_mem_degreeIdeal_two {h : ι → MvPolynomial ι A} (h0 : ∀ i, (h i).coeff 0 = 0) (i : ι) :
    nonlinearPart h i ∈ degreeIdeal 2 := by
  intro a ha
  by_contra hlt
  rw [mem_support_iff] at ha
  apply ha
  rcases (by omega : a.degree = 0 ∨ a.degree = 1) with hd | hd
  · rw [Finsupp.degree_eq_zero_iff] at hd
    subst hd
    rw [nonlinearPart, coeff_sub, h0, linearSubst_X_coeff_of_degree_ne_one _ _ (by simp), sub_zero]
  · have hmem : a ∈ {d : ι →₀ ℕ | d.degree = 1} := hd
    rw [← Finsupp.range_single_one] at hmem
    obtain ⟨l, rfl⟩ := hmem
    rw [nonlinearPart, coeff_sub, linearSubst_X_coeff_single, linearPart, Matrix.of_apply, sub_self]

end Matrix

private def isControlled (Φ : ℕ → AddSubgroup A) (c k : ℕ) (f : MvPolynomial ι A) : Prop :=
  f ∈ degreeIdeal k ∧ ∀ a, f.coeff a ∈ Φ (3 * c * a.degree - 2 * c * k)

private theorem weight_sub_add_split {c k l d e : ℕ} (hk : k ≤ d) (hl : l ≤ e) :
    3 * c * (d + e) - 2 * c * (k + l) = (3 * c * d - 2 * c * k) + (3 * c * e - 2 * c * l) := by
  have h1 : c * k ≤ c * d := Nat.mul_le_mul_left c hk
  have h2 : c * l ≤ c * e := Nat.mul_le_mul_left c hl
  have e1 : 3 * c * (d + e) = 3 * (c * d) + 3 * (c * e) := by ring
  have e2 : 2 * c * (k + l) = 2 * (c * k) + 2 * (c * l) := by ring
  have hAssocD : 3 * c * d = 3 * (c * d) := by ring
  have hAssocK : 2 * c * k = 2 * (c * k) := by ring
  have hAssocE : 3 * c * e = 3 * (c * e) := by ring
  have hAssocL : 2 * c * l = 2 * (c * l) := by ring
  rw [e1, e2, hAssocD, hAssocK, hAssocE, hAssocL]
  omega

private theorem weight_shift_le_of_two_le {c d e : ℕ} (he : 2 ≤ e) (hed : e ≤ d) :
    c + (3 * c * d - 2 * c * e) ≤ 3 * c * d - 3 * c := by
  have h1 : c * 2 ≤ c * e := Nat.mul_le_mul_left c he
  have h2 : c * e ≤ c * d := Nat.mul_le_mul_left c hed
  have e1 : 3 * c * d = 3 * (c * d) := by ring
  have e2 : 2 * c * e = 2 * (c * e) := by ring
  rw [e1, e2]
  omega

private theorem weight_shift_le_of_one_le {c d : ℕ} (hd : 1 ≤ d) :
    c + (3 * c * d - 3 * c) ≤ 3 * c * d - 2 * c * 1 := by
  have h1 : c * 1 ≤ c * d := Nat.mul_le_mul_left c hd
  have e1 : 3 * c * d = 3 * (c * d) := by ring
  rw [e1]
  omega

section Bounds

variable {Φ : ℕ → AddSubgroup A} {c : ℕ} (hmono : Monotone Φ) (h1 : (1 : A) ∈ Φ 0)
  (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
include hmul

private theorem isControlled.mul {k l : ℕ} {f g : MvPolynomial ι A} (hf : isControlled Φ c k f)
    (hg : isControlled Φ c l g) : isControlled Φ c (k + l) (f * g) := by
  refine ⟨mul_mem_degreeIdeal hf.1 hg.1, fun a => ?_⟩
  classical
  rw [coeff_mul]
  refine AddSubgroup.sum_mem _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases hx1 : x.1 ∈ f.support
  swap
  · rw [notMem_support_iff.1 hx1, zero_mul]; exact zero_mem _
  by_cases hx2 : x.2 ∈ g.support
  swap
  · rw [notMem_support_iff.1 hx2, mul_zero]; exact zero_mem _
  have hd : x.1.degree + x.2.degree = a.degree := by rw [← hx, map_add]
  have := hmul _ _ _ _ (hf.2 x.1) (hg.2 x.2)
  rwa [← weight_sub_add_split (hf.1 _ hx1) (hg.1 _ hx2), hd] at this

include h1 in
private theorem isControlled.prod_pow2 {u : ι → MvPolynomial ι A}
    (hu : ∀ i, isControlled Φ c 1 (u i)) (e : ι → ℕ) (s : Finset ι) :
    isControlled Φ c (∑ i ∈ s, e i) (∏ i ∈ s, u i ^ e i) := by
  classical
  have hOne : isControlled Φ c 0 (1 : MvPolynomial ι A) := by
    refine ⟨mem_degreeIdeal_zero 1, fun a => ?_⟩
    rw [coeff_one]
    split_ifs with ha
    · subst ha; simpa using h1
    · exact zero_mem _
  have hPow : ∀ i n, isControlled Φ c n (u i ^ n) := by
    intro i n
    induction n with
    | zero => simpa using hOne
    | succ n ih => rw [pow_succ]; exact isControlled.mul hmul ih (hu i)
  induction s using Finset.induction_on with
  | empty => simpa using hOne
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact isControlled.mul hmul (hPow i _) ih

variable [Fintype ι] {h : ι → MvPolynomial ι A} (h0 : ∀ i, (h i).coeff 0 = 0)
  (hc : ∀ i a, (h i).coeff a ∈ Φ c)

omit hmul in
include h0 hc in
private theorem nonlinearPart_coeff_mem (j : ι) (b : ι →₀ ℕ) : (nonlinearPart h j).coeff b ∈ Φ c := by
  by_cases hb : b ∈ (nonlinearPart h j).support
  · have := nonlinearPart_mem_degreeIdeal_two h0 j b hb
    rw [nonlinearPart, coeff_sub, linearSubst_X_coeff_of_degree_ne_one _ _ (by omega), sub_zero]
    exact hc j b
  · rw [notMem_support_iff.1 hb]; exact zero_mem _

include hmono h1 h0 hc in
private theorem X_sub_aeval_nonlinear_coeff_mem {g : ι → MvPolynomial ι A}
    (hg : ∀ i, isControlled Φ c 1 (g i)) (j : ι) (a : ι →₀ ℕ) :
    (X j - aeval g (nonlinearPart h j)).coeff a ∈ Φ (3 * c * a.degree - 3 * c) := by
  classical
  rw [coeff_sub]
  refine sub_mem ?_ ?_
  · rw [coeff_X]
    split_ifs with ha
    · subst ha; simpa using h1
    · exact zero_mem _
  · rw [aeval_eq_sum_monomials, coeff_sum]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    rw [coeff_C_mul]
    have hb2 := nonlinearPart_mem_degreeIdeal_two h0 j b hb
    have hP := isControlled.prod_pow2 h1 hmul hg b b.support
    rw [← Finsupp.degree_apply] at hP
    by_cases ha : a ∈ (∏ i ∈ b.support, g i ^ b i).support
    · exact hmono (weight_shift_le_of_two_le hb2 (hP.1 a ha))
        (hmul _ _ _ _ (nonlinearPart_coeff_mem h0 hc j b) (hP.2 a))
    · rw [notMem_support_iff.1 ha, mul_zero]; exact zero_mem _

private def inverseStep (h : ι → MvPolynomial ι A) (B : Matrix ι ι A) (g : ι → MvPolynomial ι A)
    (i : ι) : MvPolynomial ι A :=
  linearSubst B (fun j => X j - aeval g (nonlinearPart h j)) i

include hmono h1 h0 hc in
private theorem inverseStep_controlled {B : Matrix ι ι A} (hB : ∀ i j, B i j ∈ Φ c)
    {g : ι → MvPolynomial ι A} (hg : ∀ i, isControlled Φ c 1 (g i)) (i : ι) :
    isControlled Φ c 1 (inverseStep h B g i) := by
  have hDegMem : inverseStep h B g i ∈ degreeIdeal 1 :=
    linearSubst_mem_ideal B (fun j => sub_mem (X_mem_degreeIdeal_one j) (degreeIdeal_antitone (by norm_num)
      (aeval_mem_degreeIdeal (fun l => (hg l).1) (nonlinearPart_mem_degreeIdeal_two h0 j)))) i
  refine ⟨hDegMem, fun a => ?_⟩
  by_cases ha : a ∈ (inverseStep h B g i).support
  · have hd := hDegMem a ha
    rw [inverseStep, linearSubst, coeff_sum]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    rw [coeff_C_mul]
    exact hmono (weight_shift_le_of_one_le hd)
      (hmul _ _ _ _ (hB i j) (X_sub_aeval_nonlinear_coeff_mem hmono h1 hmul h0 hc hg j a))
  · rw [notMem_support_iff.1 ha]; exact zero_mem _

include hmono h1 h0 hc in
private theorem inverseStep_iterate_converges {B : Matrix ι ι A} (hB : ∀ i j, B i j ∈ Φ c) (n : ℕ) :
    (∀ i, isControlled Φ c 1 ((inverseStep h B)^[n] 0 i)) ∧
      ∀ i, (inverseStep h B)^[n + 1] 0 i - (inverseStep h B)^[n] 0 i ∈ degreeIdeal (n + 1) := by
  induction n with
  | zero =>
    have hz : ∀ i, isControlled Φ c 1 ((0 : ι → MvPolynomial ι A) i) :=
      fun i => ⟨zero_mem _, fun a => by simp⟩
    refine ⟨hz, fun i => ?_⟩
    simpa using (inverseStep_controlled hmono h1 hmul h0 hc hB hz i).1
  | succ n ih =>
    obtain ⟨ihb, hdiff⟩ := ih
    have hs : (inverseStep h B)^[n + 1] 0 = inverseStep h B ((inverseStep h B)^[n] 0) :=
      Function.iterate_succ_apply' _ _ _
    rw [Function.iterate_succ_apply' _ (n + 1), hs]
    rw [hs] at hdiff
    generalize (inverseStep h B)^[n] 0 = s at ihb hdiff ⊢
    have hb := inverseStep_controlled hmono h1 hmul h0 hc hB ihb
    refine ⟨hb, fun i => ?_⟩
    rw [inverseStep, inverseStep, linearSubst_sub]
    refine linearSubst_mem_ideal B (fun j => ?_) i
    have := aeval_sub_aeval_mem_degreeIdeal (fun l => (hb l).1) (fun l => (ihb l).1) hdiff
      (nonlinearPart_mem_degreeIdeal_two h0 j)
    have e : X j - aeval (inverseStep h B s) (nonlinearPart h j) - (X j - aeval s (nonlinearPart h j)) =
        -(aeval (inverseStep h B s) (nonlinearPart h j) - aeval s (nonlinearPart h j)) := by ring
    rw [e]
    exact neg_mem (degreeIdeal_antitone (by omega) this)

end Bounds

private theorem exists_controlled_formal_inverse [Fintype ι] [DecidableEq ι] (Φ : ℕ → AddSubgroup A) (c t : ℕ)
    (h : ι → MvPolynomial ι A) (B : Matrix ι ι A) (hmono : Monotone Φ) (h1 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) (h0 : ∀ i, (h i).coeff 0 = 0)
    (hc : ∀ i a, (h i).coeff a ∈ Φ c) (hB : ∀ i j, B i j ∈ Φ c) (hLeftInv11 : B * linearPart h = 1) :
    ∃ g : ι → MvPolynomial ι A, (∀ i, isControlled Φ c 1 (g i)) ∧
      (∀ i, aeval g (h i) - X i ∈ degreeIdeal (t + 1)) ∧
      ∀ i, g i - linearSubst B X i ∈ degreeIdeal 2 := by
  have hLinMul : linearPart h * B = 1 := mul_eq_one_comm.1 hLeftInv11
  obtain ⟨hbs, hdiff⟩ := inverseStep_iterate_converges hmono h1 hmul h0 hc hB t
  refine ⟨(inverseStep h B)^[t + 1] 0, (inverseStep_iterate_converges hmono h1 hmul h0 hc hB (t + 1)).1, ?_⟩
  rw [Function.iterate_succ_apply'] at hdiff ⊢
  generalize (inverseStep h B)^[t] 0 = s at hbs hdiff ⊢
  have hbg := inverseStep_controlled hmono h1 hmul h0 hc hB hbs
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hLinApply : linearSubst (linearPart h) (inverseStep h B s) i = X i - aeval s (nonlinearPart h i) := by
      rw [show inverseStep h B s = linearSubst B (fun j => X j - aeval s (nonlinearPart h j)) from rfl,
        linearSubst_comp, hLinMul, linearSubst_one]
    rw [eq_linear_add_nonlinear h i, map_add, aeval_linearSubst_X, hLinApply]
    have := aeval_sub_aeval_mem_degreeIdeal (fun l => (hbg l).1) (fun l => (hbs l).1) hdiff
      (nonlinearPart_mem_degreeIdeal_two h0 i)
    have e : X i - aeval s (nonlinearPart h i) + aeval (inverseStep h B s) (nonlinearPart h i) - X i =
        aeval (inverseStep h B s) (nonlinearPart h i) - aeval s (nonlinearPart h i) := by ring
    rw [e]
    exact degreeIdeal_antitone (by omega) this
  · rw [inverseStep, linearSubst_sub]
    refine linearSubst_mem_ideal B (fun j => ?_) i
    rw [sub_sub_cancel_left]
    exact neg_mem (aeval_mem_degreeIdeal (fun l => (hbs l).1) (nonlinearPart_mem_degreeIdeal_two h0 j))

theorem formal_inverse_bound : FormalInverseWithGrowth := by
  intro A ι _ _ _ Φ c t h B hmono h1 hmul hh hB hLeftInv11
  have h0 : ∀ i, (h i).coeff 0 = 0 := fun i => (hh i).1
  have hc : ∀ i a, (h i).coeff a ∈ Φ c := fun i => (hh i).2
  have hMulLin : B * linearPart h = 1 := hLeftInv11
  obtain ⟨g, hgb, hG1, hG2⟩ := exists_controlled_formal_inverse Φ c t h B hmono h1 hmul h0 hc hB hMulLin
  have hLinG : linearPart g = B := by
    ext i j
    have := coeff_eq_zero_of_mem_degreeIdeal (hG2 i) (a := Finsupp.single j 1) (by simp)
    rw [coeff_sub, linearSubst_X_coeff_single, sub_eq_zero] at this
    exact this
  have hg0 : ∀ i, (g i).coeff 0 = 0 := fun i => coeff_eq_zero_of_mem_degreeIdeal (hgb i).1 (by simp)
  obtain ⟨k, hK, hgk, -⟩ := exists_controlled_formal_inverse (fun _ => (⊤ : AddSubgroup A)) 0 t g (linearPart h)
    (fun _ _ _ => le_rfl) (AddSubgroup.mem_top 1) (fun _ _ _ _ _ _ => AddSubgroup.mem_top _) hg0
    (fun _ _ => AddSubgroup.mem_top _) (fun _ _ => AddSubgroup.mem_top _)
    (by rw [hLinG]; exact mul_eq_one_comm.1 hMulLin)
  have hg1 : ∀ i, g i ∈ degreeIdeal 1 := fun i => (hgb i).1
  have hKMem : ∀ i, k i ∈ degreeIdeal 1 := fun i => (hK i).1
  have hHMem : ∀ i, h i ∈ degreeIdeal 1 := by
    intro i a ha
    by_contra hlt
    have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by omega)
    subst ha0
    exact (mem_support_iff.1 ha) (h0 i)
  have hhk : ∀ i, h i - k i ∈ degreeIdeal (t + 1) := by
    intro i
    have hEvalMem : ∀ j, aeval k (g j) ∈ degreeIdeal 1 := fun j => aeval_mem_degreeIdeal hKMem (hg1 j)
    have e1 := aeval_sub_aeval_mem_degreeIdeal hEvalMem X_mem_degreeIdeal_one hgk (hHMem i)
    rw [aeval_X_left_apply, ← aeval_aeval_comp] at e1
    have e2 := aeval_mem_degreeIdeal hKMem (hG1 i)
    rw [map_sub, aeval_X] at e2
    have := sub_mem e2 e1
    rw [sub_sub_sub_cancel_left] at this
    simpa using this
  refine ⟨g, fun i => ⟨hg0 i, fun a => hmono (Nat.sub_le _ _) ((hgb i).2 a),
    fun a ha => hG1 i a ha, fun a ha => ?_⟩⟩
  have hExpEqPow2 := aeval_sub_aeval_mem_degreeIdeal hHMem hKMem hhk (hg1 i)
  have := add_mem hExpEqPow2 (hgk i)
  rw [sub_add_sub_cancel] at this
  exact (by simpa using this : _ ∈ degreeIdeal (t + 1)) a ha

end ArithmeticCore.FixedDegree2
