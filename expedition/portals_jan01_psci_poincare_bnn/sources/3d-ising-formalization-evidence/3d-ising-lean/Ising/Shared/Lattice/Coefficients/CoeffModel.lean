import Ising.Shared.Lattice.Clusters.TightBox
import Ising.Shared.Analysis.PowerSeries.LogCoeffPowers
import Ising.Shared.Lattice.Coefficients.BoxDigits

/-!
# The coefficient model is correct
-/

namespace Ising3D

/-- A list sum over `List.range n` is the finset sum over `Finset.range n`. -/
theorem list_sum_map_range_eq_finset_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- A sum of a flattened list over `List.range n` is the finset sum of the inner sums. -/
theorem list_sum_flatMap_range_eq_finset_sum {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : ℕ → List M) :
    ((List.range n).flatMap f).sum = ∑ i ∈ Finset.range n, (f i).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- A triply nested list sum over ranges is the triple finset sum. -/
theorem list_sum_flatMap_range_three {M : Type*} [AddCommMonoid M] (p q s : ℕ)
    (f : ℕ → ℕ → ℕ → M) :
    ((List.range p).flatMap fun x ↦ (List.range q).flatMap fun y ↦
      (List.range s).map fun z ↦ f x y z).sum =
      ∑ x ∈ Finset.range p, ∑ y ∈ Finset.range q, ∑ z ∈ Finset.range s, f x y z := by
  simp only [list_sum_flatMap_range_eq_finset_sum, list_sum_map_range_eq_finset_sum]

/-- The total degree of `expo a j k` is `a + j + k`. -/
theorem degree_expo (a j k : ℕ) : (expo a j k).degree = a + j + k := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  rfl

/-- The number of even sub-bond-sets of a box with half-degree exponent `k` is the base-`boxB`
digit of `boxZ` at the exponent `2 k`. -/
theorem card_filter_halfMonomial_box_eq_digitAt (L W W' : ℕ) (k : Fin 3 →₀ ℕ) :
    (((evenSubsets (bonds (box ![L, W, W']))).filter (halfMonomial · = k)).card : ℤ) =
      ((digitAt (boxZ L W W') (boxB L W W') (boxD L W W') (2 * k 0) (2 * k 1) (2 * k 2) :
        ℕ) : ℤ) := by
  have h := coeff_htPolynomial_box_eq_digitAt L W W' (2 • k)
  rw [htPolynomial_eq_expand, MvPolynomial.coeff_expand_smul _ two_ne_zero] at h
  simp only [Finsupp.smul_apply, smul_eq_mul] at h
  rw [← h, halfPoly]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.card_filter,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  split_ifs <;> simp_all

/-- The truncated half-degree polynomial of a box, evaluated at a Kronecker point, is the
Kronecker code `truncCode`. -/
theorem eval_truncHalfPoly_box_eq_truncCode (L W W' a j k B₂ D₂ : ℕ) :
    MvPolynomial.eval ![B₂, B₂ ^ D₂, B₂ ^ (D₂ * D₂)]
        (truncHalfPoly (bonds (box ![L, W, W'])) (expo a j k)) =
      truncCode (boxZ L W W') (boxB L W W') (boxD L W W') a j k B₂ D₂ := by
  classical
  set T := truncHalfPoly (bonds (box ![L, W, W'])) (expo a j k) with hT
  set S : Finset (Fin 3 →₀ ℕ) :=
    (Finset.range (a + 1) ×ˢ Finset.range (j + 1) ×ˢ Finset.range (k + 1)).image
      fun t ↦ expo t.1 t.2.1 t.2.2 with hS
  have heval : MvPolynomial.eval ![B₂, B₂ ^ D₂, B₂ ^ (D₂ * D₂)] T =
      ∑ k' ∈ T.support, T.coeff k' * B₂ ^ kronPos D₂ (k' 0) (k' 1) (k' 2) := by
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, kronPos]
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  have hsub : T.support ⊆ S := by
    intro k' hk'
    rw [MvPolynomial.mem_support_iff, hT, coeff_truncHalfPoly] at hk'
    have hle : k' ≤ expo a j k := by
      by_contra h
      exact hk' (by simp [h])
    rw [hS, Finset.mem_image]
    refine ⟨(k' 0, k' 1, k' 2), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hle 0), Nat.lt_succ_of_le (hle 1), Nat.lt_succ_of_le (hle 2)⟩
    · ext d
      fin_cases d <;> rfl
  have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ ↦ expo t.1 t.2.1 t.2.2)
      (Finset.range (a + 1) ×ˢ Finset.range (j + 1) ×ˢ Finset.range (k + 1) : Finset _) := by
    intro x _ y _ hxy
    have h0 := DFunLike.congr_fun hxy 0
    have h1 := DFunLike.congr_fun hxy 1
    have h2 := DFunLike.congr_fun hxy 2
    exact Prod.ext h0 (Prod.ext h1 h2)
  rw [heval, Finset.sum_subset hsub fun x _ hx ↦ by
      rw [MvPolynomial.notMem_support_iff.1 hx, zero_mul],
    hS, Finset.sum_image hinj, Finset.sum_product, truncCode, list_sum_flatMap_range_three]
  refine Finset.sum_congr rfl fun a' ha' ↦ ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun j' hj' ↦ Finset.sum_congr rfl fun k' hk' ↦ ?_
  rw [Finset.mem_range] at ha' hj' hk'
  change T.coeff (expo a' j' k') * B₂ ^ kronPos D₂ a' j' k' = _
  rw [hT, coeff_truncHalfPoly]
  by_cases h0 : a' + j' + k' = 0
  · obtain ⟨rfl, rfl, rfl⟩ : a' = 0 ∧ j' = 0 ∧ k' = 0 := by omega
    have hz : expo 0 0 0 = 0 := by
      ext d
      fin_cases d <;> rfl
    simp [hz]
  · have hne : expo a' j' k' ≠ 0 := by
      intro hz
      have h0' : a' = 0 := DFunLike.congr_fun hz 0
      have h1' : j' = 0 := DFunLike.congr_fun hz 1
      have h2' : k' = 0 := DFunLike.congr_fun hz 2
      omega
    have hle : expo a' j' k' ≤ expo a j k := fun d ↦ by
      fin_cases d
      exacts [Nat.le_of_lt_succ ha', Nat.le_of_lt_succ hj', Nat.le_of_lt_succ hk']
    have hcard := card_filter_halfMonomial_box_eq_digitAt L W W' (expo a' j' k')
    simp only [ne_eq, hne, not_false_eq_true, hle, and_self, ↓reduceIte, h0]
    congr 1
    exact_mod_cast hcard

/-- The coefficient of `m = (a, j, k)` in the `(r + 1)`-st power of the truncated half-degree
polynomial of a box is a base-`powB` digit of the `(r + 1)`-st power of `truncCode`. -/
theorem coeff_truncHalfPoly_box_pow_eq_digitAt (L W W' a j k r : ℕ) (hr : r + 1 ≤ a + j + k) :
    (truncHalfPoly (bonds (box ![L, W, W'])) (expo a j k) ^ (r + 1)).coeff (expo a j k) =
      digitAt (truncCode (boxZ L W W') (boxB L W W') (boxD L W W') a j k
          (powB L W W' (a + j + k)) (powD a j k) ^ (r + 1))
        (powB L W W' (a + j + k)) (powD a j k) a j k := by
  set T := truncHalfPoly (bonds (box ![L, W, W'])) (expo a j k) with hT
  have hB : ∀ k', (T ^ (r + 1)).coeff k' < powB L W W' (a + j + k) := by
    intro k'
    calc (T ^ (r + 1)).coeff k' ≤ MvPolynomial.eval (fun _ ↦ 1) T ^ (r + 1) :=
          coeff_pow_le_eval_one_pow T (r + 1) k'
      _ ≤ (2 ^ boxNb L W W') ^ (r + 1) :=
          Nat.pow_le_pow_left ((eval_one_truncHalfPoly_le _ _).trans
            (Nat.pow_le_pow_right two_pos (card_bonds_box_le_boxNb L W W'))) _
      _ = 2 ^ (boxNb L W W' * (r + 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (boxNb L W W' * (a + j + k)) :=
          Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hr)
      _ < powB L W W' (a + j + k) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
  have hT1 : ∀ k' ∈ T.support, ∀ d, k' d ≤ max a (max j k) := by
    intro k' hk' d
    rw [MvPolynomial.mem_support_iff, hT, coeff_truncHalfPoly] at hk'
    have hle : k' ≤ expo a j k := by
      by_contra h
      exact hk' (by simp [h])
    have hd := hle d
    have he : expo a j k d ≤ max a (max j k) := by
      fin_cases d
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    exact hd.trans he
  have hD : ∀ k' ∈ (T ^ (r + 1)).support, ∀ d, k' d < powD a j k := by
    intro k' hk' d
    have h1 := le_of_mem_support_pow T _ hT1 (r + 1) k' hk' d
    have h2 : (r + 1) * max a (max j k) ≤ (a + j + k) * max a (max j k) :=
      Nat.mul_le_mul_right _ hr
    rw [powD]
    omega
  rw [coeff_eq_digitAt_eval (T ^ (r + 1)) _ _ hB hD, map_pow, hT,
    eval_truncHalfPoly_box_eq_truncCode]
  rfl

/-- The coefficient of `q^a u^j v^k` in `log Z` of the box `L × W × W'`. -/
theorem coeff_logSeries_box_eq_logNum (L W W' a j k : ℕ) :
    MvPowerSeries.coeff (expo a j k) (logSeries (bonds (box ![L, W, W']))) =
      (logNum L W W' a j k : ℚ) / ((a + j + k).factorial : ℚ) := by
  rw [coeff_logSeries_eq_sum_pow, degree_expo, logNum, list_sum_map_range_eq_finset_sum,
    Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' : r + 1 ≤ a + j + k := Finset.mem_range.1 hr
  rw [coeff_halfSeries_sub_one_pow_eq, coeff_truncHalfPoly_box_pow_eq_digitAt L W W' a j k r hr',
    Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    Int.cast_natCast, Nat.cast_div (Nat.dvd_factorial r.succ_pos hr') (by positivity),
    Nat.cast_succ]
  have hf : ((a + j + k).factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- The coefficient of `q^a u^j v^k` in the reduced free energy is `cNum a j k / (a + j + k)!`. -/
theorem coeff_htFreeEnergy_eq_cNum (a j k : ℕ) :
    MvPowerSeries.coeff (expo a j k) htFreeEnergy =
      (cNum a j k : ℚ) / ((a + j + k).factorial : ℚ) := by
  let e : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2) :=
    { toFun := fun t ↦ ![t.1, t.2.1, t.2.2]
      invFun := fun ε ↦ (ε 0, ε 1, ε 2)
      left_inv := fun _ ↦ rfl
      right_inv := fun ε ↦ by
        funext d
        fin_cases d <;> rfl }
  rw [coeff_htFreeEnergy_eq_mixedDifference_tight (expo a j k) ![a + 1, j + 1, k + 1]
      (fun d ↦ by fin_cases d <;> exact le_rfl), cNum, list_sum_flatMap_range_three,
    ← e.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Int.cast_sum, Finset.sum_div, Finset.sum_range]
  refine Finset.sum_congr rfl fun e₀ _ ↦ Finset.sum_congr rfl fun e₁ _ ↦
    Finset.sum_congr rfl fun e₂ _ ↦ ?_
  have hbox : (fun d ↦ ![a + 1, j + 1, k + 1] d - ((e (e₀, e₁, e₂) d : Fin 2) : ℕ)) =
      ![a + 1 - e₀, j + 1 - e₁, k + 1 - e₂] := by
    funext d
    fin_cases d <;> rfl
  have he0 : e (e₀, e₁, e₂) 0 = e₀ := rfl
  have he1 : e (e₀, e₁, e₂) 1 = e₁ := rfl
  have he2 : e (e₀, e₁, e₂) 2 = e₂ := rfl
  rw [hbox, coeff_logSeries_box_eq_logNum, Fin.sum_univ_three, he0, he1, he2]
  push_cast
  ring

end Ising3D
