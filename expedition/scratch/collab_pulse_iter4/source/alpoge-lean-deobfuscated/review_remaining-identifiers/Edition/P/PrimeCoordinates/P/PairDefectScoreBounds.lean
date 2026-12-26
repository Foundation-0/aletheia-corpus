/- Reading edition
Defines local and global defects of a polynomial pair relative to prescribed vanishing
orders, relating them to scores and showing the defect equals the minimal degree for
coprime representatives.
-/

module
public import P.PrimeCoordinates.C.CoefficientSpaceInterpolation

@[expose] public section

open Polynomial
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedSupport

variable {k : Type} [Field k] {ι : Type}

open Classical in
def localPairDefect (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℕ :=
  if targetPolynomial l f g = 0 then 0 else a - projectiveVanishingOrder b (pairDegree f g) (targetPolynomial l f g)

def pairDefect (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℕ :=
  ∑ v ∈ N, localPairDefect (a v) (b v) (l v) f g + pairDegree f g

theorem local_score_eq_weight_sub_twice_defect (a : ℕ) (b l : OnePoint k) (f g : k[X]) : localPairScore a b l f g = a - 2 * localPairDefect a b l f g := by
  unfold localPairScore localPairDefect
  split_ifs <;> omega

theorem pair_score_eq_sum_sub_twice_defect (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    pairScore a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * pairDefect a N b l f g := by
  simp only [pairScore, pairDefect, local_score_eq_weight_sub_twice_defect, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast; ring

theorem target_natDegree_le_pairDegree (l : OnePoint k) (f g : k[X]) : (targetPolynomial l f g).natDegree ≤ pairDegree f g :=
  natDegree_targetPolynomial_le2 (D := pairDegree f g) l (le_max_left _ _) (le_max_right _ _)

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

theorem exists_multiple_in_coefficientSpace (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ coefficientSpace a N b l (pairDefect a N b l f g) (c * f) (c * g) := by
  set m : ι → ℕ := fun v => localPairDefect (a v) (b v) (l v) f g
  have hc := natDegree_vanishingProduct_le m N b
  refine ⟨vanishingProduct m N b, vanishingProduct_ne_zero m N b, ⟨?_, ?_, fun v hWitness => ?_⟩⟩
  · exact natDegree_mul_le.trans (add_le_add hc (le_max_left _ _))
  · exact natDegree_mul_le.trans (add_le_add hc (le_max_right _ _))
  rw [targetPolynomial_mul]
  by_cases h0 : targetPolynomial (l v) f g = 0
  · rw [h0, mul_zero]; exact vanishesToOrder_zero _ _ _
  have hq := target_natDegree_le_pairDegree (l v) f g
  refine ((vanishesToOrder_vanishingProduct m b hWitness).mul hc hq ((vanishes_iff_zero_or_le_order hq).2 (Or.inr le_rfl))).mono ?_
  simp only [m, localPairDefect, h0, ↓reduceIte]; omega

theorem sum_le_defect_add_degree_of_det_ne (hb : Set.InjOn b N) (h : coefficientSpace a N b l D x y) (hNonzero : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ pairDefect a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := exists_multiple_in_coefficientSpace a N b l f g
  refine hs.val_sum_le_log_card hb h ?_
  rw [show c * f * y - c * g * x = c * (f * y - g * x) by ring]
  exact mul_ne_zero hc (sub_ne_zero.2 hNonzero)

theorem exists_multiple_of_coprime_cross_eq (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨u, w, huw⟩ := hfg
  exact ⟨u * x + w * y, by linear_combination (-x) * huw - w * e, by linear_combination (-y) * huw + u * e⟩

theorem pairDegree_mul_of_coprime {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    pairDegree (c * f) (c * g) = c.natDegree + pairDegree f g := by
  have hNotBothZero : ¬ (f = 0 ∧ g = 0) := fun ⟨hf, hg⟩ => not_isCoprime_zero_zero (hf ▸ hg ▸ hfg)
  unfold pairDegree
  by_cases hf : f = 0
  · have hg : g ≠ 0 := fun hg => hNotBothZero ⟨hf, hg⟩
    simp [hf, natDegree_mul hc hg]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]; omega

theorem pairDefect_le_degree_of_multiple (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : coefficientSpace a N b l D (c * f) (c * g)) : pairDefect a N b l f g ≤ D := by
  have hl : pairDegree (c * f) (c * g) ≤ D := max_le h.hxBound3 h.hDegY4
  rw [pairDegree_mul_of_coprime hc hfg] at hl
  obtain ⟨E, rfl⟩ : ∃ E, D = E + pairDegree f g := ⟨D - pairDegree f g, by omega⟩
  have hNatDegreeCLeE : c.natDegree ≤ E := by omega
  have hWitness : ∀ v ∈ N, VanishesToOrder (b v) E (localPairDefect (a v) (b v) (l v) f g) c := by
    intro v hWitness
    by_cases h0 : targetPolynomial (l v) f g = 0
    · simp only [localPairDefect, h0, ↓reduceIte]; exact vanishesToOrder_zero_order _ _ _
    have hq := target_natDegree_le_pairDegree (l v) f g
    have h1 := h.hVanishesToOrder v hWitness
    rw [targetPolynomial_mul, vanishes_iff_le_order_of_ne_zero (mul_ne_zero hc h0) (natDegree_mul_le.trans (add_le_add hNatDegreeCLeE hq)),
      projectiveVanishingOrder_mul _ hNatDegreeCLeE hq hc h0] at h1
    rw [vanishes_iff_le_order_of_ne_zero hc hNatDegreeCLeE]; simp only [localPairDefect, h0, ↓reduceIte]; omega
  obtain ⟨e, -, he, -, -⟩ := exists_vanishingProduct_quotient (fun v => localPairDefect (a v) (b v) (l v) f g) b N hb hc hNatDegreeCLeE hWitness
  simp only [pairDefect]; omega

theorem pairDefect_eq_of_complementary_degrees (hb : Set.InjOn b N) (h : coefficientSpace a N b l D x y) (h' : coefficientSpace a N b l D' x' y')
    (hD : D + D' = ∑ v ∈ N, a v) (hd : x * y' - y * x' ≠ 0) (hfg : IsCoprime f g) (e : f * y = g * x) :
    pairDefect a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := exists_multiple_of_coprime_cross_eq hfg e
  have hc : c ≠ 0 := by rintro rfl; simp at hd
  have hNonzero : f * y' ≠ g * x' := fun e' => hd (by linear_combination c * e')
  have := sum_le_defect_add_degree_of_det_ne hb h' hNonzero
  have := pairDefect_le_degree_of_multiple hb hfg hc h
  omega

theorem exists_model_for_weighted_support (x y : k[X]) : ∃ f g : k[X], IsCoprime f g ∧ f * y = g * x := by
  classical
  obtain ⟨f, g, hx, hy, hu⟩ := extract_gcd x y
  refine ⟨f, g, (gcd_isUnit_iff f g).1 hu, ?_⟩
  conv_lhs => rw [hy]
  conv_rhs => rw [hx]
  ring

theorem ratio_mul_left_of_ne_zero {u : k} (hu : u ≠ 0) (s t : k) : projectiveRatio (u * s) (u * t) = projectiveRatio s t := by
  unfold projectiveRatio
  rw [mul_div_mul_left _ _ hu]
  split_ifs <;> simp_all

theorem projectivePairEval_const_mul {u : k} (hu : u ≠ 0) (f g : k[X]) : projectivePairEval (C u * f) (C u * g) = projectivePairEval f g := by
  funext s
  simp only [projectivePairEval, pairDegree, natDegree_C_mul hu, coeff_C_mul, eval_mul, eval_C, ratio_mul_left_of_ne_zero hu]

theorem local_score_weight_lipschitz (a a' : ℕ) (b l : OnePoint k) (f g : k[X]) :
    |localPairScore a b l f g - localPairScore a' b l f g| ≤ |(a : ℤ) - a'| := by
  unfold localPairScore
  split_ifs
  · exact le_rfl
  rw [abs_le, min_def, min_def]
  rcases abs_cases ((a : ℤ) - a') with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> split_ifs <;> constructor <;> omega

end AuxiliaryTheory.PrimeCoordinates.WeightedSupport
