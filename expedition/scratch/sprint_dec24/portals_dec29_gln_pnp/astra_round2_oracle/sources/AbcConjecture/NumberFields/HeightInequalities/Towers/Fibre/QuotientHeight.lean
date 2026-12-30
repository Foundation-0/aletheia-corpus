module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.HeightStatements
public import AbcConjecture.NumberFields.Vojta.StrongLangVojta.PolynomialValueHeight
public import AbcConjecture.NumberFields.Vojta.StrongLangVojta.LogCoordinateHeightSum

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Fibre
open AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.Bounded AbcVojtaHyperbolicity NumberField Height MvPolynomial Module

private def coeffSum {σ : Type} (P : MvPolynomial σ ℤ) : ℝ := ∑ t ∈ P.support, |(P.coeff t : ℝ)|

private theorem coeffSum_eq_of_subset {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (hS : P.support ⊆ S) : coeffSum P = ∑ t ∈ S, |(P.coeff t : ℝ)| := by
  refine Finset.sum_subset hS fun t _ ht => ?_
  rw [MvPolynomial.notMem_support_iff.mp ht]
  simp

private theorem coeffSum_add_le {σ : Type} [DecidableEq σ] (P Q : MvPolynomial σ ℤ) :
    coeffSum (P + Q) ≤ coeffSum P + coeffSum Q := by
  classical
  set S := P.support ∪ Q.support
  rw [coeffSum_eq_of_subset (P + Q) (support_add), coeffSum_eq_of_subset P Finset.subset_union_left,
    coeffSum_eq_of_subset Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [show (P + Q).coeff t = P.coeff t + Q.coeff t by simp, Int.cast_add]
  exact abs_add_le _ _

private theorem coeffSum_sum_le {σ α : Type} [DecidableEq σ] (S : Finset α) (f : α → MvPolynomial σ ℤ) :
    coeffSum (∑ s ∈ S, f s) ≤ ∑ s ∈ S, coeffSum (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coeffSum]
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs]
    exact (coeffSum_add_le _ _).trans (by linarith)

private theorem coeffSum_monomial {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : coeffSum (monomial m c) = |(c : ℝ)| := by
  classical
  by_cases hc : c = 0
  · simp [coeffSum, hc]
  · simp [coeffSum, support_monomial, hc, coeff_monomial]

private theorem coeffSum_homogenizeOption_le {σ : Type} (D : ℕ) (b : MvPolynomial σ ℤ) :
    coeffSum (homogenizeOption D b) ≤ coeffSum b := by
  classical
  refine (coeffSum_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [rename_monomial, monomial_mul_monomial, mul_one, coeffSum_monomial]

private theorem logHeight_le_sum {F ι : Type} [Field F] [NumberField F] [Fintype ι] (y : ι → F) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  set e := Fintype.equivFin ι
  rw [← logHeight_comp_equiv e.symm y]
  refine (logHeight_le_sum_logHeight₁ (y ∘ e.symm)).trans (le_of_eq ?_)
  exact Equiv.sum_comp e.symm fun i => logHeight₁ (y i)

private theorem logHeight₁_le {F ι : Type} [Field F] [NumberField F] [Fintype ι] {g : ℕ} (w : ι → F) {x : F}
    {p q : MvPolynomial ι ℤ} (hp : Bounded g p) (hq : Bounded g q) (hq0 : aeval w q ≠ 0)
    (hx : aeval w q * x = aeval w p) :
    logHeight₁ x ≤ finrank ℚ F * (g * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
  classical
  set h : Fin 2 → MvPolynomial (Option ι) ℤ := fun j => homogenizeOption g (![p, q] j)
  have hb : ∀ j, Bounded g (![p, q] j) := by
    intro j
    fin_cases j
    exacts [hp, hq]
  have hH : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous g := fun j =>
    (isHomogeneous_homogenizeOption fun s hs => (le_totalDegree hs).trans (hb j).1).map _
  have key := logHeight_eval_le hH (fun o : Option ι => o.elim 1 w)
  have hval : (fun j => eval (fun o : Option ι => o.elim 1 w) (map (Int.castRingHom F) (h j))) =
      ![aeval w p, aeval w q] := by
    funext j
    rw [eval_map, eval₂_homogenizeOption]
    fin_cases j <;> simp [aeval_def]
  have hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ (2 : ℝ) ^ g := by
    intro j
    refine (coeffSum_homogenizeOption_le g _).trans ?_
    have h2 : ((∑ t ∈ (![p, q] j).support, ((![p, q] j).coeff t).natAbs : ℕ) : ℝ) ≤ 2 ^ g := by
      exact_mod_cast (hb j).2
    refine le_of_eq_of_le ?_ h2
    unfold coeffSum
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    rfl
  have hB := max_mulHeightBound_map_le (F := F) h (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hsum
  have hlogB : Real.log (max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1) ≤
      finrank ℚ F * (g * Real.log 2) := by
    calc _ ≤ Real.log (((2 : ℝ) ^ g) ^ finrank ℚ F) := Real.log_le_log (by positivity) hB
      _ = _ := by rw [Real.log_pow, Real.log_pow]
  have hy : logHeight (fun o : Option ι => o.elim 1 w) ≤ ∑ l, logHeight₁ (w l) := by
    refine (logHeight_le_sum _).trans (le_of_eq ?_)
    rw [Fintype.sum_option]
    simp [logHeight₁_one]
  have hxq : x = aeval w p / aeval w q := by rw [eq_div_iff hq0, mul_comm, hx]
  rw [hval] at key
  rw [hxq, logHeight₁_div_eq_logHeight]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith [mul_le_mul_of_nonneg_left hy hg]

private theorem self_le_fair (a b : ℕ) : b ≤ fair a b :=
  (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

theorem quotientHeights : QuotientHeights := by
  intro a G G' hs g F ι _ _ _ w x ⟨p, q, hp, hq, hq0, hx⟩
  have hid : ∀ b, id b ≤ G b := fun b => (self_le_fair a b).trans (hs.1.2 b)
  have hgG : (g : ℝ) ≤ G' g := by
    exact_mod_cast (Function.id_le_iterate_of_id_le hid 9 g).trans (hs.2 g)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := logHeight₁_le w hp hq hq0 hx
  have hsum : ∑ l, logHeight₁ (w l) = finrank ℚ F * ∑ l, ht (w l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold ht
    field_simp
  have hH : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ => by
    unfold ht
    exact div_nonneg (zero_le_logHeight₁ _) hd.le
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : (finrank ℚ F : ℝ) * (g * Real.log 2) ≤ finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg hlog2) hd.le
  have h2 : (g : ℝ) * ((1 + ∑ l, ht (w l)) * finrank ℚ F) ≤ G' g * ((1 + ∑ l, ht (w l)) * finrank ℚ F) :=
    mul_le_mul_of_nonneg_right hgG (by positivity)
  rw [hsum] at key
  rw [show ht x = logHeight₁ x / finrank ℚ F from rfl, div_le_iff₀ hd]
  nlinarith

end AbcNumberFields.Extra.Towers.Fibre
