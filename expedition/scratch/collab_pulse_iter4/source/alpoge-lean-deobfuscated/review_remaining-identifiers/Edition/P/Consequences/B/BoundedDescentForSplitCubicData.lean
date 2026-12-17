/- Reading edition
Encodes split cubic relations and distinct roots by bounded integer polynomial equations,
then applies a common zero estimate to obtain number field witnesses of controlled height.
-/

module
public import P.Consequences.I.IntegralPointCountingInputs
public import P.Arithmetic.C.CoeffAbsSumSubadditive
public import P.Arithmetic.C.CoeffAbsSumSubmultiplicative

public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting
open NumberField Height Real Module Polynomial ArithmeticCore.V.Vojta ArithmeticCore.Heights6.ExplicitInequalities2.Sized2

namespace SplitCubicDescent

abbrev ParamVars2 (d n : ℕ) : Type :=
  (Fin d × Fin (n + 1)) ⊕ (Fin d × Fin (n + 1)) ⊕ Fin (n + 1) ⊕ Fin 3 ⊕ Unit

variable {d n : ℕ}

def bivariateEvalPoly (c : Fin d × Fin (n + 1) → ParamVars2 d n) (z : Fin 2 → ℤ) : MvPolynomial (ParamVars2 d n) ℤ :=
  ∑ p : Fin d × Fin (n + 1), MvPolynomial.C (z 1 ^ (p.1 : ℕ) * z 0 ^ (p.2 : ℕ)) * MvPolynomial.X (c p)

def denominatorCoeffVar (j : Fin (n + 1)) : MvPolynomial (ParamVars2 d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))

def denominatorEvalPoly (x : ℤ) : MvPolynomial (ParamVars2 d n) ℤ :=
  ∑ j : Fin (n + 1), MvPolynomial.C (x ^ (j : ℕ)) * denominatorCoeffVar j

def rootVar (a : Fin 3) : MvPolynomial (ParamVars2 d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))

def pointRelation (z : Fin 2 → ℤ) : MvPolynomial (ParamVars2 d n) ℤ :=
  bivariateEvalPoly (fun p => Sum.inr (Sum.inl p)) z ^ 2 * denominatorEvalPoly (z 0) - ∏ a : Fin 3, (bivariateEvalPoly Sum.inl z - rootVar a * denominatorEvalPoly (z 0))

def crossMultRelation (i : Fin d) (j l : Fin (n + 1)) : MvPolynomial (ParamVars2 d n) ℤ :=
  MvPolynomial.X (Sum.inl (i, j)) * denominatorCoeffVar l - if (i : ℕ) = 0 then MvPolynomial.X (Sum.inl (i, l)) * denominatorCoeffVar j else 0

def inverse (i : Fin d) (j l : Fin (n + 1)) : MvPolynomial (ParamVars2 d n) ℤ :=
  MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
    (denominatorCoeffVar l * crossMultRelation i j l * ((rootVar 0 - rootVar 1) * (rootVar 0 - rootVar 2) * (rootVar 1 - rootVar 2))) - 1

def relationSystem (T : Finset (Fin 2 → ℤ)) (E : Finset ℤ) (i : Fin d) (j l : Fin (n + 1)) :
    Set (MvPolynomial (ParamVars2 d n) ℤ) :=
  {f | (∃ z ∈ T, z 0 ∉ E ∧ f = pointRelation z) ∨ f = inverse i j l}

theorem aeval_numerator_eval_poly2 {Ω : Type} [CommRing Ω] (u : ParamVars2 d n → Ω) (c : Fin d × Fin (n + 1) → ParamVars2 d n)
    (z : Fin 2 → ℤ) : MvPolynomial.aeval u (bivariateEvalPoly c z) =
      ∑ p : Fin d × Fin (n + 1), u (c p) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ)) := by
  simp only [bivariateEvalPoly, map_sum, map_mul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  simp

theorem aeval_denominator_eval_poly2 {Ω : Type} [CommRing Ω] (u : ParamVars2 d n → Ω) (x : ℤ) : MvPolynomial.aeval u (denominatorEvalPoly x) =
    ∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (x : Ω) ^ (j : ℕ) := by
  simp only [denominatorEvalPoly, denominatorCoeffVar, map_sum, map_mul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  simp

theorem aeval_pointRelation {Ω : Type} [CommRing Ω] (u : ParamVars2 d n → Ω) (z : Fin 2 → ℤ) :
    MvPolynomial.aeval u (pointRelation z) =
      (∑ p : Fin d × Fin (n + 1), u (Sum.inr (Sum.inl p)) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ))) ^ 2 *
          (∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (z 0 : Ω) ^ (j : ℕ)) -
        ∏ a : Fin 3, ((∑ p : Fin d × Fin (n + 1), u (Sum.inl p) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ))) -
          u (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) *
            ∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (z 0 : Ω) ^ (j : ℕ)) := by
  simp only [pointRelation, map_sub, map_mul, map_pow, map_prod, aeval_numerator_eval_poly2, aeval_denominator_eval_poly2, rootVar, MvPolynomial.aeval_X]

theorem aeval_inverse_constraint {Ω : Type} [CommRing Ω] (u : ParamVars2 d n → Ω) (i : Fin d) (j l : Fin (n + 1)) :
    MvPolynomial.aeval u (inverse i j l) = u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
      (u (Sum.inr (Sum.inr (Sum.inl l))) * (u (Sum.inl (i, j)) * u (Sum.inr (Sum.inr (Sum.inl l))) -
        if (i : ℕ) = 0 then u (Sum.inl (i, l)) * u (Sum.inr (Sum.inr (Sum.inl j))) else 0) *
        ((u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 1))))) *
          (u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 2))))) *
          (u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 1)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 2))))))) - 1 := by
  by_cases hi : (i : ℕ) = 0 <;> simp [inverse, crossMultRelation, denominatorCoeffVar, rootVar, hi]


section FieldLemmas5
variable {k : Type} [Field k]

def polyOfCoeffs4 (a : Fin d × Fin (n + 1) → k) : k[X][X] :=
  ∑ p : Fin d × Fin (n + 1), C (C (a p) * X ^ (p.2 : ℕ)) * X ^ (p.1 : ℕ)

def univariateOfCoeffs (b : Fin (n + 1) → k) : k[X] := ∑ j : Fin (n + 1), C (b j) * X ^ (j : ℕ)

theorem bivariate_coeff_eq_sum (a : Fin d × Fin (n + 1) → k) (i j : ℕ) :
    ((polyOfCoeffs4 a).coeff i).coeff j = ∑ p : Fin d × Fin (n + 1), if (p.1 : ℕ) = i ∧ (p.2 : ℕ) = j then a p else 0 := by
  rw [polyOfCoeffs4, finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h1 : i = (p.1 : ℕ)
  · rw [ite_eq_left h1, coeff_C_mul_X_pow]
    by_cases h2 : j = (p.2 : ℕ)
    · rw [ite_eq_left h2, ite_eq_left ⟨h1.symm, h2.symm⟩]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.2.symm]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1.symm, coeff_zero]

theorem univariate_coeff_eq_sum (b : Fin (n + 1) → k) (j : ℕ) :
    (univariateOfCoeffs b).coeff j = ∑ q : Fin (n + 1), if (q : ℕ) = j then b q else 0 := by
  rw [univariateOfCoeffs, finsetSum_coeff]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h : j = (q : ℕ)
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

theorem bivariate_coeff_at_index (a : Fin d × Fin (n + 1) → k) (p : Fin d × Fin (n + 1)) :
    ((polyOfCoeffs4 a).coeff p.1).coeff p.2 = a p := by
  rw [bivariate_coeff_eq_sum, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    rw [ite_eq_right]
    exact fun h => hq (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · simp

theorem univariate_coeff_at_index (b : Fin (n + 1) → k) (j : Fin (n + 1)) : (univariateOfCoeffs b).coeff j = b j := by
  rw [univariate_coeff_eq_sum, Finset.sum_eq_single j]
  · simp
  · intro q _ hq
    rw [ite_eq_right]
    exact fun h => hq (Fin.ext h)
  · simp

theorem bivariate_coeff_zero_or_entry (a : Fin d × Fin (n + 1) → k) (i j : ℕ) :
    ((polyOfCoeffs4 a).coeff i).coeff j = 0 ∨ ∃ p, ((polyOfCoeffs4 a).coeff i).coeff j = a p := by
  by_cases h : ∃ p : Fin d × Fin (n + 1), (p.1 : ℕ) = i ∧ (p.2 : ℕ) = j
  · obtain ⟨p, rfl, rfl⟩ := h
    exact Or.inr ⟨p, bivariate_coeff_at_index a p⟩
  · refine Or.inl ?_
    rw [bivariate_coeff_eq_sum]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => h ⟨q, hq⟩

theorem univariate_coeff_zero_or_entry (b : Fin (n + 1) → k) (j : ℕ) :
    (univariateOfCoeffs b).coeff j = 0 ∨ ∃ q, (univariateOfCoeffs b).coeff j = b q := by
  by_cases h : j < n + 1
  · exact Or.inr ⟨⟨j, h⟩, univariate_coeff_at_index b ⟨j, h⟩⟩
  · refine Or.inl ?_
    rw [univariate_coeff_eq_sum]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun (hq : (q : ℕ) = j) => h (hq ▸ q.2)

theorem nat_degree_bivariate_lt (hd : 0 < d) (a : Fin d × Fin (n + 1) → k) : (polyOfCoeffs4 a).natDegree < d := by
  have : (polyOfCoeffs4 a).natDegree ≤ d - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    ext j
    rw [bivariate_coeff_eq_sum, coeff_zero]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.1.2; omega
  omega

theorem nat_degree_bivariate_coeff_le (a : Fin d × Fin (n + 1) → k) (i : ℕ) : ((polyOfCoeffs4 a).coeff i).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
  rw [bivariate_coeff_eq_sum]
  exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.2.2; omega

theorem nat_degree_univariate_le (b : Fin (n + 1) → k) : (univariateOfCoeffs b).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
  rw [univariate_coeff_eq_sum]
  exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.2; omega

theorem eval_eval_bivariate_of_coeffs (a : Fin d × Fin (n + 1) → k) (x y : k) :
    (polyOfCoeffs4 a).evalEval x y = ∑ p : Fin d × Fin (n + 1), a p * (y ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)) := by
  simp only [polyOfCoeffs4, evalEval, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem eval_univariate_of_coeffs (b : Fin (n + 1) → k) (x : k) :
    (univariateOfCoeffs b).eval x = ∑ j : Fin (n + 1), b j * x ^ (j : ℕ) := by
  simp [univariateOfCoeffs, eval_finsetSum]

theorem bivariate_of_coeffs_eq_self {A : k[X][X]} (hA : A.natDegree < d) (hA' : ∀ i, (A.coeff i).natDegree ≤ n) :
    polyOfCoeffs4 (fun p : Fin d × Fin (n + 1) => (A.coeff p.1).coeff p.2) = A := by
  ext i j
  by_cases h : i < d ∧ j < n + 1
  · exact bivariate_coeff_at_index _ (⟨i, h.1⟩, ⟨j, h.2⟩)
  · rw [bivariate_coeff_eq_sum, Finset.sum_eq_zero fun q _ => ite_eq_right fun (hq : (q.1 : ℕ) = i ∧ (q.2 : ℕ) = j) =>
      h ⟨hq.1 ▸ q.1.2, hq.2 ▸ q.2.2⟩]
    by_cases hi : i < d
    · exact (coeff_eq_zero_of_natDegree_lt (by have := hA' i; omega)).symm
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i), coeff_zero]

theorem univariate_of_coeffs_eq_self {B : k[X]} (hB : B.natDegree ≤ n) :
    univariateOfCoeffs (fun j : Fin (n + 1) => B.coeff j) = B := by
  ext j
  by_cases h : j < n + 1
  · exact univariate_coeff_at_index _ ⟨j, h⟩
  · rw [univariate_coeff_eq_sum, coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Finset.sum_eq_zero fun (q : Fin (n + 1)) _ => ite_eq_right fun hq => h (by have := q.2; omega)

end FieldLemmas5

theorem split_cubic_data_of_common_zero {k : Type} [Field k] [CharZero k] (S : k → Prop) {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ}
    {i : Fin d} {j l : Fin (n + 1)} (hE : E.card ≤ n) (u : ParamVars2 d n → k) (hu : IsCommonZero (relationSystem T E i j l) u)
    (hSZero : S 0) (hS : ∀ s, S (u s)) : SplitCubicData S d (2 * n) T := by
  classical
  set a : Fin d × Fin (n + 1) → k := fun p => u (Sum.inl p)
  set a' : Fin d × Fin (n + 1) → k := fun p => u (Sum.inr (Sum.inl p))
  set b : Fin (n + 1) → k := fun q => u (Sum.inr (Sum.inr (Sum.inl q)))
  set e : Fin 3 → k := fun x => u (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))
  have hinv := hu _ (Or.inr rfl)
  rw [aeval_inverse_constraint] at hinv
  have hMinorEq : b l * (a (i, j) * b l - if (i : ℕ) = 0 then a (i, l) * b j else 0) *
      ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_sub] at hinv
    exact one_ne_zero (neg_eq_zero.1 hinv)
  simp only [mul_ne_zero_iff, sub_ne_zero] at hMinorEq
  obtain ⟨⟨hbl, hm⟩, ⟨hbNeZero, hMinorNeZero⟩, h12⟩ := hMinorEq
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hB : univariateOfCoeffs b ≠ 0 := fun h => hbl (by rw [← univariate_coeff_at_index b l, h, coeff_zero])
  have hSpanMem : ∀ c : Fin d × Fin (n + 1) → k, (∀ p, S (c p)) → FractionBounds S d (2 * n) (polyOfCoeffs4 c) (univariateOfCoeffs b) :=
    fun c hc => ⟨nat_degree_bivariate_lt hd c, fun i => (nat_degree_bivariate_coeff_le c i).trans (by omega), hB,
      (nat_degree_univariate_le b).trans (by omega),
      fun i j => (bivariate_coeff_zero_or_entry c i j).elim (fun h => h ▸ hSZero) fun ⟨p, h⟩ => h ▸ hc p,
      fun j => (univariate_coeff_zero_or_entry b j).elim (fun h => h ▸ hSZero) fun ⟨q, h⟩ => h ▸ hS _⟩
  set R : Finset ℤ := (T.image fun z => z 0).filter fun x => (univariateOfCoeffs b).eval (x : k) = 0
  have hR : R.card ≤ n := by
    calc R.card ≤ (univariateOfCoeffs b).roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun x : ℤ => (x : k)) (fun x hx => ?_) fun x _ y _ h => ?_
          · simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hB, IsRoot.def]
            exact (Finset.mem_filter.1 hx).2
          · exact Int.cast_injective h
      _ ≤ (univariateOfCoeffs b).roots.card := Multiset.toFinset_card_le _
      _ ≤ (univariateOfCoeffs b).natDegree := card_roots' _
      _ ≤ n := nat_degree_univariate_le b
  refine ⟨polyOfCoeffs4 a, polyOfCoeffs4 a', univariateOfCoeffs b, e, E ∪ R, hSpanMem a fun p => hS _, hSpanMem a' fun p => hS _, ?_, ?_,
    fun x => hS _, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  · intro c hc
    have key : ∀ q : Fin (n + 1), a (i, q) = if (i : ℕ) = 0 then c * b q else 0 := by
      intro q
      have := congrArg (fun P : k[X][X] => (P.coeff (i : ℕ)).coeff (q : ℕ)) hc
      simp only [bivariate_coeff_at_index a (i, q), coeff_C] at this
      rw [this]
      split_ifs <;> simp [coeff_C_mul, univariate_coeff_at_index]
    apply hm
    rw [key j, key l]
    split_ifs <;> ring
  · intro x y hxy
    fin_cases x <;> fin_cases y
    all_goals first
      | rfl
      | exact absurd hxy hbNeZero
      | exact absurd hxy.symm hbNeZero
      | exact absurd hxy hMinorNeZero
      | exact absurd hxy.symm hMinorNeZero
      | exact absurd hxy h12
      | exact absurd hxy.symm h12
  · intro z hz hzCond4
    simp only [Finset.mem_union, not_or] at hzCond4
    have hB0 : (univariateOfCoeffs b).eval (z 0 : k) ≠ 0 := fun h =>
      hzCond4.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨hB0, ?_⟩
    have hr := hu _ (Or.inl ⟨z, hz, hzCond4.1, rfl⟩)
    rw [aeval_pointRelation] at hr
    simp only [evalFraction, eval_eval_bivariate_of_coeffs, eval_univariate_of_coeffs] at hB0 ⊢
    rw [Fin.prod_univ_three] at hr ⊢
    rw [← sub_eq_zero]
    have hCubeNe : (∑ q : Fin (n + 1), b q * (z 0 : k) ^ (q : ℕ)) ^ 3 ≠ 0 := pow_ne_zero _ hB0
    rw [← mul_eq_zero_iff_right hCubeNe]
    rw [← hr]
    field_simp
    ring

theorem eval_eval_eq_bounded_coeff_sum {k : Type} [Field k] {A : k[X][X]} (hA : A.natDegree < d)
    (hA' : ∀ i, (A.coeff i).natDegree ≤ n) (x y : k) :
    A.evalEval x y = ∑ p : Fin d × Fin (n + 1), (A.coeff p.1).coeff p.2 * (y ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)) := by
  conv_lhs => rw [← bivariate_of_coeffs_eq_self hA hA']
  exact eval_eval_bivariate_of_coeffs _ x y

theorem eval_eq_bounded_coeff_sum {k : Type} [Field k] {B : k[X]} (hB : B.natDegree ≤ n) (x : k) :
    B.eval x = ∑ q : Fin (n + 1), B.coeff q * x ^ (q : ℕ) := by
  conv_lhs => rw [← univariate_of_coeffs_eq_self hB]
  exact eval_univariate_of_coeffs _ x

theorem exists_common_zero_of_split_cubic_data {k : Type} [Field k] {S : k → Prop} {T : Finset (Fin 2 → ℤ)} (h : SplitCubicData S d n T) :
    ∃ E : Finset ℤ, E.card ≤ n ∧ ∃ (i : Fin d) (j l : Fin (n + 1)) (u : ParamVars2 d n → k),
      IsCommonZero (relationSystem T E i j l) u := by
  classical
  obtain ⟨A, A', B, e, E, hA, hA', hc, he, -, hE, hT⟩ := h
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hA.1
  set l : Fin (n + 1) := ⟨B.natDegree, Nat.lt_succ_of_le hA.2.2.2.1⟩
  have hl : B.coeff l ≠ 0 := leadingCoeff_ne_zero.2 hA.2.2.1
  set m : Fin d → Fin (n + 1) → k := fun i j =>
    (A.coeff i).coeff j * B.coeff l - if (i : ℕ) = 0 then (A.coeff i).coeff l * B.coeff j else 0
  have hm : ∃ i j, m i j ≠ 0 := by
    by_contra hm
    simp only [not_exists, ne_eq, not_not] at hm
    apply hc ((A.coeff 0).coeff l / B.coeff l)
    ext i j
    rw [coeff_C]
    have hA1 := hA.1
    have hB1 := hA.2.2.2.1
    by_cases hij : i < d ∧ j < n + 1
    · have := hm ⟨i, hij.1⟩ ⟨j, hij.2⟩
      simp only [m] at this
      split_ifs at this ⊢ with hi
      · subst hi
        rw [coeff_C_mul]
        field_simp
        linear_combination this
      · rw [coeff_zero]
        rw [sub_zero] at this
        exact (mul_eq_zero.1 this).resolve_right hl
    · rw [not_and_or, not_lt, not_lt] at hij
      have hz : (A.coeff i).coeff j = 0 := by
        by_cases hi : i < d
        · exact coeff_eq_zero_of_natDegree_lt (by have := hA.2.1 i; omega)
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i), coeff_zero]
      rw [hz]
      split_ifs with hi
      · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := B) (n := j) (by omega), mul_zero]
      · rw [coeff_zero]
  obtain ⟨i, j, hij⟩ := hm
  have hΔ : (e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, sub_eq_zero, not_or]
    exact ⟨⟨fun h => by simpa using he h, fun h => by simpa using he h⟩, fun h => by simpa using he h⟩
  refine ⟨E, hE, i, j, l, Sum.elim (fun p => (A.coeff p.1).coeff p.2) (Sum.elim (fun p => (A'.coeff p.1).coeff p.2)
    (Sum.elim (fun q => B.coeff q) (Sum.elim e fun _ => (B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) *
      (e 1 - e 2)))⁻¹))), ?_⟩
  rintro f (⟨z, hz, hzCond4, rfl⟩ | rfl)
  · rw [aeval_pointRelation]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← eval_eval_eq_bounded_coeff_sum hA.1 hA.2.1, ← eval_eval_eq_bounded_coeff_sum hA'.1 hA'.2.1, ← eval_eq_bounded_coeff_sum hA.2.2.2.1]
    obtain ⟨hB0, hzEq⟩ := hT z hz hzCond4
    simp only [evalFraction] at hzEq
    rw [Fin.prod_univ_three] at hzEq ⊢
    set x := B.eval (z 0 : k)
    set y := A.evalEval (z 0 : k) (z 1 : k)
    set y' := A'.evalEval (z 0 : k) (z 1 : k)
    have key : y' ^ 2 * x - (y - e 0 * x) * (y - e 1 * x) * (y - e 2 * x) =
        x ^ 3 * ((y' / x) ^ 2 - (y / x - e 0) * (y / x - e 1) * (y / x - e 2)) := by
      field_simp
    rw [key, hzEq, sub_self, mul_zero]
  · rw [aeval_inverse_constraint]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hCoeffNeZero : B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hl hij) hΔ
    simp only [m] at hCoeffNeZero
    rw [inv_mul_cancel₀ hCoeffNeZero, sub_self]

def Small2 {σ : Type} (m : ℕ) (r : ℝ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ m ∧ (coeffAbsSum P : ℝ) ≤ r

section Small
variable {σ : Type} {m m' : ℕ} {r s : ℝ} {P Q : MvPolynomial σ ℤ}

theorem Small2.mono (h : Small2 m r P) (hm : m ≤ m') (hr : r ≤ s) : Small2 m' s P := ⟨h.1.trans hm, h.2.trans hr⟩

theorem Small2.add (hP : Small2 m r P) (hQ : Small2 m s Q) : Small2 m (r + s) (P + Q) :=
  ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le hP.1 hQ.1),
    (Nat.cast_le.2 (coeffAbsSum_add_subadditive P Q)).trans (by push_cast; linarith [hP.2, hQ.2])⟩

theorem Small2.sub2 (hP : Small2 m r P) (hQ : Small2 m s Q) : Small2 m (r + s) (P - Q) := by
  have hQ' : Small2 m s (-Q) := ⟨by rw [MvPolynomial.totalDegree_neg]; exact hQ.1, by
    have : coeffAbsSum (-Q) = coeffAbsSum Q := by simp [coeffAbsSum]
    rw [this]; exact hQ.2⟩
  rw [sub_eq_add_neg]
  exact hP.add hQ'

theorem Small2.mul (hP : Small2 m r P) (hQ : Small2 m' s Q) : Small2 (m + m') (r * s) (P * Q) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (Nat.cast_le.2 (coeffAbsSum_mul_le3 P Q)).trans (by
      push_cast
      exact mul_le_mul hP.2 hQ.2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hP.2))⟩

theorem small_const_mul_var (c : ℤ) (v : σ) : Small2 1 |(c : ℝ)| (MvPolynomial.C c * MvPolynomial.X v) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]), ?_⟩
  rw [MvPolynomial.C_mul_X_eq_monomial]
  by_cases hc : c = 0
  · simp [coeffAbsSum, hc]
  · rw [coeffAbsSum, MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton, MvPolynomial.coeff_monomial]
    simp

theorem small_var (v : σ) : Small2 1 1 (MvPolynomial.X v : MvPolynomial σ ℤ) := by
  simpa using small_const_mul_var 1 v

theorem Small2.sum2 {ι : Type} (t : Finset ι) {f : ι → MvPolynomial σ ℤ} {r : ι → ℝ}
    (h : ∀ x ∈ t, Small2 m (r x) (f x)) : Small2 m (∑ x ∈ t, r x) (∑ x ∈ t, f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Small2, coeffAbsSum]
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x t)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem small_linear_combination {ι : Type} (t : Finset ι) (c : ι → ℤ) (v : ι → σ) {M : ℝ} (hc : ∀ x ∈ t, |(c x : ℝ)| ≤ M) :
    Small2 1 (t.card * M) (∑ x ∈ t, MvPolynomial.C (c x) * MvPolynomial.X (v x)) := by
  refine (Small2.sum2 t fun x _ => small_const_mul_var (c x) (v x)).mono le_rfl ?_
  simpa using Finset.sum_le_card_nsmul t _ M hc

theorem Small2.sized_of_small (h : Small2 m r P) {t : ℝ} (hr : r ≤ exp t) : Sized2 m t P := by
  refine ⟨h.1, le_trans (le_of_eq ?_) (h.2.trans hr)⟩
  simp [coeffAbsSum, Nat.cast_sum]

end Small

theorem abs_pow_mul_pow_le {x y : ℤ} {K : ℝ} (hK : 1 ≤ K) (hx : |(x : ℝ)| ≤ K) (hy : |(y : ℝ)| ≤ K) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) : |((x ^ i * y ^ j : ℤ) : ℝ)| ≤ K ^ (2 * n) := by
  push_cast
  rw [abs_mul, abs_pow, abs_pow]
  calc |(x : ℝ)| ^ i * |(y : ℝ)| ^ j ≤ K ^ n * K ^ n :=
        mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) hx i).trans (pow_le_pow_right₀ hK hi))
          ((pow_le_pow_left₀ (abs_nonneg _) hy j).trans (pow_le_pow_right₀ hK hj)) (by positivity) (by positivity)
    _ = K ^ (2 * n) := by ring

theorem small_numerator_eval_poly (hdn : d ≤ n) {K : ℝ} (hK : 1 ≤ K) {z : Fin 2 → ℤ} (hz : ∀ i, |(z i : ℝ)| ≤ K)
    (c : Fin d × Fin (n + 1) → ParamVars2 d n) : Small2 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (bivariateEvalPoly c z) := by
  refine (small_linear_combination Finset.univ (fun p : Fin d × Fin (n + 1) => z 1 ^ (p.1 : ℕ) * z 0 ^ (p.2 : ℕ)) c
    fun p _ => abs_pow_mul_pow_le (n := n) hK (hz 1) (hz 0) (by have := p.1.2; omega) (by have := p.2.2; omega)).mono le_rfl ?_
  have hcard : ((Finset.univ : Finset (Fin d × Fin (n + 1))).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    have : (d : ℝ) ≤ n := by exact_mod_cast hdn
    nlinarith
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem small_denominator_eval_poly {K : ℝ} (hK : 1 ≤ K) {x : ℤ} (hx : |(x : ℝ)| ≤ K) :
    Small2 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (denominatorEvalPoly (d := d) (n := n) x) := by
  refine (small_linear_combination (M := K ^ (2 * n)) Finset.univ (fun q : Fin (n + 1) => x ^ (q : ℕ))
    (fun q => (Sum.inr (Sum.inr (Sum.inl q)) : ParamVars2 d n)) fun q _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans (pow_le_pow_right₀ hK (by have := q.2; omega))
  · rw [Finset.card_univ, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem small_cubic_relation_poly (hdn : d ≤ n) {K : ℝ} (hK : 1 ≤ K) {z : Fin 2 → ℤ} (hz : ∀ i, |(z i : ℝ)| ≤ K) :
    Small2 6 (9 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) ^ 3) (pointRelation (d := d) (n := n) z) := by
  have hA := small_numerator_eval_poly hdn hK hz Sum.inl
  have hA' := small_numerator_eval_poly hdn hK hz fun p => Sum.inr (Sum.inl p)
  have hB := small_denominator_eval_poly (d := d) (n := n) hK (hz 0)
  have h2 : ∀ a : Fin 3, Small2 2 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n) + 1 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)))
      (bivariateEvalPoly Sum.inl z - rootVar a * denominatorEvalPoly (z 0)) :=
    fun a => (hA.mono (by norm_num) le_rfl).sub2 ((small_var _).mul hB)
  have h1 := (hA'.mul hA').mul hB
  have h3 := ((h2 0).mul (h2 1)).mul (h2 2)
  rw [pointRelation, Fin.prod_univ_three, sq (bivariateEvalPoly (fun p => Sum.inr (Sum.inl p)) z)]
  refine ((h1.mono (m' := 6) (by norm_num) le_rfl).sub2 (h3.mono (m' := 6) (by norm_num) le_rfl)).mono le_rfl
    (le_of_eq ?_)
  ring

theorem small_inverse_constraint (i : Fin d) (j l : Fin (n + 1)) : Small2 7 17 (inverse i j l) := by
  have hSmallZero : Small2 2 1 (0 : MvPolynomial (ParamVars2 d n) ℤ) := ⟨by simp, by simp [coeffAbsSum]⟩
  have hSmallTerm : Small2 2 1 (if (i : ℕ) = 0 then MvPolynomial.X (Sum.inl (i, l)) * denominatorCoeffVar j else 0 :
      MvPolynomial (ParamVars2 d n) ℤ) := by
    split_ifs
    · exact ((small_var _).mul (small_var _)).mono le_rfl (by norm_num)
    · exact hSmallZero
  have hm : Small2 2 (1 * 1 + 1) (crossMultRelation i j l) := ((small_var _).mul (small_var _)).sub2 hSmallTerm
  have hSmallDiff : ∀ a b : Fin 3, Small2 1 (1 + 1) (rootVar (d := d) (n := n) a - rootVar b) :=
    fun a b => (small_var _).sub2 (small_var _)
  have hSmallOne : Small2 7 1 (1 : MvPolynomial (ParamVars2 d n) ℤ) := ⟨by simp, by simp [coeffAbsSum]⟩
  have hb : Small2 1 1 (denominatorCoeffVar (d := d) l) := small_var _
  have h := (small_var (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))).mul
    ((hb.mul hm).mul (((hSmallDiff 0 1).mul (hSmallDiff 0 2)).mul (hSmallDiff 1 2)))
  exact ((h.mono (by norm_num) le_rfl).sub2 hSmallOne).mono le_rfl (by norm_num)

theorem cubic_coeff_bound_le_exp (n : ℕ) {J : ℝ} (hIndexJ : 1 ≤ J) :
    17 * (((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n)) ^ 3 ≤ exp (12 * ((n : ℝ) + 1) * J) := by
  have h1 : (n : ℝ) + 1 ≤ exp n := by linarith [add_one_le_exp (n : ℝ)]
  have h2 : exp J ^ (2 * n) = exp (2 * n * J) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hExpSix : (17 : ℝ) ≤ exp 6 := by
    have := add_one_le_exp (2 : ℝ)
    have h : exp 6 = exp 2 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    have := pow_le_pow_left₀ (by norm_num) this 3
    norm_num at this
    linarith
  have e1 : exp (n : ℝ) ^ 2 * exp (2 * n * J) = exp (2 * n + 2 * n * J) := by
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    ring
  have e2 : exp (2 * n + 2 * n * J) ^ 3 = exp (3 * (2 * n + 2 * n * J)) := by
    rw [← Real.exp_nat_mul]
    norm_num
  calc 17 * (((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n)) ^ 3 ≤ exp 6 * (exp (n : ℝ) ^ 2 * exp (2 * n * J)) ^ 3 := by
        rw [h2]
        gcongr
    _ = exp (6 + 3 * (2 * n + 2 * n * J)) := by rw [e1, e2, ← exp_add]
    _ ≤ exp (12 * ((n : ℝ) + 1) * J) := by
        apply exp_le_exp.2
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith

end SplitCubicDescent

open SplitCubicDescent in
theorem bounded_descent_split_cubic_data : ∀ (G G' : ℕ → ℕ), ArithmeticCore.V.Vojta.Lift G G' → BoundedNumberFieldZero G → NumberFieldDescendable G' SplitCubicData := by
  intro G G' hG zero d n J T hdn hIndexJ hT hSplit2
  obtain ⟨E, hE, i, j, l, u₀, hESpec⟩ := exists_common_zero_of_split_cubic_data hSplit2
  have hK : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hR : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (one_le_pow₀ hK)
  have hFamilySmall : ∀ f ∈ relationSystem T E i j l, Sized2 (3 * ((n + 1) * (n + 1)) + 7) (12 * ((n : ℝ) + 1) * J) f := by
    rintro f (⟨z, hz, -, rfl⟩ | rfl)
    · exact ((small_cubic_relation_poly hdn hK (hT z hz)).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).sized_of_small
        (cubic_coeff_bound_le_exp n hIndexJ)
    · exact ((small_inverse_constraint i j l).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).sized_of_small
        (cubic_coeff_bound_le_exp n hIndexJ)
  have hcard : Fintype.card (ParamVars2 d n) ≤ 3 * ((n + 1) * (n + 1)) + 7 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith
  obtain ⟨F, hFMem, hSplit, u, hF, hu, hHeight⟩ := zero _ _ (ParamVars2 d n) _ hcard (by positivity) hFamilySmall ⟨u₀, hESpec⟩
  have hGBound : G (3 * ((n + 1) * (n + 1)) + 7) * (13 * (n + 1)) ≤ G' n := by
    have g := hG.1
    have h1 : n + 1 ≤ G^[2] n := g.up (g.add_le_iterate 1 n) (by norm_num)
    have hk : ∀ c ≤ 1000, c ≤ G^[2] n := fun c hc => hc.trans (g.thousand_le_iterate n)
    have hsq : (n + 1) * (n + 1) ≤ G^[3] n := g.val_prod_le_add h1 h1
    have h3 : 3 * ((n + 1) * (n + 1)) ≤ G^[4] n := g.val_prod_le_add (g.up (hk 3 (by norm_num)) (by norm_num)) hsq
    have hg : 3 * ((n + 1) * (n + 1)) + 7 ≤ G^[5] n := g.val_add_le h3 (g.up (hk 7 (by norm_num)) (by norm_num))
    have hc : 13 * (n + 1) ≤ G^[6] n := g.up (g.val_prod_le_add (hk 13 (by norm_num)) h1) (by norm_num)
    exact hG.le (g.val_prod_le_add (g.growth_le_step hg) hc) (by norm_num)
  have hGJBound : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J) ≤ G' n * J := by
    have hcast : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) ≤ G' n := by exact_mod_cast hGBound
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J)
        ≤ (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1) * J) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hcast (by linarith)
  refine ⟨F, hFMem, hSplit, ⟨hF.1.trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) hGBound), hF.2.trans hGJBound⟩,
    split_cubic_data_of_common_zero _ hE u hu ?_ fun s => (hHeight s).trans hGJBound⟩
  rw [logHeight₁_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

end ArithmeticResults.IntegralPointCounting
