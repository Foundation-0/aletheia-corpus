import Mathlib
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Statements
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.TaylorBound
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.IteratedDerivationBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.RelationPolyNorms

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimate.G IsogenyEstimate.E

noncomputable section

def pn (P : Polynomial IntPolynomialTenVariables) : ℕ := ∑ i ∈ P.support, mvNorm (P.coeff i)

theorem mvNorm_zero' : mvNorm (0 : IntPolynomialTenVariables) = 0 := by simp [mvNorm]

theorem coeffNormSum_eq_sum (P : Polynomial IntPolynomialTenVariables) (S : Finset ℕ) (h : P.support ⊆ S) :
    pn P = ∑ i ∈ S, mvNorm (P.coeff i) := by
  unfold pn
  apply Finset.sum_subset h
  intro i _ hi
  rw [Polynomial.notMem_support_iff.1 hi, mvNorm_zero']

theorem mvNorm_add_le (a b : IntPolynomialTenVariables) : mvNorm (a + b) ≤ mvNorm a + mvNorm b := by
  have := (normTotalDegreeSumLe_holds (Fin 10) (Fin 2) Finset.univ ![a, b]).1
  simpa [Fin.sum_univ_two] using this

theorem mvNorm_mul_le (a b : IntPolynomialTenVariables) : mvNorm (a * b) ≤ mvNorm a * mvNorm b := (normTotalDegreeMulLe_holds _ a b).1

theorem polyNorm_add_le (P Q : Polynomial IntPolynomialTenVariables) : pn (P + Q) ≤ pn P + pn Q := by
  classical
  rw [coeffNormSum_eq_sum (P + Q) (P.support ∪ Q.support) Polynomial.support_add,
    coeffNormSum_eq_sum P (P.support ∪ Q.support) Finset.subset_union_left,
    coeffNormSum_eq_sum Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact mvNorm_add_le _ _

theorem polyNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial IntPolynomialTenVariables) :
    pn (∑ i ∈ s, f i) ≤ ∑ i ∈ s, pn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pn]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coeffNormSum_monomial_le (n : ℕ) (a : IntPolynomialTenVariables) : pn (Polynomial.monomial n a) ≤ mvNorm a := by
  classical
  rw [coeffNormSum_eq_sum _ {n} (Polynomial.support_monomial_subset n a)]
  simp

theorem polyNorm_mul_le (P Q : Polynomial IntPolynomialTenVariables) : pn (P * Q) ≤ pn P * pn Q := by
  rw [Polynomial.mul_eq_sum_sum]
  calc _ ≤ ∑ i ∈ P.support, pn (Q.sum fun j a => Polynomial.monomial (i + j) (P.coeff i * a)) :=
        polyNorm_sum_le _ _
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, mvNorm (P.coeff i) * mvNorm (Q.coeff j) :=
        Finset.sum_le_sum fun i _ => by
          simp only [Polynomial.sum]
          exact (polyNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
            (coeffNormSum_monomial_le _ _).trans (mvNorm_mul_le _ _))
    _ = pn P * pn Q := by rw [pn, pn, Finset.sum_mul_sum]

theorem mvNorm_one' : mvNorm (1 : IntPolynomialTenVariables) = 1 := by simp [mvNorm]

theorem coeffNormSum_C_le (a : IntPolynomialTenVariables) : pn (Polynomial.C a) ≤ mvNorm a := by
  rw [← Polynomial.monomial_zero_left]; exact coeffNormSum_monomial_le _ _

theorem coeffNormSum_X_le : pn (Polynomial.X : Polynomial IntPolynomialTenVariables) ≤ 1 := by
  rw [← Polynomial.monomial_one_one_eq_X]
  exact (coeffNormSum_monomial_le _ _).trans mvNorm_one'.le

theorem polyNorm_pow_le (P : Polynomial IntPolynomialTenVariables) (i : ℕ) : pn (P ^ i) ≤ pn P ^ i := by
  induction i with
  | zero => simpa using (coeffNormSum_C_le 1).trans mvNorm_one'.le
  | succ i ih => rw [pow_succ, pow_succ]; exact (polyNorm_mul_le _ _).trans (Nat.mul_le_mul ih le_rfl)

theorem coeffNormSum_map_le (f : IntPolynomialTenVariables →+* IntPolynomialTenVariables) (P : Polynomial IntPolynomialTenVariables) (d Mf : ℕ)
    (hf : ∀ a : IntPolynomialTenVariables, a.totalDegree ≤ d → mvNorm (f a) ≤ mvNorm a * Mf)
    (hd : ∀ n, (P.coeff n).totalDegree ≤ d) : pn (P.map f) ≤ pn P * Mf := by
  rw [coeffNormSum_eq_sum _ P.support (Polynomial.support_map_subset f P), pn, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_map]; exact hf _ (hd i)

def HasLinearCoeffDegreeBound (P : Polynomial IntPolynomialTenVariables) (a b : ℕ) : Prop := ∀ n, (P.coeff n).totalDegree ≤ a + b * n

theorem Wd_mono {P : Polynomial IntPolynomialTenVariables} {a b a' b' : ℕ} (h : HasLinearCoeffDegreeBound P a b) (ha : a ≤ a') (hb : b ≤ b') :
    HasLinearCoeffDegreeBound P a' b' := fun n => (h n).trans (Nat.add_le_add ha (Nat.mul_le_mul_right n hb))

theorem Wd_add {P Q : Polynomial IntPolynomialTenVariables} {a b : ℕ} (hP : HasLinearCoeffDegreeBound P a b) (hQ : HasLinearCoeffDegreeBound Q a b) : HasLinearCoeffDegreeBound (P + Q) a b :=
  fun n => by
    rw [Polynomial.coeff_add]
    exact (totalDegree_add _ _).trans (max_le (hP n) (hQ n))

theorem Wd_zero (a b : ℕ) : HasLinearCoeffDegreeBound 0 a b := fun n => by simp

theorem Wd_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial IntPolynomialTenVariables) {a b : ℕ}
    (h : ∀ i ∈ s, HasLinearCoeffDegreeBound (f i) a b) : HasLinearCoeffDegreeBound (∑ i ∈ s, f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Wd_zero a b
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact Wd_add (h x (Finset.mem_insert_self x s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Wd_mul {P Q : Polynomial IntPolynomialTenVariables} {a a' b : ℕ} (hP : HasLinearCoeffDegreeBound P a b) (hQ : HasLinearCoeffDegreeBound Q a' b) :
    HasLinearCoeffDegreeBound (P * Q) (a + a') b := fun n => by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x hx => ?_)
  have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  refine (totalDegree_mul _ _).trans ?_
  calc _ ≤ (a + b * x.1) + (a' + b * x.2) := Nat.add_le_add (hP x.1) (hQ x.2)
    _ = a + a' + b * n := by rw [← hx]; ring

theorem Wd_C (p : IntPolynomialTenVariables) (a b : ℕ) (h : p.totalDegree ≤ a) : HasLinearCoeffDegreeBound (Polynomial.C p) a b := fun n => by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact h.trans (Nat.le_add_right _ _)
  · simp

theorem hasLinearCoeffDegreeBound_C_mul_X_pow (p : IntPolynomialTenVariables) (m a b : ℕ) (h : p.totalDegree ≤ a + b * m) :
    HasLinearCoeffDegreeBound (Polynomial.C p * Polynomial.X ^ m) a b := fun n => by
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hn
  · rw [hn]; exact h
  · simp

theorem Wd_X (b : ℕ) : HasLinearCoeffDegreeBound (Polynomial.X : Polynomial IntPolynomialTenVariables) 0 b := fun n => by
  rw [Polynomial.coeff_X]
  split_ifs <;> simp

theorem Wd_one (a b : ℕ) : HasLinearCoeffDegreeBound (1 : Polynomial IntPolynomialTenVariables) a b := by
  simpa using Wd_C 1 a b (by simp)

theorem Wd_pow {P : Polynomial IntPolynomialTenVariables} {a b : ℕ} (h : HasLinearCoeffDegreeBound P a b) (i : ℕ) : HasLinearCoeffDegreeBound (P ^ i) (i * a) b := by
  induction i with
  | zero => simpa using Wd_one 0 b
  | succ i ih => rw [pow_succ, Nat.succ_mul]; exact Wd_mul ih h

theorem Wd_shift {P : Polynomial IntPolynomialTenVariables} {a b : ℕ} (h : HasLinearCoeffDegreeBound P a b) (h0 : P.coeff 0 = 0) :
    HasLinearCoeffDegreeBound P 0 (a + b) := fun n => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  · calc _ ≤ a + b * n := h n
      _ ≤ 0 + (a + b) * n := by nlinarith

theorem Wd_map (f : IntPolynomialTenVariables →+* IntPolynomialTenVariables) {P : Polynomial IntPolynomialTenVariables} {a b : ℕ}
    (hf : ∀ p : IntPolynomialTenVariables, (f p).totalDegree ≤ p.totalDegree) (h : HasLinearCoeffDegreeBound P a b) : HasLinearCoeffDegreeBound (P.map f) a b :=
  fun n => by rw [Polynomial.coeff_map]; exact (hf _).trans (h n)

theorem mvNorm_C_le (a : ℤ) : mvNorm (C a : IntPolynomialTenVariables) ≤ a.natAbs := by
  classical
  by_cases ha : a = 0
  · simp [ha, mvNorm]
  · rw [MvPolynomial.C_apply, mvNorm, MvPolynomial.support_monomial, if_neg ha,
      Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

theorem mvNorm_X' (i : Fin 10) : mvNorm (X i : IntPolynomialTenVariables) = 1 := by
  classical
  simp [mvNorm, MvPolynomial.support_X]

theorem totalDegree_mvNorm_atY_le (b : Y) : (atY b).totalDegree ≤ b.totalDegree ∧ mvNorm (atY b) ≤ mvNorm b := by
  have h := G4subst_holds (Fin 5) (Fin 10) b yVar
  refine ⟨h.2 fun i => by simp [yVar], ?_⟩
  have := h.1 1 le_rfl fun i => by simp [yVar, mvNorm_X']
  simpa [atY] using this

theorem totalDegree_mvNorm_iterate_derivation_le (j : ℕ) (i : Fin 5) : (atY ((D ℤ)^[j] (X i))).totalDegree ≤ 1 + 2 * j ∧
    mvNorm (atY ((D ℤ)^[j] (X i))) ≤ (100 * (j + 1)) ^ j := by
  have h := iterated_derivation_degree_norm_bound j i
  have h2 := totalDegree_mvNorm_atY_le ((D ℤ)^[j] (X i))
  exact ⟨h2.1.trans h.1, h2.2.trans h.2⟩

theorem totalDegree_C_natCast_mul_le (n : ℕ) (p : IntPolynomialTenVariables) : (C ((n : ℕ) : ℤ) * p).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]

theorem hasLinearCoeffDegreeBound_taylorTailPolynomial (μ T c : ℕ) : HasLinearCoeffDegreeBound (taylorTailPolynomial μ T c) (2 * μ + 3) 2 := by
  unfold taylorTailPolynomial
  refine Wd_add (Wd_C _ _ _ (by rw [totalDegree_C]; exact Nat.zero_le _)) (Wd_sum _ _ fun i _ => Wd_sum _ _ fun j hj => ?_)
  refine hasLinearCoeffDegreeBound_C_mul_X_pow _ _ _ _ ((totalDegree_C_natCast_mul_le _ _).trans ((totalDegree_mvNorm_iterate_derivation_le j _).1.trans ?_))
  have := (Finset.mem_Ioo.1 hj).1
  omega

theorem hasLinearCoeffDegreeBound_taylorTailPolynomial_zero (μ T c : ℕ) : HasLinearCoeffDegreeBound (taylorTailPolynomial μ T c) (2 * T) 0 := by
  unfold taylorTailPolynomial
  refine Wd_add (Wd_C _ _ _ (by rw [totalDegree_C]; exact Nat.zero_le _)) (Wd_sum _ _ fun i _ => Wd_sum _ _ fun j hj => ?_)
  refine hasLinearCoeffDegreeBound_C_mul_X_pow _ _ _ _ ((totalDegree_C_natCast_mul_le _ _).trans ((totalDegree_mvNorm_iterate_derivation_le j _).1.trans ?_))
  have := (Finset.mem_Ioo.1 hj).2
  omega

theorem coeffNormSum_C_mul_X_pow_le (p : IntPolynomialTenVariables) (m : ℕ) : pn (Polynomial.C p * Polynomial.X ^ m) ≤ mvNorm p := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact coeffNormSum_monomial_le _ _

theorem polyNorm_taylorTailPolynomial_le (μ T c : ℕ) :
    pn (taylorTailPolynomial μ T c) ≤ (3 * T + 1) * ((c + 1) ^ 3 * μ.factorial * T.factorial * (100 * T) ^ T) := by
  unfold taylorTailPolynomial
  set Bd := (c + 1) ^ 3 * μ.factorial * T.factorial * (100 * T) ^ T
  have hT : 1 ≤ (100 * T) ^ T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · simp [h]
    · exact Nat.one_le_pow _ _ (by omega)
  have hc0 : mvNorm (C ((μ.factorial * T.factorial : ℕ) : ℤ) : IntPolynomialTenVariables) ≤ Bd := by
    refine (mvNorm_C_le _).trans ?_
    simp only [Int.natAbs_natCast, Bd]
    have : 1 ≤ (c + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc μ.factorial * T.factorial = 1 * μ.factorial * T.factorial * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul this le_rfl) le_rfl) hT
  have hterm : ∀ i : Fin 3, ∀ j ∈ Finset.Ioo μ T,
      pn (Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        atY ((D ℤ)^[j] (X (IsogenyEstimate.M.indexPQR i)))) * Polynomial.X ^ (j - μ - 1)) ≤ Bd := by
    intro i j hj
    have hjT : j < T := (Finset.mem_Ioo.1 hj).2
    refine (coeffNormSum_C_mul_X_pow_le _ _).trans ((mvNorm_mul_le _ _).trans ?_)
    refine Nat.mul_le_mul ((mvNorm_C_le _).trans ?_) ((totalDegree_mvNorm_iterate_derivation_le j _).2.trans ?_)
    · simp only [Int.natAbs_natCast]
      refine Nat.mul_le_mul (Nat.mul_le_mul ?_ le_rfl) (Nat.div_le_self _ _)
      calc c ^ (i.val + 1) ≤ (c + 1) ^ (i.val + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    · calc (100 * (j + 1)) ^ j ≤ (100 * T) ^ j := Nat.pow_le_pow_left (by omega) _
        _ ≤ (100 * T) ^ T := Nat.pow_le_pow_right (by omega) hjT.le
  refine (polyNorm_add_le _ _).trans ?_
  refine (Nat.add_le_add ((coeffNormSum_C_le _).trans hc0) ((polyNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (polyNorm_sum_le _ _).trans (Finset.sum_le_sum (hterm i))))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Ioo, smul_eq_mul]
  have : T - μ - 1 ≤ T := by omega
  nlinarith

theorem totalDegree_mul_C_natCast_le (p : IntPolynomialTenVariables) (n : ℕ) : (p * C ((n : ℕ) : ℤ)).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]

theorem mvNorm_mul_C_natCast_le (p : IntPolynomialTenVariables) (n : ℕ) : mvNorm (p * C ((n : ℕ) : ℤ)) ≤ mvNorm p * n :=
  (mvNorm_mul_le _ _).trans (Nat.mul_le_mul le_rfl ((mvNorm_C_le _).trans (by simp)))

theorem mvNorm_C_natCast_mul_le (p : IntPolynomialTenVariables) (n : ℕ) : mvNorm (C ((n : ℕ) : ℤ) * p) ≤ n * mvNorm p :=
  (mvNorm_mul_le _ _).trans (Nat.mul_le_mul ((mvNorm_C_le _).trans (by simp)) le_rfl)

theorem combinedRelationPoly_hasLinearCoeffDegreeBound_gen (lam : Fin 10 → IntPolynomialTenVariables) (μ T' c : ℕ) (N Pp : Polynomial IntPolynomialTenVariables) (α β' : IntPolynomialTenVariables)
    (a1 b dα dβ dN dP : ℕ)
    (hX : HasLinearCoeffDegreeBound (Polynomial.X * (taylorTailPolynomial μ (T' + μ) c).map (bind₁ lam)) a1 b)
    (hα : α.totalDegree ≤ dα) (hβ : β'.totalDegree ≤ dβ) (hN : HasLinearCoeffDegreeBound N dN 0)
    (hP : ∀ n, (Pp.coeff n).totalDegree ≤ dP) :
    HasLinearCoeffDegreeBound (CombinedRelationPoly lam μ T' c N Pp α β') (dα + dN + (dβ + (dP + Pp.natDegree * a1))) b := by
  unfold CombinedRelationPoly
  refine Wd_add (Wd_mono (a' := dα + dN + (dβ + (dP + Pp.natDegree * a1)))
    (Wd_mul (Wd_C _ dα b ((totalDegree_C_natCast_mul_le _ _).trans hα)) (Wd_mono hN le_rfl (Nat.zero_le b)))
    (by omega) le_rfl) (Wd_mono (a' := dα + dN + (dβ + (dP + Pp.natDegree * a1)))
    (Wd_mul (Wd_C _ dβ b hβ) (Wd_sum (a := dP + Pp.natDegree * a1) _ _ fun i hi => ?_)) (by omega) le_rfl)
  have hi : i ≤ Pp.natDegree := by simpa [Nat.lt_succ_iff] using hi
  exact Wd_mono (Wd_mul (Wd_C _ dP b ((totalDegree_mul_C_natCast_le _ _).trans (hP _))) (Wd_pow hX i))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _) le_rfl

theorem coeffNormSum_Rprime_le (lam : Fin 10 → IntPolynomialTenVariables) (μ T' c : ℕ) (N Pp : Polynomial IntPolynomialTenVariables) (α β' : IntPolynomialTenVariables) (P : ℕ)
    (hP1 : 1 ≤ P) (hXP : pn (Polynomial.X * (taylorTailPolynomial μ (T' + μ) c).map (bind₁ lam)) ≤ P) :
    pn (CombinedRelationPoly lam μ T' c N Pp α β') ≤ (T' + μ).factorial ^ Pp.natDegree * mvNorm α * pn N +
      mvNorm β' * ((∑ n ∈ Finset.range (Pp.natDegree + 1), mvNorm (Pp.coeff n)) *
        (T' + μ).factorial ^ Pp.natDegree * P ^ Pp.natDegree) := by
  unfold CombinedRelationPoly
  set k := Pp.natDegree
  set Tf := (T' + μ).factorial
  refine (polyNorm_add_le _ _).trans (Nat.add_le_add ((polyNorm_mul_le _ _).trans (Nat.mul_le_mul
    ((coeffNormSum_C_le _).trans ((mvNorm_mul_le _ _).trans (Nat.mul_le_mul ((mvNorm_C_le _).trans (by simp)) le_rfl)))
    le_rfl)) ((polyNorm_mul_le _ _).trans (Nat.mul_le_mul (coeffNormSum_C_le _) ?_)))
  refine (polyNorm_sum_le _ _).trans ?_
  have hTf : ∀ i ∈ Finset.range (k + 1), Tf ^ (k - i) ≤ Tf ^ k := fun i _ =>
    Nat.pow_le_pow_right (Nat.factorial_pos _) (Nat.sub_le _ _)
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), mvNorm (Pp.coeff (k - i)) * Tf ^ k * P ^ k :=
        Finset.sum_le_sum fun i hi => by
          have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
          refine (polyNorm_mul_le _ _).trans (Nat.mul_le_mul ((coeffNormSum_C_le _).trans ((mvNorm_mul_C_natCast_le _ _).trans
            (Nat.mul_le_mul le_rfl (hTf i hi)))) ((polyNorm_pow_le _ _).trans ?_))
          exact (Nat.pow_le_pow_left hXP i).trans (Nat.pow_le_pow_right hP1 hi')
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact Finset.sum_range_reflect (fun n => mvNorm (Pp.coeff n)) (k + 1)

theorem polyNorm_X_mul_map_taylorTailPolynomial_le (lam : Fin 10 → IntPolynomialTenVariables) (M : ℕ) (hM : 1 ≤ M) (hlam : ∀ i, mvNorm (lam i) ≤ M)
    (μ T c : ℕ) :
    pn (Polynomial.X * (taylorTailPolynomial μ T c).map (bind₁ lam)) ≤ pn (taylorTailPolynomial μ T c) * M ^ (2 * T) := by
  refine (polyNorm_mul_le _ _).trans ?_
  refine (Nat.mul_le_mul coeffNormSum_X_le le_rfl).trans ?_
  rw [one_mul]
  refine coeffNormSum_map_le _ _ (2 * T) _ (fun a ha => ?_) (fun n => by simpa using hasLinearCoeffDegreeBound_taylorTailPolynomial_zero μ T c n)
  refine ((G4subst_holds (Fin 10) (Fin 10) a lam).1 M hM hlam).trans (Nat.mul_le_mul le_rfl ?_)
  exact Nat.pow_le_pow_right hM ha

end
end IsogenyEstimate.X.RelationPolyNorms
