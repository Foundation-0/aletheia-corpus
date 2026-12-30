module
public import AbcConjecture.NumberFields.Vojta.Effective.Bound

@[expose] public section

noncomputable section

namespace AbcNumberFields.V.EffectiveHeightInequalities

open MvPolynomial Finset

variable {σ τ : Type}

private def coeffNorm (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem bounded_iff {g : ℕ} {P : MvPolynomial σ ℤ} :
    Bounded g P ↔ P.totalDegree ≤ g ∧ coeffNorm P ≤ 2 ^ g := Iff.rfl

private theorem coeffNorm_eq_sum_of_subset {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : coeffNorm P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem coeffNorm_add_le (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P + Q) ≤ coeffNorm P + coeffNorm Q := by
  classical
  rw [coeffNorm_eq_sum_of_subset (support_add (p := P) (q := Q)),
    coeffNorm_eq_sum_of_subset (Finset.subset_union_left (s₂ := Q.support)),
    coeffNorm_eq_sum_of_subset (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem coeffNorm_neg (P : MvPolynomial σ ℤ) : coeffNorm (-P) = coeffNorm P := by
  simp [coeffNorm, support_neg, Int.natAbs_neg]

private theorem coeffNorm_monomial (m : σ →₀ ℕ) (c : ℤ) :
    coeffNorm (monomial m c) = c.natAbs := by
  classical
  unfold coeffNorm
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem coeffNorm_one : coeffNorm (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, coeffNorm_monomial]; rfl

private theorem coeffNorm_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coeffNorm (f j) := by
  classical
  refine Finset.induction_on s (by simp [coeffNorm]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coeffNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem coeffNorm_mul_le (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P * Q) ≤ coeffNorm P * coeffNorm Q := by
  calc coeffNorm (P * Q)
      = coeffNorm (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
        conv_lhs => rw [P.as_sum, Q.as_sum]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, coeffNorm (∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := coeffNorm_sum_le _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (coeffNorm_sum_le _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => coeffNorm_monomial _ _))
    _ = coeffNorm P * coeffNorm Q := by
        unfold coeffNorm
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

private theorem coeffNorm_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) :
    coeffNorm (P ^ k) ≤ coeffNorm P ^ k := by
  induction k with
  | zero => simp [coeffNorm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coeffNorm_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem coeffNorm_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm (∏ j ∈ s, f j) ≤ ∏ j ∈ s, coeffNorm (f j) := by
  classical
  refine Finset.induction_on s (by simp [coeffNorm_one]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (coeffNorm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem coeffNorm_le_of_coeff_eq {P : MvPolynomial τ ℤ} {R : MvPolynomial σ ℤ}
    {e : (τ →₀ ℕ) → σ →₀ ℕ} (he : Function.Injective e) (h : ∀ d, P.coeff d = R.coeff (e d)) :
    coeffNorm P ≤ coeffNorm R := by
  classical
  calc coeffNorm P = ∑ m ∈ P.support.image e, (R.coeff m).natAbs := by
        rw [Finset.sum_image fun a _ b _ hab => he hab]
        exact Finset.sum_congr rfl fun d _ => by rw [h]
    _ ≤ coeffNorm R := Finset.sum_le_sum_of_subset fun m hm => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        rw [mem_support_iff, ← h]
        exact mem_support_iff.mp hd

private theorem degree_le_of_le {f g : σ →₀ ℕ} (h : f ≤ g) :
    (f.sum fun _ e => e) ≤ g.sum fun _ e => e := by
  have hg : g = f + (g - f) := (add_tsub_cancel_of_le h).symm
  conv_rhs => rw [hg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_right _ _

private theorem apply_le_degree (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  have h := degree_le_of_le (Finsupp.single_le_iff.mpr (le_refl (m i)))
  rwa [Finsupp.sum_single_index rfl] at h

private theorem totalDegree_monomial_le' (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]

private theorem totalDegree_coeffNorm_sum_le {ι : Type} {g : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded g (f i)) :
    (∑ i ∈ s, f i).totalDegree ≤ g ∧ coeffNorm (∑ i ∈ s, f i) ≤ s.card * 2 ^ g := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1), ?_⟩
  refine (coeffNorm_sum_le _ _).trans ?_
  rw [← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).2

private theorem bounded_aeval_monomial {b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, Bounded b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      coeffNorm (aeval Q (monomial m c)) ≤ c.natAbs * 2 ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have hprod : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have hdeg : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [hprod, hdeg]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (coeffNorm_mul_le _ _).trans ?_
    rw [C_apply, coeffNorm_monomial]
    refine Nat.mul_le_mul_left _ ((coeffNorm_prod_le _ _).trans ?_)
    calc ∏ i ∈ m.support, coeffNorm (Q i ^ m i) ≤ ∏ i ∈ m.support, (2 ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (coeffNorm_pow_le _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = 2 ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

private theorem sumAlgEquiv_monomial (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) =
      monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn)
        (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) c) := by
  simp only [sumAlgEquiv, AlgEquiv.trans_apply, ← single_eq_monomial]
  rw [AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.curryAlgEquiv_single]
  rfl

private theorem coeff_coeff_sumAlgEquiv (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) : ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (a.sumElim b) := by
  classical
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    have key : m = a.sumElim b ↔ m.comapDomain Sum.inl Sum.inl_injective.injOn = a ∧
        m.comapDomain Sum.inr Sum.inr_injective.injOn = b := by
      constructor
      · rintro rfl
        constructor <;> ext <;> simp
      · rintro ⟨rfl, rfl⟩
        ext (i | i) <;> simp
    rw [sumAlgEquiv_monomial, coeff_monomial]
    by_cases h1 : m.comapDomain Sum.inl Sum.inl_injective.injOn = a <;>
      by_cases h2 : m.comapDomain Sum.inr Sum.inr_injective.injOn = b <;>
      simp [key, h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]

private theorem optionEquivLeft_rename_some (p : MvPolynomial σ ℤ) :
    optionEquivLeft ℤ σ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, optionEquivLeft_X_some]

private theorem eq_sum_rename_mul_X_pow (R : MvPolynomial (Option σ) ℤ) {n : ℕ}
    (hn : (optionEquivLeft ℤ σ R).natDegree < n) :
    R = ∑ k ∈ range n, rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  apply (optionEquivLeft ℤ σ).injective
  simp only [map_sum, map_mul, map_pow, optionEquivLeft_rename_some, optionEquivLeft_X_none]
  exact Polynomial.as_sum_range_C_mul_X_pow' _ hn

private theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

variable {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem bounded_of_le (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem bounded_monomial (m : σ →₀ ℕ) (c : ℤ) (hm : (m.sum fun _ e => e) ≤ g)
    (hc : c.natAbs ≤ 2 ^ g) : Bounded g (monomial m c) :=
  bounded_iff.mpr ⟨(totalDegree_monomial_le' m c).trans hm, by rwa [coeffNorm_monomial]⟩

private theorem bounded_zero : Bounded g (0 : MvPolynomial σ ℤ) := by
  simpa using bounded_monomial (σ := σ) (g := g) 0 0 (by simp) (by simp)

private theorem bounded_X (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  bounded_monomial _ _ (by simp) (by simp)

private theorem bounded_C (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded g (C m : MvPolynomial σ ℤ) :=
  bounded_monomial _ _ (by simp) hm

private theorem bounded_neg (hP : Bounded g P) : Bounded g (-P) := by
  rw [bounded_iff] at *
  exact ⟨by rw [totalDegree_neg]; exact hP.1, by rw [coeffNorm_neg]; exact hP.2⟩

private theorem bounded_add (hP : Bounded g P) (hQ : Bounded g Q) : Bounded (g + 1) (P + Q) := by
  rw [bounded_iff] at *
  refine ⟨(totalDegree_add _ _).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (coeffNorm_add_le P Q).trans ?_⟩
  rw [pow_succ]
  omega

private theorem bounded_mul (hP : Bounded g P) (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) := by
  rw [bounded_iff] at *
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1), (coeffNorm_mul_le _ _).trans ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

private theorem bounded_pow (hP : Bounded g P) (k : ℕ) : Bounded (k * g) (P ^ k) := by
  rw [bounded_iff] at *
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (coeffNorm_pow_le P k).trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)⟩
  rw [← pow_mul, mul_comm]

private theorem bounded_pderiv (hP : Bounded g P) (i : σ) : Bounded (2 * g) (pderiv i P) := by
  rw [bounded_iff] at *
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le' _ _).trans ((degree_le_of_le tsub_le_self).trans ?_)
    exact (le_totalDegree hm).trans (hP.1.trans (by omega))
  · refine (coeffNorm_sum_le _ _).trans ?_
    calc ∑ m ∈ P.support, coeffNorm (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * g := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [coeffNorm_monomial, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((apply_le_degree m i).trans ((le_totalDegree hm).trans hP.1))
      _ = coeffNorm P * g := by rw [coeffNorm, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 (le_two_pow g)
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem bounded_rename (f : σ → τ) (hP : Bounded g P) : Bounded g (rename f P) := by
  rw [bounded_iff] at *
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeffNorm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, coeffNorm_monomial]

private theorem card_support_le_coeffNorm (P : MvPolynomial σ ℤ) :
    P.support.card ≤ coeffNorm P := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)

private theorem bounded_aeval (hP : Bounded g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded g' (f i)) : Bounded (g + g * g') (aeval f P) := by
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hm : ∀ m ∈ P.support, g' * (m.sum fun _ e => e) ≤ g * g' := fun m hm => by
    rw [mul_comm g]
    exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hP.1)
  rw [bounded_iff] at *
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
    exact ((bounded_aeval_monomial f hf m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
  · refine (coeffNorm_sum_le _ _).trans ?_
    calc ∑ m ∈ P.support, coeffNorm (aeval f (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ (g * g') :=
          Finset.sum_le_sum fun m hmem => (bounded_aeval_monomial f hf m _).2.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hm m hmem)))
      _ = coeffNorm P * 2 ^ (g * g') := by rw [coeffNorm, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := by rw [pow_add]

private theorem bounded_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) : Bounded (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨h1, h2⟩ := totalDegree_coeffNorm_sum_le s f hf
  refine bounded_iff.mpr ⟨h1.trans (Nat.le_add_right _ _), h2.trans ?_⟩
  rw [pow_add, mul_comm (2 ^ g)]
  exact Nat.mul_le_mul_right _ (le_two_pow _)

private theorem bounded_prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) : Bounded (s.card * g) (∏ i ∈ s, f i) := by
  refine bounded_iff.mpr ⟨(totalDegree_finsetProd _ _).trans ?_, (coeffNorm_prod_le _ _).trans ?_⟩
  · rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
  · calc ∏ i ∈ s, coeffNorm (f i) ≤ ∏ _i ∈ s, 2 ^ g :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

private theorem bounded_det [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, Bounded g (M i j)) : Bounded (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  have hterm : ∀ p : Equiv.Perm τ,
      Bounded (Fintype.card τ * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := by
    intro p
    have hprod := bounded_prod Finset.univ (fun i => M (p i) i) fun i _ => hM _ _
    rw [Finset.card_univ] at hprod
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
    · simpa using hprod
    · rw [Units.neg_smul, one_smul]
      exact bounded_neg hprod
  rw [Matrix.det_apply]
  obtain ⟨h1, h2⟩ := totalDegree_coeffNorm_sum_le Finset.univ _ fun p _ => hterm p
  refine bounded_iff.mpr ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), h2.trans ?_⟩
  rw [Finset.card_univ, Fintype.card_perm]
  set n := Fintype.card τ
  calc n.factorial * 2 ^ (n * g) ≤ 2 ^ (n * n) * 2 ^ (n * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left (le_two_pow n) n
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add, mul_add, add_comm]

private theorem bounded_coeff_sumAlgEquiv (R : MvPolynomial (σ ⊕ τ) ℤ) (hR : Bounded g R)
    (a : σ →₀ ℕ) : Bounded g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  rw [bounded_iff] at *
  refine ⟨Finset.sup_le fun b hb => ?_,
    (coeffNorm_le_of_coeff_eq (e := a.sumElim) ?_ (coeff_coeff_sumAlgEquiv R a)).trans hR.2⟩
  · have hmem : a.sumElim b ∈ R.support := by
      rw [mem_support_iff, ← coeff_coeff_sumAlgEquiv]
      exact mem_support_iff.mp hb
    refine le_trans ?_ ((le_totalDegree hmem).trans hR.1)
    rw [Finsupp.sum_sumElim]
    exact Nat.le_add_left _ _
  · intro b b' h
    ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)

private theorem boundedPoly_optionEquivLeft (R : MvPolynomial (Option σ) ℤ) (hR : Bounded g R) :
    BoundedPoly g (optionEquivLeft ℤ σ R) := by
  rw [bounded_iff] at hR
  refine ⟨?_, fun k => bounded_iff.mpr
    ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1,
      (coeffNorm_le_of_coeff_eq (e := fun d => d.optionElim k) ?_
      fun d => optionEquivLeft_coeff_coeff (p := R) (m := k) (d := d)).trans hR.2⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree R none).trans hR.1
  · intro d d' h
    ext i
    simpa using DFunLike.congr_fun h (some i)

private theorem bounded_of_boundedPoly (R : MvPolynomial (Option σ) ℤ)
    (hq : BoundedPoly g (optionEquivLeft ℤ σ R)) : Bounded (2 * g + 1) R := by
  rw [eq_sum_rename_mul_X_pow R (n := g + 1) (Nat.lt_succ_of_le hq.1), bounded_iff]
  have hX : ∀ k, coeffNorm (X none ^ k : MvPolynomial (Option σ) ℤ) = 1 := fun k => by
    rw [X_pow_eq_monomial, coeffNorm_monomial]
    rfl
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    have := (totalDegree_rename_le some _).trans (hq.2 k).1
    have := Finset.mem_range.mp hk
    omega
  · refine (coeffNorm_sum_le _ _).trans ?_
    calc ∑ k ∈ range (g + 1),
          coeffNorm (rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k)
        ≤ ∑ _k ∈ range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => by
          refine (coeffNorm_mul_le _ _).trans ?_
          rw [hX, mul_one]
          exact (bounded_iff.mp (bounded_rename some (hq.2 k))).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (le_two_pow _)
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf

theorem boundedLaws : BoundedLaws := by
  intro σ τ g g' P Q
  refine ⟨bounded_of_le, bounded_zero, bounded_X, bounded_C, bounded_neg, bounded_add, bounded_mul,
    bounded_pow, bounded_pderiv, fun hP f => bounded_rename f hP,
    fun hP => (card_support_le_coeffNorm P).trans (bounded_iff.mp hP).2, bounded_aeval,
    fun s f hf => ⟨bounded_sum s f hf, bounded_prod s f hf⟩, fun M hM => bounded_det M hM,
    bounded_coeff_sumAlgEquiv, boundedPoly_optionEquivLeft, bounded_of_boundedPoly⟩

end AbcNumberFields.V.EffectiveHeightInequalities
