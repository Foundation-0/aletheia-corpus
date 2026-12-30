module
public import AbcConjecture.NumberFields.Vojta.Effective.Polynomials.PolynomialSize

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities
open MvPolynomial

namespace BoundedLaws

variable {σ τ : Type}

def l1Norm (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem l1Norm_eq_sum_of_subset (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    l1Norm P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold l1Norm
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem l1Norm_zero : l1Norm (0 : MvPolynomial σ ℤ) = 0 := by
  simp [l1Norm]

theorem l1Norm_neg (P : MvPolynomial σ ℤ) : l1Norm (-P) = l1Norm P := by
  simp [l1Norm, support_neg, Int.natAbs_neg]

theorem l1Norm_add_le (P Q : MvPolynomial σ ℤ) : l1Norm (P + Q) ≤ l1Norm P + l1Norm Q := by
  classical
  rw [l1Norm_eq_sum_of_subset (P + Q) (P.support ∪ Q.support) support_add,
    l1Norm_eq_sum_of_subset P (P.support ∪ Q.support) Finset.subset_union_left,
    l1Norm_eq_sum_of_subset Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem l1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (l1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem l1Norm_monomial (m : σ →₀ ℕ) (c : ℤ) : l1Norm (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, l1Norm_zero]
  · simp [l1Norm, support_monomial, hc]

theorem l1Norm_mul_le (P Q : MvPolynomial σ ℤ) : l1Norm (P * Q) ≤ l1Norm P * l1Norm Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (l1Norm_sum_le _ _).trans ?_
  unfold l1Norm
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (l1Norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, l1Norm_monomial, Int.natAbs_mul]

theorem l1Norm_one : l1Norm (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', l1Norm_monomial]
  rfl

theorem l1Norm_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem l1Norm_pow_le (P : MvPolynomial σ ℤ) (n : ℕ) : l1Norm (P ^ n) ≤ l1Norm P ^ n := by
  simpa using l1Norm_prod_le (Finset.range n) fun _ => P

theorem l1Norm_rename_le (f : σ → τ) (P : MvPolynomial σ ℤ) : l1Norm (rename f P) ≤ l1Norm P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (l1Norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, l1Norm_monomial]

theorem exponent_le_totalDegree (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem totalDegree_pderiv_le (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

theorem l1Norm_pderiv_le (P : MvPolynomial σ ℤ) (i : σ) :
    l1Norm (pderiv i P) ≤ P.totalDegree * l1Norm P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (l1Norm_sum_le _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, l1Norm_monomial, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (exponent_le_totalDegree P ha i)

theorem sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {d L : ℕ}
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d ∧ l1Norm (f i) ≤ L) :
    (∑ i ∈ s, f i).totalDegree ≤ d ∧ l1Norm (∑ i ∈ s, f i) ≤ s.card * L := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (h i hi).1), ?_⟩
  calc l1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm (f i) := l1Norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, L := Finset.sum_le_sum fun i hi => (h i hi).2
    _ = s.card * L := by rw [Finset.sum_const, smul_eq_mul]

theorem bounded_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem bounded_zero (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

theorem bounded_X (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  change l1Norm (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, l1Norm_monomial]
  norm_num

theorem bounded_C {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : Bounded g (C m : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C m).le.trans (Nat.zero_le _), ?_⟩
  change l1Norm (C m : MvPolynomial σ ℤ) ≤ 2 ^ g
  rwa [C_apply, l1Norm_monomial]

theorem bounded_neg {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) : Bounded g (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (l1Norm_neg P).le.trans hP.2⟩

theorem bounded_add {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add _ _).trans ((max_le hP.1 hQ.1).trans (Nat.le_succ _)), ?_⟩
  calc l1Norm (P + Q) ≤ l1Norm P + l1Norm Q := l1Norm_add_le _ _
    _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hP.2 hQ.2
    _ = 2 ^ (g + 1) := by ring

theorem bounded_mul {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (l1Norm_mul_le _ _).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add _ _ _).symm)⟩

theorem bounded_pow {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (k : ℕ) : Bounded (k * g) (P ^ k) := by
  refine ⟨(totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hP.1), ?_⟩
  calc l1Norm (P ^ k) ≤ l1Norm P ^ k := l1Norm_pow_le _ _
    _ ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left hP.2 _
    _ = 2 ^ (k * g) := by rw [← pow_mul, mul_comm]

theorem bounded_pderiv {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (i : σ) :
    Bounded (2 * g) (pderiv i P) := by
  refine ⟨(totalDegree_pderiv_le P i).trans (hP.1.trans (by omega)), ?_⟩
  calc l1Norm (pderiv i P) ≤ P.totalDegree * l1Norm P := l1Norm_pderiv_le P i
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) hP.2
    _ = 2 ^ (2 * g) := by ring

theorem bounded_rename {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (f : σ → τ) :
    Bounded g (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (l1Norm_rename_le f P).trans hP.2⟩

theorem card_support_le {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) : P.support.card ≤ 2 ^ g := by
  refine le_trans ?_ hP.2
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun a ha => Int.natAbs_pos.mpr (mem_support_iff.mp ha)

theorem bounded_sum {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨h1, h2⟩ := sum_le s f h
  refine ⟨h1.trans (Nat.le_add_right _ _), h2.trans ?_⟩
  calc s.card * 2 ^ g ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (g + s.card) := by ring

theorem bounded_prod {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (s.card * g) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact bounded_mul (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem term_bound {a b : ℕ} (P : MvPolynomial σ ℤ) (ha : P.totalDegree ≤ a)
    (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, Bounded b (Q i)) {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree ≤ a * b ∧
      l1Norm (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i) ≤ (P.coeff d).natAbs * 2 ^ (a * b) := by
  have hsum : ∑ i ∈ d.support, d i ≤ a := (le_totalDegree hd).trans ha
  constructor
  · calc (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree
        ≤ (C (P.coeff d)).totalDegree + (∏ i ∈ d.support, Q i ^ d i).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + ∑ i ∈ d.support, d i * b := by
        rw [totalDegree_C]
        refine Nat.add_le_add_left ((totalDegree_finsetProd _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hQ i).1)
      _ ≤ a * b := by
        rw [zero_add, ← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ hsum
  · calc l1Norm (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ l1Norm (C (P.coeff d)) * l1Norm (∏ i ∈ d.support, Q i ^ d i) := l1Norm_mul_le _ _
      _ ≤ (P.coeff d).natAbs * ∏ i ∈ d.support, 2 ^ (b * d i) := by
        rw [C_apply, l1Norm_monomial]
        refine Nat.mul_le_mul_left _ ((l1Norm_prod_le _ _).trans (Finset.prod_le_prod fun i _ => ?_))
        rw [pow_mul]
        exact (l1Norm_pow_le _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)
      _ ≤ (P.coeff d).natAbs * 2 ^ (a * b) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_comm a b]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hsum))

theorem bounded_aeval {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, Bounded g' (Q i)) : Bounded (g + g * g') (aeval Q P) := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (term_bound P hP.1 Q hQ hd).1.trans (Nat.le_add_left _ _)
  · calc l1Norm (∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * 2 ^ (g * g') :=
          (l1Norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => (term_bound P hP.1 Q hQ hd).2)
      _ = l1Norm P * 2 ^ (g * g') := by rw [← Finset.sum_mul]; rfl
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := (pow_add _ _ _).symm

theorem bounded_units_smul {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (u : ℤˣ) : Bounded g (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hP
  · simpa using bounded_neg hP

theorem bounded_det {g : ℕ} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, Bounded g (M i j)) : Bounded (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  set n := Fintype.card τ
  have hterm : ∀ p : Equiv.Perm τ, Bounded (n * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := fun p =>
    bounded_units_smul (bounded_prod Finset.univ _ fun i _ => hM (p i) i) _
  rw [Matrix.det_apply]
  obtain ⟨h1, h2⟩ := sum_le Finset.univ _ fun p (_ : p ∈ Finset.univ) => hterm p
  refine ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), h2.trans ?_⟩
  have hfact : n.factorial ≤ 2 ^ (n * n) := calc
    n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (n * n) := (pow_mul _ _ _).symm
  rw [Finset.card_univ, Fintype.card_perm]
  calc n.factorial * 2 ^ (n * g) ≤ 2 ^ (n * n) * 2 ^ (n * g) := Nat.mul_le_mul_right _ hfact
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add]; ring_nf

theorem bounded_of_coeff_eq {ρ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} {Q : MvPolynomial ρ ℤ}
    (φ : (ρ →₀ ℕ) → (σ →₀ ℕ)) (hφ : Function.Injective φ) (hc : ∀ b, Q.coeff b = P.coeff (φ b))
    (hd : ∀ b, b.degree ≤ (φ b).degree) (hP : Bounded g P) : Bounded g Q := by
  classical
  have hmem : ∀ b ∈ Q.support, φ b ∈ P.support := fun b hb => by
    rw [mem_support_iff, ← hc]; exact mem_support_iff.mp hb
  refine ⟨Finset.sup_le fun b hb => (hd b).trans ((le_totalDegree (hmem b hb)).trans hP.1), ?_⟩
  refine le_trans ?_ hP.2
  calc ∑ b ∈ Q.support, (Q.coeff b).natAbs = ∑ b ∈ Q.support, (P.coeff (φ b)).natAbs :=
        Finset.sum_congr rfl fun b _ => by rw [hc]
    _ = ∑ x ∈ Q.support.image φ, (P.coeff x).natAbs := (Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun _ _ _ _ h => hφ h).symm
    _ ≤ ∑ x ∈ P.support, (P.coeff x).natAbs :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmem)

theorem sumAlgEquiv_monomial (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) = monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).1
      (monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).2 c) := by
  simp [sumAlgEquiv, monomial]

theorem coeff_coeff_sumAlgEquiv (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (Finsupp.sumElim a b) := by
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    classical
    have key : m = Finsupp.sumElim a b ↔ Finsupp.sumFinsuppAddEquivProdFinsupp m = (a, b) := by
      rw [← AddEquiv.eq_symm_apply]
      rfl
    rw [sumAlgEquiv_monomial, coeff_monomial, coeff_monomial]
    simp only [key]
    generalize Finsupp.sumFinsuppAddEquivProdFinsupp m = x
    obtain ⟨p, q⟩ := x
    by_cases h1 : p = a <;> by_cases h2 : q = b <;> simp [h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]

theorem bounded_coeff_sumAlgEquiv {g : ℕ} {R : MvPolynomial (σ ⊕ τ) ℤ} (hR : Bounded g R) (a : σ →₀ ℕ) :
    Bounded g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  refine bounded_of_coeff_eq (Finsupp.sumElim a) (fun b b' h => ?_) (coeff_coeff_sumAlgEquiv R a) (fun b => ?_) hR
  · ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)
  · have hb : b = (Finsupp.sumElim a b).comapDomain Sum.inr Sum.inr_injective.injOn := by
      ext i; simp
    conv_lhs => rw [hb]
    exact Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd _

theorem boundedPoly_optionEquivLeft {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : Bounded g R) :
    BoundedPoly g (optionEquivLeft ℤ σ R) := by
  refine ⟨(natDegree_optionEquivLeft ℤ R).le.trans ((degreeOf_le_totalDegree R none).trans hR.1), fun k => ?_⟩
  refine bounded_of_coeff_eq (fun d => d.optionElim k) (fun d d' h => ?_)
    (fun d => optionEquivLeft_coeff_coeff ℤ R k d) (fun d => ?_) hR
  · simpa using congrArg Finsupp.some h
  · have hd : d = (d.optionElim k).some := (Finsupp.some_optionElim k d).symm
    conv_lhs => rw [hd]
    exact Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd _

theorem eq_sum_optionEquivLeft (R : MvPolynomial (Option σ) ℤ) :
    R = ∑ k ∈ Finset.range ((optionEquivLeft ℤ σ R).natDegree + 1),
      rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  conv_lhs => rw [← (optionEquivLeft ℤ σ).symm_apply_apply R]
  rw [optionEquivLeft_symm_apply, Polynomial.aevalTower, Polynomial.eval₂AlgHom_apply,
    Polynomial.eval₂_eq_sum_range]
  rfl

theorem bounded_of_boundedPoly {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : BoundedPoly g (optionEquivLeft ℤ σ R)) : Bounded (2 * g + 1) R := by
  set q := optionEquivLeft ℤ σ R
  rw [eq_sum_optionEquivLeft R]
  have hterm : ∀ k ∈ Finset.range (q.natDegree + 1),
      (rename some (q.coeff k) * X none ^ k).totalDegree ≤ 2 * g ∧
        l1Norm (rename some (q.coeff k) * X none ^ k) ≤ 2 ^ g := fun k hk => by
    have hk' : k ≤ g := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hR.1
    have hq := bounded_rename (hR.2 k) (some : σ → Option σ)
    refine ⟨(totalDegree_mul _ _).trans ?_, (l1Norm_mul_le _ _).trans ?_⟩
    · rw [totalDegree_X_pow]
      have := hq.1
      omega
    · rw [X_pow_eq_monomial, l1Norm_monomial, Int.natAbs_one, mul_one]
      exact hq.2
  obtain ⟨h1, h2⟩ := sum_le _ _ hterm
  refine ⟨h1.trans (Nat.le_succ _), h2.trans ?_⟩
  rw [Finset.card_range]
  calc (q.natDegree + 1) * 2 ^ g ≤ 2 ^ (g + 1) * 2 ^ g :=
        Nat.mul_le_mul_right _ ((Nat.succ_le_succ hR.1).trans Nat.lt_two_pow_self.le)
    _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf

end BoundedLaws

open BoundedLaws in
theorem boundedLaws_alt : BoundedLaws := by
  intro σ τ g g' P Q
  refine ⟨bounded_mono, bounded_zero g, bounded_X, fun m hm => bounded_C hm, bounded_neg, bounded_add,
    bounded_mul, bounded_pow, bounded_pderiv, bounded_rename, card_support_le,
    fun hP f hf => bounded_aeval hP f hf, fun s f hf => ⟨bounded_sum s f hf, bounded_prod s f hf⟩,
    fun M hM => bounded_det M hM, fun R hR a => bounded_coeff_sumAlgEquiv hR a,
    fun R hR => boundedPoly_optionEquivLeft hR, fun R hR => bounded_of_boundedPoly hR⟩

end AbcNumberFields.V.EffectiveHeightInequalities
