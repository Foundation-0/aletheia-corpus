import Mathlib
import AbelianVarieties.IsogenyEstimate.Elimination.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.E.EliminationCoefficientCount

open MvPolynomial MonomialOrder

noncomputable section

abbrev mo (n : ℕ) : MonomialOrder (Fin n) := MonomialOrder.degLex (σ := (Fin n)ᵒᵈ)

theorem mo_degree_degree_eq_totalDegree {F : Type} [CommSemiring F] {n : ℕ} (f : MvPolynomial (Fin n) F) :
    ((mo n).degree f).degree = f.totalDegree :=
  MvPolynomial.degree_degLexDegree (σ := (Fin n)ᵒᵈ) (f := f)

theorem totalDegree_le_of_mo_degree_le {F : Type} [CommSemiring F] {n : ℕ} {f g : MvPolynomial (Fin n) F}
    (h : (mo n).degree f ≼[mo n] (mo n).degree g) : f.totalDegree ≤ g.totalDegree :=
  MvPolynomial.degLex_totalDegree_monotone (σ := (Fin n)ᵒᵈ) h

theorem apply_le_deg {n : ℕ} (c : Fin n →₀ ℕ) (k : Fin n) : c k ≤ c.degree := by
  classical
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (f := fun i => c i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

theorem apply_le_totalDegree {R : Type} [CommSemiring R] {n : ℕ} {p : MvPolynomial (Fin n) R}
    {c : Fin n →₀ ℕ} (hc : c ∈ p.support) (k : Fin n) : c k ≤ p.totalDegree :=
  le_trans (apply_le_deg c k) (le_totalDegree hc)

theorem two_le_degree {n : ℕ} (c : Fin n →₀ ℕ) {j k : Fin n} (hjk : k ≠ j) :
    c k + c j ≤ c.degree := by
  classical
  rw [Finsupp.degree_eq_sum, ← Finset.sum_pair hjk]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem lead_degree {F : Type} [Field F] {n : ℕ} (j : Fin n) (f : MvPolynomial (Fin n) F)
    (hf : HasPurePowerLeadingTerm j f) : (mo n).degree f = Finsupp.single j f.totalDegree := by
  classical
  obtain ⟨hv, hc⟩ := hf
  have hmem : Finsupp.single j f.totalDegree ∈ f.support := mem_support_iff.mpr hc
  have hle : ∀ c ∈ f.support, c ≼[mo n] Finsupp.single j f.totalDegree := by
    intro c hcs
    by_cases hce : c = Finsupp.single j f.totalDegree
    · rw [hce]
    · apply le_of_lt
      have hdeg : c.degree ≤ f.totalDegree := le_totalDegree hcs
      have hzero : ∀ k : Fin n, j < k → c k = 0 := by
        intro k hk
        by_contra hne
        have hkv : k ∈ f.vars := (mem_vars_iff_mem_support k).mpr ⟨c, hcs, Finsupp.mem_support_iff.mpr hne⟩
        have := hv hkv
        simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact absurd hk (not_lt.mpr this)
      have hj : c j < f.totalDegree := by
        rcases lt_or_eq_of_le (le_trans (apply_le_deg c j) hdeg) with h | h
        · exact h
        · exfalso; apply hce
          ext k
          by_cases hkj : k = j
          · subst hkj; simp [h]
          · have := two_le_degree c hkj
            rw [Finsupp.single_apply, if_neg (Ne.symm hkj)]
            have h2 : c.degree = c j := by
              have := apply_le_deg c j
              omega
            omega
      have key : toDegLex (α := (Fin n)ᵒᵈ →₀ ℕ) c <
          toDegLex (α := (Fin n)ᵒᵈ →₀ ℕ) (Finsupp.single j f.totalDegree) := by
        rw [Finsupp.DegLex.lt_iff]
        simp only [ofDegLex_toDegLex]
        rcases lt_or_eq_of_le hdeg with h | h
        · left; exact lt_of_lt_of_eq h (Finsupp.degree_single j f.totalDegree).symm
        · right
          refine ⟨h.trans (Finsupp.degree_single j f.totalDegree).symm, ?_⟩
          rw [Finsupp.Lex.lt_iff]
          refine ⟨OrderDual.toDual j, ?_, ?_⟩
          · intro k hk
            have hk' : j < OrderDual.ofDual k := hk
            have h1 : c (OrderDual.ofDual k) = 0 := hzero _ hk'
            have h2 : (Finsupp.single j f.totalDegree) (OrderDual.ofDual k) = 0 := by
              rw [Finsupp.single_apply, if_neg (ne_of_lt hk')]
            exact h1.trans h2.symm
          · show c j < (Finsupp.single j f.totalDegree) j
            rw [Finsupp.single_eq_same]; exact hj
      exact (MonomialOrder.degLex_lt_iff (σ := (Fin n)ᵒᵈ)).mpr key
  apply (mo n).toSyn.injective
  apply le_antisymm
  · exact (MonomialOrder.degree_le_iff).mpr hle
  · exact MonomialOrder.le_degree hmem

def Red {F : Type} [CommSemiring F] {n : ℕ} (z0 : ℕ) (e : Fin n → ℕ)
    (r : MvPolynomial (Fin n) F) : Prop :=
  ∀ c ∈ r.support, ∀ j : Fin n, z0 ≤ j.val → c j < e j

theorem mem_upSet {n : ℕ} (z0 : ℕ) (j : Fin n) : j ∈ upSet (n := n) z0 ↔ z0 ≤ j.val := by
  simp [upSet]

theorem divide {F : Type} [Field F] {n : ℕ} (z0 : ℕ) (b : Fin n → MvPolynomial (Fin n) F)
    (hb : ∀ j : Fin n, z0 ≤ j.val → Lead j (b j)) (f : MvPolynomial (Fin n) F) :
    ∃ (g : Fin n → MvPolynomial (Fin n) F) (r : MvPolynomial (Fin n) F),
      f = ∑ j ∈ upSet z0, g j * b j + r ∧
      (∀ j, g j = 0 ∨ (g j).totalDegree + (b j).totalDegree ≤ f.totalDegree) ∧
      r.totalDegree ≤ f.totalDegree ∧ Red z0 (fun j => (b j).totalDegree) r := by
  classical
  let bb : {j : Fin n // z0 ≤ j.val} → MvPolynomial (Fin n) F := fun j => b j.1
  have hdeg : ∀ j : {j : Fin n // z0 ≤ j.val},
      (mo n).degree (bb j) = Finsupp.single j.1 (b j.1).totalDegree :=
    fun j => lead_degree j.1 (b j.1) (hb j.1 j.2).1
  have hunit : ∀ j, IsUnit ((mo n).leadingCoeff (bb j)) := by
    intro j
    rw [isUnit_iff_ne_zero, MonomialOrder.leadingCoeff, hdeg j]
    exact (hb j.1 j.2).1.2
  obtain ⟨g, r, hf, hgd, hr⟩ := (mo n).div hunit f
  let G : Fin n → MvPolynomial (Fin n) F := fun j => if h : z0 ≤ j.val then g ⟨j, h⟩ else 0
  have hsum : Finsupp.linearCombination (MvPolynomial (Fin n) F) bb g =
      ∑ j ∈ upSet z0, G j * b j := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun i => by simp)]
    rw [Finset.sum_subtype (upSet z0) (fun x => mem_upSet z0 x)]
    apply Finset.sum_congr rfl
    intro x _
    simp [G, x.2, bb, smul_eq_mul, mul_comm]
  have hb0 : ∀ j : Fin n, z0 ≤ j.val → b j ≠ 0 := by
    intro j hj h0
    have := (hb j hj).1.2
    rw [h0] at this
    simp at this
  have hG2 : ∀ j, G j = 0 ∨ (G j).totalDegree + (b j).totalDegree ≤ f.totalDegree := by
    intro j
    by_cases hj : z0 ≤ j.val
    · by_cases hg : g ⟨j, hj⟩ = 0
      · left; simp [G, hj, hg]
      · right
        have h1 := totalDegree_le_of_mo_degree_le (hgd ⟨j, hj⟩)
        have h2 : (bb ⟨j, hj⟩ * g ⟨j, hj⟩).totalDegree = (b j).totalDegree + (g ⟨j, hj⟩).totalDegree :=
          totalDegree_mul_of_isDomain (hb0 j hj) hg
        have h3 : G j = g ⟨j, hj⟩ := by simp [G, hj]
        rw [h3]
        omega
    · left; simp [G, hj]
  have hr' : r = f - ∑ j ∈ upSet z0, G j * b j := by
    rw [← hsum]; exact eq_sub_of_add_eq' hf.symm
  refine ⟨G, r, ?_, hG2, ?_, ?_⟩
  · rw [← hsum]; exact hf
  · rw [hr']
    refine le_trans (totalDegree_sub _ _) (max_le le_rfl ?_)
    refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
    rcases hG2 j with h | h
    · simp [h]
    · exact le_trans (totalDegree_mul _ _) (by omega)
  · intro c hc j hj
    have := hr c hc ⟨j, hj⟩
    rw [hdeg ⟨j, hj⟩, Finsupp.single_le_iff] at this
    exact not_le.mp this

theorem coeff_sum_mul_deg {F : Type} [Field F] {n : ℕ} (z0 ω D0 : ℕ)
    (Rel A : Fin n → Polynomial (MvPolynomial (Fin n) F))
    (hω : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i)
    (hA : ∀ j a, (A j).coeff a = 0 ∨
      ((A j).coeff a).totalDegree + ((Rel j).coeff 0).totalDegree ≤ D0 + ω * a)
    (i : ℕ) : ((∑ j ∈ upSet z0, A j * Rel j).coeff i).totalDegree ≤ D0 + ω * i := by
  rw [Polynomial.finsetSum_coeff]
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun j hj => ?_)
  rw [Polynomial.coeff_mul]
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun x hx => ?_)
  have hj' := (mem_upSet z0 j).mp hj
  rcases x with ⟨a, b⟩
  dsimp only at hx ⊢
  have hx' : a + b = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  subst hx'
  rcases hA j a with h | h
  · simp [h]
  · refine le_trans (totalDegree_mul _ _) ?_
    by_cases h2 : b = 0
    · subst h2; simp only [Nat.add_zero]; exact le_trans (by omega) h
    · have := hω j hj' b (by omega)
      rw [mul_add]
      nlinarith

theorem coeff_monomial_mul_gen {S : Type} [CommSemiring S] (i' i : ℕ) (m : S) (P : Polynomial S) :
    (Polynomial.monomial i' m * P).coeff i = if i' ≤ i then m * P.coeff (i - i') else 0 := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul']
  split_ifs <;> simp

theorem reduce {F : Type} [Field F] {n : ℕ} (z0 ω D0 : ℕ)
    (Rel : Fin n → Polynomial (MvPolynomial (Fin n) F))
    (hL : ∀ j : Fin n, z0 ≤ j.val → Lead j ((Rel j).coeff 0))
    (hω : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i)
    (P : Polynomial (MvPolynomial (Fin n) F)) (hP : ∀ i, (P.coeff i).totalDegree ≤ D0 + ω * i) :
    ∀ T : ℕ, ∃ (A : Fin n → Polynomial (MvPolynomial (Fin n) F))
      (R : Polynomial (MvPolynomial (Fin n) F)),
      (∀ j a, (A j).coeff a = 0 ∨
        ((A j).coeff a).totalDegree + ((Rel j).coeff 0).totalDegree ≤ D0 + ω * a) ∧
      (∀ a, (R.coeff a).totalDegree ≤ D0 + ω * a ∧
        Red z0 (fun j => ((Rel j).coeff 0).totalDegree) (R.coeff a)) ∧
      (∀ j a, T ≤ a → (A j).coeff a = 0) ∧ (∀ a, T ≤ a → R.coeff a = 0) ∧
      ∀ i < T, (P - ∑ j ∈ upSet z0, A j * Rel j - R).coeff i = 0 := by
  intro T
  induction T with
  | zero =>
    refine ⟨0, 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro j a; left; simp
    · intro a; simp [Red]
    · intro j a _; simp
    · intro a _; simp
    · intro i hi; omega
  | succ T ih =>
    obtain ⟨A, R, hA, hR, hA0, hR0, heq⟩ := ih
    set Q := P - ∑ j ∈ upSet z0, A j * Rel j - R with hQ
    have hQd : ∀ i, (Q.coeff i).totalDegree ≤ D0 + ω * i := by
      intro i
      rw [hQ, Polynomial.coeff_sub, Polynomial.coeff_sub]
      exact le_trans (totalDegree_sub _ _) (max_le (le_trans (totalDegree_sub _ _)
        (max_le (hP i) (coeff_sum_mul_deg z0 ω D0 Rel A hω hA i))) (hR i).1)
    obtain ⟨g, r, hgr, hg, hr, hred⟩ := divide z0 (fun j => (Rel j).coeff 0) hL (Q.coeff T)
    let g' : Fin n → MvPolynomial (Fin n) F := fun j => if z0 ≤ j.val then g j else 0
    refine ⟨fun j => A j + Polynomial.monomial T (g' j), R + Polynomial.monomial T r,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro j a
      simp only [Polynomial.coeff_add, Polynomial.coeff_monomial]
      by_cases ha : T = a
      · subst ha
        rw [hA0 j T le_rfl, zero_add, if_pos rfl]
        by_cases hj : z0 ≤ j.val
        · rcases hg j with h | h
          · left; simp [g', hj, h]
          · right; simp only [g', hj, if_true]; exact le_trans h (hQd T)
        · left; simp [g', hj]
      · rw [if_neg ha, add_zero]; exact hA j a
    · intro a
      simp only [Polynomial.coeff_add, Polynomial.coeff_monomial]
      by_cases ha : T = a
      · subst ha
        rw [hR0 T le_rfl, zero_add, if_pos rfl]
        exact ⟨le_trans hr (hQd T), hred⟩
      · rw [if_neg ha, add_zero]; exact hR a
    · intro j a ha
      simp only [Polynomial.coeff_add, Polynomial.coeff_monomial]
      rw [hA0 j a (by omega), if_neg (by omega), add_zero]
    · intro a ha
      simp only [Polynomial.coeff_add, Polynomial.coeff_monomial]
      rw [hR0 a (by omega), if_neg (by omega), add_zero]
    · intro i hi
      have hexp : P - ∑ j ∈ upSet z0, (A j + Polynomial.monomial T (g' j)) * Rel j -
          (R + Polynomial.monomial T r) =
          Q - ∑ j ∈ upSet z0, Polynomial.monomial T (g' j) * Rel j - Polynomial.monomial T r := by
        rw [hQ]; simp only [add_mul, Finset.sum_add_distrib]; ring
      rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
      simp only [coeff_monomial_mul_gen, Polynomial.coeff_monomial]
      by_cases hiT : i < T
      · rw [heq i hiT]
        simp [not_le.mpr hiT, (ne_of_lt hiT).symm]
      · have hiT' : i = T := by omega
        subst hiT'
        have hs : ∑ j ∈ upSet z0, (if i ≤ i then g' j * (Rel j).coeff (i - i) else 0) =
            ∑ j ∈ upSet z0, g j * (Rel j).coeff 0 := by
          apply Finset.sum_congr rfl; intro j hj; simp [g', (mem_upSet z0 j).mp hj]
        rw [hs, if_pos rfl, hgr]; ring

theorem elimination_count_field (F : Type) [Field F] (n z0 T' ω D0 : ℕ)
    (Rel : Fin n → Polynomial (MvPolynomial (Fin n) F))
    (I : Type) [Fintype I] (Ψ : I → MvPolynomial (Fin n) F)
    (hL : ∀ j : Fin n, z0 ≤ j.val → Lead j ((Rel j).coeff 0))
    (hω : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i)
    (hΨ : ∀ ι, (Ψ ι).totalDegree ≤ D0)
    (hcard : T' * (∏ j ∈ upSet (n := n) z0, ((Rel j).coeff 0).totalDegree) *
      (D0 + ω * T' + 1) ^ z0 < Fintype.card I) :
    ∃ v : I → F, v ≠ 0 ∧ ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) F),
      (∀ j i, ((A j).coeff i).totalDegree ≤ D0 + ω * i) ∧
      ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ upSet (n := n) z0, A j * Rel j).coeff i = 0 := by
  classical
  have hP : ∀ ι i, ((Polynomial.C (Ψ ι)).coeff i).totalDegree ≤ D0 + ω * i := by
    intro ι i
    rw [Polynomial.coeff_C]
    split_ifs
    · exact le_trans (hΨ ι) (Nat.le_add_right _ _)
    · simp
  choose A R hA hR hA0 hR0 heq using
    fun ι => reduce z0 ω D0 Rel hL hω (Polynomial.C (Ψ ι)) (hP ι) T'
  let bd : Fin n → ℕ := fun j => if z0 ≤ j.val then ((Rel j).coeff 0).totalDegree else D0 + ω * T' + 1
  let toMon : ((j : Fin n) → Fin (bd j)) → (Fin n →₀ ℕ) :=
    fun β => Finsupp.equivFunOnFinite.symm (fun j => (β j : ℕ))
  let w : I → (Fin T' × ((j : Fin n) → Fin (bd j))) → F :=
    fun ι x => ((R ι).coeff x.1).coeff (toMon x.2)
  have hcardB : Fintype.card (Fin T' × ((j : Fin n) → Fin (bd j))) < Fintype.card I := by
    refine lt_of_le_of_lt ?_ hcard
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    have hp : ∏ j, bd j = (∏ j ∈ upSet (n := n) z0, ((Rel j).coeff 0).totalDegree) *
        (D0 + ω * T' + 1) ^ (Finset.univ.filter fun j : Fin n => ¬ z0 ≤ j.val).card := by
      simp only [bd]
      rw [Finset.prod_ite, Finset.prod_const]
      rfl
    rw [hp]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (Nat.succ_pos _)
    calc (Finset.univ.filter fun j : Fin n => ¬ z0 ≤ j.val).card ≤ (Finset.range z0).card := by
          apply Finset.card_le_card_of_injOn (fun j => j.val)
          · intro j hj
            simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hj
            simp only [Finset.coe_range, Set.mem_Iio]; omega
          · intro a _ b _ h; exact Fin.ext h
      _ = z0 := Finset.card_range z0
  have hnli : ¬ LinearIndependent F w := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  obtain ⟨g, hg, ι₀, hι₀⟩ := Fintype.not_linearIndependent_iff.mp hnli
  have hC : ∀ (a : F) (p : MvPolynomial (Fin n) F), Polynomial.C (a • p) = a • Polynomial.C p := by
    intro a p; ext k : 1; simp only [Polynomial.coeff_C, Polynomial.coeff_smul]; split_ifs <;> simp
  refine ⟨g, fun h => hι₀ (by simp [h]), fun j => ∑ ι, g ι • A ι j, ?_, ?_⟩
  · intro j i
    rw [Polynomial.finsetSum_coeff]
    refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun ι _ => ?_)
    rw [Polynomial.coeff_smul]
    refine le_trans (totalDegree_smul_le _ _) ?_
    rcases hA ι j i with h | h
    · simp [h]
    · omega
  · intro i hi
    have hexp : Polynomial.C (∑ ι, g ι • Ψ ι) - ∑ j ∈ upSet (n := n) z0, (∑ ι, g ι • A ι j) * Rel j
        = ∑ ι, g ι • (Polynomial.C (Ψ ι) - ∑ j ∈ upSet (n := n) z0, A ι j * Rel j - R ι) +
          ∑ ι, g ι • R ι := by
      rw [← Finset.sum_add_distrib]
      simp only [smul_sub, sub_add_cancel, map_sum, hC, Finset.sum_mul, smul_mul_assoc,
        Finset.smul_sum, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
    rw [hexp, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_smul, heq _ i hi, smul_zero, Finset.sum_const_zero, zero_add]
    ext c
    rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    simp only [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hbox : ∀ j, c j < bd j
    · have h1 := congrFun hg ⟨⟨i, hi⟩, fun j => ⟨c j, hbox j⟩⟩
      have h2 : toMon (fun j => ⟨c j, hbox j⟩) = c := by
        ext j; simp [toMon]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w, h2] at h1
      exact h1
    · push Not at hbox
      obtain ⟨j, hj⟩ := hbox
      apply Finset.sum_eq_zero
      intro ι _
      by_cases hc : c ∈ ((R ι).coeff i).support
      · exfalso
        by_cases hjz : z0 ≤ j.val
        · have := (hR ι i).2 c hc j hjz
          dsimp only at this
          simp only [bd, hjz, if_true] at hj
          omega
        · have h1 := apply_le_totalDegree hc j
          have h2 := (hR ι i).1
          have h3 : ω * i ≤ ω * T' := Nat.mul_le_mul_left _ (le_of_lt hi)
          simp only [bd, hjz, if_false] at hj
          omega
      · rw [MvPolynomial.notMem_support_iff.mp hc, mul_zero]

end

end IsogenyEstimate.E.EliminationCoefficientCount

namespace IsogenyEstimate.E

theorem elimination_count_rational : IsogenyEstimate.E.E4a := by
  intro n z0 T' ω D0 Rel I _ Ψ hL hω hΨ hcard
  exact IsogenyEstimate.E.EliminationCoefficientCount.elimination_count_field ℚ n z0 T' ω D0 Rel I Ψ hL hω hΨ hcard

end IsogenyEstimate.E
