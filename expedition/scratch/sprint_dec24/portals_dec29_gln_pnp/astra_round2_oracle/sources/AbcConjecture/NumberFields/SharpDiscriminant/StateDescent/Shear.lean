module
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.IntegralClosure
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.PolynomialSize

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas.Descent
open MvPolynomial

def shear {s : ℕ} (e : Fin s → ℕ) (P : IntMvPolynomial (s + 1)) : Polynomial (IntMvPolynomial s) :=
  finSuccEquiv ℤ s (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 : Fin (s + 1) → IntMvPolynomial (s + 1)) P)

def shearHom {s : ℕ} (e : Fin s → ℕ) : IntMvPolynomial (s + 1) →+* Polynomial (IntMvPolynomial s) :=
  (finSuccEquiv ℤ s).toRingEquiv.toRingHom.comp
    (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 : Fin (s + 1) → IntMvPolynomial (s + 1))).toRingHom

theorem shearHom_apply {s : ℕ} (e : Fin s → ℕ) (P : IntMvPolynomial (s + 1)) : shearHom e P = shear e P := rfl

theorem finSuccEquiv_C_int {s : ℕ} (c : ℤ) : finSuccEquiv ℤ s (C c) = Polynomial.C (C c) := by
  have h := (finSuccEquiv ℤ s).commutes c
  rw [MvPolynomial.algebraMap_eq] at h
  exact h.trans (congrArg (fun f : ℤ →+* Polynomial (IntMvPolynomial s) => f c)
    (RingHom.ext_int _ (Polynomial.C.comp (C : ℤ →+* IntMvPolynomial s))))

theorem shear_C {s : ℕ} (e : Fin s → ℕ) (c : ℤ) : shear e (C c) = Polynomial.C (C c) := by
  rw [shear, aeval_C, MvPolynomial.algebraMap_eq, finSuccEquiv_C_int]

theorem shear_X_zero {s : ℕ} (e : Fin s → ℕ) : shear e (X 0) = Polynomial.X := by
  rw [shear, aeval_X]
  simp only [Fin.cases_zero, finSuccEquiv_X_zero]

theorem shear_X_succ {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    shear e (X i.succ) = Polynomial.C (X i) + Polynomial.C (C (e i : ℤ)) * Polynomial.X := by
  rw [shear, aeval_X]
  simp only [Fin.cases_succ]
  rw [map_add, map_mul, finSuccEquiv_X_succ, finSuccEquiv_X_zero, finSuccEquiv_C_int]

theorem natDegree_shear_X_le {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) : (shear e (X j)).natDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [shear_X_zero]
    exact Polynomial.natDegree_X_le
  · rw [shear_X_succ, add_comm]
    exact Polynomial.natDegree_linear_le

theorem coeff_one_shear_X_zero {s : ℕ} (e : Fin s → ℕ) : (shear e (X 0)).coeff 1 = 1 := by
  rw [shear_X_zero, Polynomial.coeff_X_one]

theorem coeff_one_shear_X_succ {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    (shear e (X i.succ)).coeff 1 = C (e i : ℤ) := by
  rw [shear_X_succ, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
  simp

theorem shear_eq_sum {s : ℕ} (e : Fin s → ℕ) (H : IntMvPolynomial (s + 1)) :
    shear e H = ∑ a ∈ H.support, Polynomial.C (C (H.coeff a)) * ∏ j, shear e (X j) ^ a j := by
  rw [← shearHom_apply]
  conv_lhs => rw [H.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, map_prod]
  simp only [map_pow, shearHom_apply, shear_C]

theorem natDegree_prod_pow_le_and_coeff {R ι : Type} [CommRing R] (S : Finset ι) (g : ι → Polynomial R)
    (a : ι → ℕ) (hg : ∀ j, (g j).natDegree ≤ 1) :
    (∏ j ∈ S, g j ^ a j).natDegree ≤ ∑ j ∈ S, a j ∧
      (∏ j ∈ S, g j ^ a j).coeff (∑ j ∈ S, a j) = ∏ j ∈ S, (g j).coeff 1 ^ a j := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro j S hj ih
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (g j ^ a j).natDegree ≤ a j := by
      simpa using Polynomial.natDegree_pow_le_of_le (a j) (hg j)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    congr 1
    simpa using Polynomial.coeff_pow_of_natDegree_le (m := a j) (hg j)

theorem prod_coeff_one_shear_X {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) :
    ∏ j, (shear e (X j)).coeff 1 ^ a j = C (∏ i, (e i : ℤ) ^ a i.succ) := by
  rw [Fin.prod_univ_succ, coeff_one_shear_X_zero, one_pow, one_mul, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [coeff_one_shear_X_succ, map_pow]

theorem sum_id_eq_head_add_tail {s : ℕ} (a : Fin (s + 1) →₀ ℕ) :
    (a.sum fun _ k => k) = a 0 + (Finsupp.tail a).sum fun _ k => k := by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_succ]
  simp only [Finsupp.tail_apply]

def shearLeadForm {s : ℕ} (H : IntMvPolynomial (s + 1)) : IntMvPolynomial s :=
  ∑ a ∈ H.support.filter (fun a => (a.sum fun _ k => k) = H.totalDegree), monomial (Finsupp.tail a) (H.coeff a)

theorem eval_monomial_tail {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) (c : ℤ) :
    eval (fun i => (e i : ℤ)) (monomial (Finsupp.tail a) c) = c * ∏ i, (e i : ℤ) ^ a i.succ := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [Finsupp.tail_apply]

theorem shear_natDegree_le_and_coeff {s : ℕ} (e : Fin s → ℕ) (H : IntMvPolynomial (s + 1)) :
    (shear e H).natDegree ≤ H.totalDegree ∧
      (shear e H).coeff H.totalDegree = C (eval (fun i => (e i : ℤ)) (shearLeadForm H)) := by
  classical
  have key : ∀ a : Fin (s + 1) →₀ ℕ, (∏ j, shear e (X j) ^ a j).natDegree ≤ ∑ j, a j ∧
      (∏ j, shear e (X j) ^ a j).coeff (∑ j, a j) = C (∏ i, (e i : ℤ) ^ a i.succ) := fun a => by
    obtain ⟨h1, h2⟩ := natDegree_prod_pow_le_and_coeff Finset.univ (fun j => shear e (X j)) a
      (natDegree_shear_X_le e)
    exact ⟨h1, h2.trans (prod_coeff_one_shear_X e a)⟩
  have hsum : ∀ a : Fin (s + 1) →₀ ℕ, (a.sum fun _ k => k) = ∑ j, a j := fun a =>
    Finsupp.sum_fintype _ _ fun _ => rfl
  have hle : ∀ a ∈ H.support, ∑ j, a j ≤ H.totalDegree := fun a ha => (hsum a).symm.le.trans (le_totalDegree ha)
  rw [shear_eq_sum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((key a).1.trans (hle a ha)), ?_⟩
  rw [Polynomial.finset_sum_coeff, shearLeadForm]
  simp only [map_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [← h, hsum a, (key a).2, eval_monomial_tail, map_mul]
  · have hlt : (∏ j, shear e (X j) ^ a j).natDegree < H.totalDegree :=
      (key a).1.trans_lt (lt_of_le_of_ne (hle a ha) (by rwa [hsum a] at h))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

theorem totalDegree_shearLeadForm_le {s : ℕ} (H : IntMvPolynomial (s + 1)) :
    (shearLeadForm H).totalDegree ≤ H.totalDegree := by
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_monomial_le' _ _).trans ?_
  have h := (Finset.mem_filter.1 ha).2
  have h' := sum_id_eq_head_add_tail a
  omega

theorem shearLeadForm_ne_zero {s : ℕ} (H : IntMvPolynomial (s + 1)) (hH : H ≠ 0) : shearLeadForm H ≠ 0 := by
  classical
  have hne : H.support.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hH (support_eq_empty.1 h)
  obtain ⟨a₀, ha₀, hsup⟩ := Finset.exists_mem_eq_sup H.support hne fun a => a.sum fun _ k => k
  have hD : (a₀.sum fun _ k => k) = H.totalDegree := hsup.symm
  have hcoeff : (shearLeadForm H).coeff (Finsupp.tail a₀) = H.coeff a₀ := by
    rw [shearLeadForm, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro b hb hba
      rw [if_neg]
      intro ht
      apply hba
      have hb' := (Finset.mem_filter.1 hb).2
      have h1 := sum_id_eq_head_add_tail b
      have h2 := sum_id_eq_head_add_tail a₀
      rw [ht] at h1
      have h0 : b 0 = a₀ 0 := by omega
      rw [← Finsupp.cons_tail b, ← Finsupp.cons_tail a₀, h0, ht]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨ha₀, hD⟩) h
  intro h
  apply mem_support_iff.1 ha₀
  rw [← hcoeff, h]
  simp

theorem exists_shear_leadingCoeff_eq_C {s : ℕ} (H : IntMvPolynomial (s + 1)) (hH : H ≠ 0) :
    ∃ (e : Fin s → ℕ) (h₀ : ℤ), (∀ i, e i ≤ H.totalDegree) ∧ h₀ ≠ 0 ∧ (shear e H).leadingCoeff = C h₀ := by
  classical
  have hE := shearLeadForm_ne_zero H hH
  have hdeg : ∀ i, (shearLeadForm H).degreeOf i ≤ H.totalDegree := fun i =>
    (degreeOf_le_totalDegree _ i).trans (totalDegree_shearLeadForm_le H)
  have hx : ∃ x : Fin s → ℤ, (∀ i, x i ∈ (Finset.range (H.totalDegree + 1)).image fun k : ℕ => (k : ℤ)) ∧
      eval x (shearLeadForm H) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hE (eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (H.totalDegree + 1)).image fun k : ℕ => (k : ℤ))
      (fun i => by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        exact Nat.lt_succ_of_le (hdeg i)) hcon)
  obtain ⟨x, hxS, hne⟩ := hx
  choose k hk hkx using fun i => Finset.mem_image.1 (hxS i)
  have hxk : x = fun i => ((k i : ℕ) : ℤ) := funext fun i => (hkx i).symm
  rw [hxk] at hne
  refine ⟨k, eval (fun i => (k i : ℤ)) (shearLeadForm H),
    fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hk i)), hne, ?_⟩
  obtain ⟨h1, h2⟩ := shear_natDegree_le_and_coeff k H
  have hc : (shear k H).coeff H.totalDegree ≠ 0 := by
    rw [h2]
    intro h
    exact hne (MvPolynomial.C_injective (Fin s) ℤ (by rw [h, map_zero]))
  have hnd : (shear k H).natDegree = H.totalDegree := le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero hc)
  rw [Polynomial.leadingCoeff, hnd, h2]

theorem shear_eval₂ {s : ℕ} (e : Fin s → ℕ) (P : IntMvPolynomial (s + 1)) (t : Fin (s + 1) → ℚ) :
    (shear e P).eval₂ (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0) = aeval t P := by
  have h : (Polynomial.eval₂RingHom (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0)).comp (shearHom e) =
      (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_
    · simp [shearHom_apply, shear_C]
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [shearHom_apply, shear_X_zero]
      · simp [shearHom_apply, shear_X_succ]
  exact RingHom.congr_fun h P

theorem totalDegree_aeval_le_of_totalDegree_le_one {σ τ : Type} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, (Q i).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) : (aeval Q P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree ha))
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul le_rfl (hQ i)).trans (mul_one _).le)

theorem small_coeff_finSuccEquiv {X b s : ℕ} {f : IntMvPolynomial (s + 1)} (hf : Small X b f) (k : ℕ) :
    Small X b ((finSuccEquiv ℤ s f).coeff k) := by
  classical
  refine ⟨?_, le_trans ?_ hf.2⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans ((totalDegree_coeff_finSuccEquiv_add_le f k h).trans hf.1)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) := fun m m' h => by
      simpa using congrArg Finsupp.tail h
    unfold l1Norm
    calc ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support, (((finSuccEquiv ℤ s f).coeff k).coeff m).natAbs
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩, (f.coeff m).natAbs := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun m _ => by rw [finSuccEquiv_coeff_coeff]; rfl
      _ ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rw [mem_support_iff] at hm' ⊢
          rwa [finSuccEquiv_coeff_coeff] at hm'

theorem l1Norm_X {σ : Type} (i : σ) : l1Norm (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, l1Norm_monomial]
  rfl

theorem totalDegree_shearSubst_le {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (Fin.cases (X 0) (fun i => X i.succ + C (e i : ℤ) * X 0) j : IntMvPolynomial (s + 1)).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    exact (totalDegree_X _).le
  · simp only [Fin.cases_succ]
    refine (totalDegree_add _ _).trans (max_le (totalDegree_X _).le ?_)
    rw [C_mul_X_eq_monomial]
    exact (totalDegree_monomial_le' _ _).trans (by simp)

theorem small_shearSubst {X b s : ℕ} (e : Fin s → ℕ) (hX : 2 ≤ X) (he : ∀ i, e i ≤ b) (j : Fin (s + 1)) :
    Small X (b + 1) (Fin.cases (MvPolynomial.X 0) (fun i => MvPolynomial.X i.succ + C (e i : ℤ) * MvPolynomial.X 0) j :
      IntMvPolynomial (s + 1)) := by
  refine ⟨(totalDegree_shearSubst_le e j).trans (by omega), ?_⟩
  have hpow := le_pow_self_of_two_le hX (b + 1)
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    rw [l1Norm_X]
    omega
  · simp only [Fin.cases_succ]
    refine (l1Norm_add_le _ _).trans ?_
    rw [l1Norm_X, C_mul_X_eq_monomial, l1Norm_monomial, Int.natAbs_natCast]
    have := he i
    omega

theorem smallPoly_shear (hSC : SmallCalculus) {X b s : ℕ} (e : Fin s → ℕ) (P : IntMvPolynomial (s + 1)) (hX : 2 ≤ X)
    (he : ∀ i, e i ≤ b) (hP : Small X b P) :
    SmallPoly X (b + b * (b + 1)) (shear e P) ∧ (shear e P).natDegree ≤ b := by
  have hsub := (hSC (Fin (s + 1)) X b (b + 1) P P hX).2.2.2.2.2 (Fin (s + 1)) _ hP (small_shearSubst e hX he)
  have hdeg : (shear e P).natDegree ≤ b := by
    rw [shear, natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ 0).trans
      ((totalDegree_aeval_le_of_totalDegree_le_one _ (totalDegree_shearSubst_le e) P).trans hP.1)
  exact ⟨⟨hdeg.trans (Nat.le_add_right _ _), fun k => small_coeff_finSuccEquiv hsub k⟩, hdeg⟩

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas.Descent
