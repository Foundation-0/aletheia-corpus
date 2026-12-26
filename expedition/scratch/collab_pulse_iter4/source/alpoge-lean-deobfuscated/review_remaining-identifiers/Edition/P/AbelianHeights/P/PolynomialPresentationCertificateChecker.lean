/- Reading edition
Shows that a successful Boolean check of an integer polynomial certificate yields a valid
presentation, with a tower equation, divisibility of the discriminant Δ, span membership
and bounded coefficients, by interpreting list polynomials as multivariate polynomials.
-/

module
public import P.AbelianHeights.C.CheckableSeparatingCoverCertificates

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial SparsePoly

namespace interpretationLemmas

variable (laws : interpretationLemmas)
include laws

private lemma asUnivariate_add (n : ℕ) (p q : SparsePoly) :
    (add p q).toMvPolynomial2 n = p.toMvPolynomial2 n + q.toMvPolynomial2 n := laws.1 n p q

private lemma asUnivariate_sub (n : ℕ) (p q : SparsePoly) :
    (sub2 p q).toMvPolynomial2 n = p.toMvPolynomial2 n - q.toMvPolynomial2 n := laws.2.1 n p q

private lemma asUnivariate_mul (n : ℕ) (p q : SparsePoly) :
    (mul p q).toMvPolynomial2 n = p.toMvPolynomial2 n * q.toMvPolynomial2 n := laws.2.2.1 n p q

private lemma asUnivariate_pow (n : ℕ) (p : SparsePoly) (k : ℕ) :
    (pow p k).toMvPolynomial2 n = p.toMvPolynomial2 n ^ k := laws.2.2.2.1 n p k

private lemma asUnivariate_coord (n i : ℕ) (hi : i < n) : (coord3 i).toMvPolynomial2 n = X ⟨i, hi⟩ :=
  laws.2.2.2.2.2.1 n i hi

private lemma as_univariate_pderiv (n i : ℕ) (hi : i < n) (p : SparsePoly) :
    (SparsePoly.pderiv2 i p).toMvPolynomial2 n = MvPolynomial.pderiv ⟨i, hi⟩ (p.toMvPolynomial2 n) :=
  laws.2.2.2.2.2.2.1 n i hi p

private lemma asUnivariate_substLinear (n : ℕ) (lam : List ℤ) (p : SparsePoly) (h : lam.length = n) :
    (substituteLinearForm n lam p).toMvPolynomial2 n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.toMvPolynomial2 (n + 1)) :=
  laws.2.2.2.2.2.2.2.1 n lam p h

private lemma asUnivariate_trunc (n : ℕ) (p : SparsePoly) :
    (trunc n p).toMvPolynomial2 (n + 1) = rename Fin.castSucc (p.toMvPolynomial2 n) := laws.2.2.2.2.2.2.2.2.1 n p

private lemma asUnivariate_sumProducts (n : ℕ) (l : List (SparsePoly × SparsePoly)) :
    (sumProducts l).toMvPolynomial2 n = (l.map fun x => x.1.toMvPolynomial2 n * x.2.toMvPolynomial2 n).sum :=
  laws.2.2.2.2.2.2.2.2.2.1 n l

private lemma polyEq_true_iff (n : ℕ) (p q : SparsePoly) : polyEqCheck n p q = true ↔ p.toMvPolynomial2 n = q.toMvPolynomial2 n :=
  laws.2.2.2.2.2.2.2.2.2.2.1 n p q

private lemma var_ok_of_varsCheck (n : ℕ) (ok : ℕ → Bool) (p : SparsePoly) (h : usesOnlyAllowed n ok p = true)
    (v : Fin n) (hWitness : v ∈ (p.toMvPolynomial2 n).vars) : ok v = true :=
  laws.2.2.2.2.2.2.2.2.2.2.2.1 n ok p h v hWitness

private lemma aeval_sumProducts_eq_zero {K : Type} [CommRing K] {n : ℕ} (x : Fin n → K)
    (l : List (SparsePoly × SparsePoly)) (h : ∀ p ∈ l, aeval x (p.2.toMvPolynomial2 n) = 0) :
    aeval x ((sumProducts l).toMvPolynomial2 n) = 0 := by
  rw [laws.asUnivariate_sumProducts, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
  simp [h p hp]

private lemma aeval_substLinear {K : Type} [CommRing K] {n : ℕ} {lam : List ℤ}
    (hLamLowerBound : lam.length = n) (x : Fin n → K) (p : SparsePoly) :
    aeval x ((substituteLinearForm n lam p).toMvPolynomial2 n) =
      aeval (Fin.lastCases (∑ l : Fin n, (lam.getD l 0 : K) * x l) x) (p.toMvPolynomial2 (n + 1)) := by
  rw [laws.asUnivariate_substLinear n lam p hLamLowerBound, ← AlgHom.comp_apply, comp_aeval]
  have hf : (fun i => aeval x (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X i)) =
      Fin.lastCases (∑ l : Fin n, (lam.getD l 0 : K) * x l) x := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [map_sum]
    · simp
  rw [hf]

end interpretationLemmas

namespace ChartCertificate2

private structure CertificateValid (n : ℕ) (s : ChartCertificate2) (ρ target8 : List SparsePoly) : Prop where
  hDataLength : s.coefficients4.length = n
  hOthersNodup : s.others.Nodup
  hOthersLt : ∀ x ∈ s.others, x < n
  degree_pos : 0 < s.degree
  hNumeratorsLength : s.relations3.length = s.others.length
  hLeadingValid : usesOnlyAllowed (n + 1) (s.isFreeIndex n) s.leading = true
  hRemainderValid : usesOnlyAllowed (n + 1) (fun i => s.isFreeIndex n i || i == n) s.remainder = true
  remainder_lt : ∀ t ∈ s.remainder, t.1.getD n 0 < s.degree
  hDenominatorValid : usesOnlyAllowed (n + 1) (s.isFreeIndex n) s.denominator = true
  hNumeratorsValid :
    ∀ h ∈ s.relations3, usesOnlyAllowed (n + 1) (fun i => s.isFreeIndex n i || i == n) h = true
  hDiscriminantValid : usesOnlyAllowed (n + 1) (s.isFreeIndex n) s.discriminant = true
  derivationLaw : polyEqCheck (n + 1) (add (mul s.derivationLaw.1 (s.mainEquation n))
    (mul s.derivationLaw.2 (SparsePoly.pderiv2 n (s.mainEquation n)))) s.discriminant = true
  hLeadingMulEqDelta : polyEqCheck (n + 1) (mul s.leading s.coeffs16.1) s.delta = true
  denominatorCheck : polyEqCheck (n + 1) (mul s.denominator s.coeffs16.2.1) s.delta = true
  hDiscriminantMulEqDelta : polyEqCheck (n + 1) (mul s.discriminant s.coeffs16.2.2.1) s.delta = true
  productCheck : polyEqCheck (n + 1) (mul (mul (SparsePoly.pderiv2 n (s.mainEquation n))
    (pow s.denominator s.others.length)) s.coeffs16.2.2.2) s.delta = true
  hMembershipLength : s.membership.length = ρ.length
  membership : ∀ x ∈ (ρ.map (trunc n)).zip s.membership, x.2.length = (s.equations n).length ∧
    polyEqCheck (n + 1) (mul s.delta x.1) (sumProducts (x.2.zip (s.equations n))) = true
  hCoverLength : s.cover.length = (s.equations n).length
  cover : ∀ x ∈ (s.equations n).zip s.cover, x.2.1.length = ρ.length ∧
    x.2.2.length = target8.length ∧
    polyEqCheck n (mul (pow (substituteLinearForm n s.coefficients4 s.delta) s.coverSize)
      (pow (substituteLinearForm n s.coefficients4 x.1) s.coverSize))
      (add (sumProducts (x.2.1.zip ρ)) (sumProducts (x.2.2.zip target8))) = true

private lemma certificateValid_of_check {n : ℕ} {s : ChartCertificate2} {ρ target8 : List SparsePoly}
    (h : s.check n ρ target8 = true) : s.CertificateValid n ρ target8 := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hValArchBounds⟩, h7⟩, hAuxBound⟩, hGrowth⟩, hAux⟩, hEleven⟩, h12⟩,
    h13⟩, hFour⟩, hPowLe2⟩, hSixteenLe⟩, hNumericalBound⟩, hPow18⟩, hPow19⟩, hLast13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, hValArchBounds, h7, hAuxBound, hGrowth, hAux, hEleven, h12, h13, hFour, hPowLe2, hSixteenLe, hNumericalBound, hPow18, hPow19,
    fun x hx => ⟨(hLast13 x hx).1.1, (hLast13 x hx).1.2, (hLast13 x hx).2⟩⟩

variable (n : ℕ) (s : ChartCertificate2)

private lemma isFree_false_iff (i : ℕ) : s.isFreeIndex n i = false ↔ i = n ∨ i ∈ s.others := by
  by_cases h : i = n <;> simp [isFreeIndex, h]

private def dependentVars : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => s.isFreeIndex n i = false

private lemma mem_dependentVars_iff (i : Fin (n + 1)) :
    i ∈ s.dependentVars n ↔ (i : ℕ) = n ∨ (i : ℕ) ∈ s.others := by
  simp [dependentVars, isFree_false_iff]

private lemma last_mem_dependentVars : Fin.last n ∈ s.dependentVars n :=
  (mem_dependentVars_iff n s _).2 (Or.inl (Fin.val_last n))

private def equationAt (i : ℕ) : SparsePoly :=
  if i = n then s.mainEquation n
  else sub2 (mul s.denominator (coord3 i)) (s.relations3.getD (s.others.idxOf i) [])

variable {n s} {ρ target8 : List SparsePoly}

private lemma numerator_mem_numerators (hc : s.CertificateValid n ρ target8) {i : ℕ} (hi : i ∈ s.others) :
    s.relations3.getD (s.others.idxOf i) [] ∈ s.relations3 := by
  have hk : s.others.idxOf i < s.relations3.length := by
    rw [hc.hNumeratorsLength]; exact List.idxOf_lt_length_of_mem hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

variable (laws : interpretationLemmas)
include laws

private lemma vars_not_dependent_of_ok {p : SparsePoly} (h : usesOnlyAllowed (n + 1) (s.isFreeIndex n) p = true) :
    ∀ v ∈ (p.toMvPolynomial2 (n + 1)).vars, v ∉ s.dependentVars n := by
  intro v hWitness hmem
  have := laws.var_ok_of_varsCheck (n + 1) _ p h v hWitness
  simp only [dependentVars, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rw [hmem] at this
  exact Bool.false_ne_true this

private lemma vars_not_dependent_or_last {p : SparsePoly}
    (h : usesOnlyAllowed (n + 1) (fun i => s.isFreeIndex n i || i == n) p = true) :
    ∀ v ∈ (p.toMvPolynomial2 (n + 1)).vars, v ∉ s.dependentVars n ∨ v = Fin.last n := by
  intro v hWitness
  have := laws.var_ok_of_varsCheck (n + 1) _ p h v hWitness
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h' | h'
  · left
    intro hmem
    simp only [dependentVars, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hmem] at h'
    exact Bool.false_ne_true h'
  · exact Or.inr (Fin.ext h')

private lemma towerEquation_asUnivariate :
    (s.mainEquation n).toMvPolynomial2 (n + 1) =
      s.leading.toMvPolynomial2 (n + 1) * X (Fin.last n) ^ s.degree + s.remainder.toMvPolynomial2 (n + 1) := by
  rw [mainEquation, laws.asUnivariate_add, laws.asUnivariate_mul, laws.asUnivariate_pow,
    laws.asUnivariate_coord (n + 1) n (Nat.lt_succ_self n)]
  rfl

private lemma towerEquation_vars (hc : s.CertificateValid n ρ target8) :
    ∀ v ∈ ((s.mainEquation n).toMvPolynomial2 (n + 1)).vars,
      v ∉ s.dependentVars n ∨ v = Fin.last n := by
  intro v hWitness
  rw [towerEquation_asUnivariate laws] at hWitness
  rcases Finset.mem_union.1 (vars_add_subset _ _ hWitness) with h | h
  · rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
    · exact Or.inl (vars_not_dependent_of_ok laws hc.hLeadingValid v h)
    · right
      have := vars_pow _ _ h
      rw [vars_X] at this
      exact Finset.mem_singleton.1 this
  · exact vars_not_dependent_or_last laws hc.hRemainderValid v h

omit laws in
private lemma equationAt_last :
    (s.equationAt n (Fin.last n : ℕ)).toMvPolynomial2 (n + 1) =
      (s.mainEquation n).toMvPolynomial2 (n + 1) := by
  rw [equationAt]
  simp only [Fin.val_last, ↓reduceIte]

private lemma equationAt_of_ne_last (i : Fin (n + 1)) (hi : (i : ℕ) ≠ n) :
    (s.equationAt n i).toMvPolynomial2 (n + 1) = s.denominator.toMvPolynomial2 (n + 1) * X i -
      (s.relations3.getD (s.others.idxOf (i : ℕ)) []).toMvPolynomial2 (n + 1) := by
  rw [equationAt]
  simp only [hi, ↓reduceIte]
  rw [laws.asUnivariate_sub, laws.asUnivariate_mul, laws.asUnivariate_coord (n + 1) i i.isLt, Fin.eta]

private lemma equationAt_vars (hc : s.CertificateValid n ρ target8) (i : Fin (n + 1))
    (hi : i ∈ s.dependentVars n) :
    ∀ v ∈ ((s.equationAt n i).toMvPolynomial2 (n + 1)).vars,
      v ∉ s.dependentVars n ∨ v = Fin.last n ∨ v = i := by
  intro v hWitness
  by_cases hNeLast : (i : ℕ) = n
  · rw [equationAt] at hWitness
    simp only [hNeLast, ↓reduceIte] at hWitness
    rcases towerEquation_vars laws hc v hWitness with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hmem : (i : ℕ) ∈ s.others := ((mem_dependentVars_iff n s i).1 hi).resolve_left hNeLast
    rw [equationAt_of_ne_last laws i hNeLast] at hWitness
    rcases Finset.mem_union.1 ((vars_sub_subset ..) hWitness) with h | h
    · rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
      · exact Or.inl (vars_not_dependent_of_ok laws hc.hDenominatorValid v h)
      · rw [vars_X] at h
        exact Or.inr (Or.inr (Finset.mem_singleton.1 h))
    · rcases vars_not_dependent_or_last laws
        (hc.hNumeratorsValid _ (numerator_mem_numerators hc hmem)) v h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

private lemma pderiv_equationAt_self (hc : s.CertificateValid n ρ target8) (i : Fin (n + 1))
    (hi : i ∈ s.dependentVars n) (hNeLast : (i : ℕ) ≠ n) :
    pderiv i ((s.equationAt n i).toMvPolynomial2 (n + 1)) = s.denominator.toMvPolynomial2 (n + 1) := by
  have hmem : (i : ℕ) ∈ s.others := ((mem_dependentVars_iff n s i).1 hi).resolve_left hNeLast
  have hNonzero : i ≠ Fin.last n := fun h => hNeLast (by rw [h, Fin.val_last])
  rw [equationAt_of_ne_last laws i hNeLast, map_sub, Derivation.leibniz, pderiv_X,
    pderiv_eq_zero_of_notMem_vars (fun h => vars_not_dependent_of_ok laws hc.hDenominatorValid
      i h hi),
    pderiv_eq_zero_of_notMem_vars (fun h => (vars_not_dependent_or_last laws
      (hc.hNumeratorsValid _ (numerator_mem_numerators hc hmem)) i h).elim (· hi) hNonzero)]
  simp

omit laws in
private lemma card_dependentVars_le :
    (s.dependentVars n).card ≤ s.others.length + 1 := by
  calc (s.dependentVars n).card ≤ (n :: s.others).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_)
          (Fin.val_injective.injOn)
        rcases (mem_dependentVars_iff n s i).1 hi with h | h <;> simp [h]
    _ ≤ (n :: s.others).length := List.toFinset_card_le _
    _ = s.others.length + 1 := rfl

private lemma jacobian_det_dvd_delta (hc : s.CertificateValid n ρ target8) :
    (Matrix.of fun i j : s.dependentVars n =>
      pderiv (j : Fin (n + 1)) ((s.equationAt n (i : Fin (n + 1))).toMvPolynomial2 (n + 1))).det ∣
      s.delta.toMvPolynomial2 (n + 1) := by
  rw [Matrix.det_of_isUpperTriangular]
  · let a : s.dependentVars n := ⟨Fin.last n, last_mem_dependentVars n s⟩
    rw [Fintype.prod_eq_mul_prod_compl a]
    have hdiag : ∀ i ∈ ({a}ᶜ : Finset (s.dependentVars n)),
        Matrix.of (fun i j : s.dependentVars n =>
          pderiv (j : Fin (n + 1)) ((s.equationAt n (i : Fin (n + 1))).toMvPolynomial2 (n + 1))) i i =
          s.denominator.toMvPolynomial2 (n + 1) := by
      intro i hi
      have hia : i ≠ a := by simpa using hi
      have hNeLast : ((i : Fin (n + 1)) : ℕ) ≠ n := fun h => hia (Subtype.ext (Fin.ext h))
      exact pderiv_equationAt_self laws hc i i.2 hNeLast
    rw [Finset.prod_congr rfl hdiag, Finset.prod_const, Finset.card_compl, Finset.card_singleton,
      Fintype.card_coe]
    have hBelowFind := (laws.polyEq_true_iff _ _ _).1 hc.productCheck
    rw [laws.asUnivariate_mul, laws.asUnivariate_mul, laws.asUnivariate_pow,
      laws.as_univariate_pderiv (n + 1) n (Nat.lt_succ_self n)] at hBelowFind
    have hG : Matrix.of (fun i j : s.dependentVars n =>
        pderiv (j : Fin (n + 1)) ((s.equationAt n (i : Fin (n + 1))).toMvPolynomial2 (n + 1))) a a =
        pderiv (Fin.last n) ((s.mainEquation n).toMvPolynomial2 (n + 1)) := by
      simp only [Matrix.of_apply, a]
      rw [equationAt_last]
    rw [hG]
    refine dvd_trans (mul_dvd_mul_left _ (pow_dvd_pow _ ?_)) (Dvd.intro _ hBelowFind)
    have := card_dependentVars_le (n := n) (s := s)
    omega
  · intro i j hji
    simp only [Matrix.of_apply]
    apply pderiv_eq_zero_of_notMem_vars
    intro hj
    have hjLtI : (j : Fin (n + 1)) < i := hji
    rcases equationAt_vars laws hc i i.2 j hj with h | h | h
    · exact h j.2
    · exact absurd (h ▸ hjLtI.trans_le (Fin.le_last _)) (lt_irrefl _)
    · exact absurd (h ▸ hjLtI) (lt_irrefl _)

private def ordinaryCotangentRealization (hc : s.CertificateValid n ρ target8) : JacobianPresentation (Fin (n + 1)) where
  dependent := s.dependentVars n
  eqn i := (s.equationAt n (i : Fin (n + 1))).toMvPolynomial2 (n + 1)
  Δ := s.delta.toMvPolynomial2 (n + 1)
  dvd2 := jacobian_det_dvd_delta laws hc

private lemma dvd_delta_of_mulEq {p q : SparsePoly} (h : polyEqCheck (n + 1) (mul p q) s.delta = true) :
    p.toMvPolynomial2 (n + 1) ∣ s.delta.toMvPolynomial2 (n + 1) := by
  rw [laws.polyEq_true_iff, laws.asUnivariate_mul] at h
  exact Dvd.intro _ h

private lemma presentation_delta (hc : s.CertificateValid n ρ target8) :
    (ordinaryCotangentRealization laws hc).Δ = s.delta.toMvPolynomial2 (n + 1) := rfl

private lemma presentation_eqn (hc : s.CertificateValid n ρ target8)
    (i : (ordinaryCotangentRealization laws hc).dependent) :
    (ordinaryCotangentRealization laws hc).eqn i = (s.equationAt n (i : Fin (n + 1))).toMvPolynomial2 (n + 1) := rfl

private def towerData2 (hc : s.CertificateValid n ρ target8) :
    (ordinaryCotangentRealization laws hc).SeparatingReductionData where
  expTower := Fin.last n
  memSupport := last_mem_dependentVars n s
  degree := s.degree
  degree_pos := hc.degree_pos
  leading := s.leading.toMvPolynomial2 (n + 1)
  remainder := s.remainder.toMvPolynomial2 (n + 1)
  hEquationEq := by
    change (s.equationAt n (Fin.last n : ℕ)).toMvPolynomial2 (n + 1) = _
    rw [equationAt_last, towerEquation_asUnivariate laws]
  hRemainderDegree := laws.2.2.2.2.2.2.2.2.2.2.2.2.2 (n + 1) (Fin.last n) s.degree s.remainder
    hc.degree_pos
    (by simpa using hc.remainder_lt)
  hEquationVars := by
    change ∀ v ∈ ((s.equationAt n (Fin.last n : ℕ)).toMvPolynomial2 (n + 1)).vars, _
    rw [equationAt_last]
    exact towerEquation_vars laws hc
  hLeadingVars := vars_not_dependent_of_ok laws hc.hLeadingValid
  denominator := s.denominator.toMvPolynomial2 (n + 1)
  hDenominatorVars := vars_not_dependent_of_ok laws hc.hDenominatorValid
  numerator8 x := (s.relations3.getD (s.others.idxOf (x : ℕ)) []).toMvPolynomial2 (n + 1)
  numeratorVars x hx hNonzero := vars_not_dependent_or_last laws (hc.hNumeratorsValid _
    (numerator_mem_numerators hc (((mem_dependentVars_iff n s x).1 hx).resolve_left
      fun h => hNonzero (Fin.ext (by rw [h, Fin.val_last])))))
  dependentEqn x hx := equationAt_of_ne_last laws x.1
    fun h => hx (Fin.ext (by rw [h, Fin.val_last]))
  discriminant := s.discriminant.toMvPolynomial2 (n + 1)
  hDiscriminantVars := vars_not_dependent_of_ok laws hc.hDiscriminantValid
  offset21 := s.derivationLaw.1.toMvPolynomial2 (n + 1)
  denominator5 := s.derivationLaw.2.toMvPolynomial2 (n + 1)
  derivationLaw := by
    have h := (laws.polyEq_true_iff _ _ _).1 hc.derivationLaw
    rw [laws.asUnivariate_add, laws.asUnivariate_mul, laws.asUnivariate_mul,
      laws.as_univariate_pderiv (n + 1) n (Nat.lt_succ_self n)] at h
    change _ * (s.equationAt n (Fin.last n : ℕ)).toMvPolynomial2 (n + 1) +
      _ * pderiv (Fin.last n) ((s.equationAt n (Fin.last n : ℕ)).toMvPolynomial2 (n + 1)) = _
    rw [equationAt_last]
    exact h
  hLeadingDvdDelta := dvd_delta_of_mulEq laws hc.hLeadingMulEqDelta
  hDenominatorDvdDelta := dvd_delta_of_mulEq laws hc.denominatorCheck
  hDiscriminantDvdDelta := dvd_delta_of_mulEq laws hc.hDiscriminantMulEqDelta

omit laws in
private lemma equationAt_mem_equations (hc : s.CertificateValid n ρ target8) (i : Fin (n + 1))
    (hi : i ∈ s.dependentVars n) : s.equationAt n i ∈ s.equations n := by
  by_cases hNeLast : (i : ℕ) = n
  · rw [equationAt]
    simp only [hNeLast, ↓reduceIte]
    exact List.mem_cons.2 (Or.inl rfl)
  · have hmem : (i : ℕ) ∈ s.others := ((mem_dependentVars_iff n s i).1 hi).resolve_left hNeLast
    have hk : s.others.idxOf (i : ℕ) < s.others.length := List.idxOf_lt_length_of_mem hmem
    have hk' : s.others.idxOf (i : ℕ) < s.relations3.length := hc.hNumeratorsLength ▸ hk
    have hz : s.others.idxOf (i : ℕ) < (s.others.zip s.relations3).length := by
      rw [List.length_zip]; omega
    rw [equationAt]
    simp only [hNeLast, ↓reduceIte]
    refine List.mem_cons.2 (Or.inr (List.mem_map.2 ⟨_, List.getElem_mem hz, ?_⟩))
    rw [List.getElem_zip]
    simp only [List.getElem_idxOf hk]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]

omit laws in
private lemma exists_equationAt_of_mem (hc : s.CertificateValid n ρ target8) {e : SparsePoly}
    (he : e ∈ s.equations n) : ∃ i ∈ s.dependentVars n, s.equationAt n i = e := by
  rcases List.mem_cons.1 he with rfl | he
  · refine ⟨Fin.last n, last_mem_dependentVars n s, ?_⟩
    rw [equationAt]
    simp only [Fin.val_last, ↓reduceIte]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
    have hkOthers : k < s.others.length := by rw [List.length_zip] at hk; omega
    have hkLen : k < s.relations3.length := by rw [List.length_zip] at hk; omega
    have hlt : s.others[k] < n := hc.hOthersLt _ (List.getElem_mem hkOthers)
    refine ⟨⟨s.others[k], by omega⟩,
      (mem_dependentVars_iff n s _).2 (Or.inr (List.getElem_mem hkOthers)), ?_⟩
    rw [equationAt]
    simp only [Nat.ne_of_lt hlt, ↓reduceIte, List.getElem_zip,
      hc.hOthersNodup.idxOf_getElem k hkOthers]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLen, Option.getD_some]

private lemma delta_mul_relation_mem_span (hc : s.CertificateValid n ρ target8) (j : Fin ρ.length) :
    (ordinaryCotangentRealization laws hc).Δ * rename Fin.castSucc ((ρ.get j).toMvPolynomial2 n) ∈
      Ideal.span (Set.range (ordinaryCotangentRealization laws hc).eqn) := by
  have hj : (j : ℕ) < ((ρ.map (trunc n)).zip s.membership).length := by
    simp [hc.hMembershipLength]
  obtain ⟨-, h⟩ := hc.membership _ (List.getElem_mem hj)
  rw [laws.polyEq_true_iff] at h
  simp only [List.getElem_zip, List.getElem_map, laws.asUnivariate_mul, laws.asUnivariate_trunc,
    laws.asUnivariate_sumProducts] at h
  change s.delta.toMvPolynomial2 (n + 1) * _ ∈ _
  rw [List.get_eq_getElem, h]
  refine list_sum_mem fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨i, hi, hiSpec⟩ := exists_equationAt_of_mem hc (List.of_mem_zip (a := x.1) (b := x.2) hx).2
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨i, hi⟩, ?_⟩)
  change (s.equationAt n i).toMvPolynomial2 (n + 1) = _
  rw [hiSpec]

private lemma presentation_isBounded (hc : s.CertificateValid n ρ target8) {b : ℕ} (hb : s.size n ≤ b) :
    (ordinaryCotangentRealization laws hc).HasComplexityAtMost b := by
  have hp : ∀ p ∈ s.delta :: s.equations n,
      (p.toMvPolynomial2 (n + 1)).totalDegree ≤ b ∧ ∀ a, |(p.toMvPolynomial2 (n + 1)).coeff a| ≤ b := by
    intro p hp
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := SparsePoly.size (n + 1)) hp)
    have h2 : ((s.delta :: s.equations n).map (SparsePoly.size (n + 1))).sum ≤ b := by
      unfold ChartCertificate2.size at hb; omega
    obtain ⟨hd, hTail⟩ := laws.2.2.2.2.2.2.2.2.2.2.2.2.1 (n + 1) p
    refine ⟨by omega, fun a => (hTail a).trans ?_⟩
    exact_mod_cast h1.trans h2
  refine ⟨?_, fun i => hp _ (List.mem_cons_of_mem _ (equationAt_mem_equations hc i i.2)),
    hp _ (List.mem_cons.2 (Or.inl rfl))⟩
  rw [Fintype.card_fin]
  unfold ChartCertificate2.size at hb
  omega

omit laws in
private lemma abs_linearCoeff_le {b : ℕ} (hb : s.size n ≤ b) (l : ℕ) :
    |s.coefficients4.getD l 0| ≤ b := by
  have h : (s.coefficients4.getD l 0).natAbs ≤ (s.coefficients4.map Int.natAbs).sum := by
    by_cases hl : l < s.coefficients4.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
      exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hl))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  unfold ChartCertificate2.size at hb
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (show (s.coefficients4.getD l 0).natAbs ≤ b by omega)

end ChartCertificate2

theorem check_sound : soundFromInterpretation := by
  classical
  intro laws n ρ c hCheck
  simp only [checkCover, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hCheck
  obtain ⟨⟨⟨⟨hN, -⟩, -⟩, hBound⟩, hRest⟩ := hCheck
  have hc : ∀ t : Fin c.1.length,
      (c.1.get t).CertificateValid n ρ ((c.1.map (ChartCertificate2.substitutedDelta n)).take t) := by
    intro t
    have h := hRest t t.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt, Option.getD_some] at h
    exact ChartCertificate2.certificateValid_of_check h
  have hsize : ∀ t : Fin c.1.length, (c.1.get t).size n ≤ sizeBound9 n c := by
    intro t
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := ChartCertificate2.size n) (List.get_mem c.1 t))
    unfold sizeBound9
    omega
  refine ⟨fun t => ChartCertificate2.ordinaryCotangentRealization laws (hc t),
    fun t l => (c.1.get t).coefficients4.getD l 0, fun t => ⟨⟨ChartCertificate2.towerData2 laws (hc t)⟩,
      ChartCertificate2.presentation_isBounded laws (hc t) (hsize t),
      fun l => ChartCertificate2.abs_linearCoeff_le (hsize t) l⟩,
    fun t j => ChartCertificate2.delta_mul_relation_mem_span laws (hc t) j, ?_⟩
  intro K _ _ x hx
  have hρ : ∀ r ∈ ρ, aeval x (r.toMvPolynomial2 n) = 0 := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.get_of_mem hr
    exact hx j
  have hex : ∃ t, ∃ ht : t < c.1.length,
      aeval x ((c.1[t].substitutedDelta n).toMvPolynomial2 n) ≠ 0 := by
    by_contra hno
    push Not at hno
    have h := congrArg (aeval x) ((laws.polyEq_true_iff _ _ _).1 hBound)
    rw [laws.asUnivariate_add, map_add,
      laws.aeval_sumProducts_eq_zero x _ (fun p hp => hρ _ (List.of_mem_zip (a := p.1) hp).2),
      laws.aeval_sumProducts_eq_zero x _ ?_, laws.2.2.2.2.1, aeval_C, add_zero] at h
    · have h' := h.symm
      rw [eq_intCast, Int.cast_eq_zero] at h'
      exact hN h'
    · intro p hp
      obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.1 (List.of_mem_zip (a := p.1) hp).2
      rw [← hkp, List.getElem_map]
      exact hno k (by simpa using hk)
  obtain ⟨t, ht, hNonzero, hBelowFind⟩ : ∃ t, ∃ ht : t < c.1.length,
      aeval x ((c.1[t].substitutedDelta n).toMvPolynomial2 n) ≠ 0 ∧
        ∀ k < t, ∀ hk : k < c.1.length, aeval x ((c.1[k].substitutedDelta n).toMvPolynomial2 n) = 0 := by
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk hk' => ?_⟩
    by_contra h
    exact Nat.find_min hex hk ⟨hk', h⟩
  have hct := hc ⟨t, ht⟩
  have hne' : aeval x ((substituteLinearForm n (c.1.get ⟨t, ht⟩).coefficients4
      (c.1.get ⟨t, ht⟩).delta).toMvPolynomial2 n) ≠ 0 := by
    rw [List.get_eq_getElem]
    exact hNonzero
  have hLamLowerBound := hct.hDataLength
  have hTakeSpec : ∀ e ∈ (c.1.map (ChartCertificate2.substitutedDelta n)).take t,
      aeval x (e.toMvPolynomial2 n) = 0 := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    rw [List.getElem_take, List.getElem_map]
    simp only [List.length_take, List.length_map] at hk
    exact hBelowFind k (by omega) (by omega)
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · beta_reduce
    have heq : ∀ e ∈ (c.1.get ⟨t, ht⟩).equations n,
        aeval (Fin.lastCases
          (∑ l : Fin n, ((c.1.get ⟨t, ht⟩).coefficients4.getD (l : ℕ) 0 : K) * x l) x)
          (e.toMvPolynomial2 (n + 1)) = 0 := by
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
      have hz : k < (((c.1.get ⟨t, ht⟩).equations n).zip (c.1.get ⟨t, ht⟩).cover).length := by
        rw [List.length_zip, hct.hCoverLength]; omega
      obtain ⟨-, -, h⟩ := hct.cover _ (List.getElem_mem hz)
      have h' := congrArg (aeval x) ((laws.polyEq_true_iff _ _ _).1 h)
      rw [laws.asUnivariate_mul, laws.asUnivariate_pow, laws.asUnivariate_pow, laws.asUnivariate_add, map_mul, map_pow,
        map_pow, map_add,
        laws.aeval_sumProducts_eq_zero x _ (fun p hp => hρ _ (List.of_mem_zip (a := p.1) hp).2),
        laws.aeval_sumProducts_eq_zero x _ (fun p hp => hTakeSpec _ (List.of_mem_zip (a := p.1) hp).2),
        add_zero, ← mul_pow] at h'
      rcases mul_eq_zero.1 (eq_zero_of_pow_eq_zero h') with h'' | h''
      · exact absurd h'' hne'
      · rw [laws.aeval_substLinear hLamLowerBound, List.getElem_zip] at h''
        exact h''
    intro i
    rw [ChartCertificate2.presentation_eqn]
    exact heq _ (ChartCertificate2.equationAt_mem_equations hct i i.2)
  · beta_reduce
    rw [ChartCertificate2.presentation_delta, ← laws.aeval_substLinear hLamLowerBound]
    exact hne'

end ArithmeticCore.AbelianHeights2
