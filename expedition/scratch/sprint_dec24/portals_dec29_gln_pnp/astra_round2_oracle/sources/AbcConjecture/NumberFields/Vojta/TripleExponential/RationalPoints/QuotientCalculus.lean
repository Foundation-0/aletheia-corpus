module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.RationalPoints
import AbcConjecture.NumberFields.Vojta.Effective.Polynomials.PolynomialSize

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcVojtaHyperbolicity

section Norm

variable {σ : Type}

private def coeffNorm (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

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

private theorem coeffNorm_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coeffNorm (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (coeffNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem coeffNorm_monomial (m : σ →₀ ℕ) (c : ℤ) : coeffNorm (monomial m c) = c.natAbs := by
  classical
  rw [coeffNorm_eq_sum_of_subset support_monomial_subset, Finset.sum_singleton]
  simp

private theorem apply_le_degree (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  classical
  rw [Finsupp.sum]
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

private theorem degree_sub_single_add_one {m : σ →₀ ℕ} {i : σ} (hi : m i ≠ 0) :
    ((m - Finsupp.single i 1).sum fun _ e => e) + 1 = m.sum fun _ e => e := by
  have h : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  conv_rhs => rw [← h]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private theorem pderiv_le (i : σ) (P : MvPolynomial σ ℤ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 ∧
      coeffNorm (pderiv i P) ≤ coeffNorm P * P.totalDegree := by
  classical
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    by_cases hi : m i = 0
    · simp [hi]
    · have h1 := degree_sub_single_add_one hi
      have h2 := le_totalDegree hm
      by_cases hc : P.coeff m * (m i : ℤ) = 0
      · simp [hc]
      · rw [totalDegree_monomial _ hc]
        omega
  · refine (coeffNorm_sum_le _ _).trans ?_
    calc ∑ m ∈ P.support, coeffNorm (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * P.totalDegree := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [coeffNorm_monomial, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((apply_le_degree m i).trans (le_totalDegree hm))
      _ = coeffNorm P * P.totalDegree := by rw [coeffNorm, Finset.sum_mul]

private theorem iterate_pderiv_le (i : σ) (P : MvPolynomial σ ℤ) (j : ℕ) :
    ((pderiv i)^[j] P).totalDegree ≤ P.totalDegree - j ∧
      coeffNorm ((pderiv i)^[j] P) ≤ coeffNorm P * P.totalDegree ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := pderiv_le i ((pderiv i)^[j] P)
    refine ⟨by omega, h2.trans ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul ih.2 (ih.1.trans (Nat.sub_le _ _))

end Norm

section Root

variable {τ K : Type} [Field K]

private def aevalSome (y : τ → K) : MvPolynomial (Option τ) ℤ →ₐ[ℤ] Polynomial K :=
  aeval fun o : Option τ => o.elim Polynomial.X fun i => Polynomial.C (y i)

private theorem derivative_aevalSome (y : τ → K) (P : MvPolynomial (Option τ) ℤ) :
    Polynomial.derivative (aevalSome y P) = aevalSome y (pderiv none P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalSome]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [aevalSome, Derivation.leibniz, hp] at * <;> ring

private theorem eval_aevalSome (y : τ → K) (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (aevalSome y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalSome]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p o hp => cases o <;> simp [aevalSome, hp] at *

private theorem aevalSome_injective [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (aevalSome y) := by
  have h : aevalSome y = (Polynomial.mapAlgHom (aeval y)).comp (optionEquivLeft ℤ τ).toAlgHom := by
    refine MvPolynomial.algHom_ext fun o => ?_
    cases o <;> simp [aevalSome, optionEquivLeft_X_none, optionEquivLeft_X_some]
  rw [h, AlgHom.coe_comp, Polynomial.coe_mapAlgHom]
  refine (Polynomial.map_injective _ fun p q hpq => ?_).comp (optionEquivLeft ℤ τ).injective
  refine map_injective _ (algebraMap ℤ ℚ).injective_int (hy ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  exact hpq

private theorem iterate_derivative_aevalSome (y : τ → K) (P : MvPolynomial (Option τ) ℤ)
    (j : ℕ) : Polynomial.derivative^[j] (aevalSome y P) = aevalSome y ((pderiv none)^[j] P) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      derivative_aevalSome]

private theorem exists_simple_relation [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {g : ℕ} {x : K} (hx : AlgOfSize g y x) :
    ∃ R : MvPolynomial (Option τ) ℤ, Bounded ((g + 1) ^ 2) R ∧
      aeval (fun o : Option τ => o.elim x y) R = 0 ∧
      aeval (fun o : Option τ => o.elim x y) (pderiv none R) ≠ 0 := by
  obtain ⟨H, hH0, hHb, hHx⟩ := hx
  set q := aevalSome y H
  have hq : q ≠ 0 := fun h => hH0 (aevalSome_injective hy (h.trans (map_zero _).symm))
  have hiter : ∀ j, (Polynomial.derivative^[j] q).eval x =
      aeval (fun o : Option τ => o.elim x y) ((pderiv none)^[j] H) := fun j => by
    rw [iterate_derivative_aevalSome, eval_aevalSome]
  set m := q.rootMultiplicity x
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq).mpr (by
    rw [Polynomial.IsRoot, eval_aevalSome]; exact hHx)
  have hsimple : aeval (fun o : Option τ => o.elim x y) ((pderiv none)^[m] H) ≠ 0 := by
    rw [← hiter, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hq)
  have hsucc : (pderiv none)^[m] H = pderiv none ((pderiv none)^[m - 1] H) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [Function.iterate_succ_apply']
  obtain ⟨hdeg, hnorm⟩ := iterate_pderiv_le none H (m - 1)
  have hmg : m ≤ g := by
    by_contra hlt
    have h0 : ((pderiv none)^[m - 1] H).totalDegree = 0 := by have := hHb.1; omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [hsucc, h0, pderiv_C, map_zero] at hsimple
    exact hsimple rfl
  have hsize : g + g * g ≤ (g + 1) ^ 2 := by nlinarith
  have hg2 : g ≤ (g + 1) ^ 2 := by nlinarith
  refine ⟨(pderiv none)^[m - 1] H, ⟨hdeg.trans ((Nat.sub_le _ _).trans (hHb.1.trans hg2)), ?_⟩, ?_,
    by rwa [← hsucc]⟩
  · change coeffNorm _ ≤ _
    calc coeffNorm ((pderiv none)^[m - 1] H) ≤ 2 ^ g * g ^ g := by
          refine hnorm.trans (Nat.mul_le_mul hHb.2 ?_)
          exact (Nat.pow_le_pow_left hHb.1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ 2 ^ g * (2 ^ g) ^ g :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2 ^ (g + g * g) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ ((g + 1) ^ 2) := Nat.pow_le_pow_right (by omega) hsize
  · rw [← hiter]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)

end Root

section Laws

variable {σ : Type}

private theorem bounded_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedLaws σ σ g g' P P).1 h hP

private theorem bounded_one (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, hC, -⟩ := boundedLaws σ σ g g 0 0
  simpa using hC 1 (by simp [Nat.one_le_two_pow])

private theorem bounded_zero (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) :=
  (boundedLaws σ σ g g 0 0).2.1

private theorem bounded_neg {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) : Bounded g (-P) := by
  obtain ⟨-, -, -, -, hneg, -⟩ := boundedLaws σ σ g g P P
  exact hneg hP

private theorem bounded_add {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P + Q) := by
  obtain ⟨-, -, -, -, -, hadd, -⟩ := boundedLaws σ σ g g P Q
  exact hadd hP hQ

private theorem bounded_mul {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := boundedLaws σ σ g g' P Q
  exact hmul hP hQ

private theorem bounded_pderiv {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (i : σ) :
    Bounded (2 * g) (pderiv i P) := by
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := boundedLaws σ σ g g P P
  exact hpd hP i

private theorem bounded_rename {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P)
    (f : σ → τ) : Bounded g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hren, -⟩ := boundedLaws σ τ g g P P
  exact hren hP f

private theorem bounded_sum_prod {ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) ∧ Bounded (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsp, -⟩ := boundedLaws σ ι g g 0 0
  exact hsp s f hf

private theorem bounded_det {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial σ ℤ)) (hM : ∀ i j, Bounded g (M i j)) :
    Bounded (Fintype.card ι * (g + Fintype.card ι)) M.det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hdet, -⟩ := boundedLaws σ ι g g 0 0
  exact hdet M hM

end Laws

section Chain

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

omit [DecidableEq ι] in
private theorem derivation_aeval (D : Derivation ℚ K K) (v : ι → K) (P : MvPolynomial ι ℤ) :
    D (aeval v P) = ∑ j, aeval v (pderiv j P) * D (v j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_mul, Finset.sum_add_distrib]
    have hsingle : ∑ j, aeval v p * aeval v ((Pi.single j 1 : ι → MvPolynomial ι ℤ) n) * D (v j) =
        aeval v p * D (v n) := by
      rw [Finset.sum_eq_single n (fun j _ hj => by simp [Ne.symm hj])
        (fun h => absurd (Finset.mem_univ n) h)]
      simp
    rw [hsingle, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)

private def chainNum (den num : ι → MvPolynomial ι ℤ) (A : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ b, pderiv b A * num b * ∏ b' ∈ Finset.univ.erase b, den b'

private theorem aeval_chainNum (x : ι → K) (D : Derivation ℚ K K) (den num : ι → MvPolynomial ι ℤ)
    (hden : ∀ b, aeval x (den b) * D (x b) = aeval x (num b)) (A : MvPolynomial ι ℤ) :
    aeval x (∏ b, den b) * D (aeval x A) = aeval x (chainNum den num A) := by
  rw [derivation_aeval, Finset.mul_sum, chainNum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hΔ : aeval x (∏ b, den b) =
      aeval x (den b) * ∏ b' ∈ Finset.univ.erase b, aeval x (den b') := by
    rw [map_prod]
    exact (Finset.mul_prod_erase _ (fun b => aeval x (den b)) (Finset.mem_univ b)).symm
  rw [hΔ, map_mul, map_mul, map_prod, ← hden b]
  ring

private theorem quotient_deriv (x : ι → K) (D : Derivation ℚ K K) (den num : ι → MvPolynomial ι ℤ)
    (hden : ∀ b, aeval x (den b) * D (x b) = aeval x (num b)) {A B : MvPolynomial ι ℤ} {u : K}
    (hu : aeval x B * u = aeval x A) :
    aeval x (B * B * ∏ b, den b) * D u =
      aeval x (B * chainNum den num A - A * chainNum den num B) := by
  have h1 := aeval_chainNum x D den num hden A
  have h2 := aeval_chainNum x D den num hden B
  have hl : D (aeval x A) = aeval x B * D u + u * D (aeval x B) := by
    rw [← hu, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  rw [map_sub, map_mul, map_mul, map_mul, map_mul]
  linear_combination aeval x B * h1 - aeval x A * h2 -
    aeval x B * aeval x (∏ b, den b) * hl - aeval x (∏ b, den b) * D (aeval x B) * hu

private theorem bounded_chainNum {den num : ι → MvPolynomial ι ℤ} {A : MvPolynomial ι ℤ}
    {h s c : ℕ} (hc : Fintype.card ι ≤ c) (hden : ∀ b, Bounded s (den b))
    (hnum : ∀ b, Bounded s (num b)) (hA : Bounded h A) :
    Bounded (2 * h + s + c * s + c) (chainNum den num A) := by
  have hterm : ∀ b ∈ (Finset.univ : Finset ι),
      Bounded (2 * h + s + c * s) (pderiv b A * num b * ∏ b' ∈ Finset.univ.erase b, den b') := by
    intro b _
    have hp := (bounded_sum_prod (Finset.univ.erase b) den fun b' _ => hden b').2
    have hcard : (Finset.univ.erase b).card ≤ c := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]; omega
    refine bounded_mono ?_ (bounded_mul (bounded_mul (bounded_pderiv hA b) (hnum b)) hp)
    have := Nat.mul_le_mul_right s hcard
    omega
  have hsum := (bounded_sum_prod _ _ hterm).1
  refine bounded_mono ?_ hsum
  rw [Finset.card_univ]
  omega

end Chain

private theorem pow_le_of_step {a : ℕ} {G G' : ℕ → ℕ} (hS : Step a G G') (g : ℕ) :
    (g + 2) ^ 100 ≤ G' g := by
  obtain ⟨⟨-, hG⟩, hit⟩ := hS
  have hstep : ∀ b, b ≤ G b := fun b =>
    le_trans (by
      unfold fair
      calc b ≤ a + b + 2 := by omega
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _) (hG b)
  have hself : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (ih b).trans (by rw [Function.iterate_succ_apply']; exact hstep _)
  have h1 : G g ≤ G' g := by
    refine le_trans ?_ (hit g)
    rw [Function.iterate_succ_apply]
    exact hself 8 (G g)
  have h2 : (g + 2) ^ 100 ≤ fair a g := by
    unfold fair
    calc (g + 2) ^ 100 ≤ (g + 2) ^ (a + 10) ^ 2 :=
          Nat.pow_le_pow_right (by omega)
            ((show 100 = 10 ^ 2 by norm_num).trans_le (Nat.pow_le_pow_left (by omega) 2))
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) _
  exact h2.trans ((hG g).trans h1)

private theorem sizes_le (g c : ℕ) (hc : c ≤ g + 1) :
    let W := 4 * g + 2 + 2 * (g + 1) ^ 2 + c * (2 * (g + 1) ^ 2) + c
    W + c * (W + c) ≤ (g + 2) ^ 100 := by
  intro W
  have hs : c * (2 * (g + 1) ^ 2) ≤ 2 * (g + 2) ^ 3 := by
    calc c * (2 * (g + 1) ^ 2) ≤ (g + 2) * (2 * (g + 2) ^ 2) := by
          apply Nat.mul_le_mul (by omega)
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2 * (g + 2) ^ 3 := by ring
  have hs2 : 2 * (g + 1) ^ 2 ≤ 2 * (g + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hN : 2 ≤ g + 2 := by omega
  have hN2 : (g + 2) * 2 ≤ (g + 2) ^ 2 := by nlinarith
  have hN3 : (g + 2) ^ 2 * 2 ≤ (g + 2) ^ 3 := by nlinarith
  have hW : W ≤ 7 * (g + 2) ^ 3 := by
    simp only [W]; nlinarith
  have hcW : c * (W + c) ≤ (g + 2) * (8 * (g + 2) ^ 3) := by
    apply Nat.mul_le_mul (by omega); nlinarith
  have h4 : (g + 2) ^ 4 * 16 ≤ (g + 2) ^ 8 := by
    have : 16 ≤ (g + 2) ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left hN _
    calc (g + 2) ^ 4 * 16 ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_left _ this
      _ = (g + 2) ^ 8 := by ring
  have h8 : (g + 2) ^ 8 ≤ (g + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)
  have hA : W + c * (W + c) ≤ (g + 2) ^ 4 * 16 := by
    have e1 : (g + 2) * (8 * (g + 2) ^ 3) = 8 * (g + 2) ^ 4 := by ring
    have e2 : 7 * (g + 2) ^ 3 ≤ 7 * (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  omega

theorem leafPairCalculus_holds : Leaf PairCalculus := by
  intro a G G' hS g P T hP
  have norms_le_uniformBound := pow_le_of_step hS g
  obtain ⟨hMr, hind, halg, -⟩ := hP
  have hR : ∀ b, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, Bounded ((g + 1) ^ 2) R ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) R = 0 ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (pderiv none R) ≠ 0 :=
    fun b => exists_simple_relation hind (halg b)
  refine ⟨hR, fun hD => ?_⟩
  choose R hRb hR0 hR1 using hR
  have hval : ∀ b (Q : MvPolynomial (Option (Fin P.n)) ℤ),
      aeval P.x (rename (fun o : Option (Fin P.n) => o.elim b T) Q) =
        aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) Q := by
    intro b Q
    have hcomp : P.x ∘ (fun o : Option (Fin P.n) => o.elim b T) =
        fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T) := by
      funext o
      cases o <;> rfl
    rw [aeval_rename, hcomp]
  set den : Fin (P.M + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun b => rename (fun o : Option (Fin P.n) => o.elim b T) (pderiv none (R b)) with hden_def
  set num : Fin P.n → Fin (P.M + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun j b => -rename (fun o : Option (Fin P.n) => o.elim b T) (pderiv (some j) (R b))
    with hnum_def
  have hden0 : ∀ b, aeval P.x (den b) ≠ 0 := fun b => by
    simp only [hden_def]
    rw [hval]
    exact hR1 b
  have hΔ0 : aeval P.x (∏ b, den b) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b _ => hden0 b
  have hdx : ∀ j b, aeval P.x (den b) * P.der j (P.x b) = aeval P.x (num j b) := by
    intro j b
    simp only [hden_def, hnum_def, map_neg, hval]
    have h := derivation_aeval (P.der j)
      (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (R b)
    have hD' : ∀ i, P.der j (P.x (T i)) = if i = j then 1 else 0 := fun i => hD i j
    rw [hR0 b, map_zero, Fintype.sum_option] at h
    simp only [Option.elim_none, Option.elim_some, Function.comp_apply, hD', mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    linear_combination -h
  have hs : ∀ j b, Bounded (2 * (g + 1) ^ 2) (den b) ∧ Bounded (2 * (g + 1) ^ 2) (num j b) :=
    fun j b => ⟨bounded_rename (bounded_pderiv (hRb b) _) _,
      bounded_neg (bounded_rename (bounded_pderiv (hRb b) _) _)⟩
  have hn : P.n ≤ P.M + 1 := by
    have hinj : Function.Injective T := fun i i' h => hind.injective (by simp [h])
    simpa using Fintype.card_le_of_injective T hinj
  have hsz := sizes_le g (P.M + 1) (by omega)
  simp only at hsz
  have hderiv : ∀ (u : P.K) (j : Fin P.n) (A B : MvPolynomial (Fin (P.M + 1)) ℤ),
      Bounded g A → Bounded g B → aeval P.x B * u = aeval P.x A →
      Bounded (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1))
        (B * chainNum den (num j) A - A * chainNum den (num j) B) ∧
      Bounded (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1))
        (B * B * ∏ b, den b) ∧
      aeval P.x (B * B * ∏ b, den b) * P.der j u =
        aeval P.x (B * chainNum den (num j) A - A * chainNum den (num j) B) := by
    intro u j A B hA hB hu
    have hcA := bounded_chainNum (den := den) (num := num j) (c := P.M + 1) (by simp)
      (fun b => (hs j b).1) (fun b => (hs j b).2) hA
    have hcB := bounded_chainNum (den := den) (num := num j) (c := P.M + 1) (by simp)
      (fun b => (hs j b).1) (fun b => (hs j b).2) hB
    have hΔ := (bounded_sum_prod Finset.univ den fun b _ => (hs j b).1).2
    rw [Finset.card_univ, Fintype.card_fin] at hΔ
    have hsub := bounded_add (bounded_mul hB hcA) (bounded_neg (bounded_mul hA hcB))
    rw [← sub_eq_add_neg] at hsub
    refine ⟨bounded_mono ?_ hsub, bounded_mono ?_ (bounded_mul (bounded_mul hB hB) hΔ),
      quotient_deriv P.x (P.der j) den (num j) (hdx j) hu⟩
    · omega
    · omega
  refine ⟨fun u j hu => ?_, fun u hu => ?_⟩
  · obtain ⟨A, B, hA, hB, hB0, hBu⟩ := hu
    obtain ⟨hN, hDn, heq⟩ := hderiv u j A B hA hB hBu
    refine ⟨_, _, bounded_mono ?_ hN, bounded_mono ?_ hDn, ?_, heq⟩
    · omega
    · omega
    · simp only [map_mul]
      exact mul_ne_zero (mul_ne_zero hB0 hB0) hΔ0
  · choose A B hA hB hB0 hBu using hu
    by_cases hz : ∃ i, aeval P.x (A i) = 0
    · obtain ⟨i, hi⟩ := hz
      have hu0 : u i = 0 := by
        have := hBu i
        rw [hi] at this
        exact (mul_eq_zero.mp this).resolve_left (hB0 i)
      have hL : P.logJacobian u = 0 := by
        unfold Pair.logJacobian
        exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [hu0]
      rw [hL]
      exact ⟨0, 1, bounded_zero _, bounded_one _, by simp, by simp⟩
    · push Not at hz
      set N : Matrix (Fin P.n) (Fin P.n) (MvPolynomial (Fin (P.M + 1)) ℤ) :=
        Matrix.of fun i j => B i * chainNum den (num j) (A i) - A i * chainNum den (num j) (B i)
        with hN_def
      set q : Fin P.n → MvPolynomial (Fin (P.M + 1)) ℤ := fun i => B i * (∏ b, den b) * A i
        with hq_def
      have hq0 : ∀ i, aeval P.x (q i) ≠ 0 := fun i => by
        simp only [hq_def, map_mul]
        exact mul_ne_zero (mul_ne_zero (hB0 i) hΔ0) (hz i)
      have hentry : ∀ i j, P.der j (u i) / u i = (aeval P.x (q i))⁻¹ * aeval P.x (N i j) := by
        intro i j
        obtain ⟨-, -, h1⟩ := hderiv (u i) j (A i) (B i) (hA i) (hB i) (hBu i)
        have hui : u i ≠ 0 := by
          intro h0
          apply hz i
          rw [← hBu i, h0, mul_zero]
        have hAi := hBu i
        have hBi := hB0 i
        simp only [hN_def, hq_def, Matrix.of_apply, map_mul] at h1 ⊢
        rw [← h1, ← hAi]
        field_simp
      have hL : P.logJacobian u =
          (∏ i, (aeval P.x (q i))⁻¹) * (N.map (aeval P.x)).det := by
        rw [← Matrix.det_mul_column]
        unfold Pair.logJacobian
        congr 1
        ext i j
        simp [hentry]
      refine ⟨N.det, ∏ i, q i, ?_, ?_, ?_, ?_⟩
      · have hNb : ∀ i j, Bounded
            (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) (N i j) :=
          fun i j => (hderiv (u i) j (A i) (B i) (hA i) (hB i) (hBu i)).1
        refine bounded_mono ?_ (bounded_det N hNb)
        rw [Fintype.card_fin]
        have := Nat.mul_le_mul hn (Nat.add_le_add_left hn
          (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)))
        omega
      · have hqb : ∀ i ∈ (Finset.univ : Finset (Fin P.n)), Bounded
            (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) (q i) := by
          intro i _
          have hΔ := (bounded_sum_prod Finset.univ den fun b _ =>
            (bounded_rename (bounded_pderiv (hRb b) none) _ :
              Bounded (2 * (g + 1) ^ 2) (den b))).2
          rw [Finset.card_univ, Fintype.card_fin] at hΔ
          refine bounded_mono ?_ (bounded_mul (bounded_mul (hB i) hΔ) (hA i))
          omega
        refine bounded_mono ?_ (bounded_sum_prod _ _ hqb).2
        rw [Finset.card_univ, Fintype.card_fin]
        have := Nat.mul_le_mul_right
          (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) hn
        have := Nat.mul_le_mul_left (P.M + 1) (Nat.le_add_right
          (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) (P.M + 1))
        omega
      · rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => hq0 i
      · rw [hL, map_prod, AlgHom.map_det, ← mul_assoc, ← Finset.prod_mul_distrib,
          Finset.prod_eq_one (fun i _ => mul_inv_cancel₀ (hq0 i)), one_mul]
        rfl

end AbcNumberFields.V.Four
