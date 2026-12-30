module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial AbcFoundations.WittJets.WittPolynomials

section Weighted
variable {σ R M : Type} [CommRing R] [AddCommMonoid M] [LinearOrder M] (ω : σ → M)

private def Below (w : M) (P : MvPolynomial σ R) : Prop :=
  ∀ e ∈ P.support, Finsupp.weight ω e < w

private def Leading (γ : R) (e : σ →₀ ℕ) (P : MvPolynomial σ R) : Prop :=
  Below ω (Finsupp.weight ω e) (P - monomial e γ)

private lemma below_sum {ι : Type} {w : M} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (h : ∀ i ∈ s, Below ω w (f i)) : Below ω w (∑ i ∈ s, f i) := by
  classical
  intro e he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.1 (support_sum he)
  exact h i hi e he

private lemma weight_le_of_mem_monomial {γ : R} {e d : σ →₀ ℕ} (hd : d ∈ (monomial e γ).support) :
    Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]

private lemma eq_of_mem_support_C_mul_X {c : R} {s : σ} {e : σ →₀ ℕ}
    (he : e ∈ (C c * X s).support) : e = Finsupp.single s 1 := by
  classical
  rw [C_mul_X_eq_monomial] at he
  exact Finset.mem_singleton.1 (support_monomial_subset he)

private lemma Leading.weight_le {γ : R} {e d : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : Leading ω γ e P) (hd : d ∈ P.support) : Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  classical
  have hsum : P = (P - monomial e γ) + monomial e γ := by ring
  rw [hsum] at hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact (hP d h).le
  · exact weight_le_of_mem_monomial ω h

private lemma below_mul_left [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R} (hP : Below ω w P)
    (hQ : ∀ e ∈ Q.support, Finsupp.weight ω e ≤ w') : Below ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_lt_of_le (hP a ha) (hQ b hb)

private lemma below_mul_right [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R}
    (hP : ∀ e ∈ P.support, Finsupp.weight ω e ≤ w) (hQ : Below ω w' Q) :
    Below ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_le_of_lt (hP a ha) (hQ b hb)

private lemma Leading.mul [IsOrderedCancelAddMonoid M]
    {γ δ : R} {e f : σ →₀ ℕ} {P Q : MvPolynomial σ R}
    (hP : Leading ω γ e P) (hQ : Leading ω δ f Q) : Leading ω (γ * δ) (e + f) (P * Q) := by
  classical
  have key : P * Q - monomial (e + f) (γ * δ) =
      (P - monomial e γ) * Q + monomial e γ * (Q - monomial f δ) := by
    rw [← monomial_mul_monomial]; ring
  unfold Leading
  rw [key, map_add]
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact below_mul_left ω hP (fun _ h' => hQ.weight_le ω h') d h
  · exact below_mul_right ω (fun _ h' => weight_le_of_mem_monomial ω h') hQ d h

private lemma leading_one : Leading ω (1 : R) 0 (1 : MvPolynomial σ R) := by
  intro e he
  simp at he

private lemma leading_prod [IsOrderedCancelAddMonoid M]
    {ι : Type} (s : Finset ι) (γ : ι → R) (e : ι → σ →₀ ℕ)
    (P : ι → MvPolynomial σ R) (h : ∀ i ∈ s, Leading ω (γ i) (e i) (P i)) :
    Leading ω (∏ i ∈ s, γ i) (∑ i ∈ s, e i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using leading_one ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul ω
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma Leading.pow [IsOrderedCancelAddMonoid M]
    {γ : R} {e : σ →₀ ℕ} {P : MvPolynomial σ R} (hP : Leading ω γ e P)
    (k : ℕ) : Leading ω (γ ^ k) (k • e) (P ^ k) := by
  induction k with
  | zero => simpa using leading_one ω
  | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul ω hP

private lemma leading_monomial [IsOrderedCancelAddMonoid M]
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (c : σ → R)
    (h : ∀ v, Leading ω (c v) (Finsupp.single v 1) (φ (X v))) (d : σ →₀ ℕ) :
    Leading ω (d.prod fun v k => c v ^ k) d (φ (monomial d 1)) := by
  classical
  have hφ : φ (monomial d 1) = ∏ v ∈ d.support, φ (X v) ^ d v := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp
  have hd : ∑ v ∈ d.support, d v • Finsupp.single v 1 = d := by
    simp_rw [Finsupp.smul_single_one]
    exact Finsupp.sum_single d
  have := leading_prod ω d.support (fun v => c v ^ d v) (fun v => d v • Finsupp.single v 1)
    (fun v => φ (X v) ^ d v) fun v _ => (h v).pow ω (d v)
  rw [hd] at this
  rw [hφ]
  exact this

private lemma Leading.coeff_eq [DecidableEq σ] {γ : R} {d e : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : Leading ω γ d P) (hde : Finsupp.weight ω d ≤ Finsupp.weight ω e) :
    P.coeff e = if d = e then γ else 0 := by
  have h0 : (P - monomial d γ).coeff e = 0 := by
    by_contra hne
    exact absurd (hP e (mem_support_iff.2 hne)) (not_lt.2 hde)
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at h0
  exact h0

end Weighted

private def towerWeight (p n m : ℕ) (v : Var fun _ : Fin n => m + 1) : Lex (Fin n → ℕ) :=
  toLex fun l => if v.1.1 = l then p ^ v.1.2 else 0

private lemma weight_towerWeight (p n m : ℕ) (I : Mon fun _ : Fin n => m + 1) :
    Finsupp.weight (towerWeight p n m) I = toLex (tw p I) := by
  rw [← toLex_ofLex (Finsupp.weight (towerWeight p n m) I)]
  congr 1
  funext l
  simp only [tw, Finsupp.weight_apply, Finsupp.sum]
  change (∑ x ∈ I.support, I x • (ofLex (towerWeight p n m x) : Fin n → ℕ)) l = _
  simp [Finset.sum_apply, towerWeight]

private lemma prod_diagonal (p m : ℕ) {n : ℕ} {S : Type} [CommRing S]
    (I : Mon fun _ : Fin n => m + 1) (a : Fin n → Fin n → S) :
    (I.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k) = ∏ i, a i i ^ tw p I i := by
  classical
  simp only [tw, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm, Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1.1]
  · simp [← pow_mul, mul_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem triangular_holds : Triangular := by
  intro p _ m n S _ P I a hI ha
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hw : ∀ w, Finsupp.weight (towerWeight p n m) (Finsupp.single w 1) = towerWeight p n m w := by
    intro w; simp [Finsupp.weight_apply]
  have hX : ∀ v, Leading (towerWeight p n m) (a v.1.1 v.1.1 ^ p ^ v.1.2) (Finsupp.single v 1)
      (lin p m a (X v)) := by
    intro v
    have hsplit : lin p m a (X v) - monomial (Finsupp.single v 1) (a v.1.1 v.1.1 ^ p ^ v.1.2) =
        ∑ k ∈ Finset.univ.erase v.1.1, C (a v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
      have hm : ∀ b : S, C b * X v = monomial (Finsupp.single v 1) b := fun b => C_mul_X_eq_monomial
      rw [lin, aeval_X, ← Finset.add_sum_erase _ _ (Finset.mem_univ v.1.1), ← hm]
      exact add_sub_cancel_left _ _
    unfold Leading
    rw [hsplit, hw]
    refine below_sum _ _ _ fun k hk => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hlt | hgt
    · rw [ha _ _ hlt, zero_pow (pow_ne_zero _ hp.ne'), C_0, zero_mul]
      intro e he
      simp at he
    · intro e he
      rw [eq_of_mem_support_C_mul_X he]
      refine lt_of_eq_of_lt (hw _) ?_
      exact ⟨v.1.1, fun i hi => by simp [towerWeight, hi.ne', (hi.trans hgt).ne'],
        by simp [towerWeight, hgt.ne', hp]⟩
  have hle : ∀ d ∈ P.support,
      Finsupp.weight (towerWeight p n m) d ≤ Finsupp.weight (towerWeight p n m) I := by
    intro d hd
    rw [weight_towerWeight, weight_towerWeight]
    exact hI d hd
  have hC : ∀ b, lin p m a (C b) = C b := fun b => by simp [lin]
  have hterm : ∀ d ∈ P.support, (lin p m a (monomial d (P.coeff d))).coeff I =
      if d = I then P.coeff d * d.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k else 0 := by
    intro d hd
    rw [← mul_one (P.coeff d), ← C_mul_monomial, map_mul, hC, coeff_C_mul,
      (leading_monomial _ (lin p m a) _ hX d).coeff_eq _ (hle d hd), mul_one, mul_ite, mul_zero]
  conv_lhs => rw [as_sum P]
  rw [map_sum, coeff_sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq', prod_diagonal]
  split_ifs with h
  · ring
  · simp only [mem_support_iff, not_not] at h
    rw [h, mul_zero]

end AbcNumberFields.V.Four
