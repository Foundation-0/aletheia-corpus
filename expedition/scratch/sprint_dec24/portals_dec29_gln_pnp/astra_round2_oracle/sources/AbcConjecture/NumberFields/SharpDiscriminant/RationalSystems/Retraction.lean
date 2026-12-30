module
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.RetractionStatements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β : Type}

omit [Fact p.Prime] in
theorem deg_one_eq_levelWeight {ι : Type} (I : Mon fun _ : ι => n) :
    deg p 1 I = levelWeight p I * (p : ℝ) / (p : ℝ) ^ n := by
  simp only [deg, levelWeight, Finsupp.weight_apply, Finsupp.sum, dv, Pi.one_apply, one_mul, Nat.cast_sum,
    Finset.sum_mul, Finset.sum_div, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun v _ => by rw [pow_succ]; ring

theorem ev_correction_monomial_eq_zero (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {I : Mon fun _ : α ⊕ β => n} {v : Var fun _ : α ⊕ β => n}
    (hv : v ∈ I.support) {a : α} (ha : v.1.1 = Sum.inl a) :
    ev K _ (correction p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero hv ?_
  rw [ha]
  simp [correction, Finsupp.mem_support_iff.1 hv]

omit [Fact p.Prime] in
theorem pull_inl_eq_rename (N : Jet K n α) :
    pull p K n (Sum.inl : α → α ⊕ β) N =
      rename (fun v : Var fun _ : α => n => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : Var fun _ : α ⊕ β => n)) N := by
  refine congrArg (fun f : Jet K n α →ₐ[K] Jet K n (α ⊕ β) => f N) (MvPolynomial.algHom_ext fun v => ?_)
  rw [pull, ev_X]
  erw [rename_X]
  simp [uni, v.2]
  rfl

theorem D_pull_inl_eq_zero [Fintype α] [Fintype β] (N : Jet K n α) {J : Mon fun _ : α ⊕ β => n} {v : Var fun _ : α ⊕ β => n}
    (hv : v ∈ J.support) {l : β} (hl : v.1.1 = Sum.inr l) :
    D p K J (pull p K n Sum.inl N) = 0 := by
  classical
  let ω : α ⊕ β → ℝ := Sum.elim (fun _ => 0) fun _ => 1
  have hω : ∀ x, 0 ≤ ω x := by intro x; cases x <;> simp [ω]
  have h0 : pull p K n Sum.inl N ∈ weightedDegreeLE p _ K ω 0 := by
    rw [pull_inl_eq_rename]
    refine mem_dLe.2 fun b hb => ?_
    have hfree : ∀ u ∈ b.support, ω u.1.1 = 0 := by
      intro u hu
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ ((mem_vars_iff_mem_support u).2 ⟨b, hb, hu⟩))
      simp [ω]
    simp only [deg, Finsupp.weight_apply, Finsupp.sum]
    exact (Finset.sum_eq_zero fun u hu => by rw [hfree u hu, zero_mul, smul_zero]).le
  have h1 := D_dLe J h0
  have hpos : 0 < deg p ω J := by
    simp only [deg, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _) (mul_nonneg (hω _) (varDegree_pos u).le))
      ⟨v, hv, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)) (by simpa [ω] using varDegree_pos v)
  rw [← MvPolynomial.support_eq_empty]
  by_contra hne
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have := (mem_dLe.1 h1) a ha
  have := deg_nonneg (p := p) hω a
  linarith

theorem D_one_of_ne_zero {ι : Type} {dep : ι → ℕ} {I : Mon dep} (hI : I ≠ 0) : D p K I 1 = 0 := by
  classical
  rw [D_apply, map_one, coeff_one]
  exact ite_eq_right_iff.2 fun h => absurd h (Ne.symm hI)

theorem retraction_apply [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (A : Jet K n (α ⊕ β)) :
    retraction p K n den num t A = ∑ I ∈ lowSet p (fun _ : α ⊕ β => n) t, D p K I A *
      ((denWitt p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - levelWeight p I)) *
        ev K _ (correction p K n den num) (monomial I 1)) := by
  simp [retraction, LinearMap.sum_apply, mul_assoc]

theorem mem_lowSet {ι : Type} [Finite ι] {t : ℝ} {I : Mon fun _ : ι => n} :
    I ∈ lowSet p (fun _ : ι => n) t ↔ deg p 1 I < t := by
  simp only [lowSet, atMost, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

end

theorem retractionPull : RetractionPull := by
  intro p _ K _ _ n α β _ _ den num t N A
  classical
  rw [retraction_apply, retraction_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = Sum.inl a
  · obtain ⟨v, hv, a, ha⟩ := hI
    rw [ev_correction_monomial_eq_zero den num hv ha]
    simp
  simp only [not_exists, not_and] at hI
  have hD : D p K I (pull p K n Sum.inl N * A) = pull p K n Sum.inl N * D p K I A := by
    rw [D_mul, Finset.sum_eq_single (0, I)]
    · rw [D_zero]
      rfl
    · intro q hq hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hq1 : q.1 ≠ 0 := by
        intro h
        apply hne
        ext1
        · exact h
        · simpa [h] using hq
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.2 hq1
      have hvI : v ∈ I.support := by
        rw [Finsupp.mem_support_iff] at hv ⊢
        rw [← hq, Finsupp.add_apply]
        omega
      rcases h : v.1.1 with a | l
      · exact absurd h (hI v hvI a)
      · rw [D_pull_inl_eq_zero N hv h, zero_mul]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h
  rw [hD]
  ring

theorem retractionOne : RetractionOne := by
  intro p _ K _ _ n α β _ _ den num t hn ht
  rw [retraction_apply, Finset.sum_eq_single 0]
  · rw [D_zero]
    simp only [Module.End.one_apply, levelWeight, map_zero, Nat.sub_zero, ← one_def, map_one, mul_one,
      one_mul, denBar, denWitt]
    rw [← pow_mul]
    congr 1
    ring
  · intro I _ hI
    rw [D_one_of_ne_zero hI, zero_mul]
  · intro h
    exact absurd (mem_lowSet.2 (by simp [deg]; exact_mod_cast ht)) h

section degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem mem_dLe_of_mem_of_le {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} {Q : Jet K n ι} (h : Q ∈ weightedDegreeLE p _ K ω γ)
    (hγ : γ ≤ γ') : Q ∈ weightedDegreeLE p _ K ω γ' :=
  mem_dLe.2 fun a ha => (mem_dLe.1 h a ha).trans hγ

theorem one_mem_dLe_of_nonneg {ι : Type} {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : Jet K n ι) ∈ weightedDegreeLE p _ K ω γ := by
  classical
  refine mem_dLe.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simpa [deg] using hγ

def dLeFil {ι : Type} (τ : ι → ℝ) (u : ℝ) : WittJetsTheory.Fil (Jet K n ι) where
  F x := (weightedDegreeLE p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : Jet K n ι) ∈ weightedDegreeLE p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul]
    exact one_mem_dLe_of_nonneg le_rfl
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weightedDegreeLE p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact dLe_mul ha hb

theorem ev_monomial_mem_dLe {ι κ : Type} {τ : ι → ℝ} (z : Pt p κ (Jet K n ι)) (a : ℝ)
    (hz : ∀ v : Var fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ weightedDegreeLE p _ K τ (a * dv p v)) (I : Mon fun _ : κ => n) :
    ev K _ z (monomial I 1) ∈ weightedDegreeLE p _ K τ (a * deg p 1 I) := by
  classical
  have key : ∀ s : Finset (Var fun _ : κ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      weightedDegreeLE p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * dv p v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_mem_dLe_of_nonneg (p := p) (K := K) (n := n) (ω := τ) le_rfl
    | insert v s hv ih =>
      rw [Finset.prod_insert hv, Finset.sum_insert hv]
      exact dLe_mul (dLe_pow (hz v) _) ih
  have e : a * deg p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * dv p v) := by
    simp only [deg, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem correction_coeff_mem_dLe [CharP K p] {α β : Type} (hID : InvClearDegree) (hRD : RelationDegree)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (h0 : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : Var fun _ : α ⊕ β => n) :
    (correction p K n den num v.1.1).coeff v.1.2 ∈ weightedDegreeLE p _ K τ (t₀ * (n * c + 1) * dv p v) := by
  have hv : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [correction]
  have hR := hRD p K n α β den num c τ t₀ hden hnum h0 hτ
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : WittJetsTheory.ComponentsInFiltration (dLeFil (p := p) (K := K) (n := n) τ u) ((c : ℤ) + 1) (n - 1) (rel p K n den num l) := by
    intro j hj
    have hb := (hR j (by omega)).2 l
    show _ ∈ weightedDegreeLE p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) = ((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hinv : WittJetsTheory.ComponentsInFiltration (dLeFil (p := p) (K := K) (n := n) τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-invClear n (denWitt p K n (β := β) den)) := by
    intro j hj
    have hb := (hID p K n (α ⊕ β) τ (t₀ * c) (denWitt p K n den) (fun j hj => (hR j hj).1) j (by omega)).2
    show _ ∈ weightedDegreeLE p _ K τ (((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : ((n : ℝ) - 1) * (t₀ * c) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hb := WittJetsTheory.ComponentsInFiltration.mul hrel hinv v.1.2 (by omega)
  have e : (((((c : ℤ) + 1) + ((n : ℤ) - 1) * c) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * u = t₀ * (n * c + 1) * dv p v := by
    simp only [u, dv]
    push_cast
    ring
  change (rel p K n den num l * -invClear n (denWitt p K n den)).coeff v.1.2 ∈ _
  exact e ▸ hb

end degree

theorem retractionDegreeOf : RetractionDegreeOf := by
  intro hID hRD p _ K _ _ n α β _ _ den num c t hn hden hnum τ t₀ γ A h0 hτ hA
  classical
  rw [retraction_apply]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := mem_lowSet.1 hI
  have hR := hRD p K n α β den num c τ t₀ hden hnum h0 hτ
  set L := levelWeight p I with hL
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hq0 : 0 < q := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hPq : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  have hLq : (L : ℝ) * q = deg p 1 I := by
    rw [deg_one_eq_levelWeight, hq, mul_div_assoc]
  have hLt : L ≤ p ^ (n - 1) * t := by
    have h1 : (L : ℝ) * q < ((p ^ (n - 1) * t : ℕ) : ℝ) * q := by
      rw [hLq, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, hPq, mul_one]
      exact hd
    exact_mod_cast (lt_of_mul_lt_mul_right h1 hq0.le).le
  have hden0 := dLe_pow (hR 0 hn).1 (n * (p ^ (n - 1) * t - L))
  have hcorr := ev_monomial_mem_dLe (correction p K n den num) (t₀ * (n * c + 1))
    (correction_coeff_mem_dLe hID hRD den num hden hnum h0 hτ) I
  refine mem_dLe_of_mem_of_le (dLe_mul (D_dLe I hA) (dLe_mul hden0 hcorr)) ?_
  have he : ((n * (p ^ (n - 1) * t - L) : ℕ) : ℝ) * (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * t₀ * c * (t - deg p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hLt, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * t₀ * c * t) * hPq - (n * t₀ * c) * hLq
  rw [he]
  have h1 : t₀ * deg p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le h0
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := deg_nonneg (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

section thick
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem one_mem_dEq_zero {ι : Type} {ω : ι → ℝ} : (1 : Jet K n ι) ∈ dEq p _ K ω 0 := by
  classical
  refine mem_dEq.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simp [deg]

theorem dLe_mul_le {ι : Type} {ω : ι → ℝ} (a a' : ℝ) :
    weightedDegreeLE p (fun _ : ι => n) K ω a * weightedDegreeLE p _ K ω a' ≤ weightedDegreeLE p _ K ω (a + a') :=
  Submodule.mul_le.2 fun _ hx _ hy => dLe_mul hx hy

theorem relSpan_mul_le {ι κ : Type} (r : Pt p κ (Jet K n ι)) (w w' : ℝ) :
    relSpan p K n w r * relSpan p K n w' r ≤ relSpan p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, dEq_mul hX hY, by simp only [AlgHom.toLinearMap_apply, map_mul]⟩

theorem mul_mem_relSpan_mul_dLe {ι κ : Type} (r : Pt p κ (Jet K n ι)) (a : ℝ) {w w' : ℝ} {x y : Jet K n ι}
    (hx : x ∈ relSpan p K n w r * weightedDegreeLE p _ K 1 (a * w)) (hy : y ∈ relSpan p K n w' r * weightedDegreeLE p _ K 1 (a * w')) :
    x * y ∈ relSpan p K n (w + w') r * weightedDegreeLE p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (relSpan_mul_le r w w') (dLe_mul_le _ _) h

theorem one_mem_relSpan_mul_dLe {ι κ : Type} (r : Pt p κ (Jet K n ι)) (a : ℝ) :
    (1 : Jet K n ι) ∈ relSpan p K n 0 r * weightedDegreeLE p _ K 1 (a * 0) := by
  rw [← mul_one (1 : Jet K n ι), mul_zero]
  exact Submodule.mul_mem_mul (Submodule.mem_map.2 ⟨1, one_mem_dEq_zero, by simp only [AlgHom.toLinearMap_apply, map_one]⟩) (one_mem_dLe_of_nonneg le_rfl)

theorem ev_monomial_mem_relSpan_mul_dLe {ι κ σ : Type} (r : Pt p κ (Jet K n ι)) (z : Pt p σ (Jet K n ι)) (a : ℝ)
    (hz : ∀ v : Var fun _ : σ => n, (z v.1.1).coeff v.1.2 ∈ relSpan p K n (dv p v) r * weightedDegreeLE p _ K 1 (a * dv p v))
    (I : Mon fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ relSpan p K n (deg p 1 I) r * weightedDegreeLE p _ K 1 (a * deg p 1 I) := by
  classical
  have hpow : ∀ (v : Var fun _ : σ => n) (k : ℕ), (z v.1.1).coeff v.1.2 ^ k ∈
      relSpan p K n (k * dv p v) r * weightedDegreeLE p _ K 1 (a * (k * dv p v)) := by
    intro v k
    induction k with
    | zero => simpa using one_mem_relSpan_mul_dLe r a
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact mul_mem_relSpan_mul_dLe r a ih (hz v)
  have key : ∀ s : Finset (Var fun _ : σ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      relSpan p K n (∑ v ∈ s, (I v : ℝ) * dv p v) r * weightedDegreeLE p _ K 1 (a * ∑ v ∈ s, (I v : ℝ) * dv p v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_mem_relSpan_mul_dLe r a
    | insert v s hv ih =>
      rw [Finset.prod_insert hv, Finset.sum_insert hv]
      exact mul_mem_relSpan_mul_dLe r a (hpow v (I v)) ih
  have e : deg p 1 I = ∑ v ∈ I.support, (I v : ℝ) * dv p v := by
    simp only [deg, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem pow_sub_levelWeight_mem_dLe {ι κ : Type} {τ : ι → ℝ} {a : ℝ} {Q : Jet K n ι} (hn : 0 < n)
    {I : Mon fun _ : κ => n} {x : ℕ} (hI : deg p 1 I ≤ x)
    (hQ : Q ∈ weightedDegreeLE p _ K τ (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    levelWeight p I ≤ p ^ (n - 1) * x ∧
      Q ^ (n * (p ^ (n - 1) * x - levelWeight p I)) ∈ weightedDegreeLE p _ K τ (n * a * (x - deg p 1 I)) := by
  set L := levelWeight p I
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq0 : 0 < q := by positivity
  have hPq : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ hp0.ne')]
  have hLq : (L : ℝ) * q = deg p 1 I := by
    rw [deg_one_eq_levelWeight, hq, mul_div_assoc]
  have hLx : L ≤ p ^ (n - 1) * x := by
    have h1 : (L : ℝ) * q ≤ ((p ^ (n - 1) * x : ℕ) : ℝ) * q := by
      rw [hLq, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, hPq, mul_one]
      exact hI
    exact_mod_cast le_of_mul_le_mul_right h1 hq0
  refine ⟨hLx, ?_⟩
  have he : ((n * (p ^ (n - 1) * x - L) : ℕ) : ℝ) * (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * a * (x - deg p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hLx, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * a * x) * hPq - (n * a) * hLq
  have h := dLe_pow hQ (n * (p ^ (n - 1) * x - L))
  rwa [he] at h

end thick

theorem retractionThickOf : RetractionRelationWeightOf := by
  intro hCT hCR hRD p _ K _ _ n α β _ _ den num c t hn ht hden hnum hbar b A htb hA hV
  classical
  have htb' : (t : ℝ) ≤ b := by exact_mod_cast htb
  have hR1 := hRD p K n α β den num c 1 1 hden hnum zero_le_one fun _ => ⟨zero_le_one, le_rfl⟩
  have hden0 := (hR1 0 hn).1
  set f : Mon (fun _ : α ⊕ β => n) → Jet K n (α ⊕ β) := fun I => D p K I A *
    ((denWitt p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - levelWeight p I)) *
      ev K _ (correction p K n den num) (monomial I 1)) with hf
  have hlow : denBar p K n (β := β) den ^ (n * (b - t)) * retraction p K n den num t A =
      ∑ I ∈ lowSet p (fun _ : α ⊕ β => n) t, f I := by
    rw [retraction_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := (pow_sub_levelWeight_mem_dLe hn (mem_lowSet.1 hI).le hden0).1
    have hLb : levelWeight p I ≤ p ^ (n - 1) * b := hL.trans (Nat.mul_le_mul_left _ htb)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - levelWeight p I) =
        n * (p ^ (n - 1) * b - levelWeight p I) := by
      zify [htb, hL, hLb]
      ring
    simp only [hf, denBar, denWitt]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (atMost p (fun _ : α ⊕ β => n) b)
    (fun I => deg p 1 I < t) f
  have hfilter : (atMost p (fun _ : α ⊕ β => n) b).filter (fun I => deg p 1 I < t) = lowSet p _ t := by
    ext I
    simp only [lowSet, atMost, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h.le, h⟩
    · rintro ⟨-, h⟩
      exact ⟨h.le.trans htb', h⟩
  have hCT' : ∑ I ∈ atMost p (fun _ : α ⊕ β => n) b, f I = 0 := hCT p K n α β den num b A hn hbar hA hV
  rw [hfilter, hCT'] at hsplit
  rw [hlow, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter] at hI
  have hIb : deg p 1 I ≤ b := by
    have := hI.1
    simp only [atMost, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    exact this
  have hIt : (t : ℝ) ≤ deg p 1 I := not_lt.1 hI.2
  have hd0 : 0 ≤ deg p 1 I := deg_nonneg (fun _ => zero_le_one) I
  have hm := ev_monomial_mem_relSpan_mul_dLe (rel p K n den num) (correction p K n den num) (((n : ℝ) - 1) * c)
    (fun v => by
      rcases h : v.1.1 with a | l
      · simp [correction]
      · have := hCR p K n α β den num c hden hnum l v.1.2 v.2
        simpa [dv, mul_assoc] using this) I
  have hthick : relSpan p K n (deg p 1 I) (rel p K n den num) ≤ thick p K n t b (rel p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨mem_dGe.2 fun a ha => (mem_dEq.1 hQ a ha).symm ▸ hIt,
      mem_dLe.2 fun a ha => (mem_dEq.1 hQ a ha).symm ▸ hIb⟩
  have hpow := (pow_sub_levelWeight_mem_dLe hn hIb hden0).2
  have hy := dLe_mul (D_dLe I hA) hpow
  have hx := Submodule.mul_mem_mul (mul_le_mul' hthick le_rfl hm) hy
  rw [mul_assoc] at hx
  have hle : ((n : ℝ) - 1) * c * deg p 1 I + ((b : ℝ) - deg p 1 I + n * (1 * c) * (b - deg p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    have : 0 ≤ (c : ℝ) * deg p 1 I := by positivity
    nlinarith
  have hfI : f I = ev K _ (correction p K n den num) (monomial I 1) * (D p K I A *
      (denWitt p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - levelWeight p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl ((dLe_mul_le _ _).trans fun Q hQ => mem_dLe_of_mem_of_le hQ hle) hx

end AbcNumberFields.SharpDiscriminant.RationalSystems
