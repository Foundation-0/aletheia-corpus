module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial AbcFoundations.WittJets.WittPolynomials

section WittLemmas
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]

omit hp in
private theorem coeff_init (x : WittVector p R) (n i : ℕ) :
    (WittVector.init n x).coeff i = if i < n then x.coeff i else 0 := by
  simp [WittVector.init, WittVector.select, WittVector.coeff_mk]

private theorem iterate_verschiebung_add (a b : WittVector p R) (n : ℕ) :
    WittVector.verschiebung^[n] (a + b) =
      WittVector.verschiebung^[n] a + WittVector.verschiebung^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

private def lowShift (n : ℕ) (x : WittVector p R) : WittVector p R :=
  WittVector.mk p fun i => x.coeff (i + n)

private theorem init_add_verschiebung (x : WittVector p R) (n : ℕ) :
    x = WittVector.init n x + WittVector.verschiebung^[n] (lowShift n x) := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · rw [coeff_init]
    split_ifs with h
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, add_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + n := ⟨i - n, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, zero_add, lowShift, WittVector.coeff_mk]
  · intro k
    rw [coeff_init]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl

private theorem coeff_add_verschiebung (x γ : WittVector p R) (n : ℕ) :
    (x + WittVector.verschiebung^[n] γ).coeff n = x.coeff n + γ.coeff 0 := by
  conv_lhs => rw [init_add_verschiebung x n]
  rw [add_assoc, ← iterate_verschiebung_add, WittVector.coeff_add_of_disjoint]
  · simp only [coeff_init, lt_irrefl, ↓reduceIte, zero_add]
    have := WittVector.iterate_verschiebung_coeff (lowShift n x + γ) n 0
    rw [zero_add] at this
    rw [this, WittVector.add_coeff_zero, lowShift, WittVector.coeff_mk, zero_add]
  · intro k
    rw [coeff_init]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl

private theorem coeff_add_carry (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = a.coeff n + b.coeff n +
      (WittVector.init n a + WittVector.init n b).coeff n := by
  have hV := iterate_verschiebung_add (lowShift n a) (lowShift n b) n
  have e : a + b = (WittVector.init n a + WittVector.init n b) +
      WittVector.verschiebung^[n] (lowShift n a + lowShift n b) := by
    conv_lhs => rw [init_add_verschiebung a n, init_add_verschiebung b n]
    rw [hV]; ring
  rw [e, coeff_add_verschiebung, WittVector.add_coeff_zero, lowShift, lowShift,
    WittVector.coeff_mk, WittVector.coeff_mk, zero_add]
  ring

private theorem coeff_init_add_succ (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = (WittVector.init (n + 1) a + WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_add a b (n + 1))
  simp only [coeff_init, Nat.lt_succ_self, ↓reduceIte] at h
  exact h

private theorem coeff_init_mul_succ (a b : WittVector p R) (n : ℕ) :
    (a * b).coeff n = (WittVector.init (n + 1) a * WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_mul a b (n + 1))
  simp only [coeff_init, Nat.lt_succ_self, ↓reduceIte] at h
  exact h

variable [CharP R p]

private theorem teichmuller_mul_coeff_charP (t : R) (g : WittVector p R) (n : ℕ) :
    (WittVector.teichmuller p t * g).coeff n = t ^ p ^ n * g.coeff n := by
  induction n generalizing t g with
  | zero => simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  | succ n ih =>
    have hg := init_add_verschiebung g 1
    have h1 : WittVector.init 1 g = WittVector.teichmuller p (g.coeff 0) := by
      ext i
      rw [coeff_init]
      rcases i with _ | i
      · simp [WittVector.teichmuller_coeff_zero]
      · simp only [show ¬ (i + 1 < 1) by omega, ↓reduceIte]
        rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    have hF : WittVector.frobenius (WittVector.teichmuller p t) =
        WittVector.teichmuller p (t ^ p) := by
      ext i
      rw [WittVector.coeff_frobenius_charP]
      rcases i with _ | i
      · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega),
          WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega), zero_pow hp.out.ne_zero]
    have key : WittVector.teichmuller p t * g = WittVector.teichmuller p (t * g.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (t ^ p) * lowShift 1 g) := by
      conv_lhs => rw [hg, h1]
      rw [mul_add, ← map_mul, Function.iterate_one, mul_comm (WittVector.teichmuller p t),
        ← WittVector.verschiebung_mul_frobenius, hF, mul_comm (lowShift 1 g)]
    rw [key, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ (n + 1)
      (by omega), zero_add, WittVector.verschiebung_coeff_succ, ih, lowShift,
      WittVector.coeff_mk, ← pow_mul, ← pow_succ']
    intro k
    rcases k with _ | k
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos p _ (k + 1) (by omega))

end WittLemmas

section Weights
variable {p : ℕ} {m : ℕ} {ι S : Type} [CommRing S]

private theorem above_zero_left (P : O S fun _ : ι => m + 1) : Above p m 0 P :=
  fun _ _ => Nat.zero_le _

private theorem Above.mono {e e' : ℕ} {P : O S fun _ : ι => m + 1} (h : e' ≤ e)
    (hP : Above p m e P) : Above p m e' P :=
  fun a ha => h.trans (hP a ha)

private theorem above_zero (e : ℕ) : Above p m e (0 : O S fun _ : ι => m + 1) := by
  simp [Above]

private theorem Above.add {e : ℕ} {P Q : O S fun _ : ι => m + 1} (hP : Above p m e P)
    (hQ : Above p m e Q) : Above p m e (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  · exact hP a h
  · exact hQ a h

private theorem Above.mul {e e' : ℕ} {P Q : O S fun _ : ι => m + 1} (hP : Above p m e P)
    (hQ : Above p m e' Q) : Above p m (e + e') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private theorem Above.pow {e : ℕ} {P : O S fun _ : ι => m + 1} (hP : Above p m e P) (n : ℕ) :
    Above p m (n * e) (P ^ n) := by
  induction n with
  | zero => simpa using above_zero_left (p := p) (1 : O S fun _ : ι => m + 1)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP

private theorem Above.mul_left {e : ℕ} (Q : O S fun _ : ι => m + 1) {P : O S fun _ : ι => m + 1}
    (hP : Above p m e P) : Above p m e (Q * P) := by
  simpa using (above_zero_left (p := p) Q).mul hP

private theorem Above.mul_right {e : ℕ} {P : O S fun _ : ι => m + 1} (hP : Above p m e P)
    (Q : O S fun _ : ι => m + 1) : Above p m e (P * Q) := by
  simpa using hP.mul (above_zero_left (p := p) Q)

private theorem above_sum {α : Type} {e : ℕ} (s : Finset α) (f : α → O S fun _ : ι => m + 1)
    (h : ∀ i ∈ s, Above p m e (f i)) : Above p m e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using above_zero (p := p) (m := m) (ι := ι) (S := S) e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem above_X (v : Var fun _ : ι => m + 1) :
    Above p m (levelWeight p m v.1.2) (X v : O S fun _ : ι => m + 1) := by
  intro a ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [Finsupp.weight_apply]

variable (p m) in
private def scale : (O S fun _ : ι => m + 1) →ₐ[S] Polynomial (O S fun _ : ι => m + 1) :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ levelWeight p m v.1.2

private theorem scale_monomial (u : Var (fun _ : ι => m + 1) →₀ ℕ) (a : S) :
    scale p m (monomial u a) = Polynomial.C (monomial u a) *
      Polynomial.X ^ Finsupp.weight (fun v => levelWeight p m v.1.2) u := by
  rw [scale, aeval_monomial, monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum, map_mul, map_prod, map_pow, smul_eq_mul]
  rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, mul_assoc]
  congr 3
  exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _

private theorem coeff_scale (P : O S fun _ : ι => m + 1) (d : ℕ) :
    (scale p m P).coeff d = weightedHomogeneousComponent (fun v => levelWeight p m v.1.2) d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [scale_monomial, Polynomial.coeff_C_mul_X_pow, weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial _ _ _ rfl))]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ, map_add]

private theorem above_iff_dvd (e : ℕ) (P : O S fun _ : ι => m + 1) :
    Above p m e P ↔ (Polynomial.X : Polynomial (O S fun _ : ι => m + 1)) ^ e ∣ scale p m P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  simp_rw [coeff_scale]
  constructor
  · intro h d hd
    ext a
    rw [coeff_weightedHomogeneousComponent]
    split_ifs with ha
    · by_contra hne
      exact absurd (h a (mem_support_iff.2 (by simpa using hne))) (by omega)
    · simp
  · intro h a ha
    by_contra hlt
    have h0 := congrArg (fun P : O S (fun _ : ι => m + 1) => P.coeff a) (h _ (Nat.lt_of_not_le hlt))
    simp only [coeff_weightedHomogeneousComponent, ite_true] at h0
    exact (mem_support_iff.1 ha) (by simpa using h0)

end Weights

section Taylor
private theorem taylor_sub_mem {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] (f : A →+* B)
    (x δ : ι → B) (I : Ideal B) (hδ : ∀ l, δ l ∈ I) (F : MvPolynomial ι A) :
    eval₂ f (x + δ) F - eval₂ f x F - ∑ l, eval₂ f x (pderiv l F) * δ l ∈ I * I := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have e : eval₂ f (x + δ) (P + Q) - eval₂ f x (P + Q) - ∑ l, eval₂ f x (pderiv l (P + Q)) * δ l
        = (eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l) +
          (eval₂ f (x + δ) Q - eval₂ f x Q - ∑ l, eval₂ f x (pderiv l Q) * δ l) := by
      simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e]; exact Ideal.add_mem _ hP hQ
  | mul_X P n hP =>
    set T := eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l with hT
    have hsum : ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
        (∑ l, eval₂ f x (pderiv l P) * δ l) * x n + eval₂ f x P * δ n := by
      have h1 : ∀ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          eval₂ f x (pderiv l P) * δ l * x n +
            eval₂ f x P * (eval₂ f x (pderiv l (X n)) * δ l) := by
        intro l; rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]; ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; rw [pderiv_X_of_ne (Ne.symm hb)]; simp
      · simp
    have e : eval₂ f (x + δ) (P * X n) - eval₂ f x (P * X n) -
        ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          T * x n + (eval₂ f (x + δ) P - eval₂ f x P) * δ n := by
      rw [hsum, hT]; simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hP) (Ideal.mul_mem_mul ?_ (hδ n))
    have hs : ∑ l, eval₂ f x (pderiv l P) * δ l ∈ I :=
      Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hδ l)
    have : eval₂ f (x + δ) P - eval₂ f x P = T + ∑ l, eval₂ f x (pderiv l P) * δ l := by
      rw [hT]; ring
    rw [this]; exact Ideal.add_mem _ (Ideal.mul_le_right hP) hs

end Taylor

section Main

variable {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {S κ : Type} [CommRing S] [CharP S p]

private def Slope (c : ℕ) (h : WittVector p (O S fun _ : κ => m + 1)) : Prop :=
  ∀ i, Above p m (c * p ^ i) (h.coeff i)

private theorem slope_iff (c : ℕ) (h : WittVector p (O S fun _ : κ => m + 1)) :
    Slope c h ↔ ∃ g, WittVector.map (scale p m).toRingHom h =
      WittVector.teichmuller p (Polynomial.X ^ c) * g := by
  constructor
  · intro hh
    choose g hg using fun i => (above_iff_dvd _ _).1 (hh i)
    refine ⟨WittVector.mk p g, ?_⟩
    ext n
    rw [WittVector.map_coeff, teichmuller_mul_coeff_charP, WittVector.coeff_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hg n, pow_mul]
  · rintro ⟨g, hg⟩ i
    rw [above_iff_dvd]
    have hc := congrArg (fun y => y.coeff i) hg
    simp only [WittVector.map_coeff, teichmuller_mul_coeff_charP, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hc
    rw [hc, ← pow_mul]
    exact dvd_mul_right _ _

private theorem Slope.add {c : ℕ} {a b : WittVector p (O S fun _ : κ => m + 1)} (ha : Slope c a)
    (hb : Slope c b) : Slope c (a + b) := by
  obtain ⟨g, hg⟩ := (slope_iff c a).1 ha
  obtain ⟨g', hg'⟩ := (slope_iff c b).1 hb
  exact (slope_iff c _).2 ⟨g + g', by rw [map_add, hg, hg', mul_add]⟩

private theorem Slope.mul_left {c : ℕ} {a : WittVector p (O S fun _ : κ => m + 1)} (ha : Slope c a)
    (y : WittVector p (O S fun _ : κ => m + 1)) : Slope c (y * a) := by
  obtain ⟨g, hg⟩ := (slope_iff c a).1 ha
  exact (slope_iff c _).2 ⟨WittVector.map (scale p m).toRingHom y * g, by rw [map_mul, hg]; ring⟩

private theorem Slope.mul {c d : ℕ} {a b : WittVector p (O S fun _ : κ => m + 1)} (ha : Slope c a)
    (hb : Slope d b) : Slope (c + d) (a * b) := by
  obtain ⟨g, hg⟩ := (slope_iff c a).1 ha
  obtain ⟨g', hg'⟩ := (slope_iff d b).1 hb
  refine (slope_iff _ _).2 ⟨g * g', ?_⟩
  rw [map_mul, hg, hg', pow_add, map_mul]
  ring

omit [CharP S p] hp in
private theorem slope_init {c n : ℕ} {x : WittVector p (O S fun _ : κ => m + 1)}
    (h : ∀ i < n, Above p m (c * p ^ i) (x.coeff i)) : Slope c (WittVector.init n x) := by
  intro i
  rw [coeff_init]
  split_ifs with hi
  · exact h i hi
  · exact above_zero _

omit [CharP S p] hp in
private theorem le_levelWeight {i n : ℕ} (h : i ≤ n) : (m + 1 - n) * p ^ i ≤ levelWeight p m i := by
  rw [levelWeight, mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

omit [CharP S p] hp in
private theorem levelWeight_eq (n : ℕ) : levelWeight p m n = (m + 1 - n) * p ^ n := by
  rw [levelWeight, mul_comm]

omit [CharP S p] hp in
private theorem le_below {i j : ℕ} (h : i < j) : (m + 2 - j) * p ^ i ≤ levelWeight p m i :=
  le_trans (Nat.mul_le_mul_right _ (by omega : m + 2 - j ≤ m + 1 - (j - 1)))
    (le_levelWeight (n := j - 1) (by omega))

omit [CharP S p] in
private theorem levelWeight_lt {j : ℕ} (hj : j ≤ m) :
    levelWeight p m j + 1 ≤ (m + 2 - j) * p ^ j := by
  have h1 : m + 2 - j = (m + 1 - j) + 1 := by omega
  have h2 := Nat.one_le_pow j p hp.out.pos
  rw [h1, add_mul, one_mul, levelWeight, mul_comm]
  omega

omit [CharP S p] in
private theorem levelWeight_lt_two {j : ℕ} (hj : j ≤ m) :
    levelWeight p m j + 1 ≤ ((m + 1 - j) + (m + 1 - j)) * p ^ j :=
  (levelWeight_lt hj).trans (Nat.mul_le_mul_right _ (by omega))

variable (p m S κ) in
private def firstOrder : Ideal (WittVector p (O S fun _ : κ => m + 1)) where
  carrier := {h | ∀ i, Above p m (levelWeight p m i) (h.coeff i)}
  add_mem' {a b} ha hb n := by
    rw [coeff_init_add_succ]
    have hs := (slope_init (c := m + 1 - n) (n := n + 1) (x := a)
      fun i hi => (ha i).mono (le_levelWeight (n := n) (by omega))).add
      (slope_init (c := m + 1 - n) (n := n + 1) (x := b)
        fun i hi => (hb i).mono (le_levelWeight (n := n) (by omega)))
    exact (hs n).mono (levelWeight_eq n).le
  zero_mem' n := by rw [WittVector.zero_coeff]; exact above_zero _
  smul_mem' y a ha n := by
    rw [smul_eq_mul, coeff_init_mul_succ]
    have hs := (slope_init (c := m + 1 - n) (n := n + 1) (x := a)
      fun i hi => (ha i).mono (le_levelWeight (n := n) (by omega))).mul_left
        (WittVector.init (n + 1) y)
    exact (hs n).mono (levelWeight_eq n).le

private theorem first_of_second {a : WittVector p (O S fun _ : κ => m + 1)}
    (ha : ∀ j ≤ m, Above p m (levelWeight p m j + 1) (a.coeff j)) : a ∈ firstOrder p m S κ := by
  intro i
  by_cases hi : i ≤ m
  · exact (ha i hi).mono (Nat.le_succ _)
  · rw [levelWeight_eq, show m + 1 - i = 0 by omega, zero_mul]; exact above_zero_left _

private theorem above_carry {a b : WittVector p (O S fun _ : κ => m + 1)}
    (ha : a ∈ firstOrder p m S κ) (hb : b ∈ firstOrder p m S κ) {j : ℕ} (hj : j ≤ m) :
    Above p m (levelWeight p m j + 1) ((WittVector.init j a + WittVector.init j b).coeff j) := by
  have hl := fun i (hi : i < j) => le_below (p := p) (m := m) hi
  have hs := (slope_init (c := m + 2 - j) (n := j) (x := a) fun i hi => (ha i).mono (hl i hi)).add
    (slope_init fun i hi => (hb i).mono (hl i hi))
  exact (hs j).mono (levelWeight_lt hj)

private theorem above_add_sub {a b : WittVector p (O S fun _ : κ => m + 1)}
    (ha : a ∈ firstOrder p m S κ) (hb : b ∈ firstOrder p m S κ) {j : ℕ} (hj : j ≤ m) :
    Above p m (levelWeight p m j + 1) ((a + b).coeff j - (a.coeff j + b.coeff j)) := by
  rw [coeff_add_carry, add_sub_cancel_left]
  exact above_carry ha hb hj

variable (p m S κ) in
private def secondOrder : Ideal (WittVector p (O S fun _ : κ => m + 1)) where
  carrier := {h | ∀ j ≤ m, Above p m (levelWeight p m j + 1) (h.coeff j)}
  add_mem' {a b} ha hb j hj := by
    rw [coeff_add_carry]
    exact ((ha j hj).add (hb j hj)).add (above_carry (first_of_second ha) (first_of_second hb) hj)
  zero_mem' j _ := by rw [WittVector.zero_coeff]; exact above_zero _
  smul_mem' y a ha j hj := by
    have ha' := first_of_second ha
    rw [smul_eq_mul, init_add_verschiebung a j, mul_add, mul_comm y (WittVector.verschiebung^[j] _),
      WittVector.iterate_verschiebung_mul_left, coeff_add_verschiebung, WittVector.mul_coeff_zero]
    have hl := fun i (hi : i < j) => le_below (p := p) (m := m) hi
    have hs := (slope_init (c := m + 2 - j) (n := j) (x := a)
      fun i hi => (ha' i).mono (hl i hi)).mul_left y
    refine ((hs j).mono (levelWeight_lt hj)).add (Above.mul_right ?_ _)
    simpa [lowShift] using ha j hj

private theorem above_mul_sub (A : WittVector p (O S fun _ : κ => m + 1))
    {δ : WittVector p (O S fun _ : κ => m + 1)} (hδ : δ ∈ firstOrder p m S κ) {j : ℕ} (hj : j ≤ m) :
    Above p m (levelWeight p m j + 1) ((A * δ).coeff j - A.coeff 0 ^ p ^ j * δ.coeff j) := by
  have hA : A * δ = WittVector.init 1 A * δ + WittVector.verschiebung^[1] (lowShift 1 A) * δ := by
    rw [← add_mul, ← init_add_verschiebung]
  have hT : WittVector.init 1 A = WittVector.teichmuller p (A.coeff 0) := by
    ext i
    rw [coeff_init]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [ite_eq_right_iff.2 (by omega), WittVector.teichmuller_coeff_pos _ _ _ hi]
  have h1 := above_add_sub ((firstOrder p m S κ).mul_mem_left (WittVector.init 1 A) hδ)
    ((firstOrder p m S κ).mul_mem_left (WittVector.verschiebung^[1] (lowShift 1 A)) hδ) hj
  rw [← hA, hT, teichmuller_mul_coeff_charP] at h1
  have h2 : Above p m (levelWeight p m j + 1)
      ((WittVector.verschiebung^[1] (lowShift 1 A) * δ).coeff j) := by
    rw [WittVector.iterate_verschiebung_mul_left]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ (by omega)]
      exact above_zero _
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, coeff_init_mul_succ]
      have hF : Slope (p * (m + 1 - j'))
          (WittVector.init (j' + 1) (WittVector.frobenius^[1] δ)) := by
        refine slope_init fun i hi => ?_
        rw [WittVector.iterate_frobenius_coeff]
        refine ((hδ i).pow (p ^ 1)).mono ?_
        simp only [levelWeight_eq, pow_one]
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      have hs := hF.mul_left (WittVector.init (j' + 1) (lowShift 1 A))
      refine (hs j').mono ?_
      have h2 := Nat.one_le_pow (j' + 1) p hp.out.pos
      have h3 : m + 1 - j' = (m + 1 - (j' + 1)) + 1 := by omega
      rw [levelWeight_eq, show p * (m + 1 - j') * p ^ j' = (m + 1 - j') * p ^ (j' + 1) by ring, h3,
        add_mul, one_mul]
      omega
  convert h1.add h2 using 1
  ring

private theorem mul_mem_second {a b : WittVector p (O S fun _ : κ => m + 1)}
    (ha : a ∈ firstOrder p m S κ) (hb : b ∈ firstOrder p m S κ) : a * b ∈ secondOrder p m S κ := by
  intro j hj
  rw [coeff_init_mul_succ]
  have hs := (slope_init (c := m + 1 - j) (n := j + 1) (x := a)
      fun i hi => (ha i).mono (le_levelWeight (n := j) (by omega))).mul
    (slope_init (c := m + 1 - j) (n := j + 1) (x := b)
      fun i hi => (hb i).mono (le_levelWeight (n := j) (by omega)))
  exact (hs j).mono (levelWeight_lt_two hj)

private theorem above_sum_sub {α : Type} (s : Finset α)
    (u : α → WittVector p (O S fun _ : κ => m + 1))
    (hu : ∀ a, u a ∈ firstOrder p m S κ) {j : ℕ} (hj : j ≤ m) :
    Above p m (levelWeight p m j + 1) ((∑ a ∈ s, u a).coeff j - ∑ a ∈ s, (u a).coeff j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using above_zero (p := p) (m := m) (S := S) (ι := κ) _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h := above_add_sub (b := ∑ b ∈ s, u b) (hu a) (Ideal.sum_mem _ fun b _ => hu b) hj
    convert h.add ih using 1
    ring

end Main

theorem linearLaws_holds : LinearLaws := by
  intro p _ m S ι κ _ _ _ _ x J
  have hlinX : ∀ {ι' : Type} (J' : ι' → κ → S) (l : ι') (j : ℕ) (hj : j < m + 1),
      lin p m J' (X ⟨(l, j), hj⟩) = ∑ k, C (J' l k ^ p ^ j) * X ⟨(k, j), hj⟩ :=
    fun _ _ _ _ => aeval_X _ _
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨l, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    rw [add_sub_cancel_left]
    have hu : ∀ k, WittVector.teichmuller p (C (J l k)) * uni p (fun _ : κ => m + 1) S k ∈
        firstOrder p m S κ := by
      intro k i
      rw [teichmuller_mul_coeff_charP]
      simp only [uni, WittVector.coeff_mk]
      split_ifs with hi
      · exact Above.mul_left _ (above_X (p := p) ⟨(k, i), hi⟩)
      · rw [mul_zero]; exact above_zero _
    have hc : ∀ k, (WittVector.teichmuller p (C (J l k)) * uni p (fun _ : κ => m + 1) S k).coeff j =
        C (J l k ^ p ^ j) * X ⟨(k, j), hj⟩ := fun k => by
      rw [teichmuller_mul_coeff_charP]; simp [uni, WittVector.coeff_mk, hjm, map_pow]
    rw [hlinX, ← Finset.sum_congr rfl fun k _ => hc k]
    exact above_sum_sub _ _ hu hjm
  · intro x' hx' μ f
    rintro ⟨⟨i, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    set δ : ι → WittVector p (O S fun _ : κ => m + 1) := fun l => x' l - WittVector.map C (x l)
    have hδ : ∀ l, δ l ∈ firstOrder p m S κ := by
      intro l i'
      by_cases hi : i' < m + 1
      · have h := hx' ⟨(l, i'), hi⟩
        have hL : Above p m (levelWeight p m i') (lin p m J (X ⟨(l, i'), hi⟩)) := by
          rw [hlinX]
          exact above_sum _ _ fun k _ => Above.mul_left _ (above_X (p := p) ⟨(k, i'), hi⟩)
        have h2 := (h.mono (Nat.le_succ _)).add hL
        simpa [δ] using h2
      · rw [levelWeight_eq, show m + 1 - i' = 0 by omega, zero_mul]; exact above_zero_left _
    have hx'eq : x' = (fun l => WittVector.map C (x l)) + δ := funext fun l => by simp [δ]
    have hev : ∀ G : MvPolynomial ι (WittVector p S),
        eval₂ (WittVector.map (C : S →+* O S fun _ : κ => m + 1))
          (fun l => WittVector.map C (x l)) G =
          WittVector.map C (eval x G) := fun G => by
      rw [show eval x G = eval₂ (RingHom.id _) x G from rfl, eval₂_comp_left]
      simp [Function.comp_def]
    have hT := taylor_sub_mem (WittVector.map C) (fun l => WittVector.map C (x l)) δ
      (firstOrder p m S κ) hδ (f i)
    rw [← hx'eq] at hT
    simp only [hev] at hT
    have hT2 := Ideal.mul_le.2 (fun a ha b hb => mul_mem_second ha hb) hT
    set A : ι → WittVector p (O S fun _ : κ => m + 1) :=
      fun l => WittVector.map C (eval x (pderiv l (f i))) with hAdef
    set E := eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) - ∑ l, A l * δ l
      with hEdef
    have hSum : ∑ l, A l * δ l ∈ firstOrder p m S κ :=
      Ideal.sum_mem _ fun l _ => (firstOrder p m S κ).mul_mem_left _ (hδ l)
    have n1 := above_add_sub hSum (first_of_second hT2) hjm
    have n2 := hT2 j hjm
    have n3 := above_sum_sub Finset.univ (fun l => A l * δ l)
      (fun l => (firstOrder p m S κ).mul_mem_left _ (hδ l)) hjm
    have n4 := fun l => above_mul_sub (A l) (hδ l) hjm
    have n5 := fun l => Above.mul_left ((A l).coeff 0 ^ p ^ j) (hx' ⟨(l, j), hj⟩)
    have hfin :
        lin p m (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k) (X ⟨(i, j), hj⟩) =
        ∑ l, (A l).coeff 0 ^ p ^ j * lin p m J (X ⟨(l, j), hj⟩) := by
      rw [hlinX]
      simp only [hlinX, hAdef, WittVector.map_coeff]
      simp_rw [sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, map_pow]; ring
    have hD : eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) =
        ∑ l, A l * δ l + E := by rw [hEdef]; ring
    rw [hD, hfin]
    convert (((n1.add n2).add n3).add (above_sum Finset.univ _ fun l _ => n4 l)).add
      (above_sum Finset.univ _ fun l _ => n5 l) using 1
    simp only [mul_sub, Finset.sum_sub_distrib, δ]; ring

end AbcNumberFields.V.Four
