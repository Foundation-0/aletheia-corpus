module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four.NormalOrderAux
open MvPolynomial WittJetsTheory AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Aux AbcNumberFields.SharpDiscriminant.Forms AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.SharpDiscriminant.Rat (Jet wittEval)
open AbcNumberFields.SharpDiscriminant.Core (Eqn)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def levelDeg (p m : ℕ) {κ : Type} (a : Mon fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : Var fun _ : κ => m + 1 => levelWeight p m v.1.2) a

def rightDeg (p m : ℕ) {μ ν : Type} (a : Mon fun _ : μ ⊕ ν => m + 1) : ℕ :=
  Finsupp.weight
    (fun v : Var fun _ : μ ⊕ ν => m + 1 => Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1) a

def highIdeal (p m : ℕ) (μ ν Ω : Type) [Field Ω] (t d : ℕ) :
    Ideal (O Ω fun _ : μ ⊕ ν => m + 1) where
  carrier := {P | ∀ a ∈ P.support, d ≤ rightDeg p m a ∨ t ≤ levelDeg p m a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    rcases hP a' ha' with h | h
    · left
      exact h.trans (by unfold rightDeg; rw [map_add]; exact Nat.le_add_left _ _)
    · right
      exact h.trans (by unfold levelDeg; rw [map_add]; exact Nat.le_add_left _ _)

def aboveIdeal (p m : ℕ) (κ S : Type) [CommRing S] (t : ℕ) : Ideal (O S fun _ : κ => m + 1) where
  carrier := {P | Above p m t P}
  zero_mem' := by simp [Above]
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans (by rw [map_add]; exact Nat.le_add_left _ _)

def varInl {μ ν : Type} (v : Var fun _ : μ => m + 1) : Var fun _ : μ ⊕ ν => m + 1 :=
  ⟨(.inl v.1.1, v.1.2), v.2⟩

def scaleRight (p m : ℕ) (μ ν Ω : Type) [Field Ω] :
    (O Ω fun _ : μ ⊕ ν => m + 1) →ₐ[Ω] Polynomial (O Ω fun _ : μ ⊕ ν => m + 1) :=
  aeval fun v =>
    Polynomial.X ^ Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1 * Polynomial.C (X v)

def squareUp {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p Ω) :=
  Sum.elim 0 fun i => (ρ i).map (WittVector.map (algebraMap K Ω))


omit [Fact p.Prime] in
theorem mem_highIdeal_iff {μ ν Ω : Type} [Field Ω] {t d : ℕ}
    {P : O Ω fun _ : μ ⊕ ν => m + 1} :
    P ∈ highIdeal p m μ ν Ω t d ↔ ∀ a ∈ P.support, d ≤ rightDeg p m a ∨ t ≤ levelDeg p m a :=
  Iff.rfl

omit [Fact p.Prime] in
theorem highIdeal_mul {μ ν Ω : Type} [Field Ω] {t d e : ℕ} {P P' : O Ω fun _ : μ ⊕ ν => m + 1}
    (hP : P ∈ highIdeal p m μ ν Ω t d) (hP' : P' ∈ highIdeal p m μ ν Ω t e) :
    P * P' ∈ highIdeal p m μ ν Ω t (d + e) := by
  classical
  rw [mem_highIdeal_iff] at hP hP' ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P P' ha)
  have hr : rightDeg p m (b + c) = rightDeg p m b + rightDeg p m c := by
    simp only [rightDeg, map_add]
  have hl : levelDeg p m (b + c) = levelDeg p m b + levelDeg p m c := by
    simp only [levelDeg, map_add]
  rcases hP b hb with h1 | h1 <;> rcases hP' c hc with h2 | h2 <;>
    first | (left; omega) | (right; omega)

omit [Fact p.Prime] in
theorem mem_highIdeal_zero {μ ν Ω : Type} [Field Ω] {t : ℕ} (P : O Ω fun _ : μ ⊕ ν => m + 1) :
    P ∈ highIdeal p m μ ν Ω t 0 :=
  mem_highIdeal_iff.mpr fun _ _ => Or.inl (Nat.zero_le _)

omit [Fact p.Prime] in
theorem highIdeal_anti {μ ν Ω : Type} [Field Ω] {t d d' : ℕ} (h : d' ≤ d) :
    highIdeal p m μ ν Ω t d ≤ highIdeal p m μ ν Ω t d' := by
  intro P hP
  rw [mem_highIdeal_iff] at hP ⊢
  intro a ha
  rcases hP a ha with h1 | h1
  · exact Or.inl (h.trans h1)
  · exact Or.inr h1

omit [Fact p.Prime] in
theorem rightDeg_eq {μ ν : Type} [Fintype ν] [DecidableEq μ] [DecidableEq ν]
    (a : Mon fun _ : μ ⊕ ν => m + 1) : rightDeg p m a = ∑ k, tw p a (.inr k) := by
  simp only [rightDeg, tw, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rcases v with ⟨⟨l | k, j⟩, hj⟩
  · simp
  · simp

omit [Fact p.Prime] in
theorem pow_mem_highIdeal {μ ν Ω : Type} [Field Ω] {t d : ℕ} {P : O Ω fun _ : μ ⊕ ν => m + 1}
    (h : P ∈ highIdeal p m μ ν Ω t d) (e : ℕ) : P ^ e ∈ highIdeal p m μ ν Ω t (e * d) := by
  induction e with
  | zero => simpa using mem_highIdeal_zero (p := p) (t := t) (1 : O Ω fun _ : μ ⊕ ν => m + 1)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact highIdeal_mul ih h

omit [Fact p.Prime] in
theorem prod_pow_mem_highIdeal {μ ν ν' Ω : Type} [Field Ω] {t : ℕ}
    (g : (Var fun _ : ν' => m + 1) → O Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ highIdeal p m μ ν Ω t (p ^ u.1.2)) (a : Mon fun _ : ν' => m + 1) :
    a.prod (fun u e => g u ^ e) ∈ highIdeal p m μ ν Ω t (a.sum fun u e => e * p ^ u.1.2) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction a.support using Finset.induction_on with
  | empty => simpa using mem_highIdeal_zero (p := p) (t := t) (1 : O Ω fun _ : μ ⊕ ν => m + 1)
  | insert u s hu ih =>
    rw [Finset.prod_insert hu, Finset.sum_insert hu]
    exact highIdeal_mul (pow_mem_highIdeal (hg u) _) ih

theorem aeval_mem_highIdeal {K μ ν ν' Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {t θ : ℕ}
    (g : (Var fun _ : ν' => m + 1) → O Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ highIdeal p m μ ν Ω t (p ^ u.1.2))
    {P : O K fun _ : ν' => m + 1} (hP : P ∈ weightedDegreeGE p (fun _ : ν' => m + 1) K 1 θ) :
    aeval g P ∈ highIdeal p m μ ν Ω t (θ * p ^ m) := by
  classical
  unfold weightedDegreeGE at hP
  rw [mem_restrictSupport_iff] at hP
  rw [P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [aeval_monomial]
  refine Ideal.mul_mem_left _ _ (highIdeal_anti ?_ (prod_pow_mem_highIdeal g hg a))
  have hdeg : (θ : ℝ) ≤ deg p (1 : ν' → ℝ) a := hP (Finset.mem_coe.2 ha)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : deg p (1 : ν' → ℝ) a * (p : ℝ) ^ m = ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    simp only [deg, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_pow, dv, Pi.one_apply, one_mul, nsmul_eq_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp
    ring
  have h2 : (θ : ℝ) * (p : ℝ) ^ m ≤ ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    rw [← key]; exact mul_le_mul_of_nonneg_right hdeg (by positivity)
  exact_mod_cast h2


theorem eval₂_add_sub_mem {A B ι : Type} [CommRing A] [CommRing B] (c : A →+* B) (a h : ι → B)
    (I : Ideal B) (hh : ∀ l, h l ∈ I) (f : MvPolynomial ι A) :
    eval₂ c (a + h) f - eval₂ c a f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    have : eval₂ c (a + h) (f + g) - eval₂ c a (f + g) =
        (eval₂ c (a + h) f - eval₂ c a f) + (eval₂ c (a + h) g - eval₂ c a g) := by
      simp only [eval₂_add]; ring
    rw [this]
    exact I.add_mem hf hg
  | mul_X f n hf =>
    have : eval₂ c (a + h) (f * X n) - eval₂ c a (f * X n) =
        (eval₂ c (a + h) f - eval₂ c a f) * a n + eval₂ c (a + h) f * h n := by
      simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_left _ (hh n))

theorem coeff_add_of_coeff_eq_zero {S : Type} [CommRing S] (a b : WittVector p S) (j : ℕ)
    (h : ∀ r ≤ j, a.coeff r = 0) : (a + b).coeff j = b.coeff j := by
  have ha : WittVector.truncate (j + 1) a = 0 := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
    exact h i (Nat.lt_succ_iff.mp i.2)
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (map_add (WittVector.truncate (p := p) (R := S) (j + 1)) a b)
  rw [ha, zero_add, WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  exact this

theorem coeff_eval₂_congr {A S ι : Type} [CommRing A] [CommRing S] (c : A →+* WittVector p S)
    (x y : Pt p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

theorem ev_coeff_wittEval_uni {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : Pt p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((wittEval p K (uni p (fun _ : ι => m + 1) K) f).coeff j) =
      (wittEval p K x f).coeff j := by
  set φ := AbcFoundations.WittJets.WittPolynomials.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have hmap : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (O K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((wittEval p K (AbcFoundations.WittJets.WittPolynomials.uni p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (wittEval p K (AbcFoundations.WittJets.WittPolynomials.uni p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [AbcNumberFields.SharpDiscriminant.Rat.wittEval, coe_eval₂Hom]
  rw [eval₂_comp_left, hmap]
  refine coeff_eval₂_congr _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, AbcFoundations.WittJets.WittPolynomials.uni,
    WittVector.coeff_mk]
  split
  · rw [hφ, AbcFoundations.WittJets.WittPolynomials.ev]
    exact MvPolynomial.aeval_X _ _
  · omega


omit [Fact p.Prime] in
theorem varInl_injective {μ ν : Type} : Function.Injective (varInl (m := m) (μ := μ) (ν := ν)) := by
  intro a b h
  have h' := congrArg Subtype.val h
  simp only [varInl, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

omit [Fact p.Prime] in
theorem above_rename {μ ν S : Type} [CommRing S] {t : ℕ} {P : O S fun _ : μ => m + 1}
    (h : Above p m t P) : Above p m t (rename (varInl (m := m) (ν := ν)) P) := by
  classical
  intro a ha
  rw [support_rename_of_injective varInl_injective, Finset.mem_image] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have := h b hb
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simpa [Finsupp.weight_apply, varInl] using this

theorem linear_rename {ι μ ν S : Type} [CommRing S] [Fintype μ] [Fintype ν] (x : Pt p ι S)
    (J : ι → μ → S) (x₀ : Pt p ι (O S fun _ : μ => m + 1)) (h : Linear p m x J x₀) :
    Linear p m x (fun l => Sum.elim (J l) (0 : ν → S))
      fun l => WittVector.map (rename (varInl (m := m) (ν := ν))).toRingHom (x₀ l) := by
  intro v
  have hv := above_rename (ν := ν) (h v)
  have hC : WittVector.map (C : S →+* O S fun _ : μ ⊕ ν => m + 1) (x v.1.1) =
      WittVector.map (rename (varInl (m := m) (ν := ν))).toRingHom
        (WittVector.map C (x v.1.1)) := by
    ext n; simp [WittVector.map_coeff]
  rw [hC, ← map_sub, WittVector.map_coeff]
  convert hv using 1
  rw [map_sub]
  congr 1
  simp only [lin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, C_0,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_mul, Finset.sum_const_zero,
    add_zero, aeval_eq_bind₁, bind₁_X_right, map_sum, map_mul, map_pow, algHom_C, algebraMap_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact (rename_X (R := S) (varInl (m := m) (ν := ν))
    (⟨(k, v.1.2), v.2⟩ : Var fun _ : μ => m + 1)).symm

omit [Fact p.Prime] in
theorem lin_X {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (v : Var fun _ : ι => m + 1) :
    lin p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
  unfold lin
  exact aeval_X _ _

theorem linear_add (hLL : LinearLaws) {ι κ S : Type} [CommRing S] [CharP S p] [Finite ι]
    [Fintype κ] (x : Pt p ι S) (J₀ J₁ : ι → κ → S) (x₁ y : Pt p ι (O S fun _ : κ => m + 1))
    (h₁ : Linear p m x J₀ x₁) (h₂ : Linear p m 0 J₁ y) : Linear p m x (J₀ + J₁) (x₁ + y) := by
  classical
  have := Fintype.ofFinite ι
  have hz : Linear p m (Sum.elim x 0) (Sum.elim J₀ J₁) (Sum.elim x₁ y) := by
    rintro ⟨⟨l | l, j⟩, hj⟩
    · have := h₁ ⟨(l, j), hj⟩
      erw [lin_X] at this ⊢
      simpa using this
    · have := h₂ ⟨(l, j), hj⟩
      erw [lin_X] at this ⊢
      simpa using this
  have h := (hLL p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim J₀ J₁)).2 _ hz ι
    (fun l => X (.inl l) + X (.inr l))
  have e1 : (fun i => eval (Sum.elim x 0)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x := by
    funext i; simp
  have e2 : (fun i k => ∑ l, (eval (Sum.elim x 0) (pderiv l
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S)))).coeff 0 *
        Sum.elim J₀ J₁ l k) = J₀ + J₁ := by
    funext i k
    have hc : ∀ a : ι,
        (if i = a then (1 : WittVector p S) else 0).coeff 0 = if i = a then 1 else 0 :=
      fun a => by split_ifs <;> simp
    simp [pderiv_X, Pi.single_apply, Fintype.sum_sum_type, hc]
  have e3 : (fun i => eval₂ (WittVector.map C) (Sum.elim x₁ y)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x₁ + y := by
    funext i; simp
  rw [e1, e2, e3] at h
  exact h

theorem constantCoeff_coeff_zero {K ι κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype κ]
    (x : Pt p ι Ω) (J : ι → κ → Ω) (x' : Pt p ι (O Ω fun _ : κ => m + 1)) (h : Linear p m x J x')
    (f : MvPolynomial ι (WittVector p K)) :
    constantCoeff ((wittEval p K x' f).coeff 0) = (wittEval p K x f).coeff 0 := by
  have h0 : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
    intro l
    have hA := h ⟨(l, 0), Nat.succ_pos m⟩
    have hc : constantCoeff ((x' l - WittVector.map C (x l)).coeff 0 -
        lin p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) = 0 := by
      by_contra hne
      have := hA 0 (by rw [mem_support_iff, ← constantCoeff_eq]; exact hne)
      simp at this
    have hs : ∀ a b : WittVector p (O Ω fun _ : κ => m + 1),
        (a - b).coeff 0 = a.coeff 0 - b.coeff 0 := fun a b => by
      simpa [WittVector.constantCoeff_apply] using map_sub WittVector.constantCoeff a b
    erw [lin_X] at hc
    rw [hs] at hc
    simp only [WittVector.map_coeff, pow_zero, pow_one, map_sub, constantCoeff_C, map_sum,
      map_mul] at hc
    rw [Finset.sum_eq_zero (fun k _ => by erw [constantCoeff_X]; exact mul_zero _)] at hc
    rw [sub_zero] at hc
    exact sub_eq_zero.mp hc
  have hmap : (WittVector.map (p := p) (constantCoeff : (O Ω fun _ : κ => m + 1) →+* Ω)).comp
      (WittVector.map (algebraMap K (O Ω fun _ : κ => m + 1))) =
        WittVector.map (p := p) (algebraMap K Ω) := by
    ext a n
    simp [WittVector.map_coeff]
  calc constantCoeff ((wittEval p K x' f).coeff 0)
      = (WittVector.map (p := p) (constantCoeff : (O Ω fun _ : κ => m + 1) →+* Ω)
          (wittEval p K x' f)).coeff 0 := by
        rw [WittVector.map_coeff]
    _ = (eval₂ (WittVector.map (algebraMap K Ω))
          (fun l => WittVector.map constantCoeff (x' l)) f).coeff 0 := by
        simp only [wittEval, coe_eval₂Hom]
        rw [eval₂_comp_left, hmap]
        rfl
    _ = (wittEval p K x f).coeff 0 := by
        simp only [wittEval, coe_eval₂Hom]
        refine coeff_eval₂_congr _ _ _ _ 0 fun l r hr => ?_
        obtain rfl := Nat.le_zero.mp hr
        rw [WittVector.map_coeff, h0]

end AbcNumberFields.V.Four.NormalOrderAux
