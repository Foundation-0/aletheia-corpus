module
public import AbcConjecture.NumberFields.SharpDiscriminant.LocalForms.Statements
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.JetCharts

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Forms.NormalizedJetChart
open MvPolynomial WittJetsTheory AbcNumberFields.SharpDiscriminant.Aux AbcNumberFields.SharpDiscriminant.Aux.JetChart

variable (p : ℕ) [Fact p.Prime]

abbrev NormalizedJetVar (s m : ℕ) := Option (Fin s) × Fin m

def normalizedJetWeight {s m : ℕ} (v : NormalizedJetVar s m) : ℕ := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)

def normalizedJetDegree {s m : ℕ} (v : NormalizedJetVar s m) : ℕ := p ^ ((v.2 : ℕ) + 1)

def normalizedJetWittVector {A : Type} [CommRing A] {s m : ℕ} (y : NormalizedJetVar s m → A) (n : ℕ) (i : Fin s) :
    WittVector p A :=
  vec p 1 (fun j => y (none, j)) ^ n * vec p 1 (fun j => y (some i, j))

def normalizedJetSubst (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (NormalizedJetVar s m) R :=
  (normalizedJetWittVector p (X : NormalizedJetVar s m → MvPolynomial (NormalizedJetVar s m) R) (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
    ((v.2 : ℕ) + 1)

def normalizedJetNumerator (R : Type) [CommRing R] {s m : ℕ} : NormalizedJetVar s m → MvPolynomial (LogVar s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def normalizedJetPoint {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A) (u' : Fin s → WittVector p A) (a : A)
    (c : Fin s → A) : NormalizedJetVar s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)

def normalizedJetForm (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ) (q : JetPolynomial₂ R s m) :
    MvPolynomial (LogVar s m) R :=
  ∑ b ∈ (aeval (normalizedJetSubst p R e) q).support, C ((aeval (normalizedJetSubst p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (normalizedJetDegree p) b) * ∏ v ∈ b.support, normalizedJetNumerator p R v ^ b v

theorem vec_coeff_zero {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : (vec p x₀ y).coeff 0 = x₀ := by
  simp [vec]

theorem vec_coeff_succ {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ} (h : j < m) :
    (vec p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [vec, h]

theorem coeff_zero_pow {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) : (x ^ n).coeff 0 = x.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem map_normalizedJetWittVector {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ} (y : NormalizedJetVar s m → A)
    (n : ℕ) (i : Fin s) : WittVector.map g (normalizedJetWittVector p y n i) = normalizedJetWittVector p (fun v => g (y v)) n i := by
  simp [normalizedJetWittVector, map_vec]

theorem inR_weightFil_jetVector {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    InR (weightFil (R := R) (normalizedJetWeight p (s := s) (m := m))) 0 m
      (vec p (A := MvPolynomial (NormalizedJetVar s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [vec] using (weightFil (R := R) (normalizedJetWeight p (s := s) (m := m))).one
  · simp only [vec, WittVector.coeff_mk]
    split_ifs with h
    · refine weightFil_mono _ (le_of_eq ?_) (X_mem_weightLe (R := R) (normalizedJetWeight p (s := s) (m := m)) (c, ⟨j, h⟩))
      simp only [normalizedJetWeight]
      push_cast
      ring
    · exact zero_mem _

theorem normalizedJetSubst_mem {R : Type} [CommRing R] {s m : ℕ} [CharP (MvPolynomial (NormalizedJetVar s m) R) p]
    (e : Fin s → ℤ) (v : Fin s × Fin m) : normalizedJetSubst p R e v ∈ weightLe (normalizedJetWeight p) (wW p v : ℤ) := by
  have hm := weightFil_mono (R := R) (normalizedJetWeight p (s := s) (m := m))
  have h : InR (weightFil (R := R) (normalizedJetWeight p (s := s) (m := m))) 0 m
      (normalizedJetWittVector p (X : NormalizedJetVar s m → MvPolynomial (NormalizedJetVar s m) R) (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    unfold normalizedJetWittVector
    simpa only [add_zero] using
      InR.mul hm (InR.pow hm (inR_weightFil_jetVector p none) _) (inR_weightFil_jetVector p (some v.1))
  have hv := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [wW]
  push_cast
  ring

theorem wLe_normalizedJetSubst (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : JetPolynomial₂ R s m) (hq : WeightedDegreeLe (wW p) W q) : WeightedDegreeLe (normalizedJetWeight p) W (aeval (normalizedJetSubst p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (MvPolynomial (NormalizedJetVar s m) R) p :=
      charP_of_injective_algebraMap (algebraMap K (MvPolynomial (NormalizedJetVar s m) R)).injective p
    rw [← mem_weightLe_iff_wLe] at hq ⊢
    exact aeval_mem_weightLe _ _ _ (fun v => normalizedJetSubst_mem p e v) hq

theorem weight_normalizedJetDegree_le {s m : ℕ} (b : NormalizedJetVar s m →₀ ℕ) :
    Finsupp.weight (normalizedJetDegree p) b ≤ Finsupp.weight (normalizedJetWeight p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, normalizedJetDegree, normalizedJetWeight]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem coeff_C_mul_mem {K R σ : Type} [Field K] [CommRing R] [Algebra K R] (V : Submodule K R) {r : R}
    (hr : r ∈ V) {P : MvPolynomial σ R} (hP : P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr

theorem coeff_normalizedJetSubst_mem {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ} (e : Fin s → ℤ)
    (q : JetPolynomial₂ R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (b : NormalizedJetVar s m →₀ ℕ) :
    (aeval (normalizedJetSubst p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      normalizedJetSubst p R e v ∈ (MvPolynomial.map (σ := NormalizedJetVar s m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨normalizedJetSubst p K e v, by
      unfold normalizedJetSubst
      rw [← WittVector.map_coeff, map_normalizedJetWittVector]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  have hprod : (c.prod fun v k => normalizedJetSubst p R e v ^ k) ∈
      (MvPolynomial.map (σ := NormalizedJetVar s m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, normalizedJetSubst p R e v ^ c v) ∈ _)
  exact coeff_C_mul_mem V (hq c) hprod b

theorem normalizedJetNumerator_mem {R : Type} [CommRing R] {s m : ℕ} (v : NormalizedJetVar s m) :
    normalizedJetNumerator p R v ∈ weightLe (logWeight p) ((2 * normalizedJetDegree p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine weightFil_mono _ (Nat.cast_le.2 ?_) (X_mem_weightLe (R := R) (logWeight p) (Sum.inl (none, j.succ)))
    simp only [logWeight, normalizedJetDegree, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (weightFil (R := R) (logWeight p (s := s) (m := m))).mul
      (fil_pow_mem (weightFil (R := R) (logWeight p (s := s) (m := m)))
        (X_mem_weightLe (R := R) (logWeight p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (X_mem_weightLe (R := R) (logWeight p) (Sum.inl (some i, j.succ)))
    refine weightFil_mono _ (le_of_eq ?_) h
    simp only [logWeight, normalizedJetDegree, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring

theorem weightLe_normalizedJetForm (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : JetPolynomial₂ R s m) (hq : WeightedDegreeLe (wW p) W q) : WeightedDegreeLe (logWeight p) (2 * W) (normalizedJetForm p R W e q) := by
  classical
  have hq'' := wLe_normalizedJetSubst p K e q hq
  rw [← mem_weightLe_iff_wLe]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (normalizedJetDegree p) b ≤ W := (weight_normalizedJetDegree_le p b).trans (hq'' b hb)
  have hG := prod_mem_weightLe (fun v => 2 * normalizedJetDegree p v) (logWeight p) (normalizedJetNumerator p R) (normalizedJetNumerator_mem p) b
  rw [Finsupp.prod] at hG
  have h := (weightFil (logWeight p)).mul ((weightFil (logWeight p)).mul
    (C_mem_weightLe (logWeight p) ((aeval (normalizedJetSubst p R e) q).coeff b))
    (fil_pow_mem (weightFil (logWeight p)) (X_mem_weightLe (R := R) (logWeight p) (Sum.inl (none, 0) : LogVar s m))
      (W - Finsupp.weight (normalizedJetDegree p) b))) hG
  refine weightFil_mono (logWeight p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * normalizedJetDegree p v) b = 2 * Finsupp.weight (normalizedJetDegree p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : logWeight p (Sum.inl (none, 0) : LogVar s m) = 1 := by simp [logWeight]
  have hdb' : (Finsupp.weight (normalizedJetDegree p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  linarith

theorem coeff_normalizedJetForm_mem {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ)
    (q : JetPolynomial₂ R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (a : LogVar s m →₀ ℕ) :
    (normalizedJetForm p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : LogVar s m,
      (X v : MvPolynomial (LogVar s m) R) ∈ (MvPolynomial.map (σ := LogVar s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : NormalizedJetVar s m,
      normalizedJetNumerator p R v ∈ (MvPolynomial.map (σ := LogVar s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · simp only [normalizedJetNumerator]
      exact hX _
    · simp only [normalizedJetNumerator]
      exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [normalizedJetForm, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact coeff_C_mul_mem V (coeff_normalizedJetSubst_mem p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a

theorem eval2_normalizedJetSubst {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (e : Fin s → ℤ) (q : JetPolynomial₂ R s m)
    (f : R →+* A) (y : NormalizedJetVar s m → A) :
    eval₂ f y (aeval (normalizedJetSubst p R e) q) =
      eval₂ f (fun v => (normalizedJetWittVector p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (NormalizedJetVar s m) R)) = f :=
    RingHom.ext fun r => by simp
  show eval₂Hom f y (aeval (normalizedJetSubst p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, normalizedJetSubst]
  rw [← WittVector.map_coeff, map_normalizedJetWittVector]
  simp

theorem inv_mul_pow_mul_pow_eq_mul {A : Type} [CommRing A] {x₀ x' u₀ u'₀ a t : A} {k₁ k₂ : ℕ} (hx : x₀ * x' = 1)
    (ha : u₀ * a = 1) (ht : t * u'₀ = u₀ ^ 1) (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * u'₀) :
    x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux

theorem coeff_normalizedJetWittVector_pt {A : Type} [CommRing A] [CharP A p] (hNP : NormPow p) {s m : ℕ} (e : Fin s → ℤ)
    (x u' : Fin s → WittVector p A) (u : WittVector p A) (x' t : Fin s → A) (a : A)
    (hx : ∀ i, (x i).coeff 0 * x' i = 1) (ha : u.coeff 0 * a = 1)
    (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (normalizedJetWittVector p (normalizedJetPoint p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i).coeff n =
      x' i ^ p ^ n * (x i).coeff n := by
  have hα : WittVector.truncate (m + 1) (vec p 1 fun j => normalizedJetPoint p (m := m) u u' a (fun i => t i * a) (none, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p a * u) := by
    rw [WittJetsTheory.truncate_eq_iff]
    intro j hj
    rw [WittJetsTheory.teich_mul_coeff]
    rcases j with _ | j
    · rw [vec_coeff_zero, pow_zero, pow_one]
      linear_combination -ha
    · rw [vec_coeff_succ p _ _ (by omega : j < m)]
      rfl
  have hβ : WittVector.truncate (m + 1)
      (vec p 1 fun j => normalizedJetPoint p (m := m) u u' a (fun i => t i * a) (some i, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (t i * a) * u' i) := by
    rw [WittJetsTheory.truncate_eq_iff]
    intro j hj
    rw [WittJetsTheory.teich_mul_coeff]
    rcases j with _ | j
    · rw [vec_coeff_zero, pow_zero, pow_one]
      linear_combination -ha - a * ht i
    · rw [vec_coeff_succ p _ _ (by omega : j < m)]
      rfl
  have htr : WittVector.truncate (m + 1)
      (normalizedJetWittVector p (normalizedJetPoint p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [normalizedJetWittVector, map_mul, map_pow, hα, hβ, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat = u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_zero_pow, coeff_zero_pow] at h
  have hc : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i * a := inv_mul_pow_mul_pow_eq_mul (hx i) ha (ht i) h0
  rw [WittJetsTheory.truncate_eq_iff.1 htr n hn, ← hc, ← hNP A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn,
    WittJetsTheory.teich_mul_coeff]

theorem normalizedJetNumerator_eval {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A) (ha : u.coeff 0 * a = 1) (v : NormalizedJetVar s m) :
    logVal p (m := m) u u' t (Sum.inl (none, 0)) ^ normalizedJetDegree p v * normalizedJetPoint p u u' a (fun i => t i * a) v =
      eval₂ f (logVal p u u' t) (normalizedJetNumerator p R v) := by
  obtain ⟨_ | i, j⟩ := v
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [normalizedJetNumerator, normalizedJetPoint, normalizedJetDegree, eval₂_X, logVal, Sum.elim_inl, Option.elim_none, Fin.val_zero,
      Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [normalizedJetNumerator, normalizedJetPoint, normalizedJetDegree, eval₂_mul, eval₂_pow, eval₂_X, logVal, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h

end AbcNumberFields.SharpDiscriminant.Forms.NormalizedJetChart

open MvPolynomial AbcNumberFields.SharpDiscriminant.Forms.NormalizedJetChart in
theorem AbcNumberFields.SharpDiscriminant.Forms.chartFormDoubleWeightOf_holds : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    AbcNumberFields.SharpDiscriminant.Forms.ChartFormDoubleWeightOf p K := by
  intro p _ K _ _ hNP hHE R _ _ s m W V q hV hW e
  unfold AbcNumberFields.SharpDiscriminant.Forms.ChartForm
  refine ⟨normalizedJetForm p R W e q, coeff_normalizedJetForm_mem p e q V hV, weightLe_normalizedJetForm p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have hz : AbcNumberFields.SharpDiscriminant.Forms.logVal p u u' t (Sum.inl (none, 0) : AbcNumberFields.SharpDiscriminant.Forms.LogVar s m) = u.coeff 0 := by
    simp [AbcNumberFields.SharpDiscriminant.Forms.logVal]
  have key := hHE R A (NormalizedJetVar s m) (AbcNumberFields.SharpDiscriminant.Forms.LogVar s m) f.toRingHom (normalizedJetDegree p) W
    (aeval (normalizedJetSubst p R e) q) (normalizedJetPoint p u u' a fun i => t i * a) (normalizedJetNumerator p R) (AbcNumberFields.SharpDiscriminant.Forms.logVal p u u' t)
    (Sum.inl (none, 0)) (fun b hb => (weight_normalizedJetDegree_le p b).trans (wLe_normalizedJetSubst p K e q hW b hb))
    (normalizedJetNumerator_eval p f.toRingHom u u' t a ha)
  rw [hz] at key
  rw [normalizedJetForm]
  refine Eq.trans ?_ key
  rw [eval2_normalizedJetSubst]
  congr 2
  funext v
  rw [coeff_normalizedJetWittVector_pt p hNP e x u' u x' t a hx ha ht hrel v.1 (Nat.succ_le_of_lt v.2.isLt), mul_comm]
