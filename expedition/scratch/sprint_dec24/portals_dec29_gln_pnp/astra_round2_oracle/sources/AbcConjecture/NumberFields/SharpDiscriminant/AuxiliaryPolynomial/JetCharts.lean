module
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.Statements
public import AbcConjecture.Preliminaries.WittJets.Truncation

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Aux.JetChart
open MvPolynomial WittJetsTheory

section Weight

variable {σ R : Type} [CommRing R] (w : σ → ℕ)

def weightLe (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by
    intro b hb
    simp at hb
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb)

theorem mem_weightLe {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ weightLe w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x := Iff.rfl

theorem C_mem_weightLe (a : R) : C a ∈ weightLe (σ := σ) w 0 := (mem_weightLe w).2 fun b hb => by
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp

theorem X_mem_weightLe (v : σ) : (X v : MvPolynomial σ R) ∈ weightLe w (w v) :=
  (mem_weightLe w).2 fun b hb => by
    change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]

def weightFil : Fil (MvPolynomial σ R) where
  F := weightLe w
  one := C_1 (R := R) ▸ C_mem_weightLe w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)

theorem weightFil_mono : Monotone (weightFil (R := R) w).F := fun _ _ hxy _ hP =>
  (mem_weightLe w).2 fun b hb => ((mem_weightLe w).1 hP b hb).trans hxy

theorem mem_weightLe_iff_wLe {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ weightLe w (N : ℤ) ↔ WeightedDegreeLe w N P := by
  simp only [mem_weightLe, WeightedDegreeLe, Nat.cast_le]

theorem fil_pow_mem {S : Type} [CommRing S] (Φ : Fil S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ]
    convert Φ.mul ih h using 2
    push_cast
    ring

theorem prod_mem_weightLe {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ weightLe w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ weightLe w' (Finsupp.weight w b) := by
  classical
  have key : ∀ t : Finset σ, (∏ v ∈ t, φ v ^ b v) ∈ weightLe w' ((∑ v ∈ t, b v * w v : ℕ) : ℤ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
      exact (weightFil w').one
    | insert v t hv ih =>
      rw [Finset.prod_insert hv, Finset.sum_insert hv, Nat.cast_add]
      have h1 := fil_pow_mem (weightFil w') (hφ v) (b v)
      rw [← Nat.cast_mul] at h1
      exact (weightFil w').mul h1 ih
  have hw : Finsupp.weight w b = ∑ v ∈ b.support, b v * w v := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact key b.support

theorem aeval_mem_weightLe {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ weightLe w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ weightLe w x) :
    aeval φ Q ∈ weightLe w' x := by
  classical
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (weightFil w').mul (C_mem_weightLe w' (Q.coeff b)) (prod_mem_weightLe w w' φ hφ b)
  rw [zero_add] at h
  exact weightFil_mono w' ((mem_weightLe w).1 hQ b hb) h

end Weight

variable (p : ℕ) [Fact p.Prime]

theorem map_vec {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ} (x₀ : A) (y : Fin m → A) :
    WittVector.map g (vec p x₀ y) = vec p (g x₀) (fun j => g (y j)) := by
  ext j
  rw [WittVector.map_coeff]
  rcases j with _ | j
  · simp [vec]
  · simp only [vec, WittVector.coeff_mk]
    split_ifs <;> simp

def chartVec {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector p A :=
  vec p 1 (fun j => y (i₀, j)) ^ n * (if i = i₀ then 1 else vec p 1 fun j => y (i, j))

theorem map_chartVec {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (chartVec p y n i₀ i) = chartVec p (fun v => g (y v)) n i₀ i := by
  unfold chartVec
  split_ifs <;> simp [map_vec]

def chartSub (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) (v : Fin s × Fin m) :
    JetPolynomial₂ R s m :=
  (chartVec p (X : Fin s × Fin m → JetPolynomial₂ R s m) (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)

theorem chartZ_eq (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    chartZ p R m e i₀ = aeval (chartSub p R m e i₀) :=
  rfl

theorem inR_vec_X {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    InR (weightFil (R := R) (wW p (s := s) (m := m))) 0 m (vec p (A := JetPolynomial₂ R s m) 1 fun j => X (i, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [vec] using (weightFil (R := R) (wW p (s := s) (m := m))).one
  · simp only [vec, WittVector.coeff_mk]
    split_ifs with h
    · refine weightFil_mono _ (le_of_eq ?_) (X_mem_weightLe (R := R) (wW p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [wW]
      push_cast
      ring
    · exact zero_mem _

theorem coeff_chartVec_mem {R : Type} [CommRing R] {s m : ℕ} [CharP (JetPolynomial₂ R s m) p] (n : ℕ) (i₀ : Fin s)
    (v : Fin s × Fin m) :
    (chartVec p (X : Fin s × Fin m → JetPolynomial₂ R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      weightLe (wW p) (wW p v : ℤ) := by
  have hm := weightFil_mono (R := R) (wW p (s := s) (m := m))
  have h1 : InR (weightFil (R := R) (wW p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else vec p (A := JetPolynomial₂ R s m) 1 fun j => X (v.1, j)) := by
    split_ifs
    · exact ComponentsInFiltration.toR hm ComponentsInFiltration.one
    · exact inR_vec_X p v.1
  have h : InR (weightFil (R := R) (wW p (s := s) (m := m))) 0 m
      (chartVec p (X : Fin s × Fin m → JetPolynomial₂ R s m) n i₀ v.1) := by
    unfold chartVec
    simpa only [add_zero] using InR.mul hm (InR.pow hm (inR_vec_X p i₀) n) h1
  have hv := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [wW]
  push_cast
  ring

variable (K : Type) [Field K] [CharP K p]

theorem wLe_chartZ {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : JetPolynomial₂ R s m) (N : ℕ) (hQ : WeightedDegreeLe (wW p) N Q) : WeightedDegreeLe (wW p) N (chartZ p R m e i₀ Q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (JetPolynomial₂ R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (JetPolynomial₂ R s m)).injective p
    rw [← mem_weightLe_iff_wLe] at hQ ⊢
    rw [chartZ_eq]
    exact aeval_mem_weightLe _ _ _ (fun v => coeff_chartVec_mem p _ i₀ v) hQ

theorem coeff_chartZ_mem {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : JetPolynomial₂ R s m) (V : Submodule K R) (hQ : ∀ b, Q.coeff b ∈ V) (b : Fin s × Fin m →₀ ℕ) :
    (chartZ p R m e i₀ Q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      chartSub p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨chartSub p K m e i₀ v, by
      unfold chartSub
      rw [← WittVector.map_coeff, map_chartVec]
      simp [map_X]⟩
  rw [chartZ_eq, Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
  have hprod : (c.prod fun v k => chartSub p R m e i₀ v ^ k) ∈
      (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, chartSub p R m e i₀ v ^ c v) ∈ _)
  obtain ⟨P, hP⟩ := RingHom.mem_range.1 hprod
  rw [← hP, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ (hQ c)

theorem eval₂_chartZ {s m : ℕ} {R : Type} [CommRing R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : JetPolynomial₂ R s m)
    {A : Type} [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A) :
    eval₂ f v' (chartZ p R m e i₀ Q) =
      eval₂ f (fun v => (chartVec p v' (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)) Q := by
  have hk : (eval₂Hom f v').comp (algebraMap R (JetPolynomial₂ R s m)) = f := RingHom.ext fun r => by simp
  show eval₂Hom f v' (chartZ p R m e i₀ Q) = _
  rw [chartZ_eq, aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, chartSub]
  rw [← WittVector.map_coeff, map_chartVec]
  simp

end AbcNumberFields.SharpDiscriminant.Aux.JetChart

open AbcNumberFields.SharpDiscriminant.Aux.JetChart in
theorem AbcNumberFields.SharpDiscriminant.Aux.chartSubst : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    AbcNumberFields.SharpDiscriminant.Aux.ChartSubst p K := by
  intro p _ K _ _ s m R _ _ e i₀ Q
  exact ⟨fun N hN => wLe_chartZ p K e i₀ Q N hN, fun V hV b => coeff_chartZ_mem p K e i₀ Q V hV b,
    fun A _ f v' => eval₂_chartZ p e i₀ Q f v'⟩
