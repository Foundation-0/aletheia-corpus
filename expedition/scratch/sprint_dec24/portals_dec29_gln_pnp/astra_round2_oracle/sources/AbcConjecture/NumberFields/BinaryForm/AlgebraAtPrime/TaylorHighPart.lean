module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorExpansion

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

namespace HighPart

section grading
variable {σ K : Type} [CommRing K]

def wFil (w : σ → ℕ) : WittJetsTheory.Fil (MvPolynomial σ K) where
  F γ :=
    { carrier := {b | ∀ d ∈ b.support, (Finsupp.weight w d : ℤ) = γ}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb d hd => by
        classical
        exact (Finset.mem_union.1 (support_add hd)).elim (ha d) (hb d)
      neg_mem' := fun {a} ha d hd => ha d (by rwa [support_neg] at hd) }
  one := by
    intro d hd
    rw [← C_1, C_apply] at hd
    rw [Finset.mem_singleton.1 (support_monomial_subset hd)]; simp
  mul := by
    classical
    intro x y a b ha hb d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul a b hd)
    rw [map_add, Nat.cast_add, ha d₁ hd₁, hb d₂ hd₂]

end grading

theorem fil_pow {S : Type} [CommRing S] (Φ : WittJetsTheory.Fil S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha


theorem fil_prod {S τ : Type} [CommRing S] (Φ : WittJetsTheory.Fil S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {dep' : κ → ℕ} {K : Type} [CommRing K]

theorem one_mem_dLe (ω : ι → ℝ) : (1 : O K dep) ∈ weightedDegreeLE p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ 0
  simp

theorem dLe_mono {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : O K dep} (h : Q ∈ weightedDegreeLE p dep K ω γ) :
    Q ∈ weightedDegreeLE p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

theorem dLe_prod {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → O K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ weightedDegreeLE p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ weightedDegreeLE p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_dLe ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact dLe_mul (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem deg_eq_sum {m : ℕ} (hdep : ∀ l, dep l = m + 1) (a : Mon dep) :
    deg p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [deg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [dv, hdep, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]


theorem ev_monomial_dLe {m : ℕ} (hdep : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ} (x : Pt p ι (O K dep'))
    (hx : ∀ v : Var dep, (x v.1.1).coeff v.1.2 ∈ weightedDegreeLE p dep' K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : Mon dep) : ev K dep x (monomial a 1) ∈ weightedDegreeLE p dep' K ω' (Λ * deg p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, deg_eq_sum hdep, Finset.mul_sum]
  refine dLe_prod _ _ _ fun v _ => ?_
  convert dLe_pow (hx v) (a v) using 2
  ring

theorem ev_dLe {m : ℕ} (hdep : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ) (x : Pt p ι (O K dep'))
    (hx : ∀ v : Var dep, (x v.1.1).coeff v.1.2 ∈ weightedDegreeLE p dep' K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K 1 γ) : ev K dep x Q ∈ weightedDegreeLE p dep' K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (dLe_mono (mul_le_mul_of_nonneg_left (hQ ha) hΛ) (ev_monomial_dLe hdep x hx a))

end degrees

section universal
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

abbrev UnivIncrementVar : Type := Var (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

def relWeight : UnivIncrementVar m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

def cofWeight : UnivIncrementVar m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

def univRel (j₀ : Fin 5) : WittVector p (MvPolynomial (UnivIncrementVar m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

def univCof : WittVector p (MvPolynomial (UnivIncrementVar m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

def univInc (c' : WittVector p K) (j₀ : Fin 5) : Pt p (Fin 2) (MvPolynomial (UnivIncrementVar m) K) :=
  ![0, WittVector.map C c' * univRel p K m j₀ * univCof p K m]

def special (r : ℕ) (ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)) (w : WittVector p (O K (depOne r m))) :
    MvPolynomial (UnivIncrementVar m) K →ₐ[K] O K (depOne r m) :=
  aeval (Sum.elim (fun v => (relPointOne p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

theorem C_mem_wFil {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (wFil (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

theorem X_mem_wFil {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (wFil (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul, one_mul]

theorem univInc_isobaric {w : UnivIncrementVar m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) = a * (p : ℤ) ^ j)
    (hcof : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) : WittJetsTheory.ComponentsInFiltration (wFil w) 1 m (univInc p K m c' j₀ l) := by
  have hc : WittJetsTheory.ComponentsInFiltration (wFil (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact C_mem_wFil w _
  have hr : WittJetsTheory.ComponentsInFiltration (wFil (K := K) w) a m (univRel p K m j₀) := fun j hj => by
    simp only [univRel, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact X_mem_wFil w _
  have hw : WittJetsTheory.ComponentsInFiltration (wFil (K := K) w) b m (univCof p K m) := fun j hj => by
    simp only [univCof, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hcof j]
    exact X_mem_wFil w _
  fin_cases l
  · exact WittJetsTheory.ComponentsInFiltration.zero
  · exact ((hc.mul hr).mul hw).of_eq (by rw [zero_add, hab])

end universal

section special
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)}
  {w : WittVector p (O K (depOne r m))} {c' : WittVector p K} {j₀ : Fin 5}

theorem truncate_special (l : Fin 2) :
    WittVector.truncate (m + 1)
        (Pt.map (special p K m r ρ w : MvPolynomial (UnivIncrementVar m) K →+* O K (depOne r m)) (univInc p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * relPointOne p K r m ρ j₀ * w] : Pt p (Fin 2) (O K (depOne r m))) l) := by
  fin_cases l
  · simp [Pt.map, univInc]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * univRel p K m j₀ * univCof p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * relPointOne p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine WittJetsTheory.truncate_eq_iff.2 fun j hj => ?_
    · simp [special]
    · simp only [univRel, special, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [univCof, special, hj]

theorem ev_inc_eq (I : Mon (constDepth 2 (m + 1))) :
    ev K (constDepth 2 (m + 1)) (![0, WittVector.map C c' * relPointOne p K r m ρ j₀ * w] : Pt p (Fin 2) (O K (depOne r m)))
        (monomial I 1) =
      special p K m r ρ w (ev K (constDepth 2 (m + 1)) (univInc p K m c' j₀) (monomial I 1)) := by
  rw [map_ev, ev_congr (fun l => (truncate_special l).symm)]

theorem ev_univInc_mem {w' : UnivIncrementVar m → ℕ} (hinc : ∀ l, WittJetsTheory.ComponentsInFiltration (wFil (K := K) w') 1 m (univInc p K m c' j₀ l))
    (I : Mon (constDepth 2 (m + 1))) :
    ev K (constDepth 2 (m + 1)) (univInc p K m c' j₀) (monomial I 1) ∈
      (wFil w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact fil_prod _ _ _ _ fun v _ => fil_pow _ (hinc v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

theorem weight_eq_deg {w' : UnivIncrementVar m → ℕ} (hinc : ∀ l, WittJetsTheory.ComponentsInFiltration (wFil (K := K) w') 1 m (univInc p K m c' j₀ l))
    (I : Mon (constDepth 2 (m + 1))) {d : UnivIncrementVar m →₀ ℕ}
    (hd : d ∈ (ev K (constDepth 2 (m + 1)) (univInc p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = deg p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (ev_univInc_mem hinc I d hd)
  push_cast at h
  rw [h, deg_eq_sum (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end special

section terms
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)}
  {w : WittVector p (O K (depOne r m))} {c' : WittVector p K} {j₀ : Fin 5}

def relMon (d : UnivIncrementVar m →₀ ℕ) : Mon (fun _ : Fin 5 => m + 1) := Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

theorem special_monomial (d : UnivIncrementVar m →₀ ℕ) :
    special p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (relPointOne p K r m ρ) (monomial (relMon d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [special, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [relMon]

theorem deg_relMon (d : UnivIncrementVar m →₀ ℕ) :
    deg p 1 (relMon d) = (Finsupp.weight (relWeight p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [deg_eq_sum (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ hv => by rw [Finsupp.notMem_support_iff.1 hv, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [relMon, relWeight, Finset.sum_div, mul_div_assoc]

theorem cof_mem_dLe {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ weightedDegreeLE p (depOne r m) K 1 (Γ * p ^ j / p ^ m))
    (d : UnivIncrementVar m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      weightedDegreeLE p (depOne r m) K 1 (Γ * ((Finsupp.weight (cofWeight p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine dLe_mono (le_of_eq ?_)
    (dLe_prod Finset.univ _ _ fun j _ => dLe_pow (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [cofWeight, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end terms

section assembly
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)} {w : WittVector p (O K (depOne r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

theorem ev_relMon_mem {d : UnivIncrementVar m →₀ ℕ} (h1 : 1 ≤ deg p 1 (relMon d)) (hk : deg p 1 (relMon d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (relPointOne p K r m ρ) (monomial (relMon d) 1) ∈ relIdealOne p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem term_mem {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ weightedDegreeLE p (depOne r m) K 1 (Γ * p ^ j / p ^ m)) (I : Mon (constDepth 2 (m + 1)))
    (h1 : 1 ≤ deg p 1 I) (hID : deg p 1 I ≤ D') (hD' : D' ≤ k) {Q : O K (depOne r m)}
    (hQ : Q ∈ weightedDegreeLE p (depOne r m) K 1 (Λ * (D' - deg p 1 I))) :
    Q * ev K (constDepth 2 (m + 1))
        (![0, WittVector.map C c' * relPointOne p K r m ρ j₀ * w] : Pt p (Fin 2) (O K (depOne r m))) (monomial I 1) ∈
      relIdealOne p K r m k ρ * weightedDegreeLE p (depOne r m) K 1 ((Λ + Γ) * D') := by
  have hrel := univInc_isobaric (K := K) (w := relWeight p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have hcof := univInc_isobaric (K := K) (w := cofWeight p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [ev_inc_eq, (ev K (constDepth 2 (m + 1)) (univInc p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (constDepth 2 (m + 1)) (univInc p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (constDepth 2 (m + 1)) (univInc p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hdeg : deg p 1 (relMon d) = deg p 1 I := by rw [deg_relMon, weight_eq_deg hrel I hd]
  have hcof' := cof_mem_dLe hw d
  rw [weight_eq_deg hcof I hd] at hcof'
  rw [hm, map_smul, special_monomial, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (relPointOne p K r m ρ) (monomial (relMon d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (relPointOne p K r m ρ) (monomial (relMon d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (ev_relMon_mem (hdeg ▸ h1) (hdeg ▸ hID.trans hD'))
    (dLe_mono ?_ (dLe_mul hcof' hQ)))
  nlinarith [deg_nonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end assembly

end HighPart

open HighPart in
theorem highPart : HighPart := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [taylor x _ P (subset_refl _), lowSum,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => deg p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ deg p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : deg p 1 I ≤ D'
  · exact term_mem hΛ hΓ hw I h1 hID hD'
      (ev_dLe (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (D_dLe I hP))
  · have hzero : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : deg p 1 a ≤ D' - deg p 1 I := D_dLe I hP ha
      rw [not_le] at hID
      linarith [deg_nonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [hzero, map_zero, zero_mul]
    exact zero_mem _

end AbcNumberFields.BinaryForm.AlgebraAtPrime
