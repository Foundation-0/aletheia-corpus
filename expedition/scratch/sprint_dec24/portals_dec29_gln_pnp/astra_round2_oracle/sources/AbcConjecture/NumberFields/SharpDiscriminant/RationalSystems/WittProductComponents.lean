module
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.RetractionStatements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat

section Filtrations
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

theorem one_mem_dLe_zero (ω : ι → ℝ) : (1 : O K dep) ∈ weightedDegreeLE p dep K ω 0 :=
  mem_dLe.2 fun a ha => by
    rw [← MvPolynomial.C_1] at ha
    rw [WittJetsTheory.WtAux.mem_support_C ha]
    simp [deg]

theorem C_mem_dEq_zero (ω : ι → ℝ) (x : K) : (C x : O K dep) ∈ dEq p dep K ω 0 :=
  mem_dEq.2 fun a ha => by
    rw [WittJetsTheory.WtAux.mem_support_C ha]
    simp [deg]

theorem X_mem_dEq [Nontrivial K] (v : Var dep) : (X v : O K dep) ∈ dEq p dep K 1 (dv p v) :=
  mem_dEq.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [deg, Finsupp.weight_single]

theorem X_coeff_mem_dLe_zero {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (O K dep)).coeff a ∈ weightedDegreeLE p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact one_mem_dLe_zero ω
  · exact zero_mem _

variable (p K dep) in
def coeffDegSub (σ : Type) (ω : ι → ℝ) (t : ℝ) : AddSubgroup (MvPolynomial σ (O K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ weightedDegreeLE p dep K ω t}
  add_mem' {P Q} hP hQ a := by
    have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [h]; exact add_mem (hP a) (hQ a)
  zero_mem' a := by
    have h : (0 : MvPolynomial σ (O K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _
  neg_mem' {P} hP a := by
    have h : (-P).coeff a = -P.coeff a := by simp
    rw [h]; exact neg_mem (hP a)

omit [Fact p.Prime] in
theorem mem_coeffDegSub {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (O K dep)} :
    P ∈ coeffDegSub p K dep σ ω t ↔ ∀ a, P.coeff a ∈ weightedDegreeLE p dep K ω t := Iff.rfl

variable (p K dep) in
def coeffDegFil (σ : Type) (ω : ι → ℝ) (c : ℝ) : WittJetsTheory.Fil (MvPolynomial σ (O K dep)) where
  F k := coeffDegSub p K dep σ ω (c * k)
  one := mem_coeffDegSub.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using one_mem_dLe_zero (p := p) (K := K) (dep := dep) ω
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine mem_coeffDegSub.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := dLe_mul (mem_coeffDegSub.1 hP b.1) (mem_coeffDegSub.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
def degEqFil (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) : WittJetsTheory.Fil (O R dep) where
  F k := (dEq p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact C_mem_dEq_zero 1 1
  mul := by
    intro x y P Q hP hQ
    have h := dEq_mul ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rw [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]
    exact h

theorem mem_degEqFil {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : O R dep} :
    P ∈ (degEqFil p R dep c).F k ↔ P ∈ dEq p dep R 1 (c * k) := Submodule.mem_toAddSubgroup _

end Filtrations

section Universal
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

theorem universalPoint_isobaric_coeffDegFil (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    WittJetsTheory.ComponentsInFiltration (coeffDegFil p K dep (Var fun _ : κ => N) ω c) 0 m (uni p (fun _ : κ => N) (O K dep) i) := by
  intro k _
  refine mem_coeffDegSub.2 fun a => ?_
  simp only [uni, WittVector.coeff_mk]
  split_ifs
  · simpa using X_coeff_mem_dLe_zero (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (Var fun _ : κ => N) (O K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _

theorem universalPoint_isobaric_degEqFil [Nontrivial K] (N m : ℕ) (i : κ) :
    WittJetsTheory.ComponentsInFiltration (degEqFil p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m (uni p (fun _ : κ => N) K i) := by
  intro k _
  rw [mem_degEqFil]
  simp only [uni, WittVector.coeff_mk]
  split_ifs with h
  · have e : dv (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [dv]; push_cast; ring
    rw [← e]
    exact X_mem_dEq _
  · exact zero_mem _

theorem map_C_isobaric_degEqFil {R : Type} [CommRing R] (m : ℕ) (c : ℝ) (Z : WittVector p R) :
    WittJetsTheory.ComponentsInFiltration (degEqFil p R dep c) 0 m (WittVector.map (C : R →+* O R dep) Z) := by
  intro k _
  rw [mem_degEqFil, WittVector.map_coeff]
  simpa using C_mem_dEq_zero (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

theorem map_C_isobaric_coeffDegFil (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ) (Z : WittVector p (Jet K (m + 1) ι))
    (hZ : ∀ k < m + 1, Z.coeff k ∈ weightedDegreeLE p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    WittJetsTheory.ComponentsInFiltration (coeffDegFil p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : Jet K (m + 1) ι →+* MvPolynomial σ (Jet K (m + 1) ι)) Z) := by
  intro k hk
  refine mem_coeffDegSub.2 fun a => ?_
  classical
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · have e : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) =
        γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)) := by
      push_cast; ring
    rw [e]
    exact hZ k (by omega)
  · exact zero_mem _

theorem eval_mem_relSpan_mul {n : ℕ} (r : Pt p κ (Jet K n ι)) (ω : ι → ℝ) (w γ' : ℝ)
    (P : O (Jet K n ι) fun _ : κ => n) (h1 : ∀ a, P.coeff a ∈ weightedDegreeLE p (fun _ : ι => n) K ω γ')
    (h2 : P ∈ dEq p (fun _ : κ => n) (Jet K n ι) 1 w) :
    MvPolynomial.eval (fun v : Var (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      relSpan p K n w r * weightedDegreeLE p _ K ω γ' := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, mem_dEq.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact mem_dEq.1 h2 a ha
  · show MvPolynomial.aeval (fun v : Var (fun _ : κ => n) => (r v.1.1).coeff v.1.2) (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

theorem coeff_mul_eq_eval {m : ℕ} (r : Pt p κ (Jet K (m + 1) ι)) (i : κ) (Z : WittVector p (Jet K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval (fun v : Var (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((uni p (fun _ : κ => m + 1) (Jet K (m + 1) ι) i *
        WittVector.map (C : Jet K (m + 1) ι →+* O (Jet K (m + 1) ι) fun _ : κ => m + 1) Z).coeff j) := by
  rw [← WittVector.map_coeff, map_mul]
  have hZ : WittVector.map (MvPolynomial.eval fun v : Var (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (WittVector.map (C : Jet K (m + 1) ι →+* O (Jet K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : Var (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (uni p (fun _ : κ => m + 1) (Jet K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval (fun v : Var (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (if h : k < m + 1 then
        (X (⟨(i, k), h⟩ : Var fun _ : κ => m + 1) : O (Jet K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : Var (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : Var fun _ : κ => m + 1)).symm
  rw [hZ]
  refine WittJetsTheory.truncate_eq_iff.1 ?_ j hj
  rw [map_mul, map_mul, WittJetsTheory.truncate_eq_iff.2 hY]

end Evaluation

theorem wittProductIso : WittProductIso := by
  intro p _ K _ _ n ι κ r i Z ω γ hZ j hj
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (universalPoint_isobaric_coeffDegFil (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1) m ω
    (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (map_C_isobaric_coeffDegFil m (Var fun _ : κ => m + 1) ω γ Z hZ) j hj'
  have h2 := (universalPoint_isobaric_degEqFil (p := p) (K := Jet K (m + 1) ι) (m + 1) m i).mul
    (map_C_isobaric_degEqFil (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z) j hj'
  rw [coeff_mul_eq_eval r i Z hj']
  have e1 : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [mem_degEqFil, e2] at h2
  have h1' := mem_coeffDegSub.1 h1
  rw [e1] at h1'
  exact eval_mem_relSpan_mul r ω _ _ _ h1' h2

end AbcNumberFields.SharpDiscriminant.RationalSystems
