module
public import AbcConjecture.NumberFields.IntegralCoordinates.ChangeOfTowers

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields
namespace ChangeTowersIsobaricAux
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {σ : Type} {dep : σ → ℕ}

theorem one_mem_dEq (ω : σ → ℝ) : (1 : O K dep) ∈ dEq p dep K ω 0 := by
  have h := dEq_pow (zero_mem (dEq p dep K ω 0)) 0
  simpa using h

theorem prod_mem_dEq {ω : σ → ℝ} {α : Type} (s : Finset α) (g : α → O K dep) (e : α → ℝ)
    (h : ∀ i ∈ s, g i ∈ dEq p dep K ω (e i)) : ∏ i ∈ s, g i ∈ dEq p dep K ω (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_dEq (p := p) (K := K) (dep := dep) ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact dEq_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem X_mem_dEq (ω : σ → ℝ) (v : Var dep) : (X v : O K dep) ∈ dEq p dep K ω (ω v.1.1 * dv p v) := by
  rw [mem_dEq]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), deg, Finsupp.weight_single, one_smul]

theorem C_mem_dEq (ω : σ → ℝ) (x : K) : (C x : O K dep) ∈ dEq p dep K ω 0 := by
  rw [mem_dEq]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg, map_zero]

variable (p K dep) in
def degreeFiltration (ω : σ → ℝ) (c : ℝ) : WittJetsTheory.Fil (O K dep) where
  F γ := (dEq p dep K ω (c * γ)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup]
    simpa using one_mem_dEq (p := p) (K := K) (dep := dep) ω
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup] at ha hb ⊢
    have h := dEq_mul ha hb
    rw [Int.cast_add, mul_add]
    exact h

theorem mem_fil {ω : σ → ℝ} {c : ℝ} {γ : ℤ} {x : O K dep} :
    x ∈ (degreeFiltration p K dep ω c).F γ ↔ x ∈ dEq p dep K ω (c * γ) := Iff.rfl
end gen

section lin
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {d n : ℕ}

abbrev towerGroupFiltration (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (ω : ι → ℝ) (l : ι) :
    WittJetsTheory.Fil (O K (fun _ : ι × Fin d => n)) :=
  degreeFiltration p K (fun _ : ι × Fin d => n) (fun q => ω q.1) (ω l * ((p : ℝ) / (p : ℝ) ^ n))

omit [Fact p.Prime] in
theorem deg_eq (ω : ι → ℝ) (l : ι) (j : ℕ) :
    ω l * ((p : ℝ) / (p : ℝ) ^ n) * (((1 * (p : ℤ) ^ j : ℤ)) : ℝ) = ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  push_cast
  rw [pow_succ]
  ring

theorem universalPoint_isobaric_towerGroupFiltration (ω : ι → ℝ) (l : ι) (a : Fin d) (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (towerGroupFiltration p K ι d n ω l) 1 m (uni p (fun _ : ι × Fin d => n) K (l, a)) := by
  intro j _
  rw [mem_fil]
  simp only [uni, WittVector.coeff_mk]
  split_ifs with h
  · have hx := X_mem_dEq (p := p) (K := K) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (⟨((l, a), j), h⟩ : Var (fun _ : ι × Fin d => n))
    rw [deg_eq]
    exact hx
  · exact zero_mem _

theorem map_C_isobaric_towerGroupFiltration (ω : ι → ℝ) (l : ι) (m : ℕ) (c : WittVector p K) :
    WittJetsTheory.ComponentsInFiltration (towerGroupFiltration p K ι d n ω l) 0 m (WittVector.map (C : K →+* O K (fun _ : ι × Fin d => n)) c) := by
  intro j _
  rw [mem_fil, WittVector.map_coeff]
  simpa using C_mem_dEq (p := p) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (c.coeff j)

theorem sum_mul_universalPoint_isobaric (ω : ι → ℝ) (l : ι) (m : ℕ) (c : Fin d → WittVector p K) :
    WittJetsTheory.ComponentsInFiltration (towerGroupFiltration p K ι d n ω l) 1 m
      (∑ a : Fin d, WittVector.map (C : K →+* O K (fun _ : ι × Fin d => n)) (c a) *
        uni p (fun _ : ι × Fin d => n) K (l, a)) :=
  WittJetsTheory.ComponentsInFiltration.sum fun a _ => ((map_C_isobaric_towerGroupFiltration ω l m (c a)).mul (universalPoint_isobaric_towerGroupFiltration ω l a m)).of_eq (zero_add 1)

theorem row_coeff (ω : ι → ℝ) (c : Fin d → Fin d → WittVector p K) (v : Var (fun _ : ι × Fin d => n)) :
    (∑ a : Fin d, WittVector.map (C : K →+* O K (fun _ : ι × Fin d => n)) (c v.1.1.2 a) *
        uni p (fun _ : ι × Fin d => n) K (v.1.1.1, a)).coeff v.1.2 ∈
      dEq p (fun _ : ι × Fin d => n) K (fun q => ω q.1) ((fun q : ι × Fin d => ω q.1) v.1.1 * dv p v) := by
  have h := sum_mul_universalPoint_isobaric (n := n) ω v.1.1.1 v.1.2 (c v.1.1.2) v.1.2 le_rfl
  rw [mem_fil, deg_eq] at h
  exact h
end lin
end ChangeTowersIsobaricAux

open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial ChangeTowersIsobaricAux in
theorem change_towers_isobaric : ChangeTowersIsobaric := by
  intro p _ K _ ι d n c ω a
  simp only [changeTowers, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  have e : deg p (fun q : ι × Fin d => ω q.1) a =
      ∑ v ∈ a.support, (a v : ℝ) * ((fun q : ι × Fin d => ω q.1) v.1.1 * dv p v) := by
    simp only [deg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [e]
  exact prod_mem_dEq _ _ _ fun v _ => dEq_pow (row_coeff ω c v) (a v)

end AbcNumberFields
