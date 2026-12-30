import AbcConjecture.NumberFields.AllDegrees.WittCalculus.LocalAlgebraStatements
import AbcConjecture.NumberFields.Calculus.PlaceFormDegrees

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial BlockC

namespace DegStage
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] in
theorem wittWeight_eval_map_C_of_totalDegree_le [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type} {u : σ → WittVector p (O (JetTheory.Kb p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WittJetsTheory.ComponentsInFiltration (degFil p (fun _ : ι => n) (JetTheory.Kb p) n T) γ m (u i))
    {P : MvPolynomial σ (Witt p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    WittJetsTheory.ComponentsInFiltration (degFil p (fun _ : ι => n) (JetTheory.Kb p) n T) (e * γ) m (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine WittJetsTheory.ComponentsInFiltration.sum fun a ha => ?_
  have hprod : ∀ s : Finset σ, WittJetsTheory.ComponentsInFiltration (degFil p (fun _ : ι => n) (JetTheory.Kb p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittJetsTheory.ComponentsInFiltration.one
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).of_eq (by push_cast; ring)
  have hc : WittJetsTheory.ComponentsInFiltration (degFil p (fun _ : ι => n) (JetTheory.Kb p) n T) 0 m (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact WittJetsTheory.C_mem_filLe _ _
  refine (hc.mul (hprod a.support)).mono (PowerLocus.degFil_mono (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem relPt_dLe {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (Witt p)) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : Mon (fun _ : κ => n)) :
    ev (JetTheory.Kb p) (fun _ : κ => n) (relPt p n ρ) (monomial B 1) ∈
      weightedDegreeLE p (fun _ : ι => n) (JetTheory.Kb p) 1 (k * deg p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WittJetsTheory.ComponentsInFiltration (degFil p (fun _ : ι => m + 1) (JetTheory.Kb p) (m + 1) Finset.univ) 1 m
      (uni p (fun _ : ι => m + 1) (JetTheory.Kb p) l) := fun l => by
    have h := uni_isobaric_degFil (p := p) (dep := fun _ : ι => m + 1) (K := JetTheory.Kb p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WittJetsTheory.ComponentsInFiltration (degFil p (fun _ : ι => m + 1) (JetTheory.Kb p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (relPt p (m + 1) ρ c) := fun c => by
    have h := wittWeight_eval_map_C_of_totalDegree_le zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : JetTheory.Kb p)) ∈ weightedDegreeLE p (fun _ : κ => m + 1) (JetTheory.Kb p) 1 (deg p 1 B) := by
    refine mem_dLe.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact PowerLocus.ev_dLe (fun _ => le_rfl) hz hA

end DegStage

theorem degStage : DegStage := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (JetTheory.Kb p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact emb_dLe (bar_dLe hn _ h1)
  · intro B
    exact emb_dLe (DegStage.relPt_dLe ρ hρ hn B)

end AbcNumberFields.DegreeFree.Calc
