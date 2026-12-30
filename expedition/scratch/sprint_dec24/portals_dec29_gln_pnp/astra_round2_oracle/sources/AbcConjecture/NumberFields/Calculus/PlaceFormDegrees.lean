import AbcConjecture.NumberFields.Calculus.LocalAlgebraStatements
import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.MonomialFactors
import AbcConjecture.Foundations.WittJets.WittPolynomials.GridVanishing.Substitution
import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

section degpf
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem emb_eq_rename :
    emb (κ := κ) (φ := φ) (s := s) p n =
      rename (PowerLocus.vmap (dep' := fun _ : ι => n) (dep := templateDepth ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl

theorem emb_dLe {γ : ℝ} {Q : O (JetTheory.Kb p) (fun _ : ι => n)} (hQ : Q ∈ weightedDegreeLE p _ _ 1 γ) :
    emb (κ := κ) (φ := φ) (s := s) p n Q ∈ weightedDegreeLE p (templateDepth ι κ φ n s) (JetTheory.Kb p) 1 γ := by
  rw [emb_eq_rename]
  exact PowerLocus.rename_dLe _ hQ

theorem bar_dLe (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (JetTheory.Kb p)) (hP : P.totalDegree ≤ k) :
    bar p (fun _ : ι => n) (JetTheory.Kb p) P ∈ weightedDegreeLE p (fun _ : ι => n) (JetTheory.Kb p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := bar_mem_dEq (p := p) (K := JetTheory.Kb p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine mem_dLe.2 fun a ha => ?_
  rw [mem_dEq.1 h a ha]
  have hδk : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast hδk

theorem rel_dLe (ρ : κ → MvPolynomial ι ℤ) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n)
    (B : Mon (fun _ : κ => n)) :
    ev (JetTheory.Kb p) (fun _ : κ => n) (fun c => aeval (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ c))
      (monomial B 1) ∈ weightedDegreeLE p (fun _ : ι => n) (JetTheory.Kb p) 1 (k * deg p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WittJetsTheory.ComponentsInFiltration (degFil p (fun _ : ι => m + 1) (JetTheory.Kb p) (m + 1) Finset.univ) 1 m
      (uni p (fun _ : ι => m + 1) (JetTheory.Kb p) l) := fun l => by
    have h := uni_isobaric_degFil (p := p) (dep := fun _ : ι => m + 1) (K := JetTheory.Kb p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WittJetsTheory.ComponentsInFiltration (degFil p (fun _ : ι => m + 1) (JetTheory.Kb p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (aeval (uni p (fun _ : ι => m + 1) (JetTheory.Kb p)) (ρ c)) := fun c => by
    have h := GridSpan.isobaric_aeval_of_totalDegree_le (PowerLocus.degFil_mono (p := p)) zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : JetTheory.Kb p)) ∈ weightedDegreeLE p (fun _ : κ => m + 1) (JetTheory.Kb p) 1 (deg p 1 B) := by
    refine mem_dLe.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact PowerLocus.ev_dLe (fun _ => le_rfl) hz hA

end degpf

theorem c9d : C9d := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  constructor
  · intro j hj f
    have h0 : (MvPolynomial.map (Int.castRingHom (JetTheory.Kb p)) (u j f)).support ⊆ (u j f).support :=
      support_map_subset _ _
    have h1 : (MvPolynomial.map (Int.castRingHom (JetTheory.Kb p)) (u j f)).totalDegree ≤ k := by
      refine le_trans ?_ (hu j hj f)
      unfold totalDegree
      exact Finset.sup_mono h0
    exact emb_dLe (bar_dLe hn _ h1)
  · intro B
    exact emb_dLe (rel_dLe ρ hρ hn B)

end AbcNumberFields.BlockC
