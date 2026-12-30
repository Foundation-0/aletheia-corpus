module

public import AbcConjecture.Foundations.JetTheory.FiniteVariables.Independence

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable {Γ Δ Θ : Type}

namespace FiniteVariables
theorem prob_eq_finite_prob_extend {Z : NameSampleSpace → Γ} {I : Finset Name} (h : DependsOn Z (I : Set Name)) (P : Γ → Prop) :
    pr (fun ω => P (Z ω)) = FiniteEntropy₂.pr fun x : OmI I => P (Z (extend I x)) :=
  prob_eq_probOn (dependsOn_funOf h (funOf_comp Z P))

theorem entropy_eq_finiteEntropy_extend {Z : NameSampleSpace → Γ} {I : Finset Name} (h : DependsOn Z (I : Set Name)) :
    H Z = FiniteEntropy₂.H fun x : OmI I => Z (extend I x) := by
  classical
  rw [H, FiniteEntropy₂.H, finsum_eq_sum_of_support_subset (s := Finset.univ.image fun x : OmI I => Z (extend I x))]
  · exact Finset.sum_congr (by congr) fun c _ => congrArg _ (prob_eq_finite_prob_extend h (· = c))
  · intro c hc
    by_contra hc'
    refine hc ((congrArg _ (prob_eq_zero_of_forall_not fun ω e => hc' ?_)).trans Real.negMulLog_zero)
    exact Finset.mem_image.2 ⟨CoordinateRestriction₂ I ω, Finset.mem_univ _, (apply_extend_coordinateRestriction h ω).trans e⟩

theorem dependsOn_pair' {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {S : Set Name} (h : DependsOn Z S) (h' : DependsOn Z' S) :
    DependsOn (pair Z Z') S := fun _ _ e => Prod.ext (h e) (h' e)
end FiniteVariables

theorem H_eq_ent {Z : NameSampleSpace → Γ} {I : Finset Name} (h : DependsOn Z (I : Set Name)) : H Z = ent I (Setoid.ker Z) := by
  rw [FiniteVariables.entropy_eq_finiteEntropy_extend h, ent_eq_H]
  exact FiniteEntropy₂.H_congr fun _ _ => Quotient.eq
theorem H_nonneg (Z : NameSampleSpace → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ => Real.negMulLog_nonneg (FiniteVariables.eventProb_nonneg _) (FiniteVariables.eventProb_le_one _)
theorem Unif.H [Fintype Γ] {E : NameSampleSpace → Γ} (h : Unif E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h.1
  rw [FiniteVariables.entropy_eq_finiteEntropy_extend hI]
  exact FiniteEntropy₂.H_of_unif fun c => (FiniteVariables.prob_eq_finite_prob_extend hI (· = c)).symm.trans (h.2 c)
theorem H_mono {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Loc Z) (h' : FunOf Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [FiniteVariables.entropy_eq_finiteEntropy_extend hI, FiniteVariables.entropy_eq_finiteEntropy_extend (FiniteVariables.dependsOn_funOf hI h')]
  exact FiniteEntropy₂.H_le_of_fun fun _ _ => h' _ _
theorem H_pair_le {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') : H (pair Z Z') ≤ H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := FiniteVariables.exists_common₂ h h'
  rw [FiniteVariables.entropy_eq_finiteEntropy_extend hI, FiniteVariables.entropy_eq_finiteEntropy_extend hI', FiniteVariables.entropy_eq_finiteEntropy_extend (FiniteVariables.dependsOn_pair' hI hI')]
  exact FiniteEntropy₂.H_pair_le _ _
theorem Indep.H {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') : H (pair Z Z') = H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := FiniteVariables.exists_common₂ h.1 h.2.1
  rw [FiniteVariables.entropy_eq_finiteEntropy_extend hI, FiniteVariables.entropy_eq_finiteEntropy_extend hI', FiniteVariables.entropy_eq_finiteEntropy_extend (FiniteVariables.dependsOn_pair' hI hI')]
  refine FiniteEntropy₂.H_pair_of_indep fun a b => ?_
  rw [← FiniteVariables.prob_eq_finite_prob_extend hI (· = a), ← FiniteVariables.prob_eq_finite_prob_extend hI' (· = b), ← h.2.2]
  exact (FiniteVariables.prob_eq_finite_prob_extend (FiniteVariables.dependsOn_pair' hI hI') fun x => x.1 = a ∧ x.2 = b).symm
theorem condEntropy_le_fano {Z Z' : NameSampleSpace → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H (pair Z Z') - H Z' ≤ Real.binEntropy (pr fun ω => Z ω ≠ Z' ω) + (pr fun ω => Z ω ≠ Z' ω) * Real.log N := by
  obtain ⟨I, hI, hI'⟩ := FiniteVariables.exists_common₂ h h'
  have fano := FiniteEntropy₂.fano' (fun x : FiniteVariables.OmI I => Z (extend I x)) (fun x => Z' (extend I x)) id h.finite_range.toFinset
    fun x => by simp
  have log : Real.log h.finite_range.toFinset.card ≤ Real.log N :=
    Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 ⟨Z 0, by simp⟩))
      (Nat.cast_le.2 (Set.ncard_eq_toFinset_card _ h.finite_range ▸ hN))
  rw [FiniteVariables.entropy_eq_finiteEntropy_extend hI', FiniteVariables.entropy_eq_finiteEntropy_extend (FiniteVariables.dependsOn_pair' hI hI'),
    FiniteVariables.prob_eq_finite_prob_extend (FiniteVariables.dependsOn_pair' hI hI') fun x => x.1 ≠ x.2]
  exact fano.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left log (FiniteEntropy₂.prob_nonneg₅ _)))
theorem H_le_fano [Fintype Γ] {Z : NameSampleSpace → Γ} (h : Loc Z) (c₀ : Γ) : H Z ≤ Real.binEntropy (pr fun ω => Z ω ≠ c₀) +
    (pr fun ω => Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  have fano := FiniteEntropy₂.fano (fun x : FiniteVariables.OmI I => Z (extend I x)) (fun _ => ()) fun _ => c₀
  have unit : FiniteEntropy₂.H (fun _ : FiniteVariables.OmI I => ()) ≤ 0 := by simpa using FiniteEntropy₂.H_le_log_card fun _ : FiniteVariables.OmI I => ()
  have mono : FiniteEntropy₂.H (fun x : FiniteVariables.OmI I => Z (extend I x)) ≤ FiniteEntropy₂.H fun x : FiniteVariables.OmI I => (Z (extend I x), ()) :=
    FiniteEntropy₂.H_le_of_fun fun _ _ => congrArg Prod.fst
  rw [FiniteVariables.entropy_eq_finiteEntropy_extend hI, FiniteVariables.prob_eq_finite_prob_extend hI (· ≠ c₀)]
  rw [FiniteEntropy₂.condH] at fano
  linarith

end AbcFoundations.JetTheory
