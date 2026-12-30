import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.LawsStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Near ofUnit Lvl)

namespace TeichUnitBaseOf

variable {p : ℕ} [Fact p.Prime]

def partialDiagonal {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (JetTheory.Kb p)ˣ) : Matrix σ σ (Witt p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : JetTheory.Kb p) else 1

theorem partialDiagonal_empty {σ : Type} [DecidableEq σ] (t : σ → (JetTheory.Kb p)ˣ) :
    partialDiagonal ∅ t = 1 := by
  simp [partialDiagonal]

theorem partialDiagonal_univ {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (JetTheory.Kb p)ˣ) :
    partialDiagonal Finset.univ t = Matrix.diagonal fun α => WittVector.teichmuller p (t α : JetTheory.Kb p) := by
  simp [partialDiagonal]

theorem partialDiagonal_insert [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ} (hβ : β ∉ s)
    (t : σ → (JetTheory.Kb p)ˣ) : partialDiagonal (insert β s) t = scaleColumn β (t β) (partialDiagonal s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [partialDiagonal, scaleColumn, hβ]
    · simp [partialDiagonal, scaleColumn, Matrix.diagonal_apply_ne _ hα]
  · simp [partialDiagonal, scaleColumn, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem isFrame_partialDiagonal [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) (t : σ → (JetTheory.Kb p)ˣ) :
    IsFrame (partialDiagonal s t) := by
  let u : σ → (JetTheory.Kb p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (partialDiagonal s t α l).coeff 0) = u • fun α => Pi.basisFun (JetTheory.Kb p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [partialDiagonal, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [partialDiagonal, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold IsFrame
  rw [e]
  exact (Pi.basisFun (JetTheory.Kb p) σ).linearIndependent.units_smul u

theorem eq_of_tendsNear (lim : NearLimit) {M : FiniteLengthSystem.{0} (JetTheory.Kb p)} (N : Lvl M) {y z : M.F} (hy : N.Keeps y)
    (s : ℕ → (JetTheory.Kb p)ˣ) (h : TendsNear p (fun D => ofUnit (N.tor p D (s D)) • y) z) : z = y := by
  have fix : (fun D => ofUnit (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => AbcFoundations.WittJets.unit_smul_eq fun a => Lvl.stab_fn (hy a) _
  rw [fix] at h
  have const : TendsNear p (fun _ => y) y := ⟨0, .of_forall fun _ => Near.refl y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end TeichUnitBaseOf

open TeichUnitBaseOf in
theorem teichUnitBaseOf : TeichUnitBaseOf := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (partialDiagonal s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [partialDiagonal_empty]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, hkeep, htor⟩ := hR.torus E β hE
      have h := htor (partialDiagonal s t) a (t β) (isFrame_partialDiagonal s t)
      beta_reduce at h hkeep
      rw [ih, ← partialDiagonal_insert hβ] at h
      exact eq_of_tendsNear lim N (hkeep a) _ h
  simpa [partialDiagonal_univ] using key Finset.univ

end AbcNumberFields.DegreeFree.Continued.Frames
