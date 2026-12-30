import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.UnitStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.ShearLaw
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.RowOperations
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.StandardTeichmullerScaling
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.TeichmullerScaling

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace AbcNumberFields.DegreeFree.Continued.Frames

open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Near ofUnit Lvl)

namespace TeichShearBaseOf

variable {p : ℕ} [Fact p.Prime]

open ShearOf

theorem shearMatrix_zero {σ : Type} [DecidableEq σ] (α γ : σ) : shearMatrix α γ (0 : Witt p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [shearMatrix, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [shearMatrix, Matrix.updateRow_ne hk]

theorem shearMatrix_mul_diagonal {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ)
    (t : (JetTheory.Kb p)ˣ) :
    shearMatrix α γ ((p : Witt p) ^ i) * Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : JetTheory.Kb p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : JetTheory.Kb p))) *
        shearMatrix α γ ((p : Witt p) ^ i * WittVector.teichmuller p (t : JetTheory.Kb p)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : k = α
  · subst hk
    by_cases hl : l = γ
    · subst hl
      simp [shearMatrix, h, mul_comm]
    · simp [shearMatrix, Pi.single_apply, hl, h]
  · simp [shearMatrix, Matrix.updateRow_ne hk, Matrix.one_apply, Function.update_apply]
    split_ifs <;> simp_all

theorem map_shearMatrix {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (shearMatrix α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → Witt p) = shearMatrix α γ ((p : Witt p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [shearMatrix, Pi.single_apply]
  · simp [shearMatrix, Matrix.updateRow_ne hk, Matrix.one_apply]

omit [Fact p.Prime] in
theorem sum_shearMatrix {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → NameSampleSpace → ZMod (p ^ n)) :
    (fun k ω => ∑ β, ((shearMatrix α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [shearMatrix, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [shearMatrix, Matrix.one_apply, hk]

theorem unif_update_shear {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] {E : σ → NameSampleSpace → ZMod q}
    (hE : Unif fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) :
    Unif fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
  let f : (σ → ZMod q) ≃ (σ → ZMod q) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk]
      right_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk] }
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k => E k ω := by
    funext ω k
    by_cases hk : k = α
    · subst hk
      simp [f]
    · simp [f, hk]
  rw [e]
  exact hE.comp (JetTheory.balanced_equiv f)

end TeichShearBaseOf

open TeichShearBaseOf ShearOf in
theorem teichShearBaseOf : TeichShearBaseOf := by
  intro lim hRM hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t hne hE hlev
  show ξ E (shearMatrix α γ ((p : Witt p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : Witt p, IsFrame (shearMatrix α γ c) := fun c =>
    RowMoveOf.isFrame_of_isUnit_det _ (by rw [det_shearMatrix hne]; exact isUnit_one)
  have hU := unif_update_shear hE hne ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := sum_shearMatrix (p := p) hne i E
  have int : ξ E (shearMatrix α γ ((p : Witt p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → NameSampleSpace → ZMod (p ^ n) => Unif fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (shearMatrix α γ ((p : ℤ) ^ i)) 1 a hE hU' (RowMoveOf.isFrame_of_isUnit_det 1 (by simp))
    have e : 1 * (shearMatrix α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → Witt p) = shearMatrix α γ ((p : Witt p) ^ i) := by
      rw [Matrix.one_mul, map_shearMatrix]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans (hR.shear E a α γ i 1 hne hE hlev)
  by_cases ht : t = 0
  · subst ht
    have e : shearMatrix α γ ((p : Witt p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, shearMatrix_zero]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (JetTheory.Kb p)ˣ := Units.mk0 t ht
  have tu : WittVector.teichmuller p t = WittVector.teichmuller p (u : JetTheory.Kb p) := rfl
  have diag : ∀ E' : σ → NameSampleSpace → ZMod (p ^ n), Unif (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : JetTheory.Kb p)))) a = ζ E' a := by
    intro E' hE'
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a (Function.update (1 : σ → (JetTheory.Kb p)ˣ) γ u) hE'
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (JetTheory.Kb p)ˣ) γ u k : (JetTheory.Kb p)ˣ) : JetTheory.Kb p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : JetTheory.Kb p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := hRM lim p W n ζ ξ κ hn hp hex hR hT _ a (MovesScalingOf.isUnit_det_diagonal γ u) diag E _ hE
    (frame ((p : Witt p) ^ i * WittVector.teichmuller p (u : JetTheory.Kb p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : JetTheory.Kb p))) *
      shearMatrix α γ ((p : Witt p) ^ i * WittVector.teichmuller p (u : JetTheory.Kb p)) =
      scaleColumn γ u (shearMatrix α γ ((p : Witt p) ^ i)) := by
    rw [← shearMatrix_mul_diagonal hne i u, MovesScalingOf.mul_diagonal_eq_scaleColumn]
  obtain ⟨N, keep, tor⟩ := hR.torus E γ hE
  have h := tor (shearMatrix α γ ((p : Witt p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [tu]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| TeichUnitBaseOf.eq_of_tendsNear lim N (keep a) _ h

end AbcNumberFields.DegreeFree.Continued.Frames
