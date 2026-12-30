import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.ModulusStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

namespace ModulusReduceOf

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n} {κ : ℝ}

theorem dist_single_le (rule : IsFrameRule ζ ξ κ) {l : ℝ≥0} (one : OneRowModulus ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p))
    (hZ : Unif fun ω α => Z α ω) (hZ' : Unif fun ω α => Z' α ω) (hw : IsFrame w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(JetTheory.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have carried : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have hne : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne hne 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) = (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : IsFrame (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ hZ hw carried, rule.sub Z' w i _ hZ' hw carried, restrict]
  exact one Z Z' _ x.2 hZ hZ' frame

theorem point_zero (rule : IsFrameRule ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (hY : Unif fun ω α => Y α ω) (hw : IsFrame w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [_root_.smul_zero] at h

theorem dist_le (rule : IsFrameRule ζ ξ κ) {l : ℝ≥0} (one : OneRowModulus ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (a : σ × Fin n → ℝ≥0)
    (hZ : Unif fun ω α => Z α ω) (hZ' : Unif fun ω α => Z' α ω) (hw : IsFrame w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α, √(JetTheory.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(JetTheory.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, point_zero rule Z w hZ hw, point_zero rule Z' w hZ' hw, HCone.dist_smul]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ hZ hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ hZ hw, rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (HCone.dist_box _ _ _ _).trans ?_
      rw [HCone.dist_smul]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤ a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (dist_single_le rule one Z Z' w hZ hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ

end ModulusReduceOf

theorem modulusReduceOf : ModulusReduceOf := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a hZ hZ' hw
  exact ModulusReduceOf.dist_le rule one Z Z' w a hZ hZ' hw

end AbcNumberFields.DegreeFree.Continued.Frames
