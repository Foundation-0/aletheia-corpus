import AbcConjecture.NumberFields.LiouvilleRule.Defs
import AbcConjecture.Foundations.WittJets.LiouvillePoints.BlockFrames.Basic

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.G
open AbcFoundations AbcFoundations.Heights

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem fr_zero (Z : BlockVariableName dep → IntVariableSeq) : fr dep (0 : ι → IntegerSeq) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [fr]

def framePartial (s : Finset (Blk dep)) (y : ι → IntegerSeq) (Z : BlockVariableName dep → IntVariableSeq) : BlockVariableName dep → IntVariableSeq
  | (β, false) => if β ∈ s then Z (β, false) + y (Blk.l β) • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem framePartial_empty (y : ι → IntegerSeq) (Z : BlockVariableName dep → IntVariableSeq) : framePartial ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [framePartial]

theorem framePartial_univ (y : ι → IntegerSeq) (Z : BlockVariableName dep → IntVariableSeq) : framePartial Finset.univ y Z = fr dep y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [framePartial, fr]

theorem framePartial_insert {s : Finset (Blk dep)} {β : Blk dep} (hβ : β ∉ s) (y : ι → IntegerSeq) (Z : BlockVariableName dep → IntVariableSeq) :
    framePartial (insert β s) y Z = ShearWords.shear (β, false) (β, true) (y (Blk.l β)) (framePartial s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [framePartial, ShearWords.shear, hγ, hβ]
    · simp [framePartial, ShearWords.shear, hγ]
  · simp [framePartial, ShearWords.shear]

theorem fr_induction {P : (BlockVariableName dep → IntVariableSeq) → Prop} {y : ι → IntegerSeq} {Z : BlockVariableName dep → IntVariableSeq} (base : P Z)
    (step : ∀ V β, P V → P (ShearWords.shear (β, false) (β, true) (y (Blk.l β)) V)) : P (fr dep y Z) := by
  rw [← framePartial_univ]
  induction (Finset.univ : Finset (Blk dep)) using Finset.induction_on with
  | empty => rwa [framePartial_empty]
  | insert β s hβ ih => exact framePartial_insert hβ y Z ▸ step _ β ih

def frameHom {A : Type} [CommRing A] (y : ι → A) : (BlockVariableName dep → A) →+ (BlockVariableName dep → A) where
  toFun := fr dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [fr]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [fr, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem frHom_surjective {A : Type} [CommRing A] (y : ι → A) : Function.Surjective (frameHom (dep := dep) y) := fun v =>
  ⟨fr dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [frameHom, fr]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem j_lt (hd : ∀ l, dep l ≤ n) (β : Blk dep) : Blk.j β < n := lt_of_lt_of_le β.2 (hd _)

def levelOf (hd : ∀ l, dep l ≤ n) (β : Blk dep) : Fin n := ⟨Blk.j β, j_lt hd β⟩

def pickWeight (s t : Blk dep → ℝ≥0) (α : BlockVariableName dep) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem wt_eq_ordWt (hd : ∀ l, dep l ≤ n) (s t : Blk dep → ℝ≥0) :
    wt dep (n := n) s t = ordWt (fun α => levelOf hd α.1) (pickWeight s t) := by
  funext q
  simp [wt, ordWt, sing, levelOf, pickWeight, Fin.ext_iff]

theorem wt_false (hd : ∀ l, dep l ≤ n) (s t : Blk dep → ℝ≥0) (β : Blk dep) (j : Fin n) :
    wt dep s t ((β, false), j) = sing (levelOf hd β) (s β) j := by
  simp [wt_eq_ordWt hd, ordWt, pickWeight]

theorem wt_true (hd : ∀ l, dep l ≤ n) (s t : Blk dep → ℝ≥0) (β : Blk dep) (j : Fin n) :
    wt dep s t ((β, true), j) = sing (levelOf hd β) (t β) j := by
  simp [wt_eq_ordWt hd, ordWt, pickWeight]

theorem wt_add (s s' t t' : Blk dep → ℝ≥0) : wt dep (n := n) (s + s') (t + t') = wt dep s t + wt dep s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem wt_smul (ξ : ℝ≥0) (s t : Blk dep → ℝ≥0) : wt dep (n := n) (ξ • s) (ξ • t) = ξ • wt dep s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem wt_eq_zero (hd : ∀ l, dep l ≤ n) {s t : Blk dep → ℝ≥0} : wt dep (n := n) s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [wt_false hd, sing] using congrFun h ((β, false), levelOf hd β)
  · simpa [wt_true hd, sing] using congrFun h ((β, true), levelOf hd β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

def baseBlock (ϖ : ι) (h1 : dep ϖ = 1) : Blk dep := ⟨(ϖ, 0), show 0 < dep ϖ by omega⟩

theorem l_eq_iff {ϖ : ι} (h1 : dep ϖ = 1) {β : Blk dep} : Blk.l β = ϖ ↔ β = baseBlock ϖ h1 := by
  obtain ⟨⟨l, j⟩, hj⟩ := β
  change l = ϖ ↔ _
  constructor
  · rintro rfl
    have hj' : j < dep l := hj
    have : j = 0 := by omega
    subst this
    rfl
  · intro e
    exact congrArg (fun b : Blk dep => b.1.1) e

theorem wt_one (hd : ∀ l, dep l ≤ n) {ϖ : ι} (h1 : dep ϖ = 1) {s : Blk dep → ℝ≥0}
    (hs : ∀ β, s β = if Blk.l β = ϖ then 1 else 0) :
    wt dep (n := n) s 0 = fun p => if p.1 = (baseBlock ϖ h1, false) then sing (levelOf hd (baseBlock ϖ h1)) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = baseBlock ϖ h1 <;> simp [wt_false hd, hs, l_eq_iff h1, hβ, sing]
  · simp [wt]

end Weights

theorem small_mul {R : Regime} {X : IntVariableSeq} (h : R.HasSize X R.LogScaleSq) {u : IntegerSeq} (hu : R.Exp u)
    (h0 : R.sz (fun i => Real.log (max 1 |(u i : ℝ)|)) = 0) : R.Small (u • X) := fun ε hε => by
  refine ShearWords.below_smul h.below _ ?_
  filter_upwards [WittJets.BlockFrames.mul_exp_logScaleSq_le (WittJets.BlockFrames.tendsto_posLog_div hu) (h0.trans_lt hε),
    Regime.tendsto_J.eventually_ge_atTop 1] with i hi hJ
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hJ

end AbcNumberFields.G
