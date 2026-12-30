module

public import AbcConjecture.Foundations.JetTheory.Jets
import AbcConjecture.Foundations.JetTheory.ModelPullback.Pullback
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.LengthPreservingMaps

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

structure Core {K : Type} [Field K] (W : LeveledPartitionPartyModel K) where
  W' : LeveledPartitionPartyModel K
  dense : W'.IsDense
  φ : W'.M.toPP.Hom W.M.toPP
  lg : ∀ (ι : Type) [Fintype ι] (S : W'.M.Sub ι), FiniteLengthSystem.lg (M := W.M) (φ.app ι S) = FiniteLengthSystem.lg S
  range : ∀ (ι : Type) [Fintype ι] (S : W.M.Sub ι), S ∈ Set.range (φ.app ι) ↔ S ∈ W.M.WordClosure W.steps ι
  F : ∀ x : LeveledPartitionParty Name, x.Plus → FiniteLengthSystem.mapFiltration₂ φ (lg Unit) (W'.F x) = W.F x
  g : ∀ (g : Ren) (y : W'.M.F), FiniteLengthSystem.mapFiltration₂ φ (lg Unit) (g • y) = g • FiniteLengthSystem.mapFiltration₂ φ (lg Unit) y
attribute [instance] Core.dense

theorem exists_core {K : Type} [Field K] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (W : LeveledPartitionPartyModel K) : Nonempty (Core W) := by
  obtain ⟨b, range⟩ := exists_below W
  exact ⟨{ W' := b.model
           dense := ⟨fun ι _ => b.cl_eq_univ fun S => (range ι).le ⟨S, rfl⟩, hK⟩
           φ := b.φ
           lg := b.keeps
           range := fun ι _ S => by rw [← range]; rfl
           F := b.map_F
           g := b.map_smul }⟩

namespace Core
section Field
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} (c : Core W) {Γ : Type}
def inc (y : c.W'.M.F) : W.M.F := FiniteLengthSystem.mapFiltration₂ c.φ (c.lg Unit) y
theorem isometry_inc : Isometry c.inc := FiniteLengthSystem.isometry_mapFiltration₂ _ _
theorem inc_box (x y : c.W'.M.F) : c.inc (x ⊞₂ y) = c.inc x ⊞₂ c.inc y := FiniteLengthSystem.mapFiltration_box _ _ x y
theorem inc_smul (t : ℝ≥0) (x : c.W'.M.F) : c.inc (t • x) = t • c.inc x := FiniteLengthSystem.mapFiltration_smul₂ _ _ t x
theorem inc_zero : c.inc 0 = 0 := FiniteLengthSystem.mapFiltration_zero₂ _ _
theorem inner_norm_inclusion (x y : c.W'.M.F) : ip (c.inc x) (c.inc y) = ip x y ∧ nrm (c.inc x) = nrm x :=
  ⟨FiniteLengthSystem.product_mapF _ _ x y, by rw [nrm, ← c.inc_zero, c.isometry_inc.dist_eq, nrm]⟩
theorem inc_law (x : c.W'.M.F) : (c.inc x).law = x.law ∧ (c.inc x).mean = x.mean :=
  ⟨FiniteLengthSystem.law_mapFiltration _ _ x, FiniteLengthSystem.mean_mapFiltration₃ _ _ x⟩
theorem inc_g (g : Ren) (x : c.W'.M.F) : c.inc (g • x) = g • c.inc x := c.g g x
theorem inclusion_clip (A : ℝ≥0) (x : c.W'.M.F) : c.inc (x.clip A) = (c.inc x).clip A := FiniteLengthSystem.mapFiltration_clip _ _ A x
theorem inclusion_variableFiltration {Z : NameSampleSpace → Γ} (h : Loc Z) : c.inc (FZ c.W' Z) = FZ W Z := c.F _ (plus_F h)
theorem range_inc (y : W.M.F) : y ∈ Set.range c.inc ↔ HasWordLimitSteps W y := by
  refine ⟨?_, fun h => FiniteLengthSystem.exists_mapFiltration_eq _ _ fun t => (c.range Unit _).2 (h t)⟩
  rintro ⟨x, rfl⟩ t
  exact (c.range Unit _).1 ⟨x.step t, rfl⟩
theorem fix_inc (Z : NameSampleSpace → Γ) (x : c.W'.M.F) : Fix Z (c.inc x) ↔ Fix Z x :=
  forall₂_congr fun g _ => by rw [← c.inc_g, c.isometry_inc.injective.eq_iff]
private theorem inc_dist (x y : c.W'.M.F) : dist (c.inc x) (c.inc y) = dist x y := c.isometry_inc.dist_eq x y
end Field
variable {p : ℕ} [Fact p.Prime] {W : ResData p} (c : Core W)
private theorem fixed_iff_exists_core {Γ : Type} {Z : NameSampleSpace → Γ} {y : W.M.F} : FixX W Z y ↔ ∃ x, FixX c.W' Z x ∧ c.inc x = y := by
  constructor
  · rintro ⟨hX, hZ⟩
    obtain ⟨x, rfl⟩ := (c.range_inc y).2 hX
    exact ⟨x, ⟨fun t => (c.dense.dense Unit).ge trivial, (c.fix_inc Z x).1 hZ⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(c.range_inc _).1 ⟨x, rfl⟩, (c.fix_inc Z x).2 hx.2⟩
private def incJets [NeZero p] {n η Λ} (𝒥 : Jets c.W' n η Λ) : Jets W n η Λ where
  comb E a := c.inc (𝒥.comb E a)
  comb_add E a b h := by rw [𝒥.comb_add E a b h, c.inc_box]
  comb_smul E t a h := by rw [𝒥.comb_smul E t a h, c.inc_smul]
  gram E a b h := by rw [(c.inner_norm_inclusion _ _).1, 𝒥.gram E a b h]
  sub E i a h h0 := by rw [𝒥.sub E i a h h0]
  equi E a g h := by rw [← c.inc_g, 𝒥.equi E a g h]
  modp E E' a h h' hd := by rw [𝒥.modp E E' a h h' hd]
  shear E a α γ β χ i hne h hl := by rw [𝒥.shear E a α γ β χ i hne h hl]
  shift_invariant E Z κ a ϱ h hZ hϱ := by
    rw [← c.inclusion_variableFiltration hZ.2.1, ← c.inc_smul, ← c.inc_box, ← c.inc_box, 𝒥.shift_invariant E Z κ a ϱ h hZ hϱ]
  mass E a h := by rw [← c.inclusion_variableFiltration h.1, (c.inner_norm_inclusion _ _).1, 𝒥.mass E a h]
  mass' E Z a h hZ := by rw [← c.inclusion_variableFiltration (h.1.pair hZ.2.1), (c.inner_norm_inclusion _ _).1, 𝒥.mass' E Z a h hZ]
  inX E a _ := (c.range_inc _).1 ⟨_, rfl⟩
  prod E Z a b y y' h hZ hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.fixed_iff_exists_core.1 hy
    obtain ⟨x', hx', rfl⟩ := c.fixed_iff_exists_core.1 hy'
    rw [← c.inc_box, ← c.inc_box, c.inc_dist, c.inc_dist, c.inc_dist, 𝒥.prod E Z a b x x' h hZ hx hx']
  pos E Z a y h hZ hy := by
    obtain ⟨x, hx, rfl⟩ := c.fixed_iff_exists_core.1 hy
    rw [(c.inner_norm_inclusion _ _).1]
    exact 𝒥.pos E Z a x h hZ hx
  moment E a k h := by
    rw [(c.inc_law _).1, (c.inner_norm_inclusion _ 0).2]
    exact 𝒥.moment E a k h
  modulusOfContinuity E E' a ϱ h h' hϱ := by
    rw [c.inc_dist]
    exact 𝒥.modulusOfContinuity E E' a ϱ h h' hϱ
  mean E a h := by rw [(c.inc_law _).2, 𝒥.mean E a h]
  unit E a β h := by rw [𝒥.unit E a β h]
private theorem incJets_Phi [NeZero p] {n η Λ} (𝒥 : Jets c.W' n η Λ) (l j E₁ E₂ s) :
    (c.incJets 𝒥).Phi l j E₁ E₂ s = c.inc (𝒥.Phi l j E₁ E₂ s) := rfl
theorem exists_jets [NeZero p] {n η Λ} (𝒥 : Jets c.W' n η Λ) (h : 𝒥.CurveNorms) : ∃ 𝒥' : Jets W n η Λ, 𝒥'.CurveNorms ∧
    ∀ {σ : Type} [Fintype σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a, 𝒥'.comb E a = c.inc (𝒥.comb E a) := by
  refine ⟨c.incJets 𝒥, fun l j E₁ E₂ N s hE hN => ?_, fun _ _ => rfl⟩
  have hom := hInf_hom p (N.map (rat p))
    (fun v => (lo η l).toNNReal • 𝒥.Phi l j E₁ E₂ (Function.invFun (rat p) v)) (rat p s) c.φ (c.lg Unit)
  change hInf p _ (fun v => c.inc _) _ = c.inc _ at hom
  simp only [c.incJets_Phi, ← c.inc_smul, hom, c.inc_dist, (c.inner_norm_inclusion _ 0).2]
  exact h l j E₁ E₂ N s hE hN
end Core

end AbcFoundations.JetTheory
