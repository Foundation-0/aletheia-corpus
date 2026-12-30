module

public import AbcConjecture.Foundations.Tiling.TwoSidedRank
import AbcConjecture.Foundations.Tiling.IntrinsicWords.RankFunctions
import AbcConjecture.Foundations.Tiling.IntrinsicWords.SubmoduleInterval
import AbcConjecture.Foundations.Tiling.IntrinsicWords.ProportionalLengths
import AbcConjecture.Foundations.Tiling.IntrinsicWords.RayCuts

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

namespace TwoSided
variable {C R : Type} [Preorder C] [Preorder R] (r : TwoSided C R)
  {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem reindex (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m := IntrinsicWords.reindex r b a m e f
theorem le_sum_one (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) ≤ ∑ k, ∑ i, r.one (b k) (a i) := IntrinsicWords.le_sum_one r b a m
theorem exists_ultrafilter_limit {S : Type} (𝒰 : Ultrafilter S) (r : S → TwoSided C R)
    (h : ∀ b a, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (r σ).one b a ≤ B) :
    ∃ r' : TwoSided C R, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) := IntrinsicWords.exists_twoSided_ultrafilter_limit 𝒰 r h
end TwoSided

theorem TwoSided.Shifts.flip {C R : Type} {r : HeightedRankFunction C R} (h : r.Shifts) : r.flip.Shifts := by
  have neg_up : ∀ {T ι : Type} (c : ℝ) (a : ι → Tag T), Tag.neg ∘ Tag.up c ∘ a = Tag.up (-c) ∘ Tag.neg ∘ a :=
    fun c a => funext fun i => Tag.ext rfl (neg_add _ _)
  refine ⟨fun b a m c => ?_, fun b a m c => ?_⟩
  · rw [r.flip_N, r.flip_N, neg_up, h.row, neg_neg]
  · rw [r.flip_N, r.flip_N, neg_up, h.col]

section len
variable (M : Len.{0} ℚ) {ι : Type} [Fintype ι]

structure Window (A B : M.toPP.Sub Unit) where
  N : FiniteLengthSystem.{0} ℚ
  read : ∀ (ι : Type) [Fintype ι], M.toPP.Sub ι →o N.Sub ι
  surj : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), ∃ S', B.pow ι ≤ S' ∧ S' ≤ A.pow ι ∧ read ι S' = S
  rel_read : ∀ (ι : Type) [Fintype ι] (S T : M.toPP.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    N.rel (read ι S) (read ι T) = M.rel S T
  read_top : ∀ (ι : Type) [Fintype ι], read ι (A.pow ι) = ⊤
  read_bot : ∀ (ι : Type) [Fintype ι], read ι (B.pow ι) = ⊥
  read_sup : ∀ (ι : Type) [Fintype ι] (S T : M.toPP.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    read ι (S ⊔ T) = read ι S ⊔ read ι T
  read_inf : ∀ (ι : Type) [Fintype ι] (S T : M.toPP.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    read ι (S ⊓ T) = read ι S ⊓ read ι T
  read_map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (S : M.toPP.Sub ι), B.pow ι ≤ S →
    S ≤ A.pow ι → read κ (S.map t ⊔ B.pow κ) = (read ι S).map t
  read_comap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (T : M.toPP.Sub κ), B.pow κ ≤ T →
    T ≤ A.pow κ → read ι (A.pow ι ⊓ T.comap t) = (read κ T).comap t

open IntrinsicWords in
theorem exists_window (A B : M.toPP.Sub Unit) (h : B ≤ A) (hfin : M.rel A B ≠ ∞) : Nonempty (Window M A B) :=
  ⟨{ N := M.sq A B h hfin
     read ι _ := read h hfin ι
     surj _ _ S := ⟨above S, pow_le_above S, above_le_pow S, read_above S⟩
     rel_read _ _ S T hS hS' hT hT' := by rw [rel_above, above_read hS hS', above_read hT hT']
     read_top _ _ := read_eq above_top
     read_bot _ _ := read_eq above_bot
     read_sup _ _ S T hS hS' hT hT' := read_eq (by rw [above_sup, above_read hS hS', above_read hT hT'])
     read_inf _ _ S T hS hS' hT hT' := read_eq (by rw [above_inf, above_read hS hS', above_read hT hT'])
     read_map t S hS hS' := read_eq (by rw [above_map, above_read hS hS'])
     read_comap t T hT hT' := read_eq (by rw [above_comap, above_read hT hT', inf_comm]) }⟩
end len

namespace LengthRealization
variable {C R : Type} [Preorder C] [Preorder R] {r r' : TwoSided C R} (ρ : LengthRealization r)
  {ι κ μ ν κ₀ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype κ₀]

theorem rel_high_low (a : ι → C) (b : κ → R) : ρ.M.rel (ρ.high a) (ρ.low b) = ENNReal.ofReal (r.ones b a) :=
  (IntrinsicWords.rel_high_low ρ a b).trans ENNReal.ofReal_coe_nnreal.symm
theorem rel_one (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = ENNReal.ofReal (r.one b a) :=
  (IntrinsicWords.rel_one ρ a b).trans ENNReal.ofReal_coe_nnreal.symm
theorem RealizationWordCorrespondence.rel_eq {ρ : LengthRealization r} {ρ' : LengthRealization r'} {b₀ : κ₀ → R} {c : ℝ≥0}
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : RealizationWordCorrespondence ρ ρ' b₀ ι A A') (hB : RealizationWordCorrespondence ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B :=
  IntrinsicWords.rel_eq_mul_rel_of_corr hN hA hB
end LengthRealization

namespace LengthRealization
variable {C R : Type} {r r' : HeightedRankFunction C R} (ρ : LengthRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem le_of_belowC {u u₀ : C} (h : r.BelowC u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := IntrinsicWords.le_of_belowC ρ h c b
theorem le_of_belowR {τ t₀ : R} (h : r.BelowR τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := IntrinsicWords.le_of_belowR ρ h c a
theorem isGLB_cut (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.cut k₀ γ c b) := IntrinsicWords.isGLB_cut ρ k₀ γ c b
theorem cut_approx (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.cut k₀ γ c b) ≤ ε := IntrinsicWords.cut_approx ρ k₀ γ c b hε
theorem cut_mono (k₀ : Tag R) (γ : ℝ → C) {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.cut k₀ γ c b ≤ ρ.cut k₀ γ c' b' := IntrinsicWords.cut_mono ρ k₀ γ hc hb
theorem cut_left (h : r.Shifts) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ b' < b, A = ρ.cut k₀ γ c b'} (ρ.cut k₀ γ c b) := IntrinsicWords.cut_left ρ k₀ γ c b h
theorem realizationWordCorrespondence_cut (ρ' : LengthRealization r') (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    RealizationWordCorrespondence ρ ρ' (fun _ : Unit => k₀) Unit (ρ.cut k₀ γ c b) (ρ'.cut k₀ γ c b) := IntrinsicWords.corr_cut_cut ρ k₀ γ c b ρ'
end LengthRealization
end AbcFoundations.Tiling
