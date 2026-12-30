module

public import AbcConjecture.Foundations.Tiling.IntrinsicWords.NormalForm
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Distance

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal AbcFoundations.LenDist
noncomputable section
namespace AbcFoundations.Tiling.IntrinsicWords
open PP PP.Sub LenDist LengthRealization
variable {C R : Type} [Preorder C] [Preorder R] {r r' : TwoSided C R} {ρ : LengthRealization r} {ρ' : LengthRealization r'}
  {ι κ₀ : Type} [Fintype ι] [Fintype κ₀] {b₀ : κ₀ → R}

private def normalFormPairs (ρ : LengthRealization r) (ρ' : LengthRealization r') (b₀ : κ₀ → R) (ι : Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | Normal ρ ρ' b₀ p.1 p.2}

private theorem closure_op {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α'] [TopologicalSpace β]
    [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ'] {s : Set (α × α')} {t : Set (β × β')}
    {u : Set (γ × γ')} (f : α → β → γ) (f' : α' → β' → γ') (hf : Continuous fun p : α × β => f p.1 p.2)
    (hf' : Continuous fun p : α' × β' => f' p.1 p.2) {a a' b b'} (ha : (a, a') ∈ closure s)
    (hb : (b, b') ∈ closure t) (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun (p : α × α') (q : β × β') => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h

section ops
variable {M : Len.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem continuous_map_sup (L : M.toPP.Sub κ) :
    Continuous fun p : M.toPP.Sub ι × M.toPP.Sub ι => p.1.map t ⊔ L :=
  continuous_of_rel_le₂ fun _ _ _ _ => le_add_right ((M.rel_sup_le _ _ _).trans (M.rel_map_le t _ _))
private theorem continuous_inf_comap : Continuous fun p : M.toPP.Sub ι × M.toPP.Sub κ => p.1 ⊓ p.2.comap t :=
  continuous_of_rel_le₂ fun _ _ _ _ => (M.rel_inf_inf_le _ _ _ _).trans (add_le_add le_rfl (M.rel_comap_le t _ _))
end ops

private theorem mem_closure {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : RealizationWordCorrespondence ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (normalFormPairs ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (Normal.mk (.mk a b q p) m)
  | sup _ _ ihA ihB =>
    exact closure_op (· ⊔ ·) (· ⊔ ·) LenDist.continuous_sup LenDist.continuous_sup
      ihA ihB fun _ h _ h' => Normal.sup h h'
  | inf _ _ ihA ihB =>
    exact closure_op (· ⊓ ·) (· ⊓ ·) LenDist.continuous_inf LenDist.continuous_inf
      ihA ihB fun _ h _ h' => Normal.inf h h'
  | @map ι κ _ _ t _ _ _ ih =>
    exact closure_op (fun A _ : ρ.Sub ι => A.map t ⊔ (ρ.low b₀).pow κ)
      (fun A _ : ρ'.Sub ι => A.map t ⊔ (ρ'.low b₀).pow κ) (continuous_map_sup t ((ρ.low b₀).pow κ))
      (continuous_map_sup t ((ρ'.low b₀).pow κ)) ih ih fun _ h _ _ => Normal.map t h
  | @comap ι κ _ _ t _ _ _ _ _ _ ihA ihB =>
    exact closure_op (fun (A : ρ.Sub ι) (B : ρ.Sub κ) => A ⊓ B.comap t)
      (fun (A : ρ'.Sub ι) (B : ρ'.Sub κ) => A ⊓ B.comap t) (continuous_inf_comap t) (continuous_inf_comap t)
      ihA ihB fun _ h _ h' => Normal.comap t h h'
  | lim _ lim lim' ih =>
    exact isClosed_closure.mem_of_tendsto ((tendsto_iff.2 lim).prodMk_nhds (tendsto_iff.2 lim')) (.of_forall ih)

theorem rel_eq_mul_rel_of_corr {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
    (m : Matrix κ ι ℚ), r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : RealizationWordCorrespondence ρ ρ' b₀ ι A A') (hB : RealizationWordCorrespondence ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have closed : IsClosed {p : (ρ.Sub ι × ρ'.Sub ι) × ρ.Sub ι × ρ'.Sub ι |
      ρ'.M.rel p.1.2 p.2.2 = c * ρ.M.rel p.1.1 p.2.1} :=
    isClosed_eq (continuous_rel.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (continuous_rel.comp (continuous_fst.fst.prodMk continuous_snd.fst)))
  have mem : ((A, A'), (B, B')) ∈ closure (normalFormPairs ρ ρ' b₀ ι ×ˢ normalFormPairs ρ ρ' b₀ ι) := by
    rw [closure_prod_eq]
    exact ⟨mem_closure hA, mem_closure hB⟩
  exact closed.closure_subset_iff.2 (fun _ h => Normal.rel_eq hN h.1 h.2) mem

end AbcFoundations.Tiling.IntrinsicWords
