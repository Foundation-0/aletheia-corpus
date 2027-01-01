import Foundations.BlendCuts

/-! The right input to a hull consists of fragments, and has
available both coordinate projections from any larger fragment. -/
namespace UniversalDet.Foundations.Blend
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}

def Slice (x t z : Z) := (∀ a ∈ z, a ∈ x ∧ a ∈ t) ∧ ∀ a ∈ x, a ∈ t → a ∈ z

theorem slice_iff : Slice x t z ↔ z = x ∩ t := by
  constructor
  · rintro ⟨h,k⟩
    ext a
    exact ⟨fun r => mem_inter.mpr (h _ r),fun r => k _ (mem_inter.mp r).1 (mem_inter.mp r).2⟩
  rintro rfl
  exact ⟨fun _ h => mem_inter.mp h,fun _ h k => mem_inter.mpr ⟨h,k⟩⟩

theorem slice_code (x t z : ι) :
    Expressible (fun _ r => Slice (r x) (r t) (r z)) := by unfold Slice; firstOrder

def pieces (U J σ : Z) := U.sep fun z => ∃ t ∈ J, Slice σ t z

theorem Cuts.piece (c : Cuts M U J) (h : σ ∈ M) (k : t ∈ J) :
    σ ∩ t ∈ pieces U J σ :=
  mem_sep.mpr ⟨c.inter _ h _ k,_,k,slice_iff.mpr rfl⟩

theorem Cuts.pieces_nonempty (c : Cuts M U J) (h : σ ∈ M) :
    (pieces U J σ).Nonempty := by
  obtain ⟨_,i,_⟩ := c.cover _ c.levels.empty _ c.levels.empty
  exact ⟨_,c.piece h i⟩

theorem Cuts.pieces_count (c : Cuts M U J) (m : ModelsZF M) (h : σ ∈ M) :
    pieces U J σ ∈ CountableIn M U := by
  have hj := (countable_parts c.count).1
  have hu := c.levels.member
  have e : Expressible (fun _ (r : Option (Fin 2) → Z) =>
      ∃ t ∈ r (some 0), Slice (r (some 1)) t (r none)) := by
    apply Expressible.bounded
    apply slice_code
  have v : InModel M ![J,σ] := by intro i; fin_cases i; exact hj; exact h
  have a : pieces U J σ ∈ M := e.sep m hu _ v
  refine count_of_lists m a (by unfold pieces; exact sep_subset)
    ((lists_of_count m c.count).chain ?_ m m.omega_mem hj a)
  let G := filterPairs (prod J U) (Slice σ)
  have b : G ∈ M := by
    apply Tower.table_mem m (m.product hj hu) ![σ] (by intro i; fin_cases i; exact h) _ _
      (slice_code (some (some (some 0))) (some none) none)
    exact fun _ _ _ _ _ _ => Iff.rfl
  refine ⟨G,b,fun {_ _ _} i j => (slice_iff.mp (pair_filterPairs.mp i).2).trans
    (slice_iff.mp (pair_filterPairs.mp j).2).symm,?_⟩
  intro z hz
  obtain ⟨i,_,j,k⟩ := mem_sep.mp hz
  exact ⟨_,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,i⟩,k⟩⟩

def Restricts (U J Γ : Z) := ∀ t ∈ J, ∃ f ∈ Γ, ∀ x ∈ U, Tower.Link f x x (x ∩ t)

theorem Room.restricts (ρ : Room M U W) (c : Cuts M U J) :
    HoldsClub M W (fun a => J ⊆ a → Restricts U J (a ∩ ops M U)) := by
  let L : Rule3 (Fin 1) := fun _ r t _ f =>
    ∀ x ∈ r 0, ∀ z ∈ r 0, Tower.Link f x x z → Slice x t z
  have d : Described3 L := by
    intro β r x y z
    unfold L
    iterate 2 apply Expressible.boundedAll
    apply Expressible.impl (Tower.link_code _ _ _ _)
    apply slice_code
  apply (ρ.select d (v := fun _ => U) (fun _ => ρ.ground)).mono
  intro a _ q s t ht
  let T : Rule3 (Fin 1) := fun _ r x _ z => Slice x (r 0) z
  have u := ρ.ground
  have m := ρ.model
  have e : Described3 T := by intro β r x y z; exact slice_code x (r 0) z
  have h : InModel M (fun _ : Fin 1 => t) :=
    fun _ => m.1.trans _ (countable_parts c.count).1 ht
  obtain ⟨_,f,p⟩ := binary m u u e h (fun _ x _ _ =>
    ⟨_,c.inter _ (m.1.trans _ u x) _ ht,slice_iff.mpr rfl⟩)
  obtain ⟨_,g,b⟩ := q _ (s ht) _ (s ht) ⟨_,f,fun _ i _ _ l => p _ i _ i _ l⟩
  refine ⟨_,g,?_⟩
  intro x hx
  obtain ⟨_,k,l⟩ := value (mem_inter.mp g).2 hx hx
  exact slice_iff.mp (b _ hx _ k l) ▸ l

theorem Cuts.pack (c : Cuts M U J) (r : Restricts U J Γ) (h : σ ∈ M) :
    Packs Γ (pieces U J σ) := by
  have l {t v} (i : t ∈ J) (j : v ∈ J) (s : t ⊆ v) :
      ∃ f ∈ Γ, Tower.Link f (σ ∩ v) (σ ∩ v) (σ ∩ t) := by
    obtain ⟨_,k,b⟩ := r _ i
    exact ⟨_,k,trace_trace s ▸ b _ (c.inter _ h _ j)⟩
  intro x hx y hy
  obtain ⟨_,_,i,p⟩ := mem_sep.mp hx
  obtain ⟨_,_,j,q⟩ := mem_sep.mp hy
  obtain ⟨_,a,s,t⟩ := c.upper _ i _ j
  rw [slice_iff.mp p,slice_iff.mp q]
  exact ⟨_,c.piece h a,l i a s,l j a t⟩

end
end UniversalDet.Foundations.Blend
