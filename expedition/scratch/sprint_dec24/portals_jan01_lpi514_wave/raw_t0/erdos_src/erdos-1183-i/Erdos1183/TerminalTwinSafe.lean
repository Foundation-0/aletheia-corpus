import Erdos1183.TerminalTwin

/-! A common local target can be lifted through two populous
incoming classes while preserving a covering cube on each side.
The cost if this fails uses spare bits in the discard estimate. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical
noncomputable section

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {σ : Scope}
variable {A g p p' P s z : ℕ} {ok : ℕ → Prop}
variable {E : Finset (Finset α)} {F B Y : Finset α}

def safe (wt : α → ℕ) (F : Finset α) (ok : ℕ → Prop) (s : ℕ) (I : Finset α) :=
  CoveredAt (inducedWeight wt F) ok s (Tree.restrict F I)

theorem unsafe_bound (hd : RunData wt E F B Y ok s A g p z)
    (hb : (traces E B).card ≤ 2^p') (hp : P*2^p' ≤ 2^p) :
    P*(E.filter fun I => ¬safe wt F ok s I).card ≤ (Tree.traces Y).card*2^A := by
  let W := (project E F).filter (fun I => ¬CoveredAt (inducedWeight wt F) ok s I)
  let V := fun Z => (fibre E Y Z).filter fun I => ¬safe wt F ok s I
  have hs : (E.filter fun I => ¬safe wt F ok s I) ⊆ (Tree.traces Y).biUnion V := by
    intro I hi
    obtain ⟨hi,hno⟩ := mem_filter.mp hi
    refine mem_biUnion.mpr ⟨Y ∩ I,?_,mem_filter.mpr ⟨mem_fibre.mpr ⟨hi,rfl⟩,hno⟩⟩
    rw [inter_comm]
    exact Tree.trace_of_ideal Y (hd.ideal _ hi)
  have hv : ∀ Z ∈ Tree.traces Y, (V Z).card ≤ W.card*2^p' := by
    intro Z _
    have hsub : V Z ⊆ E := fun _ hi => (mem_fibre.mp (mem_filter.mp hi).1).1
    exact ((hd.varies.fibre Z).sub (filter_subset _ _)).projection_count hsub hb
      (fun I hi => mem_filter.mpr ⟨mem_image_of_mem _ (hsub hi),(mem_filter.mp hi).2⟩)
  calc
    _ ≤ P*((Tree.traces Y).card*(W.card*2^p')) := Nat.mul_le_mul_left _ (union_cost hs hv)
    _ = (Tree.traces Y).card*(W.card*(P*2^p')) := by ring
    _ ≤ (Tree.traces Y).card*2^A := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left W.card hp).trans hd.discard)

omit [Fintype α] [PartialOrder α] [PartialOrder β] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem empty_lifts {U : Finset (Finset β)} {N : ℕ}
    (hu : N ≤ P*U.card) {R : Finset (Finset (α ⊕ β))}
    (hf : ∀ I ∈ E, ∀ J ∈ U, I.disjSum J ∈ R) :
    N*E.card ≤ P*R.card := by
  have hin : Function.Injective (fun p : Finset α × Finset β => p.1.disjSum p.2) :=
    fun _ _ h => Prod.ext (disjSum_inj.mp h).1 (disjSum_inj.mp h).2
  have h : (E ×ˢ U).card ≤ R.card := card_le_card_of_injOn _ (fun p hp =>
    hf _ (mem_product.mp hp).1 _ (mem_product.mp hp).2) hin.injOn
  rw [card_product] at h
  exact (Nat.mul_le_mul_right _ hu).trans ((le_of_eq (by ring)).trans (Nat.mul_le_mul_left P h))

variable {F₀ B₀ Y₀ : Finset (α ⊕ β)}

theorem Twin.common (T : Twin σ cw P)
    (hd : RunData (combined wt cw) (withCarry E β) F₀ B₀ Y₀ ok s A g p z)
    (hb : (traces (withCarry E β) B₀).card ≤ 2^p') (hp : P*2^p' ≤ 2^p) :
    (ideals β).card*E.card ≤ 2*((Tree.traces Y₀).card*2^A) ∨
      ∃ I ∈ E, (∃ J ∈ bucket cw σ.T T.lo, safe (combined wt cw) F₀ ok s (I.disjSum J)) ∧
        (∃ J ∈ bucket cw σ.T T.hi, safe (combined wt cw) F₀ ok s (I.disjSum J)) := by
  by_cases h : ∃ I ∈ E, (∃ J ∈ bucket cw σ.T T.lo,
      safe (combined wt cw) F₀ ok s (I.disjSum J)) ∧
      (∃ J ∈ bucket cw σ.T T.hi, safe (combined wt cw) F₀ ok s (I.disjSum J))
  · exact Or.inr h
  left
  let Bad := fun b => E.filter (fun I => ∀ J ∈ bucket cw σ.T b,
    ¬safe (combined wt cw) F₀ ok s (I.disjSum J))
  have subs : E ⊆ Bad T.lo ∪ Bad T.hi := by
    intro I hi
    by_cases hl : ∃ J ∈ bucket cw σ.T T.lo, safe (combined wt cw) F₀ ok s (I.disjSum J)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,fun J hj hs => h ⟨I,hi,hl,J,hj,hs⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,fun J hj hs => hl ⟨J,hj,hs⟩⟩)
  have hh : ∀ b, Popular (ideals β) (mass cw σ.T) P b →
      (ideals β).card*(Bad b).card ≤ (Tree.traces Y₀).card*2^A := by
    intro b hl
    refine le_trans ?_ (unsafe_bound hd hb hp)
    refine empty_lifts (U := bucket cw σ.T b) hl ?_
    intro I hi J hj
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(I,J),mem_product.mpr ⟨hi,(mem_filter.mp hj).1⟩,rfl⟩,
      hs _ hj⟩
  have hle := Nat.mul_le_mul_left (ideals β).card ((card_le_card subs).trans (card_union_le _ _))
  rw [Nat.mul_add] at hle
  rw [two_mul]
  exact hle.trans (Nat.add_le_add (hh _ T.first) (hh _ T.second))

end
end Erdos1183.Terminal.Giant
