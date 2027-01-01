import Erdos1183.TerminalCarry
import Erdos1183.TerminalJointLift

/-! The deterministic interface between a clock piece (including an
independent incoming interval) and the projected RUN reduction. -/

namespace Erdos1183.Terminal.Run

open Finset
open scoped Classical

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {E : Finset (Finset α)}
variable {F B Y : Finset α} {D S : Finset ℕ}
variable {A₀ u v s h b d H M g L q p a t A T r : ℕ}

structure Frame (wt : α → ℕ) (E : Finset (Finset α)) (F B Y : Finset α)
    (D : Finset ℕ) (H L h g : ℕ) : Prop where
  nonempty : E.Nonempty
  varies : Varies E ((F ∪ B) ∪ Y)
  peaks : HasPeaks wt E F D h
  low : H < L
  range : ∀ d ∈ D, L ≤ d ∧ d < 2*L
  tiny : ∀ x ∈ B, wt x ≤ H
  heavy_size : F.card*2 < 2^g
  bound_size : B.card ≤ 2^g
  steps : D.card ≤ 2^g
  convex : ConvexPart F
  free : ConvexPart Y
  apart : Apart F Y
  disjoint : Disjoint F B

omit [Fintype α] in
theorem Frame.primary (h : Frame wt E F B Y D H L b g) (q : ℕ) :
    ∃ t d A, Primary (idealWeights (inducedWeight wt F)) (stepSet D q) t d A ∧ b ≤ A :=
  h.peaks.primary h.nonempty (fun _ hm => (Nat.zero_le H).trans_lt
    (h.low.trans_le (h.range _ hm).1)) q

theorem Frame.data (hf : Frame wt E F B Y D H L (2*b) g)
    (hs : RunScale q g b h p A T s)
    (hw : ∀ x, 0 < wt x) (hq : q*H < L)
    (hp : Primary (idealWeights (inducedWeight wt F)) (stepSet D q) t d A)
    (ha : ∀ e ∈ D, AntichainBound wt e q h b p) :
    RunData wt E F B Y (stepSet D q) s A g (boundaryCost g p) (runCost q g T p) := by
  refine hs.data hw hf.heavy_size hf.bound_size hf.disjoint ?_ hf.steps hp
    hf.varies hf.peaks ha ?_
  · exact fun e he => (Nat.zero_le H).trans_lt (hf.low.trans_le (hf.range e he).1)
  · exact fun e he x hx =>
      (Nat.mul_le_mul_left _ (hf.tiny x hx)).trans_lt (hq.trans_le (hf.range e he).1)

theorem Frame.starts (hf : Frame wt E F B Y D H L b g)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hp : Primary (idealWeights (inducedWeight wt F)) (stepSet D q) t d A) :
    AllStarts S wt Y (inducedRow wt F Y a t d A) :=
  hf.convex.allStarts hf.free hf.apart hs hp.support

theorem Frame.double (hf : Frame wt E F B Y D H L b g)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    {e : ℕ} (hp : Attached (inducedWeight wt F) e r t A) :
    AllStarts S wt Y (inducedRow wt F Y a t e A) :=
  hf.convex.allStarts hf.free hf.apart hs hp.subset

variable {J : Tree.Extension α} {C : Finset Tree.Tile}

noncomputable def largeBlock (α β : Type*) [PartialOrder α] [Fintype α] [DecidableEq α]
    [Fintype β] (u v : ℕ) := (body α u v).disjSum (univ : Finset β)

noncomputable def liftBlock (F : Finset α) (β : Type*) := F.disjSum (∅ : Finset β)

omit [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem lift_weight (wt : α → ℕ) (cw : β → ℕ) (F : Finset α) :
    weight (combined wt cw) (liftBlock F β) = weight wt F := by
  rw [liftBlock,weight_combined]
  simp [weight]

omit [DecidableEq β] in
theorem largeBlock_convex (α β : Type*) [PartialOrder α] [Fintype α] [DecidableEq α]
    [Fintype β] [PartialOrder β] (u v : ℕ) : ConvexPart (largeBlock α β u v) :=
  disj_convex (body_convex α u v) (fun _ _ _ _ _ _ _ => mem_univ _)

theorem Piece.frame (P : Piece J wt C H M L h E u v) (cw : β → ℕ)
    (hc : Tree.Cap α A₀) (hg : (2*A₀+1+Fintype.card β)*2 < 2^g) :
    Frame (combined wt cw) (withCarry E β) (largeBlock α β u v)
      (liftBlock (rim J u v) β) (liftBlock (light J u v) β)
      (relevant wt (body α u v) L) H L h g := by
  have h1 := P.stable.ordered
  have h2 := P.stable.bound
  have hc' : (body α u v).card ≤ 2*A₀+1 :=
    (card_le_card (body_sub h1 le_rfl)).trans (zone_card hc h2)
  refine ⟨?_,withCarry_varies P.varies,withCarry_peaks cw P.peaks,P.scale,
    fun _ hm => (mem_filter.mp hm).2,?_,?_,?_,?_,largeBlock_convex _ _ _ _,?_,
    disj_apart (light_apart J u v) _,?_⟩
  · obtain ⟨I,hi⟩ := P.nonempty
    exact ⟨I.disjSum ∅,mem_image.mpr ⟨(I,∅),mem_product.mpr ⟨hi,
      mem_ideals.mpr (fun _ _ _ hm => (notMem_empty _ hm).elim)⟩,rfl⟩⟩
  · rintro (x | y) hx
    · exact P.stable.rim_light (inl_mem_disjSum.mp hx)
    · exact (notMem_empty _ (inr_mem_disjSum.mp hx)).elim
  · rw [largeBlock,card_disjSum,card_univ]
    omega
  · rw [liftBlock,card_disjSum,card_empty]
    have := rim_card hc J h1 h2
    omega
  · exact (card_filter_le _ _).trans (card_image_le.trans (by omega))
  · exact disj_convex (light_convex J h1 h2)
      (fun _ _ _ hm _ _ _ => (notMem_empty _ hm).elim)
  · refine disjoint_left.mpr ?_
    rintro (x | y) hx hy
    · exact disjoint_left.mp (rim_disjoint J u v)
        (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hy)
    · exact notMem_empty _ (inr_mem_disjSum.mp hy)

end Erdos1183.Terminal.Run
