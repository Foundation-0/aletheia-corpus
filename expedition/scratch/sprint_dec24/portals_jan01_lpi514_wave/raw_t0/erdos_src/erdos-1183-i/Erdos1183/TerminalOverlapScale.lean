import Erdos1183.TerminalRunBands

/-! Lift a heavy antichain from a larger meeting band to the same
free-light row family as the primary at the current scale. -/

namespace Erdos1183.Terminal.Run

open Finset
open scoped Classical

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {I Y G : Finset α} {S : Finset ℕ}
variable {e a r u v h k i : ℕ} {J : Tree.Extension α} {C : Finset Tree.Tile}
variable {E : Finset (Finset α)} {R : Cuts}

theorem flat_starts (hf : Flat wt e G) (hr : r ≤ G.card) (hy : ConvexPart Y)
    (ha : Apart G Y) (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S) :
    ∃ b, AllStarts S wt Y ⟨b,e,r⟩ := by
  refine ⟨a+weight wt (fixedBottom (G ∪ Y)),?_⟩
  intro Z hz
  have h := (hf.variable_cube hy ha hz).row_shift hs hr
  have hd : Disjoint (fixedBottom (G ∪ Y)) Z :=
    sdiff_disjoint.mono_right ((Tree.mem_traces.mp hz).1.trans subset_union_right)
  rw [weight,sum_union hd,← Nat.add_assoc] at h
  exact h

omit [Fintype β] [DecidableEq β] in
theorem lift_flat (hf : Flat wt e G) (cw : β → ℕ) :
    Flat (combined wt cw) e (liftBlock G β) := by
  have h := disj_peaks hf.pred_cube.peaks
    (show IsIdeal (∅ : Finset β) from fun _ _ _ hm => (notMem_empty _ hm).elim) cw
  exact h.flat

theorem Piece.overlap (P : Piece J wt C (R.H i) (R.M i) (2^i) h E u v)
    (hl : R.larger wt h i u v)
    (hs : ∀ I, IsIdeal I → a+weight (combined wt cw) I ∈ S) :
    ∃ j ∈ R.bands, i+R.gap < j ∧ ∃ d, 2^j ≤ d ∧ d < 2*(2^j) ∧
      ∃ b, AllStarts S (combined wt cw) (liftBlock (light J u v) β) ⟨b,d,h⟩ := by
  obtain ⟨t,hu,hv,j,hj,hlarge,hpresent⟩ := hl
  obtain ⟨d,hd,hhi,G,hG,hflat,hcard⟩ := P.larger hu hv hpresent (by omega)
  refine ⟨j,hj,hlarge,d,hd,hhi,flat_starts (lift_flat hflat cw) ?_ ?_ ?_ hs⟩
  · simpa [liftBlock] using hcard
  · exact disj_convex (light_convex J P.stable.ordered P.stable.bound)
      (fun _ _ _ hm _ _ _ => (notMem_empty _ hm).elim)
  · exact disj_apart ((light_apart J u v).sub hG Subset.rfl) _

theorem overlap_bound {F B : Finset α} {ok : ℕ → Prop} {s A g p z X : ℕ}
    {primary secondary : RunRow}
    (hd : RunData wt E F B Y ok s A g p z)
    (hk : LightCap wt Y k) (hp : AllStarts S wt Y primary)
    (ho : AllStarts S wt Y secondary)
    (hb : (success S (weight wt Y) [primary,secondary]).card ≤ X) :
    E.card ≤ X*k*2^(A+z+p) := by
  refine hd.joint hk ?_ hb
  simpa using And.intro hp ho

end Erdos1183.Terminal.Run
