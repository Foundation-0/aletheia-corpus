import Erdos1183.TerminalAnchorField
import Erdos1183.TerminalPruneEcho

/-! Transfer the unmarked-row guarantee to the chosen common
fair key. Deficient rows at this key still obey the local incidence
loss and occupy a short deterministic list. -/

namespace Erdos1183.Terminal.Run.Anchor
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open scoped Classical
noncomputable section

variable {P : World} {i d l u N x j m M : ℕ} {S X A : Finset ℕ} {v : RunRow}

theorem row_values (hx : v.sites j ⊆ X) : ∀ t < v.gaps+1, v.base+j+t*v.step ∈ X :=
  fun _ ht => hx (RunRow.mem_sites.mpr ⟨_,Nat.le_of_lt_succ ht,rfl⟩)

theorem first_mem (hx : v.sites j ⊆ X) : v.base+j ∈ X := by
  simpa using row_values hx 0 (Nat.succ_pos _)

theorem Field.distinct (h : Field P S A N l u) (s : Step P N l u i v.step)
    (hg : Guarded P S X l u) (ha : X ⊆ A) (hx : v.sites j ⊆ X) :
    v.gaps+1 < keyCount (fair P l) (v.sites j) + Kit.defect i := by
  let r : World.Ray := ⟨i,v.base+j,v.step,v.gaps+1⟩
  obtain ⟨hf,hd⟩ := h.read s hg ha (Nat.succ_pos _) (row_values hx)
  have hp : r.n ≤ pad i := hf.bound
  have hm : (range r.n).image (World.Ray.main P i r) = (v.sites j).image (P.coarse i) := by
    rw [RunRow.sites,row,image_image]
    refine image_congr ?_
    exact fun _ ht => World.Ray.main_at ((mem_range.mp ht).le.trans hp)
  have hh : ((range r.n).image (World.Ray.main P i r)).card ≤ keyCount (fair P l) (v.sites j) := by
    rw [hm]
    refine le_trans ?_ (image_refined (G := P.coarse i)
      (W := fun x : ℕ => fair P l x) (fun x y e => Layout.plus_V (h.refines s x y e)) (v.sites j))
    exact le_of_eq (congrArg card (by ext; simp))
  have hc : r.n < ((range r.n).image (World.Ray.main P i r)).card + Kit.defect i := lt_of_not_ge hd
  exact hc.trans_le (Nat.add_le_add_right hh _)

def repeated {β : Type*} (G : ℤ → β) (v : RunRow) (M : ℕ) :=
  (range (M+1)).filter (deficient G v)

theorem Field.repetitions (h : Field P S A N l u) (s : Step P N l u i v.step)
    (hH : P.H ≤ l) (hm : M ≤ v.step) (hp : 0 < v.gaps) (hr : Reach i v.gaps) :
    (repeated (fair P l) v M).card*2^(400*stretch i) ≤
      (v.gaps+1)^2*((16+56*v.gaps)*v.step) := by
  have hi : i+1 < P.top := by
    have h₁ := h.active.trans_le s.lo
    have h₂ := P.large
    have h₃ := (Nat.mul_le_mul_left i (Nat.le_add_left 2 (lg i))).trans
      ((border_mono s.hi).trans h.top)
    omega
  have hb : back l ≤ i :=
    (P.ready l h.active).back.trans s.lo
  have hf := P.kit.moving (hH.trans s.lo) hi hp hr
  apply deficient_list hf hb (s.lo.trans (Nat.le_succ _)) s.band _ le_rfl hm
    (fun _ hj => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1))
    (fun _ hj => (mem_filter.mp hj).2)
  intro hk
  apply P.kit.rare hk hp (hr.later le_rfl)
  unfold scaleY seed size
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by linarith)

end
end Erdos1183.Terminal.Run.Anchor
