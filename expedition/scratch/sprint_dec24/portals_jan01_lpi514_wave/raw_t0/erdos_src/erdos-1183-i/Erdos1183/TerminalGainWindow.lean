import Erdos1183.TerminalGainGrid

/-! A vertical alias and two high adjacent intersections force
a separating form whose prices are constant. -/

namespace Erdos1183.Terminal.Conic
open Finset Angle
open scoped Classical

variable {γ ι : Type*} [Fintype ι] {s N k : ℕ} {M : ℤ} {key : ℤ → γ}
variable {a x d i j : ℕ}

theorem cross_alias (hi : i ≤ s) (hj : j ≤ s)
    (hu : 0 < (symbols key a x d s i ∩ symbols key a x d s j).card) :
    ∃ e, (grid a x d).Match s key e ∧ e.1.1 = (i:ℤ) ∧ e.2.1 = (j:ℤ) := by
  let I := symbols key a x d s i ∩ symbols key a x d s j
  obtain ⟨z,hz⟩ := card_pos.mp hu
  obtain ⟨u,hu',_⟩ := visible_symbol (key := key) (a := a) (x := x) (d := d)
    (I := I) hi le_rfl inter_subset_left
  obtain ⟨v,hv',_⟩ := visible_symbol (key := key) (a := a) (x := x) (d := d)
    (I := I) hj le_rfl inter_subset_right
  exact ⟨_,hu'.matches hv' z hz,rfl,rfl⟩

theorem window (H : Broad s N M) (U : Frame ι M key) (hk : 0 < k)
    (hs : 2 ≤ s) (hd : 0 < d) (hi : i ≤ 2)
    (hl : (symbols key a x d s i).card < s+1)
    (h₁ : 4*budgetArc s k < (symbols key a x d s 0 ∩ symbols key a x d s 1).card)
    (h₂ : 4*budgetArc s k < (symbols key a x d s 1 ∩ symbols key a x d s 2).card) :
    ∃ Q, Firm (grid a x d) key s Q ∧ Q.C ≠ 0 ∧
      Q.price 0 = Q.price 1 ∧ Q.price 1 = Q.price 2 := by
  obtain ⟨e,he,hn,he₁,he₂⟩ := vertical_alias hd (hi.trans hs) hl
  obtain ⟨b,hb,hb₁,hb₂⟩ := cross_alias (Nat.zero_le _) (by omega)
    ((Nat.zero_le _).trans_lt h₁)
  have hh : area e b ≠ 0 := by
    simp [area,det,direction,he₁,hb₁,hb₂,sub_ne_zero.mpr he₂]
  obtain ⟨Q,hq⟩ := firm H U he hb hh
  have hc := hq.nonzero he hn he₁
  exact ⟨Q,hq,hc,by simpa using hq.price hc hk (Nat.zero_le _) (by omega) h₁,
    by simpa using hq.price hc hk (by omega) hs h₂⟩

end Erdos1183.Terminal.Conic
