import Erdos1183.CleanLidEdge

/-!
The ordinary one-change bound applies to every row length.
At a slab edge the uniform fallback uses only its actual sites.
-/
namespace Erdos1183.World.Lid.Window
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word
open scoped Classical
noncomputable section

variable {P : World} {S T : Finset ℕ} {n i x d j m a : ℕ} {b : Bool} {R : Record}
    (h : Window P S T n i R) (ha : P.B < j) (hl : i ≤ j) (hu : j < P.day (n+1))
    (hz : border j ≤ P.top) (hb : P.book.Band j d)
include h ha hl hu hz hb

theorem single (hq : P.book.Q (border j) (P.atPos (x+pad j*d)) =
      P.book.Q (border j) (P.atPos x))
    (hs : ∀ k ≤ pad j, x+k*d ∈ S) (ht : ∀ k < m, x+k*d ∈ T)
    (he : ∀ k < m, R.output P (P.day n) (x+k*d) = (b ^^ decide (a ≤ k))) :
    m < (Ray.mk j x d m).size P ∧ m < pad j ∧ m + budget j < lg d := by
  let r : Ray := ⟨j,x,d,m⟩
  let q : Ray := {r with n := r.size P}
  have hs₁ := (P.ready _ ha).classSize d hb ((channels (group j)).index d)
  have hi : 2^j ≤ 2*r.size P := hs₁.early
  have hm : r.size P ≤ pad j := hs₁.late
  have hj : r.size P + budget j ≤ lg d := hs₁.above
  have hp : 0 < r.size P := by
    have : 0 < 2^j := by positivity
    omega
  have hv : m < r.size P := by
    by_contra! hw
    have hf : q.Full P S := by
      refine ⟨⟨ha,hz,hb,hp,hm,hs,?_⟩,rfl⟩
      intro k hk
      exact between P (Nat.le_add_right x (k*d))
        (Nat.add_le_add_left (Nat.mul_le_mul_right d hk) x) hq
    apply h.full q hl hu hf (fun k hk => ht k (hk.trans_le hw)) (min a (r.size P))
      (min_le_right ..) b
    intro k hk
    have : min a (r.size P) ≤ k ↔ a ≤ k := by change k < r.size P at hk; omega
    exact (he k (hk.trans_le hw)).trans (by simp only [this])
  exact ⟨hv,hv.trans_le hm,by omega⟩

theorem across (hs : T ⊆ S) (ht : ∀ k < m, x+k*d ∈ T)
    (he : ∀ k < m, R.output P (P.day n) (x+k*d) = (b ^^ decide (a ≤ k))) :
    m ≤ 2*pad j ∧ m ≤ 8*lg d := by
  have hm : m ≤ 2*pad j := by
    by_contra! hw
    obtain ⟨p,hp,hq⟩ := half ha hb x
    have hi : ∀ k ≤ pad j, x+p*d+k*d ∈ T := by
      intro k hk
      rw [add_assoc,← add_mul]
      exact ht _ (by omega)
    have hq₁ := h.single (a := a-p) (m := pad j) (b := b) ha hl hu hz hb hq
      (fun k hk => hs (hi k hk)) (fun k hk => hi k hk.le)
    have hh : pad j < pad j := by
      apply (fun hv => (hq₁ hv).2.1)
      intro k hk
      rw [add_assoc,← add_mul,he _ (by omega)]
      have : a ≤ p+k ↔ a-p ≤ k := by omega
      simp only [this]
    exact (lt_irrefl _ hh)
  have hv : 2^j ≤ lg d := by
    apply le_lg
    exact (P.kit.place (P.ready _ ha).pos).1.trans (by exact_mod_cast hb.low)
  refine ⟨hm,hm.trans ?_⟩
  rw [pad,← mul_assoc]
  exact Nat.mul_le_mul_left _ hv

end
end Erdos1183.World.Lid.Window
