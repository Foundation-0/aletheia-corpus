import Erdos1183.TerminalAnchorDefect
import Erdos1183.TreeShortClaims

/-! The distant candidate deficit uses only the tier-wise collar,
not the local cap or the anchor law. -/

namespace Erdos1183.Terminal.Run.Anchor
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree.Incoming
open scoped Classical
noncomputable section

variable {P : World} {i d l u N n x j m M : ℕ} {S X A : Finset ℕ} {v : RunRow}

theorem tier_of_band (P : World) (hb : P.book.Band i d) (hd : n ≤ d) :
    lg n ≤ 2^(i+1) ∧ lg (lg n)-2 ≤ i := by
  have hm : d < P.book.D (i+1) := by exact_mod_cast hb.high
  have hl : lg n ≤ 2^(i+1) := lg_le (hd.trans_lt
    (hm.trans (P.kit.place (Nat.succ_pos _)).2))
  have hs := (lg_mono hl).trans (Nat.log_pow (by decide) _).le
  exact ⟨hl,by omega⟩

theorem tier_max (P : World) (hi : 0 < i) (hb : P.book.Band i d) (hd : d ≤ N) :
    i ≤ lg (lg (N+1)) :=
  le_lg (le_lg ((P.kit.place hi).1.trans
    ((show P.book.D i ≤ d by exact_mod_cast hb.low).trans (hd.trans (Nat.le_succ _)))))

structure Distant (P : World) (S A : Finset ℕ) (N l : ℕ) : Prop where
  origin : P.shift = 0
  active : P.B < l
  enough : border (lg (lg (N+1))) ≤ P.top
  within : ∀ x ∈ A, x ≤ N
  edge : TierCollar P S A N l

theorem Distant.fits (h : Distant P S A N l)
    (hb : P.book.Band i d) (hi : l ≤ i)
    (hd : d ≤ N) (hx : x ∈ A) (hm : 0 < m) (hp : m ≤ pad i) :
    (World.Ray.mk i x d m).Fits P S := by
  have hi' := tier_max P (Nat.zero_lt_of_lt (h.active.trans_le hi)) hb hd
  have hy : d < P.book.D (i+1) := by exact_mod_cast hb.high
  have he (j : ℕ) (hj : j ≤ pad i) := h.edge x hx i hi hi' (j*d)
    (Nat.mul_le_mul hj (le_min hd hy.le))
  exact ⟨h.active.trans_le hi,(border_mono hi').trans h.enough,hb,hm,hp,
    fun j hj => (he j hj).1,fun j hj => (he j hj).2⟩

theorem Distant.within_letters (h : Distant P S A N l)
    (hg : Guarded P S X l u) (ha : X ⊆ A)
    (hb : P.book.Band i v.step) (h₀ : lg (lg (N+1)) ≤ u)
    (hl : l ≤ m) (hi : m ≤ i)
    (hd : 0 < v.gaps) (hp : v.gaps+1 ≤ pad i)
    (hx : v.sites j ⊆ X) :
    deficit (fun x : ℕ => fair P m x) v j ≤ Tree.Remote.losses i := by
  let r : World.Ray := ⟨i,v.base+j,v.step,v.gaps+1⟩
  have hu : v.step ≤ N := by
    have := h.within _ (ha (row_values hx 1 (Nat.succ_lt_succ hd)))
    omega
  have hs := h.fits hb (hl.trans hi) hu (ha (first_mem hx)) (Nat.succ_pos _) hp
  have ht : i ≤ u := (tier_max P hs.ipos hb hu).trans h₀
  have hf : ¬ r.Deficient P := fun h' => hg.few r (hl.trans hi) ht hs h' (row_values hx)
  have hm : (range r.n).image (World.Ray.main P i r) = (v.sites j).image (P.coarse i) := by
    rw [RunRow.sites,row,image_image]
    refine image_congr ?_
    exact fun _ hj => World.Ray.main_at ((mem_range.mp hj).le.trans hp)
  have href (x y : ℕ) (he : fair P m x = fair P m y) : P.coarse i x = P.coarse i y := by
    have hz (z : ℕ) : P.atPos z = z := by
      change P.shift+(z:ℤ) = z
      rw [h.origin,zero_add]
    unfold World.coarse
    rw [hz,hz]
    exact Layout.key_eq.mpr ((Layout.key_eq.mp he).mono (back_mono hi) (hi.trans (Nat.le_succ i)) le_rfl)
  have hh := image_refined href (v.sites j)
  have he : v.gaps+1 < ((range r.n).image (World.Ray.main P i r)).card + Kit.defect i :=
    lt_of_not_ge hf
  rw [hm] at he
  have hcard : ((v.sites j).image (P.coarse i)).card ≤
      ((v.sites j).image fun x : ℕ => fair P m x).card := by
    refine le_trans (le_of_eq (congrArg card ?_)) (le_trans hh (le_of_eq (congrArg card ?_)))
    all_goals ext; simp
  unfold deficit Tree.Remote.losses
  unfold Kit.defect at he
  omega

theorem Distant.bound (h : Distant P S A N l)
    (hg : Guarded P S X l u) (ha : X ⊆ A)
    (hb : P.book.Band i v.step) (h₀ : lg (lg (N+1)) ≤ u)
    (hl : l ≤ lg (lg n)-2) (hn : n ≤ v.step)
    (hd : 0 < v.gaps) (hp : v.gaps ≤ lg n) :
    Within (fun x : ℕ => fair P (lg (lg n)-2) x) v (success X M [v]) (Tree.Remote.losses i) := by
  intro j hj
  obtain ⟨hu,hi⟩ := tier_of_band P hb hn
  have hr : v.gaps+1 ≤ pad i := by
    rw [pow_succ] at hu
    unfold pad
    omega
  exact h.within_letters hg ha hb h₀ hl hi hd hr ((mem_success.mp hj).2 _ (by simp))

end
end Erdos1183.Terminal.Run.Anchor
