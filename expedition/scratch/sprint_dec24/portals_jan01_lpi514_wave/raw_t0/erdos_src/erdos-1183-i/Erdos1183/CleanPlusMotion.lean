import Erdos1183.CleanSiteScale
import Erdos1183.TreeWaves
import Erdos1183.GrowthMotion

/-! For every fixed exponent denominator D, steps beyond the
tiny-step cutoff have a moving band above any fixed prefix. -/

namespace Erdos1183.World.Scan
open Finset Filter Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open scoped Classical
noncomputable section

variable {B H a i j r D R N L m n t C x τ : ℕ} {F : Profile B}
    {A : Setup F} {v : Kit H} {P : World} {S : Finset ℕ}

structure Travel (H a i D n : ℕ) : Prop where
  first : 0 < idx n/2
  kit : H ≤ idx n/2
  sign : a ≤ idx n/2
  fine : i ≤ idx n/2
  digits : 2^(idx n/2)+1 ≤ lg n/D
  motion : 1024*(idx n/2+1) ≤ stretch (idx n/2)
  positive : 0 < lg n

theorem travel (H a i : ℕ) (hd : 0 < D) : ∀ᶠ n in atTop, Travel H a i D n := by
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  have hv : Tendsto (fun n => idx n/2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hi.eventually (eventually_ge_atTop (2*k))] with n hn
    omega
  filter_upwards [hv.eventually (eventually_ge_atTop (H+a+i+2*D+1)),
    hv.eventually (stretch_large 1024 1),lg_large.eventually (eventually_gt_atTop 0)]
    with n hh hs hn
  rw [pow_one] at hs
  refine ⟨by omega,by omega,by omega,by omega,?_,hs,hn⟩
  apply (Nat.le_div_iff_mul_le hd).mpr
  have hp := Nat.lt_two_pow_self (n := idx n/2)
  calc
    _ ≤ (2^(idx n/2)*2)*D := Nat.mul_le_mul_right _ (by omega)
    _ = 2^(idx n/2)*(2*D) := Nat.mul_assoc .. 
    _ ≤ 2^(idx n/2)*2^(idx n/2) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 2^idx n := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := lg_lo hn

theorem Travel.band (h : Travel H a i D n) (v : Kit H) (hm : idx n+2 ≤ m)
    (d : ℕ) (_hd : 0 < d) (he : 2^(lg n/D) ≤ d) (hn : d < n) :
    ∃ j, a ≤ j ∧ i ≤ j ∧ v.book.Band j d ∧ v.book.Moving m j (2*lg n) := by
  have hl : v.book.D (idx n/2) ≤ d :=
    ((v.place h.first).2.le.trans (Nat.pow_le_pow_right (by decide) h.digits)).trans he
  have hu : d < v.book.D (m-1) :=
    hn.trans_le (place_local v (show idx n+1 ≤ m-1 by omega))
  obtain ⟨j,hj,ht,hb⟩ := Erdos1183.Tree.Remote.locate (v := ⟨0,d,1⟩)
    (by omega : idx n/2 + 1 < m) hl hu
  refine ⟨j,h.sign.trans hj,h.fine.trans hj,hb,
    v.moving (h.kit.trans hj) ht (Nat.mul_pos (by decide) h.positive) ?_⟩
  have hs := rel_stretch hj
  have hh := h.motion
  have hx : Bits (2*lg n) (idx n+2) := by
    rw [show idx n+2 = 1+(idx n+1) by omega]
    exact (Bits.refl 1).mul (show Bits (lg n) (idx n+1) from (lg_hi _).le)
  exact hx.mono (by omega)

end
end Erdos1183.World.Scan
