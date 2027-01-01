import Erdos1183.CleanTinyScale
import Erdos1183.World

/-!
Locate each accelerated row in a genuine active band. The lower
threshold for later damage and the AP cap now refer to the same
band independently of the nominal step.
-/
namespace Erdos1183.World.Lid.Tiny
open Growth Growth.Time Word
open scoped Classical
noncomputable section

variable {A n g d i j : ℕ} {P : World}

theorem enough (P : World) (n : ℕ) :
    n < P.book.D (lg (lg n)+1) := by
  have hh : lg n+1 ≤ 2^(lg (lg n)+1) := lg_hi _
  exact (lg_hi _).trans_le ((Nat.pow_le_pow_right (by decide) hh).trans
    (P.kit.place (Nat.succ_pos _)).1)

theorem locate (ha : P.book.D (P.B+1) ≤ d) (hu : d ≤ n) :
    ∃ j ≤ lg (lg n), P.B < j ∧ P.book.Band j d := by
  have he : ∃ j, d < P.book.D (j+1) := ⟨lg (lg n),hu.trans_lt (enough P n)⟩
  let j := Nat.find he
  have h₁ : d < P.book.D (j+1) := Nat.find_spec he
  have h₂ : P.B < j := by
    by_contra! hj
    exact h₁.not_ge ((Nat.le_of_dvd (P.book.pos _)
      (P.book.divides (Nat.succ_le_succ hj))).trans ha)
  have h₃ : P.book.D j ≤ d := by
    have hi : j-1 < j := by omega
    have ht : ¬ d < P.book.D ((j-1)+1) := Nat.find_min he hi
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j),not_lt] at ht
  exact ⟨j,Nat.find_min' he (hu.trans_lt (enough P n)),h₂,by exact_mod_cast h₃,
    by exact_mod_cast h₁⟩

theorem estimates (hb : P.book.Band j d) (hj : P.B < j)
    (hs : speed n ≤ d) :
    pad j ≤ 4*lg d ∧ lg (lg n)+1 ≤ 16*2^j := by
  have hl : 2^j ≤ lg d :=
    le_lg ((P.kit.place (P.ready _ hj).pos).1.trans (by exact_mod_cast hb.low))
  have hh : lg d ≤ 2^(j+1) :=
    lg_le ((show d < P.book.D (j+1) by exact_mod_cast hb.high).trans
      (P.kit.place (Nat.succ_pos _)).2)
  have ht : lg (lg n)/4 ≤ lg d := le_lg hs
  have hp : 0 < 2^j := by positivity
  rw [pow_succ] at hh
  exact ⟨Nat.mul_le_mul_left _ hl,by omega⟩

structure Plan (P : World) (n g d s j : ℕ) : Prop where
  positive : 0 < s
  active : P.B < j
  upper : j ≤ lg (lg n)
  step : P.book.Band j (s*d)
  fits : s*(2*pad j + 1) ≤ g+1
  reaches : lg (lg n)+1 ≤ 16*2^j

theorem plan (hr : Room A P.B n) (ha : 0 < A) (hg : lg n / A ≤ g)
    (hd : 0 < d) (hu : d ≤ n) (hh : 32*(lg d+1) ≤ g) :
    ∃ s j, Plan P n g d s j := by
  obtain ⟨s,hp,hv,hm,hk⟩ := boost hr ha hg hd hu hh
  have he : P.book.D (P.B+1) ≤ s*d :=
    (P.kit.place (Nat.succ_pos _)).2.le.trans
      ((Nat.pow_le_pow_right (by decide) hr.index).trans hv)
  obtain ⟨j,hj,ha,hb⟩ := locate he hm
  obtain ⟨ht,hr'⟩ := estimates hb ha hv
  exact ⟨s,j,hp,ha,hj,hb,(Nat.mul_le_mul_left _ (by omega)).trans hk,hr'⟩

end
end Erdos1183.World.Lid.Tiny
