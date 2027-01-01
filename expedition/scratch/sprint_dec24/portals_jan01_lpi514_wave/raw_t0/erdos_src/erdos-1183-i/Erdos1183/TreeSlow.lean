import Erdos1183.GiantThreshold

/-! Remote tests use a separate drift tolerance from the one used for
the three-match angular test. All aliases are ordered, with no positivity
assumption on the displacement. -/

namespace Erdos1183.Tree.Remote
open Finset Erdos1183.Angle Terminal.Giant Row Slot
open scoped Classical BigOperators

variable {M : ℤ} {V : Channel M} {Y n e : ℕ} {p q : Angle.Pair}

structure Alias (V : Channel M) (p : Angle.Pair) : Prop where
  agree : joint V.b V.L V.B (p.v/(V.D:ℤ)) = joint V.b V.L V.B (p.u/(V.D:ℤ))
  clear : ¬(radix V.p:ℤ) ∣ p.g V.D

structure Slow (V : Channel M) (Y n : ℕ) (p : Angle.Pair) : Prop extends Alias V p where
  step : ((n:ℤ)+V.D)*|V.speed p| ≤ (V.D:ℤ)*(Y*V.B)

structure Margin (V : Channel M) (Y : ℕ) : Prop where
  scale : 2 ≤ Y
  upper : (Y:ℤ)*V.B ≤ radix V.p
  square : 4*M*((Y:ℤ)*V.B) ≤ (V.G:ℤ)^2

namespace Alias
variable (h : Alias V p)
include h

theorem lower : (V.G:ℤ) < |V.speed p| :=
  V.control.lowerDrift _ _ h.agree h.clear

theorem upper : |V.speed p| ≤ V.B :=
  delta_bound V.control.bpos (same_phase h.agree)

theorem vector : NearZero V.b V.L (V.changeOf p) :=
  joint_near V.control.prime V.control.lpos h.agree

theorem large : (V.G:ℤ) < |V.changeOf p| := by
  have hn : V.changeOf p ≠ 0 := by
    intro hz
    apply h.clear
    change (radix V.p:ℤ) ∣ V.changeOf p
    rw [hz]
    exact dvd_zero _
  refine V.control.gap _ hn ?_
  obtain ⟨v,hv,hL⟩ := h.vector.witness
  exact ⟨v,hv,fun j => (hL j).trans (le_mul_of_one_le_left V.control.lpos.le
    (by have := V.control.mpos; omega))⟩

theorem distant : V.size < |p.offset|+(V.D:ℤ) := by
  have h₁ : (V.D:ℤ)*|V.changeOf p| ≤ |p.offset|+(V.D:ℤ) := floor_move V.pos p.v p.u
  exact (mul_lt_mul_of_pos_left h.large (by exact_mod_cast V.pos : (0:ℤ)<V.D)).trans_le h₁

theorem cutoff (hs : |p.offset| ≤ M*e) : Threshold.cutoff V ≤ e := by
  by_contra! he
  have hp := V.control.mpos
  have hD : (0:ℤ) < V.D := by exact_mod_cast V.pos
  have hh := Threshold.below (V := V) he
  have hl := h.distant
  have hz := Threshold.away V
  have hu := le_mul_of_one_le_left hD.le hp
  linarith only [hs,hh,hl,hz,hu]

theorem unique (h' : Alias V q) (he : |p.offset-q.offset| + 2*(V.D:ℤ) < V.size) :
    V.changeOf p = V.changeOf q := by
  by_contra hn
  have hv : NearZero V.b (3*M*V.L) (V.changeOf p-V.changeOf q) := by
    obtain ⟨v,hv,hb⟩ := (h.vector.sub h'.vector).witness
    exact ⟨v,hv,fun i => (hb i).trans (mul_le_mul_of_nonneg_right
        (by have := V.control.mpos; omega) V.control.lpos.le)⟩
  have hu : V.size < |(V.D:ℤ)*(V.changeOf p-V.changeOf q)| := by
    have hp : (0:ℤ) < V.D := by exact_mod_cast V.pos
    rw [abs_mul,abs_of_pos hp]
    exact mul_lt_mul_of_pos_left (V.control.gap _ (sub_ne_zero.mpr hn) hv) hp
  rw [mul_sub,lt_abs] at hu
  have := abs_le.mp (Channel.Seen.tail_bound (U := V) (a := p))
  have := abs_le.mp (Channel.Seen.tail_bound (U := V) (a := q))
  have := abs_le.mp (show |p.offset-q.offset| ≤ V.size-2*(V.D:ℤ) by omega)
  omega

end Alias

theorem Slow.short (h : Slow V Y n p) (hm : Margin V Y) : n < Threshold.cutoff V := by
  by_contra! hn
  have hu := Threshold.above (V := V) hn
  have hp := V.control.mpos
  have hD : (0:ℤ) < V.D := by exact_mod_cast V.pos
  have hb := (mul_lt_mul_of_pos_left h.toAlias.lower
    (show 0 < (n:ℤ)+V.D by positivity)).trans_le h.step
  have hv := mul_lt_mul_of_pos_left hb (show 0 < 4*M by omega)
  have he := mul_le_mul_of_nonneg_left hm.square hD.le
  have hh := mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg V.G)
  unfold Channel.size at hh
  linarith only [hv,he,hh,show 0 ≤ M*(n:ℤ)*V.G by positivity,
    show 0 ≤ M*(V.D:ℤ)*V.G by positivity]

end Erdos1183.Tree.Remote

