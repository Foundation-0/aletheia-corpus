import Erdos1183.TreeSlow
import Erdos1183.GiantCrossing

/-! For a short primary and a distant secondary, a large drift
on the whole active interval replaces the usual lower bound on the
width of the counting window. No upper bound on displacement is
needed. Every candidate carries its own light-window error. -/

namespace Erdos1183.Tree.Remote
open Finset Erdos1183.Angle Row Slot Terminal.Giant
open scoped Classical BigOperators

variable {M : ℤ} {V : Channel M} {Z N J Y : ℕ} {W E : ℤ}
    {T : Finset ℤ} {S : Finset ℕ} {d x : ℤ} {a : Erdos1183.Angle.Pair}

def Swift (V : Channel M) (Y N J : ℕ) (W E x : ℤ) :=
  ∃ d a, V.Seen d a ∧ ¬Slow V Y N a ∧ |a.offset-W| ≤ E ∧
    |x-a.u| ≤ J*(d+(V.D:ℤ))

theorem power_of_fast (h : V.Seen d a) (hs : ¬Slow V Y N a)
    (hy : 128*(Z:ℤ)*J*V.Z + 1 ≤ Y) :
    (V.D:ℤ)*(64*Z*V.tolerance J) ≤ N*|V.speed a| := by
  have h₁ : (V.D:ℤ)*(Y*V.B) < ((N:ℤ)+V.D)*|V.speed a| :=
    lt_of_not_ge fun hh => hs ⟨⟨h.agree.1,h.clear⟩,hh⟩
  have h₂ := mul_le_mul_of_nonneg_left h.upper (Int.natCast_nonneg V.D)
  have hb := V.control.bpos
  have h₃ := mul_le_mul_of_nonneg_right hy (show 0 ≤ (V.D:ℤ)*V.B by positivity)
  unfold Channel.tolerance
  linarith only [h₁,h₂,h₃]

theorem swift_count (hJ : 1 ≤ J) (hz : 0 < Z)
    (hm : 128*(Z:ℤ)*J ≤ M) (hy : 128*(Z:ℤ)*J*V.Z+1 ≤ Y)
    (he : 2*E+2*(V.D:ℤ) < V.size)
    (hl : ∀ x ∈ T, ∀ y ∈ T, |x-y| ≤ (N:ℤ))
    (ht : ∀ x ∈ T, Swift V Y N J W E x) :
    (T.card:ℤ)*Z ≤ N := by
  rcases T.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  obtain ⟨d,a,ha,hs,hw,_⟩ := ht x hx
  have hJ' : (1:ℤ) ≤ J := by exact_mod_cast hJ
  have hz' : (0:ℤ) < Z := by exact_mod_cast hz
  refine strip_count (b := (V.D:ℤ)*V.speed a*V.changeOf a)
    (radix_pos V.control.prime) (by exact_mod_cast V.pos) (Int.natCast_nonneg _) hz'
    ((Int.natCast_nonneg _).trans_lt ha.lower) (ha.upper.trans (V.tolerates hJ'))
    (V.width_room hJ' hz' hm) (power_of_fast ha hs hy) hl ?_
  intro y hy
  obtain ⟨d',a',ha',_,hw',hy'⟩ := ht y hy
  exact ha.shift ha' (ha.unique ha' he hw hw') hJ' hy'

theorem swift_size (hJ : 1 ≤ J) (hz : 0 < Z)
    (hm : 128*(Z:ℤ)*J ≤ M) (hy : 128*(Z:ℤ)*J*V.Z+1 ≤ Y)
    (he : 2*E+2*(V.D:ℤ) < V.size)
    (hl : ∀ x ∈ S, ∀ y ∈ S, x < y+N)
    (ht : ∀ x ∈ S, Swift V Y N J W E x) :
    S.card*Z ≤ N := by
  let f := fun x : ℕ => (x:ℤ)
  have hf : Function.Injective f := fun _ _ he => Int.ofNat_inj.mp he
  have hh (x : ℤ) (hx : x ∈ S.image f) (y : ℤ) (hy : y ∈ S.image f) :
      |x-y| ≤ (N:ℤ) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have := hl a ha b hb
    have := hl b hb a ha
    unfold f
    rw [abs_le];omega
  have hu (x : ℤ) (hx : x ∈ S.image f) : Swift V Y N J W E x := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact ht a ha
  have hc := swift_count hJ hz hm hy he hh hu
  rw [card_image_of_injective S hf] at hc
  exact_mod_cast hc

end Erdos1183.Tree.Remote
