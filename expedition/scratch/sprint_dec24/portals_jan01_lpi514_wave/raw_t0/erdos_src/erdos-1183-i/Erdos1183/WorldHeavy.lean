import Erdos1183.WorldMark
import Erdos1183.WorldTicket

/-! Simultaneous auxiliary requests at one physical band. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Ticket

def heavy (P : World) (S : Finset ℕ) (i : ℕ) :=
  (P.tickets S i).filter fun z => z.1.Deficient P

theorem mem_heavy {z : Ticket} :
    z ∈ P.heavy S i ↔ Allowed z P S i ∧ z.1.Deficient P := by
  simp only [heavy,mem_filter,mem_tickets]

def keys (P : World) (S : Finset ℕ) (i : ℕ) (z : Ticket) :=
  Ray.letter P S i z.1

def aim (i : ℕ) (w : ℕ → Bool) (z : Ticket) (j : ℕ) :=
  cutBit z.2 j ^^ w (z.1.point (min j (pad i)))

theorem posting (hi : P.B < i) (ht : border i ≤ P.top) :
    P.book.Posted P.top (back i) i (border i) (pad i) (Kit.defect i) (P.heavy S i)
      (X P) Y times (P.keys S i) := by
  have h := P.ready i hi
  refine ⟨h.lines ht ?_ ?_,h.motion ht,h.smooth,?_,?_,?_⟩
  · intro z hz
    have hr := (mem_heavy.mp hz).1
    rw [← hr.1]
    exact hr.2.1.band
  · intro z hz j hj
    have hr := (mem_heavy.mp hz).1
    rw [← hr.1] at hj ⊢
    have hh := hr.2.1.localize j hj
    rw [Ray.at_eq] at hh
    exact hh
  · intro z hz j hj
    have hr := (mem_heavy.mp hz).1
    exact (mem_range.mp hj).le.trans (hr.1 ▸ hr.2.1.bound)
  · intro z hz
    obtain ⟨hr,hd⟩ := mem_heavy.mp hz
    rw [← hr.1,times,card_range]
    exact hd
  · intro z hz q hq j k
    have hr := (mem_heavy.mp hz).1
    have he := (mem_heavy.mp hq).1
    exact Ray.letter_eq hr.2.1 he.2.1 hr.1 he.1 j k

theorem heavy_mark (h : (P.heavy S i).Nonempty) : Mark i := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨hr,hd⟩ := mem_heavy.mp hz
  exact hr.1 ▸ hd.mark hr.2.1
end World
end
end Erdos1183
