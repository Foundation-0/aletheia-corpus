import Erdos1183.WorldRay
import Erdos1183.WorldCut

/-! A finite inventory containing every eligible test, including
short rows for the separate auxiliary protection. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}

def rays (P : World) (S : Finset ℕ) (i : ℕ) : Finset Ray :=
  (((S ×ˢ S ×ˢ range (pad i+1)).image
    (fun z => (⟨i,z.1,z.2.1-z.1,z.2.2⟩ : Ray))).filter fun r => r.Fits P S)

theorem mem_rays {r : Ray} : r ∈ P.rays S i ↔ r.i = i ∧ r.Fits P S := by
  simp only [rays,mem_filter,mem_image,mem_product,mem_range]
  constructor
  · rintro ⟨⟨z,_,rfl⟩,h⟩
    exact ⟨rfl,h⟩
  rintro ⟨rfl,h⟩
  have hx : r.x ∈ S := by simpa [Ray.point] using h.legal 0 (Nat.zero_le _)
  have hy : r.x+r.d ∈ S := by
    simpa [Ray.point] using h.legal 1 (show 0 < pad r.i by unfold pad; positivity)
  exact ⟨⟨(r.x,r.x+r.d,r.n),⟨hx,hy,Nat.lt_succ_of_le h.bound⟩,by simp⟩,h⟩

abbrev Ticket := Ray × Cut

namespace Ticket
variable {z : Ticket}

def Allowed (z : Ticket) (P : World) (S : Finset ℕ) (i : ℕ) :=
  z.1.i = i ∧ z.1.Fits P S ∧ z.2 ∈ cuts z.1.n

def Closed (z : Ticket) (P : World) (S : Finset ℕ) :=
  z.1.Full P S ∧ z.2 ∈ cuts z.1.n

def tag (z : Ticket) := (z.1.n,z.2)

def X (P : World) (z : Ticket) := P.atPos z.1.x
def Y (z : Ticket) : ℤ := z.1.d
def times (z : Ticket) := range z.1.n
def address (P : World) (z : Ticket) := z.1.address P
def target (z : Ticket) (j : Fin z.1.n) := cutBit z.2 j

theorem Allowed.tag_mem (hz : Allowed z P S i) : tag z ∈ labels i := by
  rw [← hz.1]
  exact label_mem hz.2.1.bound hz.2.2

end Ticket

def tickets (P : World) (S : Finset ℕ) (i : ℕ) : Finset Ticket :=
  ((P.rays S i) ×ˢ cuts (pad i)).filter (fun z => z.2 ∈ cuts z.1.n)

theorem mem_tickets {z : Ticket} : z ∈ P.tickets S i ↔ Ticket.Allowed z P S i := by
  simp only [tickets,mem_filter,mem_product,mem_rays]
  exact ⟨fun h => ⟨h.1.1.1,h.1.1.2,h.2⟩,fun h =>
    ⟨⟨⟨h.1,h.2.1⟩,cut_mono (h.1 ▸ h.2.1.bound) h.2.2⟩,h.2.2⟩⟩

def closed (P : World) (S : Finset ℕ) (L : Finset ℕ) : Finset Ticket :=
  (L.biUnion (P.tickets S)).filter fun z => z.1.n = z.1.size P

theorem mem_closed {z : Ticket} {L : Finset ℕ} :
    z ∈ P.closed S L ↔ z.1.i ∈ L ∧ Ticket.Closed z P S := by
  simp only [closed,mem_filter,mem_biUnion,mem_tickets]
  constructor
  · rintro ⟨⟨i,hi,rfl,h,hc⟩,he⟩
    exact ⟨hi,⟨h,he⟩,hc⟩
  exact fun h => ⟨⟨_,h.1,rfl,h.2.1.toFits,h.2.2⟩,h.2.1.exactLen⟩
end World
end
end Erdos1183
