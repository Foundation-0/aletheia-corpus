import Erdos1183.WorldTicket
import Erdos1183.WorldSight

/-! Two residues of the next group, without paying anything
for subsequent groups that have not been admitted. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Ticket

def extension (l : ℕ) := Fast.nextBatch (channels l).period (Growth.batch (l+1))

theorem extension_valid (l : ℕ) : (extension l).Valid := (Fast.next_spec _ _).valid

theorem extension_price (h : (channels (group i+1)).period ≤
    (channels (group i)).period * 2^burst i) :
    Bits (extension (group i)).period (burst i) := by
  apply Nat.le_of_mul_le_mul_left _ (valid (group i)).positive
  exact h

def upgrade (P : World) (l : ℕ) (z : Ticket) :=
  ((address P z).1 % (extension l).period,(address P z).2 % (extension l).period)

theorem upgrade_price {A : Finset Ticket}
    (h : Bits (extension l).period b) :
    Row.Few A (P.upgrade l) (2^(2*b)) := by
  let D := (extension l).period
  have hp : 0 < D := (extension_valid _).positive
  refine ⟨range D ×ˢ range D,?_,fun _ _ =>
    mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),mem_range.mpr (Nat.mod_lt _ hp)⟩⟩
  rw [card_product,card_range,two_mul]
  exact h.mul h

theorem Ticket.symbol (P : World) (l n : ℕ) (z : Ticket) (j : Fin n) :
    (channels l).literal n (address P z) j =
    (channels l).symbol (P.fast+z.1.point j) := by
  simp [Fast.Channel.literal,Fast.Channel.word,address,Ray.address,Ray.point,add_assoc]

theorem upgrade_symbol {z q : Ticket} (h : P.upgrade l z = P.upgrade l q)
    (j : ℕ) (hs : (channels l).symbol (P.fast+z.1.point j) =
      (channels l).symbol (P.fast+q.1.point j)) :
    (channels (l+1)).symbol (P.fast+z.1.point j) =
      (channels (l+1)).symbol (P.fast+q.1.point j) := by
  have hx : P.fast+z.1.x ≡ P.fast+q.1.x [MOD (extension l).period] := (Prod.mk.inj h).1
  have hy : z.1.d ≡ q.1.d [MOD (extension l).period] := (Prod.mk.inj h).2
  have he := (extension_valid l).cyclic (hx.add (hy.mul_left j))
  rw [add_assoc,add_assoc] at he
  exact Prod.ext hs he
end World
end
end Erdos1183
