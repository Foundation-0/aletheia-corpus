import Erdos1183.WorldSlice

/-! The class-dependent length is known even on an empty fast
class, by applying the scale theorem to the same physical step. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Ticket Erdos1183.Row Word.Layout.Rows
variable {α : Type*} {A : Finset α} {F : α → Ticket} {e w h B Q : ℕ}
namespace Slice
variable (v : Slice P S F A i e n w k h)
include v

theorem tier_step (z : α) (hz : z ∈ A) :
    step F z < (w:ℤ)*P.book.D i := by
  change ((F z).1.d:ℤ) < _
  exact_mod_cast (v.scaleBand hz).cover

theorem positive : 0 < factor P.book i w := by
  obtain ⟨z,hz⟩ := v.some
  exact (v.scaleBand hz).factor_pos

theorem all_lengths (c : (channels (group i)).Class) :
    2^i ≤ 2*cap P.book i w c ∧ cap P.book i w c ≤ 4*2^i ∧
    factor P.book i w * (channels (group i)).U c ≤
      2^cap P.book i w c * 2^(bits i+1) := by
  obtain ⟨z,hz⟩ := v.some
  have hp := v.prepared.classSize (F z).1.d (v.band hz) c
  have he : P.book.tier i (F z).1.d = w := by
    rw [← v.height _ hz]
    exact v.tier _ hz
  change Length (cap P.book i (P.book.tier i (F z).1.d) c) _ _
    (factor P.book i (P.book.tier i (F z).1.d) * _) at hp
  rw [he] at hp
  exact ⟨hp.early,hp.late,hp.upper⟩

theorem fit (c : (channels (group i)).Class) :
    (factor P.book i w:ℝ) * (channels (group i)).U c ≤
      (2:ℝ)^cap P.book i w c * 2^(bits i+1) := by
  exact_mod_cast (v.all_lengths c).2.2

theorem exact_size (z : α) (hz : z ∈ A) :
    n = cap P.book i w ((channels (group i)).index (P.pair F z).2) := by
  have he := (v.full _ hz).exactLen
  unfold Ray.size at he
  rw [v.tier _ hz,v.height _ hz,v.size _ hz] at he
  exact he

theorem in_class {c : (channels (group i)).Class} {z : α}
    (hz : z ∈ (channels (group i)).inClass (P.pair F) A c) :
    n = cap P.book i w c := by
  obtain ⟨ha,hc⟩ := mem_filter.mp hz
  rw [← hc]
  exact v.exact_size z ha

theorem cost : (factor P.book i w:ℝ) ≤ (2:ℝ)^n * 2^(bits i+1) := by
  obtain ⟨z,hz⟩ := v.some
  rw [v.exact_size _ hz]
  refine le_trans ?_ (v.fit _)
  exact le_mul_of_one_le_right (by positivity)
    (by exact_mod_cast (valid _).u_pos _)
end Slice
end World
end
end Erdos1183
