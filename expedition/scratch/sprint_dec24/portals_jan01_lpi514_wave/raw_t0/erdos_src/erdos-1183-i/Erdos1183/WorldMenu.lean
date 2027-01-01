import Erdos1183.WorldHeavy
import Erdos1183.WorldSight

/-! Even when the pre-existing word was chosen adaptively, it gives
only a short list of auxiliary comparisons on a fixed slow word. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Ticket Erdos1183.Row
variable {w : ℕ → Bool}

def BeforeSign (P : World) (S : Finset ℕ) (i : ℕ) (w : ℕ → Bool) :=
  P.ReadsSight S (exacted i) (group (back i)) w

theorem BeforeSign.menu (hw : P.BeforeSign S i w) (hi : P.B < i) :
    ∀ r ⊆ P.heavy S i,
      Fixed r (fun x => Layout.line (P.book.W P.top (exacted i)) (pad i) (X P x) (Y x)) →
      Few r (fun x => (times x,aim i w x)) (2^((i+1)^8)*(ancient i*ancient i)) := by
  have h := P.ready i hi
  have hz : Few (P.heavy S i) tag (2^((i+1)^8)) :=
    ⟨labels i,(label_count h.pos).le,fun _ hx => (mem_heavy.mp hx).1.tag_mem⟩
  apply Layout.Posted.menu hz (ancient_pos i)
  intro x hx y hy he hs hm
  have ha := (mem_heavy.mp hx).1
  have hb := (mem_heavy.mp hy).1
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  refine Prod.ext (congrArg range h₁) (funext fun j => ?_)
  let k := min j (pad i)
  have hk : k ≤ pad i := min_le_right _ _
  have hu : x.1.point k ∈ S := ha.2.1.legal _ (ha.1.symm ▸ hk)
  have hv : y.1.point k ∈ S := hb.2.1.legal _ (hb.1.symm ▸ hk)
  have h₃ := congrFun hs j
  have h₄ := hm k
  have hx' : Layout.posAt (X P x) (Y x) k = P.atPos (x.1.point k) := (x.1.at_eq _ _).symm
  have hy' : Layout.posAt (X P y) (Y y) k = P.atPos (y.1.point k) := (y.1.at_eq _ _).symm
  rw [hx',hy'] at h₄
  unfold Layout.line at h₃
  rw [hx',hy'] at h₃
  have hw' := hw _ hu _ hv (Sight.of_residues h₃ h₄)
  exact congrArg₂ Bool.xor (congrArg (fun c => cutBit c j) h₂) hw'
end World
end
end Erdos1183
