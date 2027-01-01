import Erdos1183.AngleZone
import Erdos1183.TerminalGiantAngle

/-! A density statement on any finite set of natural positions. -/
namespace Erdos1183.Terminal.Giant
open Finset Angle
open scoped Classical
noncomputable section

variable {ι β : Type*} [Fintype ι] {key : ℤ → β} {M : ℤ}
variable {U : Frame ι M key} {d E W X N Z w z J L R Q : ℕ} {i : ι}

theorem zone_size {V : Channel M} {W E : ℤ} {S : Finset ℕ}
    (hJ : 1 ≤ J) (hz : 0 < Z) (hm : 128*(Z:ℤ)*J ≤ M)
    (hs : V.size ≤ 2*M*L) (he : 2*E+2*(V.D:ℤ) < V.size)
    (hl : ∀ x ∈ S, ∀ y ∈ S, x < y+L)
    (ht : ∀ x ∈ S, V.Zone W E J x) : S.card * Z ≤ L := by
  let f : ℕ → ℤ := fun x => x
  have hf : Function.Injective f := fun _ _ he => Int.ofNat_inj.mp he
  have hh (x : ℤ) (hx : x ∈ S.image f) (y : ℤ) (hy : y ∈ S.image f) :
      |x-y| ≤ (L:ℤ) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have := hl a ha b hb
    have := hl b hb a ha
    unfold f
    rw [abs_le]; omega
  have hu (x : ℤ) (hx : x ∈ S.image f) : V.Zone W E J x := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact ht a ha
  have hc := Channel.zone_count (by exact_mod_cast hJ) (by exact_mod_cast hz) hm
    (Int.natCast_nonneg L) hs he hh hu
  rw [card_image_of_injective S hf] at hc
  exact_mod_cast hc

end
end Erdos1183.Terminal.Giant
