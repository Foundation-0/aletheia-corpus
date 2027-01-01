import Erdos1183.AngleForce
import Erdos1183.CrossDrift

/-! The wider gap test applies to the three-point linear combination. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

variable {m : ℕ} {p : Fin m → ℕ} {b : Choice p}
    {q L B C : ℤ}


open Gaps

theorem NearZero.to_short {w : ℕ} (h : NearZero b L x) (hw : L ≤ w) : Short b w x := by
  obtain ⟨v,hv,he⟩ := h.witness
  intro i
  exact ⟨⟨v i,mem_Icc.mpr (abs_le.mp ((he i).trans hw))⟩,(hv i).symm⟩

theorem Gaps.near (h : Gaps M r s)
    (hx : NearZero b L x) (hy : NearZero b L y) (hz : NearZero b L z) :
    NearZero b (3*M*L) (form r s x y z) := by
  obtain ⟨v,hv,he⟩ := hx.witness
  obtain ⟨u,hu,hf⟩ := hy.witness
  obtain ⟨w,hw,hg⟩ := hz.witness
  refine ⟨fun i => form r s (v i) (u i) (w i),?_,fun i => h.bound (he i) (hf i) (hg i)⟩
  intro i
  unfold form
  push_cast
  rw [hv i,hu i,hw i]
  unfold coord
  push_cast
  ring

theorem joint_near (hp : ∀ i, (p i).Prime) (hL : 0 < L)
    (he : joint b L B x = joint b L B y) : NearZero b L (x-y) :=
  ⟨smallVector b x y,smallVector_rep hp b x y,smallVector_bound hL he⟩

end
end Erdos1183.Angle
