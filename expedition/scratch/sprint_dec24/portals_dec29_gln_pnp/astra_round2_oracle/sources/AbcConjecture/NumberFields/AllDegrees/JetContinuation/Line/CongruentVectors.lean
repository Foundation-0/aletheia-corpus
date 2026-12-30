import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.Statement

open Filter
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA)

namespace PtCongr

theorem congr_trans {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : WittVec p} (huv : u.Congr n v)
    (hvw : v.Congr n w) : u.Congr n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end PtCongr

theorem ptCongr : PtCongr := by
  intro hLim hReach p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := hReach p m w hw
  exact (hLim p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (PtCongr.congr_trans huw hc))

end AbcNumberFields.DegreeFree.Continued.Line
