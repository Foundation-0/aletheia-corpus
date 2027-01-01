import GoldIntegration.Paper
import Continuum.RestoredComparison
import Continuum.ObstructionFormula

namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open UniversalDet.Stages Order
/-- Apply the column of the actual restoration to the old set of reals. -/
theorem enumeration (a : Actual D W G) :
    ∃ f ∈ W, Approx.Surjects (MitchellChoice.row D 0).toZFSet (reals D) f := by
  have r := a.run
  have m := r.basis.model
  have z : (0 : UniversalDet.Ord).toZFSet ∈ D := by simpa using m.empty
  have hi : ((0 : UniversalDet.Ord)+1).toZFSet ∈ D := by
    rw [Ordinal.toZFSet_add_one]
    exact m.adjoin z z
  have hj : ((0 : UniversalDet.Ord)+1+1).toZFSet ∈ D := by
    rw [Ordinal.toZFSet_add_one]
    exact m.adjoin hi hi
  have d := r.layer hj
  have old := fun j h => (r.older hj j h).success
  obtain ⟨T,L,w,p,t,cuts,_⟩ := r.real d old
  have cut : ∀ h ∈ T.cuts, Stages.Cut D (series D) h := fun h hh => ((cuts h).mp hh).2
  have g : Frame.GenericOver L D (G ∩ (series D (0+1+1)).P) := by
    change Generic D T.poset L.relation _
    rw [p,t]
    exact a.stage hj
  have e := Frame.Levels.of_success cut old
  have h : 0+1 < d.frame.endPt := lt_succ _
  have c := w.columns e g (fun j hj' => (old _ hj').adj j rfl)
    (fun j hj' => (old _ hj').advances_at (old j ((lt_succ _).trans hj')) rfl)
  have high : (reals D).rank < MitchellChoice.row D (0+1) := by
    have low : reals D ⊆ omegaZ.powerset := fun _ u => (mem_inter.mp u).1
    apply (rank_mono low).trans_lt
    rw [rank_powerset,omegaZ,Ordinal.rank_toZFSet]
    exact (succ_le_iff.mpr (a.first.above m m.omega_mem)).trans_lt (a.inc (lt_succ _) hi)
  have u := c.covers 0 h _ (rankIn_iff.mpr ⟨reals_mem m,high⟩) (reals_nonempty m)
  have sub := (r.legal.nested h hj).proj.sub
  have same : G ∩ (series D (0+1+1)).P ∩ (series D (0+1)).P = G ∩ (series D (0+1)).P := by
    ext x
    rw [mem_inter,mem_inter,mem_inter]
    exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,sub z.2⟩,z.2⟩⟩
  rw [w.earlier _ h,same] at u
  obtain ⟨f,hf,s⟩ := u
  exact ⟨f,a.preSub hi hf,s⟩

theorem first_preserved (a : Actual D W G) (old : OldPlays D W) :
    Next W Ω₀ (MitchellChoice.row D 0) := by
  have n := a.first
  have m := a.run.basis.model
  have h := a.sub n.mem
  refine ⟨h,?_,?_⟩
  · rintro ⟨F,k,u,r⟩
    have ne : (MitchellChoice.row D 0).toZFSet.Nonempty :=
      ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (n.above m m.omega_mem)⟩
    obtain ⟨f,b,o⟩ := Columns.total a.zfc.1 a.zfc.1.omega_mem h ne k u r
    obtain ⟨x,e⟩ := isFunc_iff_play.mp o.1
    subst f
    exact n.large ⟨_,old _ n.mem x b,isFunc_unique o.1,o.2⟩
  intro β t
  obtain ⟨_,b,u,r⟩ := n.small _ t
  exact ⟨_,a.sub b,u,r⟩

theorem actual_ch (a : Actual D W G) (old : OldPlays D W) : CH W := by
  obtain ⟨f,h,s⟩ := enumeration a
  apply ch_of_list a.zfc (first_preserved a old)
  rw [show reals W = reals D from reals_eq a.run.basis.model a.zfc.1 a.sub old]
  exact ⟨f,h,isFunc_unique s.1,s.2⟩

theorem grounds (w : Integration.Joint Ω D K W) (s : ℕ → Z) (inW : seqZ s ∈ W)
    (o : ∀ i, (s i).IsOrdinal) :
    ∀ B, Geology.Ground B W → seqZ s ∈ B := by
  apply (mem_sep.mp (Obstruction.mantle_lists _ s inW o)).2
  exact Obstruction.often w.zfc w.determinate

end
end V3Main
