import VerificationMaster.Branch

namespace VerificationMaster.Nice
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Forcing ExteriorHigh Boundary
variable {M W P R X Y Z' U V T H g s t a b c p q r i j x y z D O F A B : Z} {ι : Type}

open Iteration

theorem countable (d : Base M P R) (cnt : (M : Set Z).Countable) (hx : X ∈ M)
    (hy : Y ∈ M) (hz : Z' ∈ M) (ht : T ∈ M) (hh : H ∈ M)
    (cover : ∀ g, Generic M P R g → Covers (extension M g) omegaZ X Y Z' T H) :
    Split M omegaZ P R X Y Z' T H := by
  intro p h a w n
  constructor
  · rintro ⟨b,v,c,u,r,s⟩
    obtain ⟨g,gen,hp⟩ := d.through cnt h
    obtain ⟨x,k,vx⟩ := eval_exists d gen hp w hx n
    have y := graph_path d gen hp w v hx hy ht r vx
    have z := graph_path d gen hp w u hx hz hh s vx
    exact (cover g gen x k vx.1).mp y z
  intro q k l
  obtain ⟨g,gen,hq⟩ := d.through cnt k
  have hp := gen.upward _ hq _ h l
  obtain ⟨x,w',v⟩ := eval_exists d gen hp w hx n
  by_cases r : Path (extension M g) omegaZ X Z' H x
  · obtain ⟨s,u,t,b⟩ := from_path d gen w hx hz hh v r hq
    exact ⟨_,u,t,.inr b⟩
  obtain ⟨s,u,t,b⟩ := from_path d gen w hx hy ht v ((cover g gen x w' v.1).mpr r) hq
  exact ⟨_,u,t,.inl b⟩

theorem countable_split (m : ModelsZF M) (cnt : (M : Set Z).Countable) (hx : X ∈ M)
    (hy : Y ∈ M) (hz : Z' ∈ M) (ht : T ∈ M) (hh : H ∈ M)
    (force : Forced M D X Y Z' T H) (o : GroundOrder M P R) (c : ∃ f ∈ M, Onto D P f) :
    Split M omegaZ P R X Y Z' T H := by
  let d : Base M P R := ⟨m,o⟩
  apply countable d cnt hx hy hz ht hh
  intro g gen
  obtain ⟨p,h⟩ := gen.nonempty
  have v := params m hx hy hz ht hh
  exact (checked d gen h _ v).mp
    (d.sound gen h _ _ (fun i => check_mem m (d.point (gen.cond _ h)) (v i))
      (force P R o c p (gen.cond _ h)))

end
end VerificationMaster.Nice
