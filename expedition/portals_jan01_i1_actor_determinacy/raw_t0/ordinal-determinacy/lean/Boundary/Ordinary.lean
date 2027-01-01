import Boundary.Referee
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

open Forcing Weak
variable {b : Seat}

theorem natural_winner (m : ModelsZF D) (dc : DC D)
    (can : Can D omegaZ A b) : Companion.Wins D omegaZ A b := by
  obtain ⟨w,win⟩ := can
  have n := m.omega_mem
  obtain ⟨Y,hy,_,_,K,hk,p⟩ := (Prepare.both m dc (Prepare.naturals m)
    (Prepare.referee m dc n w)).realize m n
  obtain ⟨H,hh,t,c⟩ := TA.close m dc hy hk
  obtain ⟨all,start,avail⟩ := p _ hh t c
  have e : H ∩ omegaZ = omegaZ :=
    ZFSet.ext (fun _ => ⟨fun h => (mem_inter.mp h).2,fun h => mem_inter.mpr ⟨all h,h⟩⟩)
  rw [e] at avail
  let B := H ∩ w.state
  have small := trace_small m w.states hh
  have hb : B ∈ D := (countable_parts small).1
  let v : Program D omegaZ := ⟨B,⟨_,start⟩,w.rule,hb,w.instructions,by
    intro l r
    obtain ⟨z,h,a⟩ := avail l _ r.property
    exact ⟨_,mem_sep.mpr ⟨h,a⟩⟩⟩
  have good : v.Wins b A := by
    intro x px r pr f
    let sub : B ⊆ w.state := fun _ a => (mem_inter.mp a).2
    apply win x px (fun i => Companion.incl sub (r i)) pr
    refine ⟨Subtype.ext (congrArg (fun k : Letter v.state => k.val) f.1),?_⟩
    intro i
    constructor
    · intro hi
      have h := (f.2 i).1 hi
      unfold Program.ask request at h ⊢
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨sub (r (i+1)).property,(x i).property⟩,
        (mem_sep.mp h).2⟩
    · exact fun hi => congrArg (Companion.incl sub) ((f.2 i).2 hi)
  have s : prod B omegaZ ⊆ prod H H := by
    intro z h
    obtain ⟨a,ha,q,hq,rfl⟩ := mem_prod.mp h
    exact pair_mem_prod.mpr ⟨(mem_inter.mp ha).1,all hq⟩
  have sq := square_small (Y := prod H H) m hh (fun _ h => h)
  obtain ⟨d⟩ := countable_device m n v
    (subset_count (Y := prod B omegaZ) m sq (m.product hb n) s (fun _ a => a))
  exact d.wins m (fun _ h => h) (fun _ _ _ h => h) n good

theorem ta_ad (m : ModelsZF D) (dc : DC D) (ta : Universal D) : AD D := by
  intro A h
  rcases ta _ m.omega_mem ⟨_,natZ_in_omega 0⟩ _ h with w|w
  · exact .inl (natural_winner m dc w)
  · exact .inr (natural_winner m dc w)

theorem ta_criterion (cat : CategoryUnion) (pet : CategoryDifference)
    (m : ModelsZF D) (dc : DC D) (ta : Universal D)
    (o : Wellorderable D I) (u : IsMeasure D I U) :
    Criterion D I U (Cantor D) (CountableIn D (Cantor D)) (quasi D (Cantor D)) :=
  quasi_criterion cat pet m (ta_ad m dc ta) dc ta o u


end
end UniversalDet.Boundary

