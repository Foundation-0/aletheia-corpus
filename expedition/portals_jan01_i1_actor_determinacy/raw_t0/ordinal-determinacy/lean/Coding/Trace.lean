import Coding.Regular

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000

/-- Membership of the literal trace is exactly the condition for the
trace to be an internal measure. Its countable intersection test ranges
over H-sequences, which are also D-sequences. -/
theorem trace_measure (h : ModelsZF H) (s : H ⊆ D) (i : I ∈ H)
    (u : IsMeasure D I U) (a : U ∩ H ∈ H) : IsMeasure H I (U ∩ H) := by
  have lift {B : Z} (b : B ∈ powers H I) : B ∈ powers D I :=
    mem_powers.mpr ⟨s (mem_powers.mp b).1,(mem_powers.mp b).2⟩
  refine ⟨⟨?_,mem_inter.mpr ⟨u.unit,i⟩,fun l => u.proper (mem_inter.mp l).1,?_,?_,?_,?_⟩,a⟩
  · intro A l
    obtain ⟨e,r⟩ := mem_inter.mp l
    exact mem_powers.mpr ⟨r,(u.parts e).2⟩
  · intro A l B b r
    exact mem_inter.mpr
      ⟨u.upward _ (mem_inter.mp l).1 _ (lift b) r,(mem_powers.mp b).1⟩
  · intro A l B b
    obtain ⟨v,r⟩ := mem_inter.mp l
    obtain ⟨w,z⟩ := mem_inter.mp b
    exact mem_inter.mpr ⟨u.inter _ v _ w,h.intersection r z⟩
  · intro A l
    have p := (mem_powers.mp l).1
    rcases u.decides A (lift l) with b|b
    · exact .inl (mem_inter.mpr ⟨b,p⟩)
    · exact .inr (mem_inter.mpr ⟨b,h.difference i p⟩)
  intro p r j
  exact mem_inter.mpr ⟨u.complete p (s r) (fun n => (mem_inter.mp (j n)).1),
    Measure.meet_mem h i a r j⟩

theorem trace_iff (h : ModelsZF H) (s : H ⊆ D) (i : I ∈ H) (u : IsMeasure D I U) :
    IsMeasure H I (U ∩ H) ↔ U ∩ H ∈ H :=
  ⟨fun r => r.internal,trace_measure h s i u⟩

/-- No need to identify an enumeration in H with a surjection. Restrict
and pad in D before composing with the real surjection there. -/
theorem carried (m : ModelsZF D) (t : Theta D K) (s : H ⊆ D)
    (u : IsMeasure D I U)
    (r : ∃ X ∈ U ∩ H, ∃ b ∈ K, Limit.Packing.Lists H b X) :
    Literature.Reduction.Carried D U := by
  obtain ⟨X,e,b,w,F,g,q,k⟩ := r
  have v := (mem_inter.mp e).1
  have hx := (u.parts v).1
  obtain ⟨x,l⟩ := u.nonempty v
  obtain ⟨i,z,_⟩ := k _ l
  obtain ⟨G,hG,r,p⟩ := Columns.total m (m.trans _ t.1 w) hx ⟨_,l⟩ (s g) q k
  refine ⟨_,v,ImageOf.comp m (cantor_mem m) (t.2.2.2.2 _ w ⟨_,z⟩) ⟨G,hG,r,?_⟩⟩
  intro y hy
  obtain ⟨j,hj,a⟩ := p _ hy
  exact ⟨j,hj,ev_eq (isFunc_iff.mp r).2.1 a⟩

end
end VerificationMaster.Coding
