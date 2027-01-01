import Intrinsic.TraceJobs

/-! Realize the joint type at the actual trace. Only positive tests
are needed here. Complements can be added by the caller. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Forcing Companion
open TA.Tuples
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}


theorem first_play (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (hy : Y ∈ D) (ne : Y.Nonempty)
    (u : IsMeasure D (prod I (CountableIn D Y)) H)
    (snd : Second D I (CountableIn D Y) H (quasi D Y))
    (diag : JointDiag D I (CountableIn D Y) H Y) :
    Prepare D (fun _ M => ∃ a ∈ I, ∀ E ∈ M, E ∈ H → pair a (M ∩ Y) ∈ E) := by
  have q := quasi_ultra m dc ta hy
  have fine (y : Z) (k : y ∈ Y) : prod I (cone D Y y) ∈ H :=
    (snd _ (q.measure.onAlgebra (q.fine y k))).mpr (q.fine y k)
  have c : FirstPlay.Setup D I Y H := ⟨m,dc,hi,hy,ne,u,fine,diag⟩
  have d := FirstPlay.arena c
  have k := FirstPlay.legal c
  have p := Prepare.both m dc (achieves d ta) (Prepare.named m (data k).1)
  have r := Prepare.both m dc (FirstPlay.job_ready c) (FirstPlay.read_ready c)
  apply (Prepare.both m dc p (Prepare.both m dc r (FirstPlay.prepare_cones c))).refine_of
  rintro _ _ _ M _ _ ⟨⟨h,z⟩,⟨jobs,reads⟩,cones⟩
  obtain ⟨b,f,v,hits⟩ := h _ z k
  obtain ⟨a,ha,s,hs,rfl⟩ := mem_prod.mp v.index
  have sub := FirstPlay.exhaust_entries c v jobs reads
  have eq : s = M ∩ Y := by
    ext y
    rw [mem_inter]
    refine ⟨fun t => ⟨sub t,(countable_parts hs).2 t⟩,?_⟩
    intro e
    exact (mem_sep.mp (pair_mem_prod.mp (hits _ (cones _ e.2 e.1) (fine _ e.2))).2).2
  exact ⟨a,ha,eq ▸ hits⟩

end
end UniversalDet.Intrinsic
