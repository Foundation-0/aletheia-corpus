import Intrinsic.TraceSecondControl
import Intrinsic.TraceSecondJobs

/-! The same trace M ∩ Y both realizes the canonical measure and
belongs to the elementary extension with ordinal control. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Forcing Companion
open TA.Tuples
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

variable {K : Z}

namespace SecondPlay

theorem extend (c : Setup D X L U) (ta : Weak.Universal D)
    (sub : CountableIn D X ⊆ L) :
    Prepare D (fun _ M => ∃ B, Control.Extension D (CountableIn D X) L U M B (M ∩ X)) := by
  have m := c.zf
  have dc := c.dc
  have d := arena c
  have k := legal c
  have p := Prepare.both m dc (achieves d ta) (Prepare.named m (data k).1)
  have r := Prepare.both m dc (job_ready c) (read_ready c)
  have enum := Prepare.both m dc r (prepare_cones m c.base)
  have hull := Prepare.both m dc (Control.closed d sub) (control d sub)
  apply (Prepare.both m dc p (Prepare.both m dc enum hull)).refine_of
  rintro _ _ _ M hm _ ⟨⟨h,z⟩,⟨⟨jobs,reads⟩,cones⟩,closed,ctl⟩
  obtain ⟨b,f,v,hits⟩ := h _ z k
  have small := exhaust_entries c v jobs reads
  have eq : b = M ∩ X := by
    ext x
    rw [mem_inter]
    refine ⟨fun t => ⟨small t,(countable_parts v.index).2 t⟩,?_⟩
    intro e
    exact (mem_sep.mp (hits _ (cones _ e.2 e.1) (c.ultra.fine _ e.2))).2
  rw [← eq]
  exact ⟨_,Control.hull_small d sub v hm,closed _ _ _ v,fun _ a =>
    Control.mem_hull.mpr (.inr (.inl (mem_inter.mp a))),Control.mem_hull.mpr (.inl rfl),
    v.index,hits,ctl _ _ _ v⟩

end SecondPlay

theorem second_play (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hy : Y ∈ D) (ne : Y.Nonempty) (hx : X ∈ D) (tr : X.IsTransitive)
    (sub : CountableIn D Y ⊆ X) (hk : K ∈ CountableIn D X) (v : FineMeasure D Y V) :
    Prepare D (fun _ M => ∃ B ∈ CountableIn D X, K ⊆ B ∧ Hull B X ∧ M ∩ X ⊆ B ∧
      M ∩ Y ∈ B ∧ Controlled (CountableIn D Y) M B (M ∩ Y) ∧
      ∀ A ∈ M, A ∈ powers D (CountableIn D Y) → (A ∈ V ↔ M ∩ Y ∈ A)) := by
  obtain ⟨L,hl,_,s,J,hj,all⟩ := Prepare.realize m (m.un hx (sequences_in m hy))
    (Prepare.both m dc (Language.prepare_hull m dc hx tr) (Prepare.seed hx hk))
  have t : X ⊆ L := fun _ h => s (mem_union.mpr (.inl h))
  have c : SecondPlay.Setup D Y L V :=
    ⟨m,dc,hy,ne,v,hl,fun _ h => s (mem_union.mpr (.inr h))⟩
  have p := SecondPlay.extend c ta (fun _ h => t (sub h))
  apply (Prepare.both m dc (Prepare.seed hl hj)
    (Prepare.both m dc p (trace_complements m (countable_in m hy)))).refine_of
  rintro _ _ _ M _ _ ⟨seed,⟨B,e⟩,co⟩
  have inc : J ⊆ B := fun _ h => e.contains (mem_inter.mpr ⟨seed h,(countable_parts hj).2 h⟩)
  obtain ⟨elem,named⟩ := all B e.countable inc e.closed
  refine ⟨_,trace_small m hx e.countable,fun _ h =>
    mem_inter.mpr ⟨named h,(countable_parts hk).2 h⟩,elem,?_,
    mem_inter.mpr ⟨e.seed,sub e.point⟩,?_,trace_decisions v.measure co e.hits⟩
  · intro x k
    obtain ⟨a,b⟩ := mem_inter.mp k
    exact mem_inter.mpr ⟨e.contains (mem_inter.mpr ⟨a,t b⟩),b⟩
  · exact fun _ h => e.controlled _ (mem_inter.mp h).1

end
end UniversalDet.Intrinsic
