import Literature.Decode
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback


theorem of_agreement (h : Source D I U P G) {p q : Z → Prop}
    (e : AE G fun x => p x ↔ q x) : AE G p ↔ AE G q := by
  obtain ⟨A,a,t⟩ := e
  constructor
  · rintro ⟨B,b,k⟩
    obtain ⟨_,s,l,r⟩ := h.gen.directed _ a _ b
    exact ⟨_,s,fun _ i => (t _ (l i)).mp (k _ (r i))⟩
  rintro ⟨B,b,k⟩
  obtain ⟨_,s,l,r⟩ := h.gen.directed _ a _ b
  exact ⟨_,s,fun _ i => (t _ (l i)).mpr (k _ (r i))⟩

theorem generic_test (h : Source D I U P G) (a : Unary D) (f : Family D I I F)
    (eq : AE G fun x => a x = ev F (ev P x)) (t : A ∈ powers D I) :
    test I (measures D I) F A ∈ U ↔ AE G fun x => A ∩ ev P x ∈ a x := by
  have m := h.zf
  have u := h.base
  have old := test_internal m (dom u) (measures_internal m (dom u)) f.1 (mem_powers.mp t).1
  have e : test I (measures D I) F A ∈ U ↔ AE U fun i => i ∈ test I (measures D I) F A :=
    ⟨AE.of_mem,fun b => b.to_mem u (mem_powers.mpr ⟨old,sep_subset⟩)⟩
  rw [e,reflects m u h.old h.gen]
  apply of_agreement h
  obtain ⟨B,b,k⟩ := eq
  refine ⟨_,b,?_⟩
  intro x i
  have r := value h.fn ((h.parts b).2 i)
  change ev P x ∈ test I (measures D I) F A ↔ A ∩ ev P x ∈ a x
  rw [k x i]
  exact test_iff f.2 (entry f.2 r)

/-- A generic internal measure containing the lower segment and all
ground members of V yields the strict comparison in the indicated direction. -/
theorem strict (h : Source D I U P G) (v : IsMeasure D I V)
    (k : K ∈ D) (d : F ∈ D) (idx : Index (measures D I) K F) (a : Unary D)
    (good : AE G fun x => IsMeasure D I (a x) ∧ ev P x ∈ a x)
    (extendsV : ∀ A ∈ V, AE G fun x => A ∈ a x) : Ketonen D I V U := by
  have l := measures_internal h.zf (dom h.base)
  obtain ⟨X,r,p⟩ := good
  obtain ⟨Y,y,f,q⟩ := descend_index h l k d idx a ⟨_,r,fun _ i => measures_iff.mpr (p _ i).1⟩
  refine ⟨_,y,f,?_⟩
  intro A t
  rw [generic_test h a ⟨y,f⟩ q t]
  constructor
  · intro z
    obtain ⟨B,b,e⟩ := extendsV _ z
    obtain ⟨_,s,i,j⟩ := h.gen.directed _ r _ b
    exact ⟨_,s,fun _ w => (p _ (i w)).1.inter _ (e _ (j w)) _ (p _ (i w)).2⟩
  rintro ⟨B,b,e⟩
  by_contra bad
  obtain ⟨C,c,w⟩ := extendsV _ ((v.decides _ t).resolve_left bad)
  obtain ⟨_,s,i,j⟩ := h.gen.directed _ r _ b
  obtain ⟨_,z,t'⟩ := h.both s c
  have m := (p _ (i z)).1
  obtain ⟨_,l⟩ := m.nonempty (m.inter _ (e _ (j z)) _ (w _ t'))
  exact (mem_sdiff.mp (mem_inter.mp l).2).2 (mem_inter.mp (mem_inter.mp l).1).1

end Pullback

end
end UniversalDet.Literature
