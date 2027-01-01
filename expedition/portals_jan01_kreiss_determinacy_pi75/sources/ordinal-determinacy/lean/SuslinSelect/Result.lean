import SuslinSelect.Outputs

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
theorem branch (m : ModelsZF D) (c : Closed D K T) (a : At T x y t) :
    At T x (output D K T x) (labels D K T x) := by
  have h := (c.types a).1
  have z : output D K T x ∈ Cantor D :=
    mem_powers.mpr ⟨(output_fn m c).val (mem_powers.mp h).1,sep_subset⟩
  have f : IsFunc omegaZ K (labels D K T x) := by
    refine ⟨sep_subset,?_⟩
    intro i b
    obtain ⟨n,rfl⟩ := omegaZ_cases b
    have p := natZ_in_omega (n+1)
    have q := natZ_lt.mpr (Nat.lt_succ_self n)
    obtain ⟨u,v,d⟩ := best D K a p
    exact ⟨_,(d.label c p q).mpr rfl,fun _ => (d.label c p q).mp⟩
  apply c.limit _ h _ z _ (stream.mpr ⟨labels_old m c h,f⟩)
  intro n b
  obtain ⟨u,v,d⟩ := best D K a b
  obtain ⟨_,l,r⟩ := c.types d.1
  exact ⟨_,h,_,l,_,r,d.1,fun _ _ => Iff.rfl,fun _ j =>
    ⟨d.bit c b j,ev_eq (isFunc_iff.mp f).2.1 ((d.label c b j).mpr rfl)⟩⟩

/-- An actual internal uniformizer on the whole given subdomain of
a projected closed relation, with no determinacy or choice premise. -/
theorem select (m : ModelsZF D) (s : Suslin D S) (b : B ∈ powers D (Cantor D))
    (total : ∀ x ∈ B, ∃ y ∈ Cantor D, pair x y ∈ S) :
    ∃ F ∈ D, IsFunc B (Cantor D) F ∧ ∀ x ∈ B, pair x (ev F x) ∈ S := by
  obtain ⟨_,_,K,T,c,p⟩ := s
  obtain ⟨v,j⟩ := mem_powers.mp b
  have f := output_fn m c
  have d (x) (h : x ∈ B) : output D K T x ∈ Cantor D :=
    mem_powers.mpr ⟨f.val (m.trans _ v h),sep_subset⟩
  refine ⟨_,graph_mem m v f,graph_fn d,?_⟩
  intro x h
  obtain ⟨y,k,u⟩ := total _ h
  obtain ⟨t,_,a⟩ := (p x (j h) y k).mp u
  rw [ev_graph h]
  have q := branch m c a
  exact (p _ (j h) _ (d x h)).mpr ⟨_,(c.types q).2.2,q⟩

theorem uniform (m : ModelsZF D) (d : DensePairs D U P) : Pullback.Uniform D U P := by
  intro A h R r s a
  obtain ⟨B,b,u,S,k,l,v⟩ := d _ h _ r s a
  obtain ⟨F,f,w,e⟩ := select m k (mem_sep.mp b).1 v
  exact ⟨_,b,u,_,f,w,fun _ i => l (e _ i)⟩

end
end VerificationMaster.SuslinSelect
