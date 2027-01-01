import Foundations.SimulationSpace

/-! Restricting a sufficiently large elementary embedding provides a
witness to the finite test in its target. -/
namespace UniversalDet.Foundations.Simulation
noncomputable section
open ZFSet OrdinalDefinition
variable {M S T D X : Z} {j : Z → Z}

structure Frame (M S T D X : Z) (j : Z → Z) : Prop where
  model : ModelsZF M
  dom : D.IsTransitive
  src : S.IsTransitive
  dst : T.IsTransitive
  small : D ⊆ S
  inc : S ⊆ T
  sub : T ⊆ M
  cap : Capacity M D X
  elem : Elementary (fun _ => False) S T j
  fix : ∀ i ∈ omegaZ, j i = i

namespace Frame
variable (f : Frame M S T D X j)
include f

theorem step {R : Rule} (code : RuleCode R) :
    Step (op R) T omegaZ (graphOn D j) X (j X) := by
  intro n hn B _ b _ C _ c _ eb ec
  obtain ⟨hb,rfl⟩ := pair_graphOn.mp eb
  obtain ⟨hc,rfl⟩ := pair_graphOn.mp ec
  have sub : D ⊆ M := fun _ k => f.sub (f.inc (f.small k))
  obtain ⟨k,rfl⟩ := omegaZ_cases hn
  obtain ⟨A,hA,ev⟩ := table_in f.model f.dom f.cap sub code (sub hb) (sub hc) k
  refine ⟨_,f.inc (f.small hA),_,f.elem.maps (f.small hA),pair_graphOn.mpr ⟨hA,rfl⟩,
    fun p h => ev p (f.sub h),?_⟩
  have hv : InModel S ![natZ k,X,B,C,A] := by
    intro i; fin_cases i
    · exact f.small (f.dom _ f.cap.2.1 hn)
    · exact f.small f.cap.1
    · exact f.small hb
    · exact f.small hc
    · exact f.small hA
  have e : op R T (j (natZ k)) (j X) (j B) (j C) (j A) :=
    ((op_code code 0 1 2 3 4).transfer f.elem f.src f.dst _ hv).mp
      (fun p h => ev p (f.sub (f.inc h)))
  rwa [f.fix _ hn] at e

theorem relates : Relates T omegaZ (graphOn D j) X (j X) := by
  have hx := f.small f.cap.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x h
    have l := f.dom _ f.cap.1 h
    exact ⟨_,(f.elem.mem (f.small l) hx).mp h,pair_graphOn.mpr ⟨l,rfl⟩⟩
  · intro x _ y _ z _ a b
    exact (pair_graphOn.mp a).2.trans (pair_graphOn.mp b).2.symm
  · exact fun i h => pair_graphOn.mpr ⟨f.dom _ f.cap.2.1 h,(f.fix i h).symm⟩
  · intro p _ q _ A _ a _ u v
    obtain ⟨hp,rfl⟩ := pair_graphOn.mp u
    obtain ⟨ha,rfl⟩ := pair_graphOn.mp v
    exact f.elem.mem (f.small hp) (f.small ha)
  intro n hn p hp u
  obtain ⟨k,rfl⟩ := omegaZ_cases hn
  have low := f.dom _ f.cap.2.2.1 (space (f.sub hp) u)
  have ps := f.small low
  refine ⟨_,f.elem.maps ps,pair_graphOn.mpr ⟨low,rfl⟩,?_,?_⟩
  · have hv : InModel S ![natZ k,X,p] := by
      intro i; fin_cases i
      · exact f.small (f.dom _ f.cap.2.1 hn)
      · exact hx
      · exact ps
    have e : IsFunc (j (natZ k)) (j X) (j p) :=
      ((Expressible.mapping 0 1 2).transfer f.elem f.src f.dst _ hv).mp u
    rwa [f.fix _ hn] at e
  intro i hi x _ y _ a b
  obtain ⟨l,_,rfl⟩ := natZ_cases hi
  obtain ⟨_,rfl⟩ := pair_graphOn.mp b
  have entry := f.elem.entry f.src f.dst ps a
  rwa [f.fix _ (natZ_in_omega l)] at entry

theorem witness : Test T omegaZ (graphOn D j) X (j X) := by
  refine ⟨f.relates,?_,?_,?_,?_,?_⟩
  · apply f.step (R := fun U i k p => Match U i k p Eq)
    intro ι x b c p; unfold Match; firstOrder
  · apply f.step (R := fun U i k p => Match U i k p (· ∈ ·))
    intro ι x b c p; unfold Match; firstOrder
  · apply f.step (R := fun _ B _ p => p ∉ B)
    intro ι x b c p; firstOrder
  · apply f.step (R := fun _ B C p => p ∈ B ∧ p ∈ C)
    intro ι x b c p; firstOrder
  apply f.step (R := fun _ B _ p => ∃ q ∈ B, ∀ z ∈ p, z ∈ q)
  intro ι x b c p; firstOrder

end Frame
end
end UniversalDet.Foundations.Simulation
