import Boundary.RealChoice
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}


/-- Martin's cone dichotomy, restricted to Turing-invariant sets. -/
def ConeTheorem :=
  ∀ D, ModelsZF D → AD D → Total D (degrees D) (martin D)

theorem degrees_old (m : ModelsZF D) : degrees D ∈ D :=
  im_mem m (cantor_mem m) (Machine.degree_fn m)

theorem martin_old (m : ModelsZF D) : martin D ∈ D := by
  have k := degrees_old m
  have c := cantor_mem m
  apply Rel.sep m (m.power _ k)
  model

def joinReal (D F : Z) := omegaZ.sep fun k =>
  ∃ i ∈ omegaZ, ∃ j ∈ omegaZ, num D i j = k ∧ j ∈ ev F i

theorem join_real (m : ModelsZF D) (a : F ∈ D) : joinReal D F ∈ Cantor D := by
  have w := m.omega_mem
  have tab := table_mem m
  refine mem_powers.mpr ⟨Rel.sep m w ?_,sep_subset⟩
  unfold num
  model

theorem join_computes (m : ModelsZF D) (a : i ∈ omegaZ) :
    Computes (joinReal D F) (ev F i) := by
  obtain ⟨i,rfl⟩ := omegaZ_cases a
  have h : Nat.Primrec (fun j => Nat.pair i j) :=
    (Nat.Primrec.const i).pair Nat.Primrec.id
  have b : Nat.RecursiveIn {oracle (joinReal D F)} (oracle (joinReal D F)) := .oracle _ rfl
  apply RecursiveIn.iff_nat.mpr
  apply (b.comp h.recursiveIn).of_eq
  intro j
  have eq : natZ (Nat.pair i j) ∈ joinReal D F ↔ natZ j ∈ ev F (natZ i) := by
    rw [joinReal,mem_sep,and_iff_right (natZ_in_omega _),← num_eq m]
    constructor
    · rintro ⟨l,hl,k,hk,t,v⟩
      obtain ⟨rfl,rfl⟩ := (num_inj m hl hk (natZ_in_omega i) (natZ_in_omega j)).mp t
      exact v
    · exact fun y => ⟨_,natZ_in_omega i,_,natZ_in_omega j,rfl,y⟩
  simp [oracle,bit]
  split_ifs <;> first | rfl | tauto

def bases (D F i : Z) := (Cantor D).sep fun x =>
  ev F i ∈ martin D → ∀ d ∈ degrees D, x ∈ d → d ∈ ev F i

theorem many_cones (m : ModelsZF D) (ad : AD D) (hf : F ∈ D) :
    ∃ d ∈ degrees D, ∀ i ∈ omegaZ, ev F i ∈ martin D → d ∈ ev F i := by
  have w := m.omega_mem
  have t := martin_old m
  have u := degrees_old m
  have c := cantor_mem m
  have k : Fn D (bases D F) := by unfold bases; model
  have b : ChoiceGame.RealFamily D (graphOn omegaZ (bases D F)) := by
    refine ⟨graph_mem m w k,graph_fn fun _ a => mem_powers.mpr ⟨k.val (m.trans _ w a),sep_subset⟩,?_⟩
    intro i a
    rw [ev_graph a]
    by_cases e : ev F i ∈ martin D
    · obtain ⟨x,hx,q⟩ := (mem_sep.mp e).2
      exact ⟨_,mem_sep.mpr ⟨hx,fun _ => q⟩⟩
    · have z : (∅ : Z) ∈ Cantor D := mem_powers.mpr ⟨m.empty,fun _ h => (notMem_empty _ h).elim⟩
      exact ⟨_,mem_sep.mpr ⟨z,fun h => (e h).elim⟩⟩
  obtain ⟨G,hg,g,h⟩ := ad_real_choice m ad b
  have p := join_real m hg
  have d : degree D (joinReal D G) ∈ degrees D := im_iff.mpr ⟨_,p,rfl⟩
  refine ⟨_,d,?_⟩
  intro i a e
  have r := h i a
  rw [ev_graph a] at r
  exact (mem_sep.mp r).2 e _ d (mem_sep.mpr ⟨value g a,join_computes m a⟩)

theorem martin_measure (cone : ConeTheorem) : MartinTheorem := by
  intro D m ad
  apply from_tests m (degrees_old m) (martin_old m) sep_subset (cone D m ad)
  intro s a
  obtain ⟨F,hf,u,c⟩ := lists_of_count a m
  obtain ⟨d,b,h⟩ := many_cones m ad hf
  refine ⟨_,b,?_⟩
  intro A e y
  obtain ⟨i,r,t⟩ := c _ e
  rw [← ev_eq u t] at y ⊢
  exact h _ r y


end
end UniversalDet.Boundary

