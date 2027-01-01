import Literature.Equality
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace ComparisonStep
open Propagation
variable {S T E R' U' V' : Z}


theorem paths (m : ModelsZF D) (p : ℕ → Z) (h : Coded D p) : seqZ p ∈ D := by
  obtain ⟨f,g,w⟩ := h
  have eq : seqZ p = graphOn omegaZ f := by
    ext z
    rw [seqZ,mem_range,mem_graphOn]
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨_,natZ_in_omega n,by rw [w]⟩
    rintro ⟨i,k,rfl⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases k
    exact ⟨n,by rw [w]⟩
  rw [eq]
  exact graph_mem m m.omega_mem g

theorem real_options (m : ModelsZF D) (idx : Pullback.Indexed D) (s : S ∈ D) (r : R ∈ D)
    (t : ∀ x ∈ S, ∃ y ∈ S, pair x y ∈ R) :
    ∃ A ∈ D, ∃ B ∈ D, ∀ x ∈ S, (ev A x).Nonempty ∧ ∀ z ∈ ev A x, z ∈ Cantor D ∧
      ev B (pair x z) ∈ S ∧ pair x (ev B (pair x z)) ∈ R := by
  obtain ⟨I,i,o,F,f,p⟩ := idx S s
  have c := cantor_mem m
  let Y := fun x => I.sep fun j =>
    ∃ z ∈ Cantor D, ev (ev F j) z ∈ S ∧ pair x (ev (ev F j) z) ∈ R
  let q := fun x => ev F (firstIn (Y x))
  let good := fun x => (Cantor D).sep fun z =>
    ev (q x) z ∈ S ∧ pair x (ev (q x) z) ∈ R
  have a : Fn D Y := by unfold Y; model
  have b : Fn D q := by unfold q firstIn; model
  have e : Fn D good := by unfold good; model
  let g := fun z => ev (q (left z)) (right z)
  have l : Fn D left := by unfold left; model
  have u : Fn D right := by unfold right; model
  have d : Fn D g := by unfold g; model
  refine ⟨_,graph_mem m s e,_,graph_mem m (m.product s c) d,?_⟩
  intro x h
  rw [ev_graph h]
  constructor
  · obtain ⟨y,v,w⟩ := t _ h
    obtain ⟨j,k,z,b,rfl⟩ := p _ v
    have n : (Y x).Nonempty := ⟨_,mem_sep.mpr ⟨k,_,b,v,w⟩⟩
    obtain ⟨j',e,t',_⟩ := (pick m i o (A := I) (fun _ z => z)).picks _
      (a.val (m.trans _ s h)) sep_subset n
    have eq := (pair_graphOn.mp t').2
    change j' = firstIn (Y x) at eq
    obtain ⟨z',r',k'⟩ := (mem_sep.mp e).2
    refine ⟨_,mem_sep.mpr ⟨r',?_⟩⟩
    unfold q
    rwa [← eq]
  intro z h'
  obtain ⟨k,w⟩ := mem_sep.mp h'
  simp only [ev_graph (pair_mem_prod.mpr ⟨h,k⟩),g,left_pair,right_pair]
  exact ⟨k,w⟩

end ComparisonStep

end
end UniversalDet.Literature
