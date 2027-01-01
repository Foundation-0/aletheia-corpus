import Foundations.OrderMonotone

/-! The order relation, the name of the filter and the forcing
test for a given point are natural under elementary embeddings. -/
namespace UniversalDet.Foundations.OrderTest
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}
open Blend
variable {β' ξ : Ord}
open Foundation

def FilterShape (M P N : Z) :=
  (∀ z ∈ N, ∃ q ∈ P, ∃ t ∈ M, Trace Collects M q q t ∧ z = pair t q) ∧
  ∀ q ∈ P, ∃ t ∈ M, Trace Collects M q q t ∧ pair t q ∈ N

theorem shape_code (p n : ι) :
    Expressible (fun W v => FilterShape W (v p) (v n)) := by
  unfold FilterShape
  apply Expressible.conj
  · apply Expressible.boundedAll
    apply Expressible.bounded
    apply Expressible.bound
    apply Expressible.conj (trace_code collects_code _ _ _)
    firstOrder
  apply Expressible.boundedAll
  apply Expressible.bound
  apply Expressible.conj (trace_code collects_code _ _ _)
  firstOrder

theorem shape_iff (m : ModelsZF M) (hp : P ∈ M) :
    FilterShape M P N ↔ N = filterName P := by
  constructor
  · rintro ⟨l,r⟩
    ext z
    constructor
    · intro h
      obtain ⟨_,i,_,j,t,rfl⟩ := l _ h
      have k := m.trans _ hp i
      rw [(check_iff m k k j).mp t]
      exact mem_range.mpr ⟨⟨_,i⟩,rfl⟩
    intro h
    obtain ⟨q,rfl⟩ := mem_range.mp h
    obtain ⟨_,j,t,v⟩ := r _ q.property
    have k := m.trans _ hp q.property
    rwa [(check_iff m k k j).mp t] at v
  rintro rfl
  have v {q} (i : q ∈ P) := (check_recursive m (m.trans _ hp i)).total (m.trans _ hp i)
  constructor
  · intro z h
    obtain ⟨q,rfl⟩ := mem_range.mp h
    exact ⟨_,q.property,_,(v q.property).1,(v q.property).2,rfl⟩
  exact fun _ i => ⟨_,(v i).1,(v i).2,mem_range.mpr ⟨⟨_,i⟩,rfl⟩⟩

theorem map_filter (m : ModelsZF M) (j : Image M) (n : ModelsZF j.target) (p : P ∈ M) :
    j.map (filterName P) = filterName (j.map P) := by
  have l := (shape_code (0 : Fin 2) 1).transfer j.elem m.trans n.trans ![P,filterName P]
    (by intro i; fin_cases i; exact p; exact filterName_mem m p)
  exact (shape_iff n (j.elem.maps p)).mp (l.mp ((shape_iff m p).mpr rfl))

def EndShape (K P R : Z) :=
  (∀ z ∈ R, ∃ x ∈ P, ∃ y ∈ P, z = pair x y ∧ EndExtends K y x) ∧
  ∀ x ∈ P, ∀ y ∈ P, EndExtends K y x → pair x y ∈ R

theorem end_iff : EndShape K P R ↔ R = endSteps K P := by
  have sub : endSteps K P ⊆ prod P P := by unfold endSteps filterPairs; exact sep_subset
  constructor
  · rintro ⟨l,r⟩
    ext z
    constructor
    · intro h
      obtain ⟨_,i,_,j,rfl,e⟩ := l _ h
      exact end_step.mpr ⟨i,j,e⟩
    intro h
    obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp (sub h)
    exact r _ i _ j (end_step.mp h).2.2
  rintro rfl
  refine ⟨?_,fun _ i _ j e => end_step.mpr ⟨i,j,e⟩⟩
  intro z h
  obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp (sub h)
  exact ⟨_,i,_,j,rfl,(end_step.mp h).2.2⟩

theorem map_end (m : ModelsZF M) (j : Image M) (k : K ∈ M) (p : P ∈ M) :
    j.map (endSteps K P) = endSteps (j.map K) (j.map P) := by
  have c : Expressible (fun _ (v : Fin 3 → Z) => EndShape (v 0) (v 1) (v 2)) := by
    unfold EndShape EndExtends
    firstOrder
  have l := c.transfer j.elem m.trans j.trans ![K,P,endSteps K P] (by
    intro i; fin_cases i; exact k; exact p; exact (step_base m k p).order.order)
  exact end_iff.mp (l.mp (end_iff.mpr rfl))

end
end UniversalDet.Foundations.OrderTest
