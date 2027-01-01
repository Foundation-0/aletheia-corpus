import Goldberg.Wide

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}

def truncateMap (D A P : Z) := graphOn (Cantor D) fun x =>
  if ev P x ∈ A then ev P x else ∅

theorem truncate_cover (m : ModelsZF D) (a : A ∈ D) (e : ∅ ∈ A)
    (h : A ⊆ I) (p : RealCover D I P) : RealCover D A (truncateMap D A P) := by
  have z := m.empty
  have l := p.1
  refine ⟨graph_mem m (cantor_mem m) (by model),graph_fn ?_,?_⟩
  · intro x b
    split <;> assumption
  intro x i
  obtain ⟨y,j,rfl⟩ := im_iff.mp (p.2.2 (h i))
  exact im_iff.mpr ⟨_,j,by rw [truncateMap,ev_graph j,ite_eq_left i]⟩

theorem trunc_less (x y A : Z) : ((if x ∈ A then x else (∅ : Z)) ∈
    (if y ∈ A then y else (∅ : Z))) ↔
    y ∈ A ∧ ((x ∈ A ∧ x ∈ y) ∨ (x ∉ A ∧ (∅ : Z) ∈ y)) := by
  split <;> split <;> simp [*]

theorem truncate_rank (m : ModelsZF D) (a : A ∈ D) (o : A.IsOrdinal) (n : A.Nonempty)
    (i : I.IsOrdinal) (h : A ⊆ I) (p : RankedCover D I P) :
    ∃ R, RankedCover D A R := by
  rcases (o.subset_iff_eq_or_mem i).mp h with e|t
  · subst I; exact ⟨_,p⟩
  have z := void_type o n
  obtain ⟨u,b,q⟩ := im_iff.mp (p.1.2.2 t)
  obtain ⟨v,c,r⟩ := im_iff.mp (p.1.2.2 (h z))
  refine ⟨_,truncate_cover m a z h p.1,?_⟩
  apply crossed m
  have d := top m
  have x := arg_cont (A₀ := fun _ => True) m
  have y := param_cont (A₀ := fun _ => True) m
  have e := Cross.pull m p.2 d x (constant_real b)
  have w := Cross.pull m p.2 d y (constant_real b)
  have g := Cross.pull m p.2 d (constant_real c) y
  have l := Cross.pull m p.2 d x y
  apply DecideOn.iff (w.and m ((e.and m l).or m (e.neg.and m g)))
  intro s j k
  rw [q,r,truncateMap,ev_graph (x.2.1 _ j k),ev_graph (y.2.1 _ j k),trunc_less]

theorem countable_union (m : ModelsZF D) (dc : DC D) (a : A ∈ D) (o : A.IsOrdinal) (h : omegaZ ⊆ A)
    (f : F ∈ D) (l : ∀ i ∈ omegaZ, ev F i ⊆ A) (q : ∀ x ∈ A, ∃ i ∈ omegaZ, x ∈ ev F i)
    (v : ∀ i ∈ omegaZ, (ev F i).IsOrdinal)
    (w : ∀ i ∈ omegaZ, ∃ P, RankedCover D (ev F i) P) :
    ∃ R, RankedCover D A R := by
  obtain ⟨K,B,b⟩ := gather m dc a f l w
  obtain ⟨L,_,j,t,P,p⟩ := blocks_length b o l h q v
  exact truncate_rank m a o ⟨_,h (natZ_in_omega 0)⟩ j t p

end
end VerificationMaster.Goldberg
