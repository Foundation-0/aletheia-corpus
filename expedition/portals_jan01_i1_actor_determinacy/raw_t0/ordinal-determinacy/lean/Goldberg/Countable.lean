import Goldberg.Successor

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

theorem divide (m : ModelsZF D)
    (l : DecideOn D (fun x => A₀ x ∧ B₀ x) p₀)
    (r : DecideOn D (fun x => A₀ x ∧ ¬ B₀ x) p₀) :
    DecideOn D A₀ p₀ := by
  constructor
  · apply Positive.iff (Positive.or m l.1 r.1)
    intro _ _
    tauto
  apply Positive.iff (Positive.or m l.2 r.2)
  intro _ _
  tauto

def numberOf (x : Z) := if x.Nonempty then firstIn x else natZ 0

theorem number_in (m : ModelsZF D) (a : x ∈ Cantor D) : numberOf x ∈ omegaZ := by
  unfold numberOf
  split
  · rename_i h
    have b := (mem_powers.mp a).2
    exact b (Heights.minimum (natural_bound m).ord b h).1
  exact natZ_in_omega 0

theorem number_fn (m : ModelsZF D) : Fn D numberOf := by
  have z := m.empty
  have w := natZ_mem m 0
  rw [show numberOf = fun x => if ∃ i ∈ x, i = i then firstIn x else natZ 0 from by
    funext x; unfold numberOf; congr 1; simp [ZFSet.Nonempty,Set.Nonempty]]
  unfold firstIn
  uniform

theorem piecewise_number (m : ModelsZF D) (q : Positive D A₀) (u : ContinuousAt D A₀ f)
    (h : ∀ B : Z → Prop, Positive D B → (∀ x, B x → A₀ x) →
      NaturalAt D B (fun x => numberOf (f x)) → DecideOn D B p₀) : DecideOn D A₀ p₀ := by
  have b := Project.restrict m q (witness_bit m) u u
  have c : On D A₀ fun x => ¬ (f x).Nonempty := by
    apply On.iff (equality m q u (constant_real (empty_real m)))
    intro x _ _
    exact ⟨by rintro e ⟨_,j⟩; rw [e] at j; exact notMem_empty _ j,
      fun y => ZFSet.ext fun z => iff_of_false (fun v => y ⟨z,v⟩) (notMem_empty _)⟩
  apply divide m (B₀ := fun x => (f x).Nonempty)
  · apply h _ b (fun _ t => t.1)
    refine ⟨(number_fn m).use u.1,fun _ j t => number_in m (u.2.1 _ j t.1),?_⟩
    intro x s j t l r
    have y := r.map fun _ z => And.intro z.1 z.2.1
    have w := first_steady (u.2.1 _ j t.1) t.2 (u.2.2 j t.1 l y)
      (r.map fun _ z => ⟨u.2.1 _ z.1 z.2.1,z.2.2⟩)
    exact (w.both r).map fun _ v => by
      simp only [numberOf,ite_eq_left t.2,ite_eq_left v.2.2.2]; exact v.1
  apply h _ c (fun _ t => t.1)
  refine ⟨(number_fn m).use u.1,fun _ j t => number_in m (u.2.1 _ j t.1),?_⟩
  intro x s j t l r
  exact r.map fun _ v => by simp only [numberOf,ite_eq_right t.2,ite_eq_right v.2.2]

theorem NaturalAt.smaller (u : NaturalAt D A₀ f) (v : ∀ x, B₀ x → A₀ x) :
    NaturalAt D B₀ f :=
  ⟨u.1,fun _ j t => u.2.1 _ j (v _ t),fun j t l q =>
    u.2.2 j (v _ t) l (q.map fun _ e => ⟨e.1,v _ e.2⟩)⟩

theorem countable (m : ModelsZF D) :
    RankedCover D omegaZ (graphOn (Cantor D) numberOf) := by
  refine ⟨⟨graph_mem m (cantor_mem m) (number_fn m),graph_fn (fun _ a => number_in m a),?_⟩,?_⟩
  · intro i t
    obtain ⟨x,h,b,e⟩ := point_marker m t
    exact im_iff.mpr ⟨x,h,by rw [ev_graph h,numberOf,ite_eq_left b,e]⟩
  apply crossed m
  apply piecewise_number m (top m) (arg_cont m)
  intro A a _ l
  apply piecewise_number m a (param_cont m)
  intro B b c r
  apply DecideOn.iff (read_digit m b (r.real m) (l.smaller c))
  intro z j _
  rw [ev_graph (show arg D z ∈ Cantor D from col_mem m 1 j),
    ev_graph (show param D z ∈ Cantor D from col_mem m 2 j)]

end
end VerificationMaster.Goldberg
