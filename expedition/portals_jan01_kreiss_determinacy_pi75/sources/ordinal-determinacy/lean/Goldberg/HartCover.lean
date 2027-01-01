import Goldberg.Lengths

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

def heightMap (D I H G : Z) := graphOn (Cantor D) fun z => typeOfOrder D I H (ev G z)

theorem empty_lt_hart (m : ModelsZF D) (h : Hart D I H) : (∅ : Z) ∈ H := by
  apply void_type h.1
  by_contra n
  have q := (eq_empty H).mpr (fun x j => n ⟨x,j⟩)
  subst H
  exact h.2.1 (emb_of_fn m m.empty (q := fun x => x) (by model)
    (fun _ j => (notMem_empty _ j).elim) (fun _ _ _ _ e => e))

theorem zero_length (i : I ∈ D) (n : I.Nonempty) :
    typeOfOrder D I H (prod I I) = ∅ := by
  have bad : ¬ Proper D I (prod I I) := by
    intro t
    obtain ⟨x,j⟩ := n
    obtain ⟨y,u,_,z⟩ := t.2.2 I (mem_powers.mpr ⟨i,fun _ t => t⟩) ⟨x,j,j⟩
    exact z _ j j (pair_mem_prod.mpr ⟨u,j⟩)
  exact ite_eq_right bad

theorem realize_length (m : ModelsZF D) (i : I ∈ D) (o : I.IsOrdinal) (n : I.Nonempty)
    (d : H ∈ D) (h : Hart D I H) (j : A ∈ H) :
    ∃ R ∈ powers D (prod I I), typeOfOrder D I H R = A := by
  have y := m.product i i
  by_cases a : A.Nonempty
  · obtain ⟨F,t,r,v⟩ := Reduction.image_emb m (m.trans _ d j) i a (h.2.2 _ j)
    let R := (prod I I).sep fun z => ev F (right z) ∈ ev F (left z)
    have e : R ∈ D := by apply Rel.sep m y; unfold left right; model
    have l (x) (u : x ∈ I) (z) (w : z ∈ I) : pair x z ∈ R ↔ ev F z ∈ ev F x := by
      simp only [R,mem_sep,pair_mem_prod,u,w,left_pair,right_pair,true_and]
    have p : Proper D I R := proper_of_values (h.1.mem j) (fun _ u => value r u) l
    refine ⟨R,mem_powers.mpr ⟨e,sep_subset⟩,?_⟩
    rw [length_exact m i o h e p]
    exact (chart_eq (order_of_proper m i e p) (h.1.mem j) ⟨_,t,fun _ u => value r u,v,l⟩).symm
  have b := (eq_empty A).mpr (fun x j => a ⟨x,j⟩)
  exact ⟨_,mem_powers.mpr ⟨y,fun _ l => l⟩,(zero_length i n).trans b.symm⟩

theorem hart_cover (m : ModelsZF D) (i : I ∈ D) (o : I.IsOrdinal) (n : I.Nonempty)
    (d : H ∈ D) (h : Hart D I H) (q : RealCover D (powers D (prod I I)) G) :
    RealCover D H (heightMap D I H G) := by
  have g := q.1
  have f := type_fn m i d
  have b : Fn D (fun z => typeOfOrder D I H (ev G z)) :=
    f.use (g := fun t : Unit → Z => ev G (t ())) (by model)
  refine ⟨graph_mem m (cantor_mem m) b,graph_fn ?_,?_⟩
  · intro x a
    have e := (mem_powers.mp (value q.2.1 a)).1
    by_cases p : Proper D I (ev G x)
    · rw [length_exact m i o h e p]
      exact (order_of_proper m i e p).bound_length o h
    simp only [typeOfOrder,ite_eq_right p]
    exact empty_lt_hart m h
  intro A j
  obtain ⟨R,r,l⟩ := realize_length m i o n d h j
  obtain ⟨x,a,rfl⟩ := im_iff.mp (q.2.2 r)
  exact im_iff.mpr ⟨_,a,(ev_graph a).trans l⟩

end
end VerificationMaster.Goldberg
