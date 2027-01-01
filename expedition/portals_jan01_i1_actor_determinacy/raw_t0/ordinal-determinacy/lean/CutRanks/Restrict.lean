import Literature.Limits

namespace VerificationMaster.CutRanks
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Literature.Pullback Literature.Pullback.CutTree Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r R E S s t : Z}
set_option maxHeartbeats 1900000

open Literature.ComparisonStep

/-- Extend a measure to a larger ordinal along the actual inclusion. -/
def extendTo (D K U : Z) := push D K U (fun x => x)

theorem extend_measure (m : ModelsZF D) (k : K ∈ D) (u : IsMeasure D i U)
    (sub : i ⊆ K) : IsMeasure D K (extendTo D K U) :=
  push_measure m u k (by model) (.of_all u fun _ c => sub c)

theorem extend_iff (u : IsMeasure D i U) (sub : i ⊆ K) (a : A ∈ powers D i) :
    A ∈ extendTo D K U ↔ A ∈ U := by
  have h := mem_powers.mp a
  rw [extendTo,push_iff (mem_powers.mpr ⟨h.1,fun _ t => sub (h.2 t)⟩)]
  exact ⟨fun t => t.to_mem u a,AE.of_mem⟩

theorem restrict_order (m : ModelsZF D) (k : K ∈ D) (o : K.IsOrdinal)
    (l : i ∈ K) (u : IsMeasure D i U) (v : IsMeasure D i V)
    (h : Ketonen D K (extendTo D K U) (extendTo D K V)) :
    Ketonen D i U V := by
  have s := o.subset_of_mem l
  have a := dom u
  have b := u.internal
  obtain ⟨F,f,z⟩ := (characterize m o (extend_measure m k v s) (extend_measure m k u s)).mp h
  have r := f.1.1
  have down := (push_event m v k (f := fun x => x) (by model)
    (.of_all v fun _ t => s t) (p := fun j => j ∈ ev F j) (by model)).mp z
  let g := fun j => if i ∈ ev F j then extendTo D i (ev F j) else U
  have fn : Fn D g := by unfold g extendTo push; zf
  have e (j : Z) (t : j ∈ i) := f.1.atIndex (s t)
  let G := graphOn i g
  have old : Family D i i G := by
    refine ⟨graph_mem m a fn,graph_fn ?_⟩
    intro j t
    unfold g
    split
    · exact measures_iff.mpr (push_measure m (e _ t) a (by model) (AE.of_mem (by assumption)))
    exact measures_iff.mpr u
  have q (j : Z) (t : j ∈ i) (p : j ∈ ev F j) (A : Z) (ha : A ∈ powers D i) :
      A ∈ ev G j ↔ A ∈ ev F j := by
    have w := e _ t
    have y := w.upward _ p _ (mem_powers.mpr ⟨a,s⟩) ((o.mem l).subset_of_mem t)
    have d := mem_powers.mp ha
    have big : A ∈ powers D K := mem_powers.mpr ⟨d.1,fun _ t => s (d.2 t)⟩
    simp only [G,ev_graph t,g,y,↓reduceIte,extendTo,push_iff ha]
    exact ⟨fun t => t.to_mem w big,AE.of_mem⟩
  apply (characterize m (o.mem l) v u).mpr
  refine ⟨_,⟨old,?_⟩,?_⟩
  · intro A w
    have d := mem_powers.mp w
    have big : A ∈ powers D K := mem_powers.mpr ⟨d.1,fun _ t => s (d.2 t)⟩
    rw [← extend_iff u s w,f.2 _ big]
    have z' := push_event m v k (f := fun x => x) (by model)
      (.of_all v fun _ t => s t) (p := fun j => A ∈ ev F j) (by have a := d.1; model)
    exact z'.trans (AE.by_agreement v (down.mono v fun j t y => (q _ t y _ w).symm))
  exact down.mono v fun j t y =>
    (q _ t y j (mem_powers.mpr ⟨m.trans _ a t,(o.mem l).subset_of_mem t⟩)).mpr y

def Trichotomy (D K : Z) : Prop :=
  ∀ P Q, IsMeasure D K P → IsMeasure D K Q →
    P = Q ∨ Ketonen D K P Q ∨ Ketonen D K Q P

theorem trichotomy_below (m : ModelsZF D) (k : K ∈ D) (o : K.IsOrdinal)
    (d : Trichotomy D K) (l : i ∈ K) : Trichotomy D i := by
  intro P Q p q
  have s := o.subset_of_mem l
  rcases d _ _ (extend_measure m k p s) (extend_measure m k q s) with a|a|a
  · left
    apply agree m p q
    intro A h
    have t := p.onAlgebra h
    rwa [← extend_iff q s t,← a,extend_iff p s t]
  · exact .inr (.inl (restrict_order m k o l p q a))
  exact .inr (.inr (restrict_order m k o l q p a))

end
end VerificationMaster.CutRanks
