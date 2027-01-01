import Literature.TableOf
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}
namespace Labels



structure Lowered (D I U P Q : Z) : Prop where
  old : Q ∈ D
  fn : IsFunc (Cantor D) I Q
  onto : im (Cantor D) (ev Q) = I
  dense : ∀ A ∈ pos D U Q, ∃ B ∈ pos D U P, B ⊆ A
  lifts : pos D U P ⊆ pos D U Q

theorem avoid (m : ModelsZF D) (u : IsMeasure D I U) (o : I.IsOrdinal) (i : omegaZ ∈ I) :
    ∃ a ∈ I, I \ {a} ∈ U := by
  have g (n) := o.mem_trans (natZ_in_omega n) i
  have s (n) : ({natZ n} : Z) ∈ powers D I := mem_powers.mpr
    ⟨m.sing (natZ_mem m n),fun _ e => (mem_singleton.mp e).symm ▸ g n⟩
  rcases u.decides _ (s 0) with b|c
  · refine ⟨_,g 1,u.upward _ b _ (mem_powers.mpr
      ⟨m.difference (dom u) (m.sing (natZ_mem m 1)),fun _ z => (mem_sdiff.mp z).1⟩) ?_⟩
    intro x e
    obtain rfl := mem_singleton.mp e
    exact mem_sdiff.mpr ⟨g 0,fun t => Nat.zero_ne_one (natZ_inj.mp (mem_singleton.mp t))⟩
  exact ⟨_,g 0,c⟩

theorem lower (m : ModelsZF D) (u : IsMeasure D I U) (o : I.IsOrdinal) (i : omegaZ ∈ I)
    (p : P ∈ D) (onto : I ⊆ im (Cantor D) (ev P)) : ∃ Q, Lowered D I U P Q := by
  obtain ⟨a,b,k⟩ := avoid m u o i
  have c := cantor_mem m
  have l := dom u
  have d := m.trans _ l b
  let f := fun x => if ev P x ∈ I then ev P x else a
  let Q := graphOn (Cantor D) f
  have z : Q ∈ D := graph_mem m c (by unfold f; model)
  have g : IsFunc (Cantor D) I Q := graph_fn (by intro x _; unfold f; split <;> assumption)
  have e (x) (h : x ∈ Cantor D) (v : ev P x ∈ I) : ev Q x = ev P x := by
    unfold Q
    rw [ev_graph h]
    exact ite_eq_left v
  refine ⟨Q,z,g,?_,?_,?_⟩
  · ext j
    constructor
    · intro h
      obtain ⟨_,r,rfl⟩ := im_iff.mp h
      exact value g r
    intro h
    obtain ⟨_,r,rfl⟩ := im_iff.mp (onto h)
    exact im_iff.mpr ⟨_,r,e _ r h⟩
  · intro A h
    obtain ⟨B,r,s,w⟩ := Pullback.refine m u z h k
    have sub := (mem_powers.mp (mem_sep.mp r).1).2
    have eq (x) (j : x ∈ B) : ev P x = ev Q x := by
      by_cases v : ev P x ∈ I
      · exact (e x (sub j) v).symm
      exfalso
      apply (mem_sdiff.mp (w _ j)).2
      simp [Q,ev_graph (sub j),f,v]
    have t : im B (ev P) = im B (ev Q) := by
      ext i
      rw [im_iff,im_iff]
      exact exists_congr fun x => and_congr_right fun y => by rw [eq x y]
    exact ⟨_,mem_sep.mpr ⟨(mem_sep.mp r).1,t.symm ▸ (mem_sep.mp r).2⟩,s⟩
  intro A h
  obtain ⟨r,t⟩ := mem_sep.mp h
  have sub := (mem_powers.mp r).2
  have eq (x) (j : x ∈ A) :=
    e _ (sub j) ((u.parts t).2 (im_iff.mpr ⟨x,j,rfl⟩))
  have y : im A (ev Q) = im A (ev P) := by
    ext i
    rw [im_iff,im_iff]
    exact exists_congr fun x => and_congr_right fun h => by rw [eq x h]
  exact mem_sep.mpr ⟨r,y.symm ▸ t⟩

end Labels

end Fusion

end
end UniversalDet.Literature
