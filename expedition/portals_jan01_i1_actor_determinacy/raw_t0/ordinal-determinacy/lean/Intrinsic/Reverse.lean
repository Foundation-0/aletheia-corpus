import Intrinsic.Synchronize
import Intrinsic.Rows

/-! Reverse disintegration for arbitrary joint laws. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}


theorem singleton_columns (m : ModelsZF D) (hi : I ∈ D) (v : IsMeasure D J V)
    (h : IsMeasure D (prod I J) H) (single : ∀ t ∈ J, t = ∅) :
    ∃ P, Columns D I J V H P := by
  let test := fun z i => z = pair i ∅
  have z0 := m.empty
  have one (z : Z) : ∀ x ∈ D, ∀ y ∈ D, test z x → test z y → x = y := by
    rintro x _ y _ rfl e
    exact (pair_inj.mp e).1
  let f := fun z => pickValue D (test z)
  have code : Fn D f := Tm.pickValueOf (p := fun v : Unit → Z => test (v ())) m
    (by unfold test; model) (fun _ _ => one _)
  have eq (z) (a : z ∈ prod I J) : f z ∈ I ∧ pair (f z) ∅ = z := by
    obtain ⟨i,b,t,k,rfl⟩ := mem_prod.mp a
    rw [single t k]
    have r : f (pair i ∅) = i := pickValue_eq (one _) (m.trans _ hi b) rfl
    rw [r]
    exact ⟨b,rfl⟩
  have good : AE H fun z => f z ∈ I := AE.of_all h fun _ a => (eq _ a).1
  have u := push_measure m h hi code good
  have p := u.internal
  refine ⟨_,family_graph m (dom v) (f := fun _ => push D I H f) (by model) (fun _ _ => u),?_⟩
  intro E a
  have e := (mem_powers.mp a).1
  have step : E ∈ H ↔ AE (push D I H f) (fun i => pair i ∅ ∈ E) := by
    rw [push_event m h hi code good (by model)]
    exact Iff.trans ⟨AE.of_mem,fun l => l.to_mem h a⟩
      (AE.congr h fun _ k => by rw [(eq _ k).2])
  refine step.trans ((AE.const v).symm.trans (AE.congr v ?_))
  intro t k
  rw [ev_graph k,single t k]

theorem reversecolumns (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (wo : Wellorderable D I) (hy : Y ∈ D)
    (u : IsMeasure D (prod I (CountableIn D Y)) H)
    (snd : Second D I (CountableIn D Y) H (quasi D Y))
    (diag : JointDiag D I (CountableIn D Y) H Y) :
    ∃ P, Columns D I (CountableIn D Y) (quasi D Y) H P := by
  by_cases ne : Y.Nonempty
  · exact Reverse.nonempty_base m dc ta hi wo hy ne u snd diag
  apply singleton_columns m hi (quasi_ultra m dc ta hy).measure u
  intro t k
  ext y
  exact ⟨fun b => (ne ⟨_,(countable_parts k).2 b⟩).elim,fun b => (notMem_empty _ b).elim⟩

theorem onehit (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (u : IsMeasure D I U) (wo : Wellorderable D I) (hy : Y ∈ D) :
    Boundary.Square D I (CountableIn D Y) U (quasi D Y) ↔ R D I U Y := by
  have v := quasi_ultra m dc ta hy
  rw [square_iff m u v.measure]
  refine ⟨hit_of_test m u hy v,?_⟩
  intro r
  obtain ⟨_,_,h,q,s,j⟩ := rows_of_hit m dc ta u hy r
  obtain ⟨_,p⟩ := reversecolumns m dc ta (dom u) wo hy h s j
  exact ⟨_,_,q.1,p.1,fun E e => (q.2 E e).symm.trans (p.2 E e)⟩

end
end UniversalDet.Intrinsic
