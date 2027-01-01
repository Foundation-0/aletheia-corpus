import Literature.Indices
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}


def Rolls (D N F U : Z) :=
  ∀ p, Pred D p → (AE U p ↔ AE N fun i => AE (ev F i) fun x => p (pair i x))

theorem rolled (m : ModelsZF D) (n : IsMeasure D K N) (f : Family D K K F) :
    ∃ U, IsMeasure D (prod K K) U ∧ Rolls D N F U := by
  let r := rect m n (dom n) f
  refine ⟨r.sum,?_,fun p hp => r.sum_event m hp⟩
  rw [← rect_support m n (dom n) f]
  exact r.sum_measure m

def Pull (F Q A i : Z) :=
  AE (ev F i) fun x => AE (ev Q (pair i x)) fun y => left y ∈ A ∧ left y ∈ i

theorem diagonal (m : ModelsZF D) (hk : K ∈ D) (o : K.IsOrdinal) (hf : F ∈ D) (hq : Q ∈ D) :
    ∃ A ∈ powers D K, ∀ i ∈ K, i ∈ A ↔ ¬ Pull F Q A i := by
  let L := powers D (powers D K)
  let g := fun i => (powers D K).sep fun A =>
    AE (ev F i) fun x => AE (ev Q (pair i x)) fun y => left y ∈ A
  have a := m.power _ hk
  have l := m.power _ a
  have ell : Fn D left := by unfold left; model
  have fn : Fn D g := by unfold g; model
  have f : IsFunc K L (graphOn K g) := graph_fn (fun i e =>
    mem_powers.mpr ⟨fn.val (m.trans _ hk e),sep_subset⟩)
  have t := diagonalSet_mem m hk l (graph_mem m hk fn)
  refine ⟨_,t,fun i e => ?_⟩
  refine (solves_diagonal o t i e).trans (not_congr ?_)
  have h : pair i (g i) ∈ graphOn K g := pair_graphOn.mpr ⟨e,rfl⟩
  have z := test_iff f h (A := diagonalSet D K L (graphOn K g))
  rw [TA.test,mem_sep,and_iff_right e] at z
  refine z.trans ?_
  have s : diagonalSet D K L (graphOn K g) ∩ i ∈ powers D K :=
    mem_powers.mpr ⟨m.intersection (mem_powers.mp t).1 (m.trans _ hk e),
      fun _ r => (mem_powers.mp t).2 (mem_inter.mp r).1⟩
  simp only [g,mem_sep,s,true_and,Pull,mem_inter]
  rfl


theorem strict_impossible (m : ModelsZF D) (o : K.IsOrdinal) (n : IsMeasure D K N)
    (f : Family D K K F) (g : Family D K K G)
    (u : IsMeasure D (prod K K) U) (v : IsMeasure D (prod K K) V)
    (r : Rolls D N F U) (s : Rolls D N G V)
    (c : Coupling D (prod K K) (prod K K) U V Q P) :
    ¬ AE U fun z => AE (ev Q z) fun y => left y ∈ left z := by
  intro lt
  obtain ⟨A,a,h⟩ := diagonal m (dom n) o f.1 c.row.1
  have ell : Fn D left := by unfold left; model
  have b := (mem_powers.mp a).1
  have q := c.row.1
  have l := c.marginal m u v (p := fun y => left y ∈ A) (by model)
  rw [s _ (by model)] at l
  have k : (AE N fun i => Pull F Q A i) ↔ (AE N fun i => i ∈ A) := by
    have e : (AE U fun z => AE (ev Q z) fun y => left y ∈ A ∧ left y ∈ left z) ↔
        (AE U fun z => AE (ev Q z) fun y => left y ∈ A) :=
      AE.by_agreement u (lt.mono u fun z hz j =>
        AE.by_agreement (c.row.atIndex hz) (j.mono (c.row.atIndex hz) fun _ _ t =>
          and_iff_left t))
    rw [r _ (by model)] at e
    refine Iff.trans (AE.congr n ?_) (e.trans (l.trans (AE.congr n ?_)))
    · intro i hi
      simp only [Pull,left_pair]
    · intro i hi
      simp only [left_pair]
      exact AE.const (g.atIndex hi)
  have neg := (AE.congr n h).trans (Iff.rfl)
  by_cases t : AE N fun i => i ∈ A
  · exact (k.mpr t).not_both n (neg.mp t)
  · have z := AE.other t m n (by model)
    exact t (k.mp (z.mono n fun i hi w => not_not.mp (mt (h i hi).mpr w)))


theorem sync (m : ModelsZF D) (o : K.IsOrdinal) (n : IsMeasure D K N)
    (f : Family D K K F) (g : Family D K K G)
    (u : IsMeasure D (prod K K) U) (v : IsMeasure D (prod K K) V)
    (r : Rolls D N F U) (s : Rolls D N G V)
    (c : Coupling D (prod K K) (prod K K) U V Q P) :
    AE U fun z => AE (ev Q z) fun y => left y = left z := by
  have ell : Fn D left := by unfold left; model
  have l := strict_impossible m o n f g u v r s c
  have h := strict_impossible m o n g f v u s r (c.symm m u v)
  have q := c.row.1
  have h' := mt (c.flip m u v (E := fun z y => left z ∈ left y)
    (by unfold Pred₂; model)).mp h
  refine ((AE.other l m u (by model)).and u (AE.other h' m u (by model))).mono u ?_
  intro z hz a
  have d := m.trans _ (dom u) hz
  have w := c.row.atIndex hz
  refine ((AE.other a.1 m w (by model)).and w (AE.other a.2 m w (by model))).mono w ?_
  intro y hy b
  obtain ⟨i,hi,x,_,rfl⟩ := mem_prod.mp hz
  obtain ⟨j,hj,y,_,rfl⟩ := mem_prod.mp hy
  simp only [left_pair] at b ⊢
  exact ((o.mem hj).mem_trichotomous (o.mem hi) |>.resolve_left b.1).resolve_right b.2

end Propagation

end
end UniversalDet.Literature
