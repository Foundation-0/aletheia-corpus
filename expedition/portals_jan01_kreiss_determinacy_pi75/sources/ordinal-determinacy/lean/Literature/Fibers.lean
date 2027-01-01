import Literature.Slices
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}



def piece (D K N Q f : Z) :=
  (powers D (prod K K)).sep fun C => AE N fun i => AE (ev Q (node f i)) fun y => y ∈ C

def GoodAt (S Q z : Z) := AE (ev Q z) fun y => y ∈ S ∧ left y = left z

theorem hit (m : ModelsZF D) (n : IsMeasure D K N) (o : K.IsOrdinal) (old : C ∈ D)
    (z : AE N fun i => ∃ x ∈ K, pair i x ∈ C) :
    ∃ F ∈ D, IsFunc K K F ∧ AE N fun i => node F i ∈ C := by
  have k := dom n
  obtain ⟨p,hp⟩ := n.domain
  have d := m.trans _ k hp
  let Y := fun i => K.sep fun x => pair i x ∈ C
  let g := fun i => if ∃ x ∈ Y i, x ∈ K then firstIn (Y i) else p
  have u : Fn D Y := by unfold Y; model
  have v : Fn D g := by unfold g firstIn; model
  have l (i : Z) (b : i ∈ K) (e : (Y i).Nonempty) : g i ∈ Y i := by
    obtain ⟨x,a,w,_⟩ := (pick m k o (A := K) (fun _ h => h)).picks _
      (u.val (m.trans _ k b)) sep_subset e
    have eq := (pair_graphOn.mp w).2
    change x = firstIn (Y i) at eq
    unfold g
    rw [ite_eq_left (show ∃ x ∈ Y i, x ∈ K from ⟨_,a,(mem_sep.mp a).1⟩),← eq]
    exact a
  have fn : IsFunc K K (graphOn K g) := by
    apply graph_fn
    intro i b
    by_cases y : (Y i).Nonempty
    · exact (mem_sep.mp (l i b y)).1
    unfold g
    exact (ite_eq_right (show ¬ ∃ x ∈ Y i, x ∈ K by rintro ⟨_,a,_⟩; exact y ⟨_,a⟩)).symm ▸ hp
  have r := graph_mem m k v
  have w : AE N fun i => node (graphOn K g) i ∈ C := by
    refine z.mono n ?_
    rintro i b ⟨x,e,u⟩
    rw [node,ev_graph b]
    exact (mem_sep.mp (l i b ⟨_,mem_sep.mpr ⟨e,u⟩⟩)).2
  exact ⟨_,r,fn,w⟩

namespace Window
variable (h : Window D K L N B S)
include h

theorem refines (t : IsMeasure D (prod K K) T)
    (z : ∀ C ∈ T, AE N fun i => ∃ x ∈ K, pair i x ∈ S ∩ C) : Refines D L N B T := by
  intro C c
  have old := h.zf.intersection h.cut (t.parts c).1
  obtain ⟨_,r,fn,w⟩ := hit h.zf h.base h.ord old (z _ c)
  obtain ⟨a,b,e⟩ := h.full _ r fn (w.mono h.base fun _ _ y => (mem_inter.mp y).1)
  exact ⟨_,b,_,r,e,w.mono h.base fun _ _ y => (mem_inter.mp y).2⟩

theorem piece_fn (hq : Q ∈ D) : Fn D (piece D K N Q) := by
  have m := h.zf
  have k := dom h.base
  have s := m.power _ (m.product k k)
  have a := h.base.internal
  unfold piece node
  model

theorem piece_measure (q : Family D (prod K K) (prod K K) Q)
    (ha : a ∈ L) (hf : F ∈ D) (e : pair F a ∈ B) :
    IsMeasure D (prod K K) (piece D K N Q F) := by
  have m := h.zf
  have k := dom h.base
  have l := q.1
  have d := (h.piece_fn l).val hf
  have u := fun i (b : i ∈ K) => q.atIndex (h.node_mem ha hf e b)
  apply from_tests m (m.product k k) d sep_subset
  · intro A w
    have r := (mem_powers.mp w).1
    by_cases x : AE N fun i => AE (ev Q (node F i)) fun y => y ∈ A
    · exact .inl (mem_sep.mpr ⟨w,x⟩)
    refine .inr (mem_sep.mpr ⟨mem_powers.mpr ⟨m.difference (m.product k k) r,
      fun _ j => (mem_sdiff.mp j).1⟩,?_⟩)
    apply (AE.other x m h.base (by unfold node; model)).mono h.base
    intro i hi v
    exact (AE.other v m (u i hi) (by model)).mono (u i hi) fun _ a b => mem_sdiff.mpr ⟨a,b⟩
  intro s hs
  have w := AE.count m h.base hs
    (P := fun C i => C ∈ piece D K N Q F → AE (ev Q (node F i)) fun y => y ∈ C)
    (by unfold node; model) fun C _ => by
      by_cases b : C ∈ piece D K N Q F
      · exact AE.mono (mem_sep.mp b).2 h.base fun _ _ z _ => z
      exact .of_all h.base fun _ _ z => (b z).elim
  obtain ⟨i,j,p⟩ := w.get h.base
  have z := AE.count m (u i j) hs (P := fun C y => C ∈ piece D K N Q F → y ∈ C)
    (by model) fun C a => by
      by_cases b : C ∈ piece D K N Q F
      · exact (p C a b).mono (u i j) fun _ _ z _ => z
      exact .of_all (u i j) fun _ _ z => (b z).elim
  exact z.get (u i j)


theorem piece_refines (q : Family D (prod K K) (prod K K) Q)
    (ha : a ∈ L) (hf : F ∈ D) (e : pair F a ∈ B)
    (good : AE N fun i => GoodAt S Q (node F i)) :
    Refines D L N B (piece D K N Q F) := by
  refine h.refines (h.piece_measure q ha hf e) ?_
  intro C c
  refine (good.and h.base (mem_sep.mp c).2).mono h.base ?_
  rintro i b ⟨w,r⟩
  have t := q.atIndex (h.node_mem ha hf e b)
  obtain ⟨z,z',⟨l,j⟩,p⟩ := (w.and t r).get t
  obtain ⟨x,_,y,u,rfl⟩ := mem_prod.mp z'
  simp only [node,left_pair] at j
  subst x
  exact ⟨_,u,mem_inter.mpr ⟨l,p⟩⟩

theorem piece_eq (ha : a ∈ L) (hf : F ∈ D) (e : pair F a ∈ B)
    (hg : G ∈ D) (p : pair G a ∈ B) :
    piece D K N Q F = piece D K N Q G := by
  ext C
  simp only [piece,mem_sep]
  refine and_congr_right fun _ => AE.by_agreement h.base ?_
  exact (h.eqv a ha F hf e G hg p).mono h.base fun _ _ w => by unfold node; rw [w]

end Window

end Propagation

end
end UniversalDet.Literature
