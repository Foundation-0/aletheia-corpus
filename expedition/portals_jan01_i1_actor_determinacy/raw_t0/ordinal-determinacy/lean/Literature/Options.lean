import Literature.Patterns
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
namespace Room
variable (r : Room D I U P H Y)
include r


theorem options (a : F ∈ H) (l : L ∈ H) (m : maps D I L ∈ H) :
    optionsAt D U P I L F ∈ H := by
  have p : Expressible (fun W (v : Option (Fin 6) → Z) =>
    ∀ A ∈ W, A ∈ v none ↔ A ∈ v (some 0) ∧
      ∃ G ∈ v (some 1), Matches (v (some 2)) (v (some 3)) G (v (some 4)) (v (some 5)) A) := by
    unfold Matches
    firstOrder
  have s := r.hull.trans _ r.space (options_mem r.zf r.base (r.prior r.mapH) (r.prior a) (r.prior l))
  apply r.hull.unique p ![pos D U P,maps D I L,P,F,I,L]
    (by intro j; fin_cases j; exact r.cond; exact m; exact r.mapH; exact a; exact r.ordH; exact l) s
  intro B b
  change (∀ A ∈ Y, A ∈ B ↔ A ∈ pos D U P ∧ ∃ G ∈ maps D I L, Matches P F G I L A) ↔ _
  constructor
  · intro t
    ext A
    exact ⟨fun z => mem_sep.mpr ((t A (r.hull.trans _ b z)).mp z),
      fun z => (t A (r.hull.trans _ s z)).mpr (mem_sep.mp z)⟩
  rintro rfl A _
  exact mem_sep

theorem option_dense (a : F ∈ H) (f : IsFunc (Cantor D) L F) (l : L ∈ H) (o : L.IsOrdinal) :
    optionsAt D U P I L F ∈ dense D (pos D U P) := by
  have d := r.prior a
  have p := r.prior r.mapH
  have m := r.zf
  have u := r.base
  refine mem_sep.mpr ⟨options_mem m u p d (r.prior l),?_⟩
  intro A y
  obtain ⟨b,c⟩ := mem_sep.mp y
  obtain ⟨_,z⟩ := u.nonempty c
  obtain ⟨x,t,_⟩ := im_iff.mp z
  obtain ⟨old,sub⟩ := mem_powers.mp b
  obtain ⟨G,k,h,B,q,w,e,s⟩ := Sparse.extract m (dom u) p r.fn (r.prior l) o b ⟨x,t⟩
    (graph_mem m old (q := ev F) (by model)) (graph_fn fun _ z => value f (sub z))
  have b' : B ∈ pos D U P := mem_sep.mpr ⟨q,e ▸ c⟩
  refine ⟨B,mem_sep.mpr ⟨b',_,maps_iff.mpr ⟨k,h⟩,(read_iff r.fn f h (mem_powers.mp q).2).mpr ?_⟩,
    b',fun _ v => w v⟩
  intro i j
  rw [← s i j,ev_graph (w j)]

theorem read (q : Chain D (pos D U P) H T Q) (a : F ∈ H) (f : IsFunc (Cantor D) L F)
    (l : L ∈ H) (o : L.IsOrdinal) (m : maps D I L ∈ H) :
    ∃ n : ℕ, ∃ G ∈ H, IsFunc I L G ∧ ∀ x ∈ ev Q (natZ n), ev F x = ev G (ev P x) := by
  obtain ⟨n,A,y,b,t⟩ := q.2.2.2.2 _ (r.options a l m) (r.option_dense a f l o)
  have p : Expressible (fun _ (v : Option (Fin 6) → Z) =>
    v none ∈ v (some 0) ∧ Matches (v (some 1)) (v (some 2)) (v none)
      (v (some 3)) (v (some 4)) (v (some 5))) := by unfold Matches; firstOrder
  obtain ⟨g,u,v⟩ := (mem_sep.mp b).2
  obtain ⟨G,j,e,w⟩ := r.hull.reflect p ![maps D I L,P,F,I,L,A]
    (by intro j; fin_cases j; exact m; exact r.mapH; exact a; exact r.ordH; exact l; exact y)
    ⟨_,r.hull.trans _ (r.hull.sub m) u,u,v⟩
  have h := (maps_iff.mp e).2
  exact ⟨n,G,j,h,fun _ z => (read_iff r.fn f h
    (mem_powers.mp (mem_sep.mp (mem_sep.mp b).1).1).2).mp w _ (t z)⟩

end Room

end Fusion

end
end UniversalDet.Literature
