import Literature.Seed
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

namespace Point
variable (r : Point D I U P H Y x)
include r


theorem control (l : L ∈ H) (o : L.IsOrdinal) (m : maps D I L ∈ H)
    (c : maps D (Cantor D) L ∈ H) (a : z ∈ values D X H x) (b : z ∈ L) :
    ∃ G ∈ H, IsFunc I L G ∧ pair (ev P x) z ∈ G := by
  obtain ⟨F,f,h,e⟩ := (mem_sep.mp a).2
  have p : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    v none ∈ v (some 0) ∧ ∀ x ∈ v (some 1), ∀ y ∈ v (some 2),
      pair x y ∈ v (some 3) → pair x y ∈ v none) := by firstOrder
  have old := r.toRoom.prior l
  obtain ⟨k,u⟩ := maps_iff.mp h
  have j : pad (Cantor D) L F z ∈ maps D (Cantor D) L := maps_iff.mpr
    ⟨pad_mem r.zf (cantor_mem r.zf) old k b,pad_func (isFunc_iff.mp u).2.1 b⟩
  have w : ∀ x ∈ Cantor D, ∀ y ∈ L, pair x y ∈ F → pair x y ∈ pad (Cantor D) L F z :=
    fun _ v _ t e => pad_keeps v t e
  obtain ⟨R,z',g,t⟩ := r.hull.reflect p ![maps D (Cantor D) L,Cantor D,L,F]
    (by intro i; fin_cases i; exact c; exact r.cant; exact l; exact f)
    ⟨_,r.hull.trans _ (r.hull.sub c) j,j,w⟩
  change R ∈ maps D (Cantor D) L at g
  have d := (maps_iff.mp g).2
  have j' : pair x z ∈ F := by rw [← e]; exact pair_at u r.real
  have z'₀ : ev R x = z := ev_eq (isFunc_iff.mp d).2.1 (t _ r.real _ b j')
  obtain ⟨G,e',g',w'⟩ := r.read_at z' d l o m
  refine ⟨_,e',g',?_⟩
  rw [← z'₀,w']
  exact pair_at g' (value r.fn r.real)

theorem hit (a : A ∈ H) (u : A ∈ U) : ev P x ∈ A := by
  let E := (pos D U P).sep fun B => ∀ y ∈ B, ∃ i ∈ A, pair y i ∈ P
  have m := r.toRoom
  have zf := r.zf
  have old := m.prior a
  have f := m.prior m.mapH
  have d : E ∈ dense D (pos D U P) := by
    refine mem_sep.mpr ⟨mem_powers.mpr ⟨Rel.sep m.zf (m.prior m.cond) (by model),sep_subset⟩,?_⟩
    intro B y
    obtain ⟨C,c,t,w⟩ := Pullback.refine r.zf r.base f y u
    have l := (mem_powers.mp (mem_sep.mp c).1).2
    exact ⟨_,mem_sep.mpr ⟨c,fun _ z => ⟨_,w _ z,pair_at r.fn (l z)⟩⟩,c,fun _ z => t z⟩
  have s := r.hull.trans _ r.space (mem_sep.mp d).1
  have e : E ∈ H := by
    have p : Expressible (fun W (v : Option (Fin 3) → Z) =>
      ∀ B ∈ W, B ∈ v none ↔ B ∈ v (some 0) ∧
        ∀ y ∈ B, ∃ i ∈ v (some 1), pair y i ∈ v (some 2)) := by firstOrder
    apply r.hull.unique p ![pos D U P,A,P] (by intro j; fin_cases j; exact r.cond; exact a; exact r.mapH) s
    intro B b
    change (∀ C ∈ Y, C ∈ B ↔ C ∈ pos D U P ∧ ∀ y ∈ C, ∃ i ∈ A, pair y i ∈ P) ↔ _
    constructor
    · intro t
      ext C
      exact ⟨fun z => mem_sep.mpr ((t C (r.hull.trans _ b z)).mp z),
        fun z => (t C (r.hull.trans _ s z)).mpr (mem_sep.mp z)⟩
    rintro rfl C _
    exact mem_sep
  obtain ⟨B,_,y,t⟩ := r.meets _ e d
  obtain ⟨i,b,w⟩ := (mem_sep.mp y).2 _ t
  rwa [ev_eq (isFunc_iff.mp r.fn).2.1 w]

end Point

end Fusion

end
end UniversalDet.Literature
