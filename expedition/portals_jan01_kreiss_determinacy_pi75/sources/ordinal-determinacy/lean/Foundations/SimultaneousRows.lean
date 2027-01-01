import Foundations.SimultaneousHull

/-! Partial enumerations indexed by pairs of natural numbers. An
extension keeps all old entries and adds one fresh row for all
members of the enlarged sample. -/
namespace UniversalDet.Foundations.Simultaneous
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

abbrev slots := prod omegaZ omegaZ

def FiniteRows (W F : Z) := ∃ n ∈ omegaZ, ∀ i ∈ omegaZ, ∀ j ∈ omegaZ,
  ∀ y ∈ W, pair (pair i j) y ∈ F → i ∈ n

structure Rows (W a F : Z) : Prop where
  entries : F ⊆ prod slots W
  range : ∀ i ∈ slots, ∀ y ∈ W, pair i y ∈ F → y ∈ a
  unique : UniqueValues F
  finite : FiniteRows W F
  covers : ∀ y ∈ a, ∃ i ∈ slots, pair i y ∈ F

theorem empty_rows (W : Z) : Rows W ∅ ∅ := by
  refine ⟨by simp,by simp,fun {_ _ _} h => (notMem_empty _ h).elim,
    ⟨_,natZ_in_omega 0,by simp⟩,by simp⟩

theorem Rows.fill (m : ModelsZF M) (hw : W ∈ M) (sub : a ⊆ W) (ne : a.Nonempty)
    (r : Rows W a F) (hf : F ∈ M) (hi : i ∈ slots) :
    ∃ G ∈ M, Rows W a G ∧ F ⊆ G ∧ ∃ x ∈ a, pair i x ∈ G := by
  by_cases h : ∃ x ∈ a, pair i x ∈ F
  · exact ⟨_,hf,r,fun _ e => e,h⟩
  obtain ⟨x,hx⟩ := ne
  have u := sub hx
  have z := m.ordered (m.trans _ (m.product m.omega_mem m.omega_mem) hi) (m.trans _ hw u)
  have j {y} (l : pair i y ∈ F) : False :=
    h ⟨_,r.range _ hi _ (pair_mem_prod.mp (r.entries l)).2 l,l⟩
  refine ⟨_,m.adjoin z hf,⟨?_,?_,?_,?_,?_⟩,fun _ l => mem_insert_of_mem _ l,
    _,hx,mem_insert _ _⟩
  · intro p hp
    rcases mem_insert_iff.mp hp with rfl|l
    · exact pair_mem_prod.mpr ⟨hi,u⟩
    exact r.entries l
  · intro p hp y hy l
    rcases mem_insert_iff.mp l with e|l
    · exact (pair_inj.mp e).2.symm ▸ hx
    exact r.range _ hp _ hy l
  · intro p y z a b
    rcases mem_insert_iff.mp a with a|a <;> rcases mem_insert_iff.mp b with b|b
    · exact (pair_inj.mp (a.trans b.symm)).2
    · exact (j (by rwa [(pair_inj.mp a).1] at b)).elim
    · exact (j (by rwa [(pair_inj.mp b).1] at a)).elim
    exact r.unique a b
  · obtain ⟨n,hn,b⟩ := r.finite
    obtain ⟨l,hl,k,_,rfl⟩ := mem_prod.mp hi
    obtain ⟨N,rfl⟩ := omegaZ_cases hn
    obtain ⟨L,rfl⟩ := omegaZ_cases hl
    refine ⟨_,natZ_in_omega (max N (L+1)),?_⟩
    intro p hp q hq y hy t
    rcases mem_insert_iff.mp t with e|e
    · rw [(pair_inj.mp (pair_inj.mp e).1).1]
      exact natZ_lt.mpr ((Nat.lt_succ_self _).trans_le (le_max_right _ _))
    obtain ⟨P,rfl⟩ := omegaZ_cases hp
    exact natZ_lt.mpr ((natZ_lt.mp (b _ hp _ hq _ hy e)).trans_le (le_max_left _ _))
  intro y hy
  obtain ⟨p,hp,l⟩ := r.covers _ hy
  exact ⟨_,hp,mem_insert_of_mem _ l⟩

end
end UniversalDet.Foundations.Simultaneous
