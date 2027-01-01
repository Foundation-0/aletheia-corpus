import Foundations.SimultaneousTasks

/-! Build the countable walk inside the ground model. Every slot is
permanently assigned, and serves its request at some stage. -/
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

theorem first_sequence (m : ModelsZF M) (ht : T ∈ M) (hp : P ∈ M)
    (f : Play (Letter P)) (hf : playZ f ∈ M) {u : ℕ → Z}
    (h : ∀ n, u n ∈ T ∧ ∃ y ∈ M, (f n).val = pair (u n) y) : seqZ u ∈ M := by
  let j := fun i : Fin 2 => some (some (some i))
  let A := filterPairs (prod omegaZ T) fun i a => ∃ p ∈ P, pair i p ∈ playZ f ∧
    ∃ y ∈ M, p = pair a y
  have ha : A ∈ M := by
    apply table_mem m (m.product m.omega_mem ht) ![P,playZ f]
      (by intro i; fin_cases i; exact hp; exact hf) _
      (fun W v => ∃ p ∈ v (j 0), pair (v (some none)) p ∈ v (j 1) ∧
        ∃ y ∈ W, p = pair (v none) y)
    · firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  have e : seqZ u = A := by
    ext p
    constructor
    · intro i
      obtain ⟨n,rfl⟩ := mem_range.mp i
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega n,(h n).1⟩,
        _,(f n).property,(at_nat f n).mpr rfl,(h n).2⟩
    intro k
    obtain ⟨i,hi,a,_,rfl⟩ := mem_prod.mp (show p ∈ prod omegaZ T from
      by unfold A filterPairs at k; exact (mem_sep.mp k).1)
    obtain ⟨_,x,_,v,y,_,l⟩ := pair_filterPairs.mp k
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain ⟨b,_,q⟩ := (h n).2
    exact (seqZ_apply _ _ _).mpr (pair_inj.mp (q.symm.trans (((at_nat f n).mp v).trans l))).1
  rwa [e]

variable (l : Plan M κ W S E T)
include l

theorem Plan.walk (hp : p ∈ positions M W S T) :
    ∃ u X F : ℕ → Z, seqZ u ∈ M ∧ (∀ n, u n ∈ T ∧ X n ∈ S ∧ Rows W (u n) (F n)) ∧
      (∀ n, relates (steps M T S (positions M W S T)) (state (u n) (X n) (F n)) p) ∧
      (∀ n, X n ⊆ X (n+1) ∧ F n ⊆ F (n+1) ∧ EndExtends (X n) (u n) (u (n+1))) ∧
      ∀ i ∈ slots, ∃ n, served M T S E (state (u n) (X n) (F n)) i := by
  have m := l.stage.model
  have ht := l.stable.member
  have b := order_base m.1 l.stage.member l.support ht
  have v := section_base b hp
  have h := tasks_mem m.1 ht l.support l.family v.order.conditions
  have c := count_of_lists m.1 (m.1.product m.1.omega_mem m.1.omega_mem)
    (fun _ t => t) (lists_square m.1 m.1.omega_mem (Limit.Packing.Lists.idle m.1 m.1.omega_mem))
  have ne : slots.Nonempty := ⟨_,pair_mem_prod.mpr ⟨natZ_in_omega 0,natZ_in_omega 0⟩⟩
  obtain ⟨f,hf,k,r⟩ := cover_countable v (dc_zfc m) h c ne ⟨_,(section_top b hp).1⟩ (by
    intro x hx i hi
    obtain ⟨a,t⟩ := mem_sep.mp hx
    obtain ⟨y,hy,q,j⟩ := l.next a hi
    have e : y ∈ sectionAt (positions M W S T) (steps M T S (positions M W S T)) p :=
      mem_sep.mpr ⟨hy,b.chain q t⟩
    exact ⟨_,e,Successor.imposed.mpr ⟨q,e,hx⟩,
      pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,hi⟩,j⟩⟩)
  choose u hu X hX F hF e using fun n => decode (mem_sep.mp (f n).property).1
  have eq (n) := (e n).1
  refine ⟨u,X,F,first_sequence m.1 ht v.order.conditions f hf
    (fun n => ⟨hu n,_,m.1.ordered (m.1.trans _ l.support (hX n)) (hF n),eq n⟩),
    fun n => ⟨hu n,hX n,(e n).2.2⟩,?_,?_,?_⟩
  · intro n
    rw [← eq]
    exact (mem_sep.mp (f n).property).2
  · intro n
    have d := (Successor.imposed.mp (k n)).1
    rw [eq,eq] at d
    exact read_step d
  intro i hi
  obtain ⟨n,o⟩ := r _ hi
  exact ⟨n,by rw [← eq]; exact (pair_filterPairs.mp o).2⟩

end
end UniversalDet.Foundations.Simultaneous
