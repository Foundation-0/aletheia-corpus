import Erdos1183.TreeMeasured
import Erdos1183.GiantCount
import Erdos1183.GiantSignal

/-! A projected channel can charge a strict subset of the coordinates
of the first short vertex. Both signal scales and the physical meeting
points may vary inside one projected test. -/

namespace Erdos1183.Tree
open Finset Segment
open scoped Classical BigOperators
open Erdos1183.Terminal.Giant

variable {M : ℤ} {T D B A J Z x y z w p q a L j t : ℕ} {E : ℤ}
    {V : Erdos1183.Angle.Channel M} {S : Axis}
    {names : ℕ → Finset ℕ}

structure Sweep (V : Erdos1183.Angle.Channel M) (T J Z : ℕ) (E : ℤ) : Prop where
  room : V.D ≤ T
  gain : 0 < Z
  margin : 128*(Z:ℤ)*(J+1:ℕ) ≤ M
  cover : V.size ≤ 2*M*T
  unique : 2*E+2*(V.D:ℤ) < V.size

namespace Sweep

theorem widen (h : V.Zone ((q:ℤ)-p) E J x)
    (hy : y ≤ x+V.D) (hx : x ≤ y+V.D) :
    V.Zone ((q:ℤ)-p) E (J+1:ℕ) y := by
  obtain ⟨d,u,hs,he,hh⟩ := h
  refine ⟨d,u,hs,he,?_⟩
  have := hs.scale
  push_cast
  rw [add_mul,one_mul]
  rw [abs_le] at hh ⊢
  omega

variable (h : Sweep V T J Z E)

def tests (names : ℕ → Finset ℕ) : Tests T where
  radius := V.D
  local_radius := h.room
  names := names
  tight := fun j p x => ∃ q ∈ names j, V.Zone ((q:ℤ)-p) E J x
  relaxed := fun j p x => ∃ q ∈ names j, V.Zone ((q:ℤ)-p) E (J+1:ℕ) x
  near := by
    rintro j p x ⟨q,hq,hz⟩ y hy hx
    exact ⟨q,hq,widen hz hy hx⟩

include h

theorem single (hl : T ≤ L) (p q a : ℕ) :
    ((range L).filter fun i => V.Zone ((q:ℤ)-p) E (J+1:ℕ) (↑(a+i : ℕ))).card * Z ≤ L := by
  let X := (range L).filter fun i => V.Zone ((q:ℤ)-p) E (J+1:ℕ) (↑(a+i : ℕ))
  have he : (X.image (a+·)).card = X.card := card_image_of_injective _
    (fun _ _ he => Nat.add_left_cancel he)
  have hs : V.size ≤ 2*M*L := h.cover.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by have := V.control.mpos;positivity))
  rw [← he]
  refine zone_size (W := (q:ℤ)-p) (Nat.succ_pos _) h.gain h.margin hs h.unique ?_ ?_
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have := mem_range.mp (mem_filter.mp hu).1
    omega
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hu).2

theorem many (hl : T ≤ L) (p j a : ℕ) :
    ((range L).filter fun i => (h.tests names).relaxed j p (a+i)).card * Z ≤
      (names j).card * L := by
  let F (q : ℕ) := (range L).filter fun i => V.Zone ((q:ℤ)-p) E (J+1:ℕ) (↑(a+i : ℕ))
  have hs : ((range L).filter fun i => (h.tests names).relaxed j p (a+i)) ⊆
      (names j).biUnion F := by
    intro i hi
    obtain ⟨hi,q,hq,hv⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hi,hv⟩⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  have hh : (∑ q ∈ names j, (F q).card * Z) ≤ ∑ _q ∈ names j,L :=
    sum_le_sum fun q _ => h.single hl p q a
  simpa only [sum_const,smul_eq_mul] using hh

theorem sparse (hn : ∀ j < S.count, (names j).card ≤ B) :
    (h.tests names).Sparse S B (B/Z) := by
  refine ⟨by positivity,fun j hj => Nat.cast_le.mpr (hn j hj),?_⟩
  intro j hj p _ a L hl
  rw [div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr h.gain)]
  exact_mod_cast (h.many (names := names) hl p j a).trans (Nat.mul_le_mul_right _ (hn j hj))

end Sweep
end Erdos1183.Tree

