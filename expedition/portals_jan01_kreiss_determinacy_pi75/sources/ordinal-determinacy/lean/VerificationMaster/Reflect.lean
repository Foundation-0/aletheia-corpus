import VerificationMaster.Compress
import Foundations.Magidor

namespace VerificationMaster.SC
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Measure TA Boundary
variable {M I U J W F A B X Y R x y H T D S : Z} {δ κ η α β : Ord} {p : Z → Z → Prop}


open Foundations Limit.Hierarchy
variable {G : Z} {j : Z → Z}

theorem row_down (s : X ⊆ M) (t : X.IsTransitive) (g : G ∈ X)
    (r : Row M G I Y) : Row X G I Y := by
  intro y hy
  rw [r _ (s hy)]
  exact ⟨fun ⟨i,l,z,_,a,b⟩ => ⟨i,l,z,snd_in t (t _ g a),a,b⟩,
    fun ⟨i,l,z,h,a,b⟩ => ⟨i,l,z,s h,a,b⟩⟩

theorem value_down (s : X ⊆ M) (t : X.IsTransitive) (g : G ∈ X)
    (h : History M G I) (r : Row M G I Y) : Value X I Y := by
  refine ⟨G,g,?_,row_down s t g r⟩
  intro i k
  obtain ⟨z,_,e,p,u⟩ := h i k
  exact ⟨z,snd_in t (t _ g e),e,row_down s t g p,fun _ l => u _ (s l)⟩

theorem reflect_ord (e : Elementary (fun _ => False) D X j) (d : D.IsTransitive)
    (t : X.IsTransitive) (hx : x ∈ D) (h : (j x).IsOrdinal) : x.IsOrdinal := by
  have k : Expressible (fun _ (r : Fin 1 → Z) =>
      ∀ u ∈ r 0, ∀ v ∈ u, v ∈ r 0 ∧ ∀ w ∈ v, w ∈ u) := by firstOrder
  exact (Iteration.ordinal_iff _).mpr ((k.transfer e d t (fun _ => x) (fun _ => hx)).mpr
    ((Iteration.ordinal_iff _).mp h))

theorem pow_succ (m : ModelsZF M) (κ : Ord) :
    powers M (rankIn M κ) = rankIn M (κ+1) := by
  ext z
  rw [mem_powers,rankIn_iff]
  exact and_congr_right fun h => (subset_rank m.trans h).trans (Order.lt_succ_iff).symm

theorem reflect_pow (m : ModelsZF M) (xm : X ∈ M) (dm : D ∈ M)
    (e : Elementary (fun _ => False) D X j) (d : D.IsTransitive)
    (t : X.IsTransitive) (f : Full M D) (a : A ∈ D) (b : B ∈ D)
    (h : j B = powers M (j A)) : B = powers M A := by
  have k : Expressible (fun V (r : Fin 2 → Z) =>
      ∀ y ∈ V, y ∈ r 1 ↔ ∀ w ∈ y, w ∈ r 0) := by firstOrder
  have l : InModel D ![A,B] := by intro i; fin_cases i; exact a; exact b
  have q : ∀ y ∈ D, y ∈ B ↔ ∀ w ∈ y, w ∈ A := by
    apply (k.transfer e d t _ l).mpr
    intro y hy
    change y ∈ j B ↔ ∀ w ∈ y, w ∈ j A
    rw [h,mem_powers,and_iff_right (m.trans _ xm hy)]
    rfl
  ext y
  exact ⟨fun i => mem_powers.mpr ⟨m.trans _ dm (d _ b i), (q _ (d _ b i)).mp i⟩,
    fun i => (q _ (f A a i)).mpr (mem_powers.mp i).2⟩

end
end VerificationMaster.SC
