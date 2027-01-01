import Erdos1183.StockBill
import Erdos1183.StockNames

/-! A direct union of literal arrays, taking the width of the
prior label exactly as in the remote-erasure inspection. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Law Near.Schedule
namespace Stock
open Erdos1183.Row
variable {α : Type} [Fintype α] {R : α → Record} {μ : Law α} {G : Finset Ray} {A B D U e w h q Q g : ℕ} {c : ℝ}
    {M : Finset ℕ} {r : Ray}
variable {x : ℕ} {a : α} {C : ℕ}

def Ready (B : ℕ) := ∀ i > B, Rates i ∧ 16 ≤ rank i

theorem ready : ∀ᶠ B in atTop, Ready B := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp (rates.and (rank_large.eventually (eventually_ge_atTop 16)))
  exact (eventually_ge_atTop u).mono (fun _ hx i hi => hu i (hx.trans hi.le))

theorem few (hr : Ready P.B) (hf : epoch P.B J = J) (hc : (R a).Legal P S)
    (hx : x ∈ S) (hi : P.B < i) (hm : m ≤ pad i)
    (hw : ∀ t ∈ tags i m h, a ∉
      overflow P S J i m h (P.phase.key S J 0 ⟨x,hx⟩) t R) :
    Few (Lid.through P J m x (Lid.stock P S A J (R a) i m h)) (Lid.word P J m)
      (2^Lid.priorBits i h) := by
  let b := P.phase.key S J 0 ⟨x,hx⟩
  let T := fun t => items P S J i m b (R a) t
  refine ⟨(tags i m h).biUnion (fun t => (T t).image (Lid.word P J m)),?_,?_⟩
  · have he := tag_room (hr _ hi).1 (P.large.trans hi.le) (hr _ hi).2 h
    refine le_trans ?_ (((tag_count hm).mul (Bits.refl _)).mono he).le
    apply card_biUnion_le_card_mul
    intro t ht
    apply card_image_le.trans
    exact (lt_of_not_ge (hw t ht)).le
  intro r hq
  obtain ⟨t,ht,u,hu,he⟩ := represents hc hf hq hx
  exact mem_biUnion.mpr ⟨t,ht,mem_image.mpr ⟨u,hu,he.symm⟩⟩

def fits (P : World) (S : Finset ℕ) (J : ℕ) (b : P.phase.Alphabet S J 0)
    (R : α → Record) (a : α) :=
  ∀ i ∈ Lid.bands P J, ∀ m ≤ pad i, ∀ h ≤ m, ∀ t ∈ tags i m h,
    a ∉ overflow P S J i m h b t R

theorem passes (hr : Ready P.B) (hf : epoch P.B J = J) (hc : (R a).Legal P S)
    (hw : ∀ b, fits P S J b R a) : a ∈ P.passesStock S C J R := by
  intro A ha
  apply Lid.counted_local
  intro i m h x hx
  rcases (Lid.through P J m x (Lid.stock P S A J (R a) i m h)).eq_empty_or_nonempty
    with he | ⟨r,hq⟩
  · exact ⟨∅,by simp,by simp [he]⟩
  obtain ⟨hi,hm,hg,hl,hu,_,z,_,he⟩ := Lid.mem_stock.mp (mem_filter.mp hq).1
  have hp := hg.active.trans_eq hi
  have hv : m ≤ pad i := by rw [← hm,← hi]; exact hg.bound
  have hd := (he.symm.trans_le ((R a).amount_bound ..)).trans_eq hm
  exact few hr hf hc hx hp hv (hw _ _ (ha.member hp hl hu) m hv h hd)
end Stock
end World
end
end Erdos1183
