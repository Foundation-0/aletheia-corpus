import Erdos1183.BarrierFamily
import Erdos1183.BarrierShort

/-! Extract one common physical test for any number of successful
starts. It uses only the n sites of each actual row. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
namespace Barrier
variable {A B D U V g x y : ℕ} {S' L H I : Finset ℕ}
    {ι Y Ξ : Type*} {v : ι} {a : Y} {p : Pins ι Y} {r s : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {α : Type} [Fintype α] {R : α → Record} {μ : Law α}
    {c d' : ℝ} {w o q : Bool} {z : Cut}
open Terminal.Run
namespace Family
variable {Q : ℕ} {X : Fin Q → ℕ}
  (h : Anchored P S T i n d t X)
include h

theorem legal : (fresh P i n d X).image (loc X d) ⊆ S := by
  apply image_subset_iff.mpr
  exact fun a _ => (h.fits a.1).covers a.2

theorem total (hl : r.Legal P S) (ho : P.Issued S m r) (ht : i < P.day m)
    (hg : assign (epoch P.B i) ≤ g) (w : Bool) :
    Q * (area i/4) ≤ ∑ a ∈ fresh P i n d X, score P i g w r (loc X d a) := by
  rw [fresh,sum_filter,sum_product]
  have he : (Q:ℝ)*(area i/4) = ∑ _ : Fin Q, area i/4 := by simp
  rw [he]
  apply sum_le_sum
  intro j _
  have hh := short (h.fits j) (h.near j).1 (h.near j).2 hl ho ht hg w _ (h.stale j)
  rw [sdiff_eq_filter,sum_filter] at hh
  exact hh

theorem select_local (hi : Large i) (ht : i < P.day m) (hg : assign (epoch P.B i) ≤ g) :
    ∃ H ⊆ S, H ⊆ T ∧ H.card ≤ Q*n ∧ Set.InjOn (P.phase.name i (group i)) ↑H ∧
      ∀ r : Record, r.Legal P S → P.Issued S m r → ∀ w : Bool, ∀ U : ℕ,
        (∀ j, ∀ k < n, r.shift P g U (X j+k*d) = w) →
        fails P H i g U w (area i*Q/8) r := by
  let I := fresh P i n d X
  obtain ⟨H,hH,hu,hv⟩ := choose_sites I (loc X d) (P.phase.name i (group i)) (same_row h)
  have hs := legal h
  have hm : I.card ≤ Q*n := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  refine ⟨H,hH.trans hs,?_,(card_le_card hH).trans (card_image_le.trans hm),hu,?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp (hH hx)
    exact h.support _ _ a.2.isLt
  intro r hl ho w U hw
  have hh := hv (score P i g w r) (fun x _ => (score_range hi ..).1)
    (fun x hx y hy he => same_score hl (hs hx) (hs hy) he)
  have hz := (total h hl ho ht hg w).trans hh
  refine ⟨by linarith only [hz],?_⟩
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp (hH hx)
  exact hw _ _ a.2.isLt

theorem select (hi : Large i) (ht : i < P.day m) (hg : assign (epoch P.B i) ≤ g) :
    ∃ H ⊆ S, H.card ≤ Q*n ∧ Set.InjOn (P.phase.name i (group i)) ↑H ∧
      ∀ r : Record, r.Legal P S → P.Issued S m r → ∀ w : Bool, ∀ U : ℕ,
        (∀ j, ∀ k < n, r.shift P g U (X j+k*d) = w) →
        fails P H i g U w (area i*Q/8) r := by
  obtain ⟨H,hs,_,hv⟩ := select_local h hi ht hg
  exact ⟨H,hs,hv⟩

end Family
end Barrier
end World
end
end Erdos1183
