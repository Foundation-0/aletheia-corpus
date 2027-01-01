import Erdos1183.BarrierPick
import Erdos1183.WordTwice

/-! Remove previously seen positions from each member of the
anchored family. The remaining fibers have size at most two. -/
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

def loc (X : Fin Q → ℕ) (d : ℕ) (a : Fin Q × Fin n) := X a.1 + a.2.val * d

def fresh (P : World) (i n d : ℕ) (X : Fin Q → ℕ) :=
  (univ ×ˢ univ).filter (fun a : Fin Q × Fin n => a.2 ∉ oldTimes P i n d X a.1)

theorem member {a : Fin Q × Fin n} :
    a ∈ fresh P i n d X ↔ a.2 ∉ oldTimes P i n d X a.1 := by simp [fresh]

theorem earlier {a b : Fin Q × Fin n} (ha : a ∈ fresh P i n d X)
    (he : P.phase.name i (group i) (loc X d a) = P.phase.name i (group i) (loc X d b)) :
    a.1 ≤ b.1 := by
  by_contra! hn
  exact member.mp ha (mem_filter.mpr ⟨mem_univ _,b.1,hn,b.2,key he⟩)

include h

theorem same_row (a : Fin Q × Fin n) (ha : a ∈ fresh P i n d X) :
    ((fresh P i n d X).filter fun b =>
      P.phase.name i (group i) (loc X d b) = P.phase.name i (group i) (loc X d a)).card ≤ 2 := by
  let F := P.book.W P.top (exacted (epoch P.B i))
  let U := (fresh P i n d X).filter fun b =>
    P.phase.name i (group i) (loc X d b) = P.phase.name i (group i) (loc X d a)
  have hit (b : Fin Q × Fin n) (hb : b ∈ U) : b.1 = a.1 :=
    le_antisymm (earlier (mem_filter.mp hb).1 (mem_filter.mp hb).2)
      (earlier ha (mem_filter.mp hb).2.symm)
  have hr := h.fits a.1
  refine le_trans ?_ (hr.motion.twice (f := F) (le_refl i) hr.band
    (fun _ _ he => Layout.w_plus he i i) (P.atPos (X a.1)) (F (P.atPos (loc X d a))))
  let f := fun b : Fin Q × Fin n => b.2.val
  have hin : Set.InjOn f ↑U := fun b hb c hc he =>
    Prod.ext ((hit b hb).trans (hit c hc).symm) (Fin.ext he)
  change U.card ≤ _
  rw [← card_image_of_injOn hin]
  apply card_le_card
  intro y hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  have hx := (key (mem_filter.mp hb).2).1
  have hp : f b ≤ pad i := b.2.isLt.le.trans hr.bound
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hp),?_⟩
  have hz : P.atPos (X a.1) + (f b:ℤ) * d = P.atPos (loc X d b) := by
    simp [loc,f,hit b hb,atPos,Phase.place,add_assoc]
  rw [hz]
  exact hx
end Family
end Barrier
end World
end
end Erdos1183
