import Erdos1183.WorldSight
import Erdos1183.WorldName

/-! XOR on disjoint sets of levels. Grouping terms by the time
of the assignment, the origin or the final read gives the same bit. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}

def blend (I : Finset ℕ) (f : ℕ → Bool) := decide ((I.filter (fun t => f t)).card % 2 = 1)

variable {I K : Finset ℕ} {f g : ℕ → Bool}

theorem blend_congr (h : ∀ j ∈ I, f j = g j) : blend I f = blend I g := by
  unfold blend
  rw [filter_congr (s := I) (q := fun j => g j = true)
    (fun j hj => by rw [h j hj])]

theorem blend_empty (f : ℕ → Bool) : blend ∅ f = false := by simp [blend]

theorem blend_one (i : ℕ) (f : ℕ → Bool) : blend {i} f = f i := by
  rw [blend,show ({i} : Finset ℕ) = insert i ∅ from rfl,filter_insert]
  cases h : f i <;> simp

theorem blend_union (h : Disjoint I K) (f : ℕ → Bool) :
    blend (I ∪ K) f = (blend I f ^^ blend K f) := by
  unfold blend
  rw [filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]
  have aux (x y : ℕ) : decide ((x+y)%2 = 1) = (decide (x%2=1) ^^ decide (y%2=1)) := by
    by_cases hx : x%2 = 1 <;> by_cases hy : y%2 = 1 <;> simp [hx,hy] <;> omega
  exact aux _ _

theorem blend_split (hi : i ≤ j) (hj : j ≤ k) (f : ℕ → Bool) :
    blend (Ico i k) f = (blend (Ico i j) f ^^ blend (Ico j k) f) := by
  have hu : Ico i k = Ico i j ∪ Ico j k := by ext; simp; omega
  rw [hu]
  exact blend_union (by rw [disjoint_left];simp;omega) _

theorem blend_step (hi : i ≤ j) (f : ℕ → Bool) :
    blend (Ico i (j+1)) f = (blend (Ico i j) f ^^ f j) := by
  rw [blend_split hi (Nat.le_succ _),show Ico j (j+1) = {j} by ext; simp,blend_one]

theorem ReadsSight.blendAt {e : ℕ} {w : ℕ → ℕ → Bool}
    (h : ∀ j ∈ I, P.ReadsSight S e l (w j)) :
    P.ReadsSight S e l (fun x => blend I (fun j => w j x)) :=
  fun x hx y hy he => blend_congr fun j hj => h j hj x hx y hy he

theorem past_reads {e : ℕ} {x y : ℕ} (h : P.Sight e l x y) (hx : x ∈ S) (hy : y ∈ S)
    (g : ∀ j, P.Signs S j → Bool) (I : Finset ℕ) :
    blend I (fun j => g j (entry S (P.refined j) x)) =
      blend I (fun j => g j (entry S (P.refined j) y)) :=
  blend_congr fun j _ => congrArg (g j) ((entry_eq hx hy).mpr (h.sign_eq j))
end World
end
end Erdos1183
