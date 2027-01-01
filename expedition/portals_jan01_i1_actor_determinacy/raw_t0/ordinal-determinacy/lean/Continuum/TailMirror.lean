import Continuum.TailOutcome
namespace CanonicalContinuum.TailGame
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Parameters
open CanonicalContinuum.Obstruction
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q a b i j k u p q r s t : Z}
variable {ι : Type} {d : Bool} {n l h : ℕ} {seat : Seat}
local notation "X₀" => Letter omegaZ
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
variable {x y : Play (Letter omegaZ)} {σ : Strategy (Letter omegaZ)}
variable {a₀ : Letter omegaZ} {k₀ : ℕ} {b₀ : List (Letter omegaZ)}

def skip (k n : ℕ) := if n < k then n else n+1

def cut (k : ℕ) (x : Play X₀) : Play X₀ := fun j => x (skip k j)

def mirror (k : ℕ) (a : X₀) (σ : Strategy X₀) : Strategy X₀ :=
  fun l => if k < l.length then σ (l.eraseIdx k) else a

theorem cut_at (i : ℕ) (e : k₀ ≤ i) : cut k₀ x i = x (i+1) := by
  simp [cut,skip,not_lt.mpr e]

theorem skip_strict (k : ℕ) : StrictMono (skip k) := by
  intro i j h
  unfold skip
  split_ifs <;> omega

theorem prior_prefix (a : n < k₀) :
    prefixAt (cut k₀ x) n = prefixAt x n := by
  apply congrArg List.ofFn
  funext i
  simp [cut,skip,i.isLt.trans a]

theorem erase_prefix (a : k₀ ≤ n) :
    (prefixAt x (n+1)).eraseIdx k₀ = prefixAt (cut k₀ x) n := by
  apply List.ext_getElem
  · simp [prefixAt,List.length_eraseIdx,show k₀ < n+1 by omega]
  intro i h _
  by_cases f : i < k₀
  · rw [List.getElem_eraseIdx_of_lt h f]
    simp only [prefixAt,List.getElem_ofFn,cut,skip,f,↓reduceIte]
  rw [List.getElem_eraseIdx_of_ge h (not_lt.mp f)]
  simp only [prefixAt,List.getElem_ofFn,cut,skip,f,↓reduceIte]

theorem twin (a : Follows seat σ x)
    (r : ∀ n, turn n ≠ seat → x n = mirror k₀ a₀ σ (prefixAt x n)) :
    Follows seat σ (cut k₀ x) := by
  intro n v
  by_cases h : n < k₀
  · rw [prior_prefix h]
    simpa [cut,skip,h] using a n v
  have l := not_lt.mp h
  rw [cut_at n l,r _ (v ▸ swaps n),← erase_prefix l]
  simp [mirror,show k₀ < (prefixAt x (n+1)).length by simp [prefixAt]; omega]

theorem gap (r : ∀ n, turn n ≠ seat → x n = mirror k₀ a₀ σ (prefixAt x n))
    (e : turn k₀ ≠ seat) : x k₀ = a₀ := by
  rw [r _ e]
  simp [mirror,prefixAt]

end
end CanonicalContinuum.TailGame
