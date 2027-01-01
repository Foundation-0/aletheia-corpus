import Continuum.TailMirror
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

def Moved (w k F i a : Z) := (i ∈ k ∧ pair i a ∈ F) ∨
  (i ∉ k ∧ ∃ j ∈ w, Succ i j ∧ pair j a ∈ F)

theorem moved_iff :
    Moved w₀ (natZ k₀) F (natZ n) a ↔ pair (natZ (skip k₀ n)) a ∈ F := by
  rw [Moved,natZ_lt]
  by_cases h : n < k₀
  · simp [skip,h]
  simp only [h,false_and,not_false_eq_true,true_and,false_or,skip,↓reduceIte]
  constructor
  · rintro ⟨j,_,t,b⟩
    rwa [(succ_iff _ _).mp t]
  exact fun b => ⟨_,natZ_in_omega _,(succ_iff _ _).mpr rfl,b⟩

theorem moved_in (m : ModelsZF M) (k : ℕ) (h : playZ x ∈ M) : playZ (cut k x) ∈ M := by
  let D := filterPairs (prod w₀ w₀) (Moved w₀ (natZ k) (playZ x))
  have e : Expressible (fun _ (v : Three (Fin 3) → Z) =>
      Moved (v (some (some (some 0)))) (v (some (some (some 1))))
        (v (some (some (some 2)))) (v (some none)) (v none)) := by
    unfold Moved Succ
    firstOrder
  have d : D ∈ M := Long.filter_in m (m.product m.omega_mem m.omega_mem) e
    (i := ![w₀,natZ k,playZ x]) (by
      intro i; fin_cases i; exact m.omega_mem; exact natZ_mem m k; exact h) (fun _ _ _ => Iff.rfl)
  have f : playZ (cut k x) = D := by
    ext a
    constructor
    · intro r
      obtain ⟨j,rfl⟩ := mem_range.mp r
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega j,(cut k x j).property⟩,
        moved_iff.mpr ((seqZ_apply _ _ _).mpr rfl)⟩
    intro b
    have s : D ⊆ prod w₀ w₀ := by unfold D filterPairs; exact sep_subset
    obtain ⟨i,g,y,_,rfl⟩ := mem_prod.mp (s b)
    obtain ⟨n,rfl⟩ := omegaZ_cases g
    exact (seqZ_apply _ _ _).mpr ((seqZ_apply _ _ _).mp (moved_iff.mp (pair_filterPairs.mp b).2))
  rwa [f]

theorem moved_pos (b : List X₀) (k n : ℕ) (y : Z) :
    pair (natZ n) y ∈ posZ (b.eraseIdx k) ↔
      Moved w₀ (natZ k) (posZ b) (natZ n) y := by
  rw [moved_iff,posZ_iff,posZ_iff]
  have g : n < (b.eraseIdx k).length ↔ skip k n < b.length := by
    rw [List.length_eraseIdx]
    unfold skip
    split_ifs <;> omega
  have q (i : n < (b.eraseIdx k).length) : (b.eraseIdx k)[n] = b[skip k n]'(g.mp i) := by
    by_cases h : n < k
    · rw [List.getElem_eraseIdx_of_lt i h]
      simp only [skip,h,↓reduceIte]
    rw [List.getElem_eraseIdx_of_ge i (not_lt.mp h)]
    simp only [skip,h,↓reduceIte]
  exact ⟨fun ⟨i,e⟩ => ⟨g.mp i,by rw [e,q]⟩,fun ⟨i,e⟩ => ⟨g.mpr i,by rw [e,q]⟩⟩

end
end CanonicalContinuum.TailGame
