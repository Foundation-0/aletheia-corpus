import Continuum.TailGame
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

theorem defined (m : ModelsZF M) : IsPayoff M w₀ (payoff M) ∧ OD M (payoff M) := by
  have t := sequences_def m m.omega_mem
  have e : Expressible (fun M (v : Option (Fin 4) → Z) =>
      v none ∈ v (some 0) ∧ Decide M (v (some 1)) (v (some 2)) (v none) (v (some 3))) :=
    (Expressible.member _ _).conj (decide_code _ _ _ _)
  have a : Def M IsOrdinal w₀ := parameter m.omega_mem (isOrdinal_toZFSet _)
  have h : Def M IsOrdinal (payoff M) := by
    apply Def.subsets m t (show payoff M ⊆ sequences M w₀ from sep_subset) e
      ![sequences M w₀,w₀,o₀,space M w₀]
    · intro i; fin_cases i
      · exact t
      · exact a
      · exact parameter (natZ_mem m 0) ((isOrdinal_toZFSet Ordinal.omega0).mem (natZ_in_omega 0))
      exact a.power m
    exact fun _ _ => by rw [payoff,mem_sep]; rfl
  exact ⟨⟨h.1,fun _ k => isFunc_iff_play.mp (mem_sep.mp (mem_sep.mp k).1).2⟩,od_iff.mpr h⟩

theorem options_in (m : ModelsZF M) (h : F ∈ M) : options M F ∈ M :=
  (valid_code (some (0 : Fin 3)) (some 1) (some 2) none).sep m (m.power _ m.omega_mem)
    ![w₀,o₀,F] (by intro i; fin_cases i; exact m.omega_mem; exact natZ_mem m 0; exact h)

theorem exact_iff : ExactPool M w₀ o₀ F (space M w₀) C ↔ C = options M F := by
  constructor
  · rintro ⟨s,e⟩
    ext x
    rw [options,mem_sep]
    exact ⟨fun i => ⟨s _ i,(e _ (s _ i)).mp i⟩,fun k => (e _ k.1).mpr k.2⟩
  rintro rfl
  exact ⟨fun _ i => (mem_sep.mp i).1,fun _ i => mem_sep.trans (and_iff_right i)⟩

theorem choose_iff (m : ModelsZF M) (h : F ∈ M) :
    Choose M w₀ o₀ F (space M w₀) ↔
      ∃ A ∈ M, selectOne M (options M F) A ∧ Marks true M w₀ o₀ F A := by
  constructor
  · rintro ⟨C,_,e,t⟩
    rwa [← exact_iff.mp e]
  exact fun k => ⟨_,options_in m h,exact_iff.mpr rfl,k⟩

theorem marks_iff (m : ModelsZF M) :
    Marks d M w₀ o₀ (playZ x) A ↔
      ∃ n : ℕ, ∀ j > n, (x j).val ∈ A ↔ colour d (turn j = .second) := by
  constructor
  · rintro ⟨u,k,h⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases k
    refine ⟨n,fun j i => ?_⟩
    rw [← right_iff m j]
    exact h _ (natZ_in_omega _) (natZ_lt.mpr i) _ (x j).property ((seqZ_apply _ _ _).mpr rfl)
  rintro ⟨n,h⟩
  refine ⟨_,natZ_in_omega n,?_⟩
  intro i k l y _ a
  obtain ⟨j,rfl⟩ := omegaZ_cases k
  obtain rfl := (seqZ_apply _ _ _).mp a
  rw [right_iff m j]
  exact h j (natZ_lt.mp l)

theorem separate (m : ModelsZF M) (p : Marks true M w₀ o₀ (playZ x) A)
    (q : Marks false M w₀ o₀ (playZ x) A) : False := by
  obtain ⟨i,h⟩ := (marks_iff m).mp p
  obtain ⟨j,k⟩ := (marks_iff m).mp q
  have e := (h (i+j+1) (by omega)).symm.trans (k _ (by omega))
  exact iff_not_self e

end
end CanonicalContinuum.TailGame
