import Continuum.RefereeCoverBound
namespace CanonicalContinuum.TailGame.ByChoice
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
variable {sel : Selection M (space M omegaZ)}

def Decision (M w o F U S : Z) := Forfeit M w o w F ∨
  ((∀ i ∈ w, SoundAt w F i) ∧ ∃ C ∈ M, ExactPool M w o F U C ∧
    ∃ A ∈ C, pair C A ∈ S ∧ Marks true M w o F A)

def game (sel : Selection M (space M omegaZ)) :=
  (sequences M w₀).sep fun F => Decision M w₀ o₀ F (space M w₀) sel.graph

theorem internal (m : ModelsZF M) (r : Selection M (space M omegaZ)) :
    IsPayoff M w₀ (game r) := by
  have e : Expressible (fun M (v : Option (Fin 4) → Z) =>
      Decision M (v (some 0)) (v (some 1)) (v none) (v (some 2)) (v (some 3))) := by
    unfold Decision
    apply Expressible.disj
    · unfold Forfeit RightTurn Doubling Succ SoundAt; firstOrder
    apply Expressible.conj
    · unfold SoundAt; firstOrder
    apply Expressible.bound
    apply Expressible.conj (exact_code _ _ _ _ _)
    apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    apply marks_code
  exact ⟨e.sep m (sequences_in m m.omega_mem) ![w₀,o₀,space M w₀,r.graph] (by
      intro i; fin_cases i; exact m.omega_mem; exact natZ_mem m 0
      · exact m.power _ m.omega_mem
      exact r.member),fun _ h => isFunc_iff_play.mp (mem_sep.mp (mem_sep.mp h).1).2⟩

theorem legal (m : ModelsZF M) (h : playZ x ∈ M) (k : Increasing x) :
    playZ x ∈ game sel ↔ ∃ A ∈ options M (playZ x),
      pair (options M (playZ x)) A ∈ sel.graph ∧ Marks true M w₀ o₀ (playZ x) A := by
  rw [game,mem_sep,and_iff_right (all_sequences x h),Decision,
    and_iff_right (legal_iff.mpr k),or_iff_right (show ¬ Forfeit M w₀ o₀ w₀ (playZ x)
      from fun ⟨_,a,_,r,_⟩ => r (legal_iff.mpr k _ a))]
  constructor
  · rintro ⟨_,_,e,t⟩
    obtain rfl := exact_iff.mp e
    exact t
  exact fun v => ⟨_,options_in m h,exact_iff.mpr rfl,v⟩

theorem opposite (m : ModelsZF M) (r : Selection M (space M omegaZ))
    (h : playZ x ∈ M) (k : Increasing x) (b : playZ y ∈ M) (v : Increasing y)
    (e : ∀ j ≥ l, y j = x (j+1)) : playZ y ∈ game r ↔ playZ x ∉ game r := by
  obtain ⟨u,p,w,g⟩ := r.picks _ (options_in m h) sep_subset ⟨_,available m h k⟩
  rw [legal m b v,legal m h k,same_pool m e]
  constructor
  · rintro ⟨A,_,q,j⟩ ⟨B,_,c,d⟩
    obtain rfl := (g A q).trans (g B c).symm
    exact separate m d ((interchange m e true).mp j)
  intro z
  refine ⟨_,p,w,(interchange m e true).mpr ?_⟩
  exact (mem_sep.mp p).2.resolve_left (fun t => z ⟨_,p,w,t⟩)

end
end CanonicalContinuum.TailGame.ByChoice
