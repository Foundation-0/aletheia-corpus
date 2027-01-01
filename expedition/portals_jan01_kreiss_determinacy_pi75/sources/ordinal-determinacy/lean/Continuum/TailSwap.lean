import Continuum.TailFlags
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

theorem swaps (n : ℕ) : turn (n+1) ≠ turn n := by
  unfold turn
  split_ifs <;> first | decide | omega

theorem flip (d : Bool) (n : ℕ) :
    colour d (turn n = .second) ↔ colour (!d) (turn (n+1) = .second) := by
  have e := swaps n
  cases a : turn n <;> cases b : turn (n+1) <;> cases d <;> simp_all [colour]

theorem interchange (m : ModelsZF M) (e : ∀ j ≥ l, y j = x (j+1)) (d : Bool) :
    Marks d M w₀ o₀ (playZ y) A ↔ Marks (!d) M w₀ o₀ (playZ x) A := by
  rw [marks_iff m,marks_iff m]
  constructor
  · rintro ⟨n,k⟩
    refine ⟨n+l+1,?_⟩
    rintro (_|j) v
    · omega
    rw [← e j (by omega),← flip d j]
    exact k _ (by omega)
  rintro ⟨n,k⟩
  refine ⟨n+l,?_⟩
  intro j v
  rw [e j (by omega),flip d j]
  exact k _ (by omega)

theorem same_pool (m : ModelsZF M) (e : ∀ j ≥ l, y j = x (j+1)) :
    options M (playZ y) = options M (playZ x) := by
  ext A
  rw [options,options,mem_sep,mem_sep]
  apply and_congr_right
  intro _
  unfold Valid
  rw [interchange m e true,interchange m e false]
  exact or_comm

def rightValues (M F : Z) := omegaZ.sep (fun z =>
  ∃ i ∈ w₀, RightTurn M w₀ o₀ i ∧ pair i z ∈ F)

theorem available (m : ModelsZF M) (h : playZ x ∈ M) (k : Increasing x) :
    rightValues M (playZ x) ∈ options M (playZ x) := by
  have e : Expressible (fun M (v : Option (Fin 3) → Z) =>
      ∃ i ∈ v (some 0), RightTurn M (v (some 0)) (v (some 1)) i ∧
        pair i (v none) ∈ v (some 2)) := by
    unfold RightTurn Doubling Succ
    firstOrder
  have a : rightValues M (playZ x) ∈ M :=
    e.sep m m.omega_mem ![w₀,o₀,playZ x] (by
      intro i; fin_cases i; exact m.omega_mem; exact natZ_mem m 0; exact h)
  refine mem_sep.mpr ⟨in_space.mpr ⟨by unfold rightValues; exact sep_subset,a⟩,
    .inl ((marks_iff m).mpr ⟨0,fun j _ => ?_⟩)⟩
  constructor
  · intro b
    obtain ⟨_,i,v,r,t⟩ := mem_sep.mp b
    obtain ⟨n,rfl⟩ := omegaZ_cases v
    have f := (seqZ_apply _ _ _).mp t
    rcases lt_trichotomy n j with z|rfl|z
    · exact absurd (k _ _ z) (by rw [f]; exact mem_irrefl _)
    · exact (right_iff m _).mp r
    exact absurd (k _ _ z) (by rw [f]; exact mem_irrefl _)
  intro v
  exact mem_sep.mpr ⟨(x j).property,_,natZ_in_omega j,(right_iff m _).mpr v,
    (seqZ_apply _ _ _).mpr rfl⟩

end
end CanonicalContinuum.TailGame
