import Continuum.BranchPlayed
namespace CanonicalContinuum.Branches
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Long CanonicalContinuum.Definition
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ c : Play (Letter K)} {σ : Strategy (Letter K)}
variable {f g : ℕ → ℕ} {d : Bool}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "o₁" => natZ 1
local notation "re" => space M omegaZ

def Realizes (M w o a H R E C K U V S J A B : Z) :=
  ∃ F ∈ U, Acts w K V J S F ∧ Prescribed M w o a H R A E C K F ∧ EvenPart M w o K F B

def coding (M K X R C S : Z) := filterPairs (prod (space M omegaZ) X)
  (Realizes M omegaZ (natZ 0) (natZ 1) (Positions M omegaZ) R (rounds .second)
    C K (sequences M K) (Positions M K) S (rounds .first))

theorem realizes_code (w o a H R E C K U V S J A B : ι) :
    Expressible (fun M v => Realizes M (v w) (v o) (v a) (v H) (v R) (v E)
      (v C) (v K) (v U) (v V) (v S) (v J) (v A) (v B)) := by
  unfold Realizes
  apply Expressible.bounded
  apply Expressible.conj
  · unfold Acts; firstOrder
  apply Expressible.conj (prescribed_code _ _ _ _ _ _ _ _ _ _)
  unfold EvenPart Doubling Succ; firstOrder

theorem coding_in (m : ModelsZF M) (k : K ∈ M) (x : X ∈ M) (r : R ∈ M)
    (v : C ∈ M) (s : S ∈ M) : coding M K X R C S ∈ M := by
  let f := fun i : Fin 12 => some (some (some i))
  apply Long.filter_in m (m.product (m.power _ m.omega_mem) x)
    (realizes_code (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9)
      (f 10) (f 11) (some none) none)
    (i := ![omegaZ,natZ 0,natZ 1,Positions M omegaZ,R,rounds .second,C,K,
      sequences M K,Positions M K,S,rounds .first])
  · intro i; fin_cases i
    · exact m.omega_mem
    · exact natZ_mem m 0
    · exact natZ_mem m 1
    · exact positions_in m m.omega_mem
    · exact r
    · exact rounds_mem m _
    · exact v
    · exact k
    · exact sequences_in m k
    · exact positions_in m k
    · exact s
    exact rounds_mem m _
  exact fun _ _ _ => Iff.rfl

theorem coding_iff (m : ModelsZF M) (k : K ∈ M) (r : R ∈ M)
    (v : playZ c ∈ M) (w : WinsWith M K X .first σ)
    (b : Bounds M K {strategyZ σ} .first c) :
    pair A B ∈ coding M K X R (playZ c) (strategyZ σ) ↔
      A ∈ re ∧ playZ (branch σ c R A) = B := by
  constructor
  · intro h
    obtain ⟨p,_,t,a,i,q⟩ := pair_filterPairs.mp h
    obtain ⟨x,_,rfl⟩ := as_play t
    have e := played ((acts_iff m k _ _ _).mp a) ((prescribed_iff m).mp i)
    subst x
    exact ⟨(pair_mem_prod.mp p).1,((part_iff m).mp q).symm⟩
  rintro ⟨a,rfl⟩
  have i := (in_space.mp a).2
  have t := place_branch m k v w b r i
  let x := followsInput σ c (path R A)
  have p : playZ x ∈ M := Match.internal m k w.1 (enum_mem m k _ (path_in m k v r i))
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a,t.hit⟩,_,all_sequences x p,
    (acts_iff m k _ _ x).mpr (against_first _ _),(prescribed_iff m).mpr (supplied σ c _),
    (part_iff m).mpr rfl⟩

end
end CanonicalContinuum.Branches
