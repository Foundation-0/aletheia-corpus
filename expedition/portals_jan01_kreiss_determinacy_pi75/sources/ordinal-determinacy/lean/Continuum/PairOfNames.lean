import Continuum.MMPlusPlus
namespace CanonicalContinuum.Reflection
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G
local notation "L₀" => sectionAt P R p
local notation "R₀" => induced R L₀
local notation "A₀" => upward P R H

def doubleRow (I P A B : Z) :=
  filterPairs (prod I (prod I P)) fun i z =>
    (i = omegaZ ∧ z ∈ A) ∨ (i ≠ omegaZ ∧ z ∈ B)

theorem double_mem (m : ModelsZF M) (i : I ∈ M) (p : P ∈ M) (a : A ∈ M) (b : B ∈ M) :
    doubleRow I P A B ∈ M := by
  let l := fun j : Fin 3 => some (some (some j))
  have c : Expressible (fun _ (v : Three (Fin 3) → Z) =>
      (v (some none) = v (l 0) ∧ v none ∈ v (l 1)) ∨
      (v (some none) ≠ v (l 0) ∧ v none ∈ v (l 2))) := by firstOrder
  have w : InModel M ![omegaZ,A,B] := by intro j; fin_cases j; exact m.omega_mem; exact a; exact b
  exact Long.filter_in m (m.product i (m.product i p)) c w (fun _ _ _ => Iff.rfl)

theorem two_tables (w : World M α) (mm : MMPlusPlus M α)
    (b : Base M P R) (k : IsTop P R t) (closed : LiteralClosed M P R)
    (d : D ∈ M) (z : D ⊆ prod Λ P) (dense : DenseRows Λ P R D)
    (a : A ∈ M) (l : A ⊆ prod Λ P) (u : B ∈ M) (j : B ⊆ prod Λ P)
    (test : ∀ G, Forcing.Generic M P R G →
      Meets (extension M G) Λ (readBits Λ G A) ∧ Meets (extension M G) Λ (readBits Λ G B)) :
    ∃ H ∈ M, FilterOn P R H ∧ HitAll Λ H D ∧
      Meets M Λ (readBits Λ H A) ∧ Meets M Λ (readBits Λ H B) := by
  classical
  let F := doubleRow Λ P A B
  have h : Step M P R t α := ⟨w,b,k,closed⟩
  have f := double_mem b.model w.first.mem b.order.conditions a u
  have r (i) (x : i ∈ Λ) :
      row Λ P F i = if i = omegaZ then A else B := by
    ext v
    rw [row,mem_sep]
    unfold F doubleRow
    rw [pair_filterPairs,pair_mem_prod]
    by_cases c : i = omegaZ
    · simp only [c,↓reduceIte,ne_eq,not_true_eq_false,true_and,false_and,or_false]
      exact ⟨fun t => t.2.2,fun t => ⟨l t,⟨c ▸ x,l t⟩,t⟩⟩
    simp only [c,↓reduceIte,ne_eq,not_false_eq_true,true_and,false_and,false_or]
    exact ⟨fun t => t.2.2,fun t => ⟨j t,⟨x,j t⟩,t⟩⟩
  obtain ⟨H,v,y,p,t⟩ := mm.2 _ _ b ⟨_,k.1⟩ (ssp h) _ d z dense _ f
    (by unfold doubleRow filterPairs; exact sep_subset) (by
      intro G g i x
      have e := h.outer g
      rw [r i x,stationary e.model e.first]
      split
      · exact (test G g).1
      exact (test G g).2)
  have m := w.first.above w.model.1 w.model.1.omega_mem
  have x : omegaZ ∈ Λ := Ordinal.toZFSet_mem_toZFSet_iff.mpr m
  obtain ⟨i,hi,oi⟩ := ((Limit.noLast_iff _).mpr
    ((Collapse.first_big w.model w.first).limit w.model.1)).2 _ x
  have neq : i ≠ omegaZ := fun j => mem_irrefl i (j.symm ▸ oi)
  refine ⟨H,v,y,p,?_,?_⟩
  · have g := t _ x
    rwa [r _ x,ite_eq_left (rfl : omegaZ = omegaZ),stationary w.model w.first] at g
  have g := t i hi
  rwa [r _ hi,ite_eq_right neq,stationary w.model w.first] at g

end
end CanonicalContinuum.Reflection
