import Continuum.LongClosure
namespace CanonicalContinuum.Referee
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Gap CanonicalContinuum.Coding CanonicalContinuum.Matrix
variable {ρ μ : UniversalDet.Ord} {n : ℕ} {s₁ : Strategy (Letter X)}
local notation "Κ" => ρ.toZFSet

set_option maxHeartbeats 600000 in
/-- Encode an ordinary strategy by a one-state program. -/
theorem ignore_referee (m : ModelsZF K) (a : X ∈ K) (p : Wins K X A seat) :
    Weak.Can K X A seat := by
  obtain ⟨s,v,w⟩ := p
  let o := natZ 0
  let B : Z := {o}
  let D := Positions K X
  let H := (prod (prod D B) (prod B X)).sep fun y =>
    ∃ p ∈ D, ∃ x ∈ X, ∃ f ∈ K, ∃ g ∈ K, y = pair f g ∧ f = pair p o ∧ g = pair o x ∧
      pair p x ∈ strategyZ s
  have o₁ := natZ_mem m 0
  have b : B ∈ K := m.sing o₁
  have i : o ∈ B := mem_singleton.mpr rfl
  have d := positions_in m a
  have e : Expressible (fun K (v : Option (Fin 4) → Z) =>
    ∃ p ∈ v (some 0), ∃ x ∈ v (some 1), ∃ f ∈ K, ∃ g ∈ K, v none = pair f g ∧
      f = pair p (v (some 2)) ∧ g = pair (v (some 2)) x ∧ pair p x ∈ v (some 3)) := by firstOrder
  have h : H ∈ K := e.sep m (m.product (m.product d b) (m.product b a)) ![D,X,o,strategyZ s]
    (by intro j; fin_cases j; exact d; exact a; exact o₁; exact v)
  have t (l : List (Letter X)) (r : Letter B) :
      (Weak.request B X H (posZ l) r.val).Nonempty := by
    have k := mem_singleton.mp r.property
    rw [k]
    have c := position m a l
    have z := (s l).property
    have u := pair_mem_prod.mpr ⟨i,z⟩
    exact ⟨_,mem_sep.mpr ⟨u,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨c,i⟩,u⟩,
      _,c,_,z,_,m.ordered (posZ_internal m a l) o₁,_,m.ordered o₁ (m.trans _ a z),
      rfl,rfl,rfl,(strategyZ_at _ _ _).mpr rfl⟩⟩⟩
  let q : Weak.Program K X := ⟨B,⟨_,i⟩,H,b,h,t⟩
  refine ⟨q,?_⟩
  intro x z r _ u
  have k : Follows seat s x := by
    intro n j
    have r₀ : pair (r (n+1)).val (x n).val ∈ Weak.request B X H (posZ (prefixAt x n))
        (r n).val := (u.2 n).1 j
    unfold Weak.request at r₀
    have d₀ := (mem_sep.mp r₀).2
    unfold H at d₀
    obtain ⟨_,p,_,y,_,f,_,g,_,b₁,b₂,b₃,l⟩ := mem_sep.mp d₀
    obtain ⟨rfl,rfl⟩ := pair_inj.mp b₁
    obtain ⟨rfl,_⟩ := pair_inj.mp b₂
    obtain ⟨_,rfl⟩ := pair_inj.mp b₃
    exact Subtype.ext ((strategyZ_at _ _ _).mp l).symm
  have l := w _ z k
  cases seat <;> exact l

namespace ListsFrom
variable (p₀ : ListsFrom K V ρ)
include p₀

theorem small_ordinary (v : X ∈ K) (l : Lists V Κ X) :
    Wins V X A seat ↔ Wins K X A seat := by
  refine ⟨?_,lift_win p₀.sub p₀.plays v⟩
  rintro ⟨s,h,u⟩
  exact ⟨s,p₀.strategies v l h,fun x k => u _ (p₀.sub k)⟩

theorem small_referee (v : X ∈ K) (l : Lists V Κ X) :
    Wins V X A seat ↔ Weak.Can K X A seat :=
  ⟨fun w => ignore_referee p₀.ground v ((p₀.small_ordinary v l).mp w),
    fun u => u.wins p₀.outer p₀.sub p₀.plays v⟩

theorem transfer (p : Prefixes K B) (v : X ∈ K) (a : A ∈ K) : Wins B X A seat → Wins V X A seat :=
  fun w => ((p.games v a seat).mp w).wins p₀.outer p₀.sub p₀.plays v

theorem small_game (p : Prefixes K B) (v : X ∈ K) (a : A ∈ K) (l : Lists V Κ X) :
    Wins B X A seat ↔ Wins V X A seat :=
  (p.games v a seat).trans (p₀.small_referee v l).symm

end ListsFrom
end
end CanonicalContinuum.Referee
