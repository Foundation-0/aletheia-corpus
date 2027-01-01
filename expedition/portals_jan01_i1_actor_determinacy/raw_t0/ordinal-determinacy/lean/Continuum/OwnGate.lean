import Continuum.OwnBound
namespace CanonicalContinuum.OwnMoves
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Obstruction UniversalDet.ClubGame
variable {seat : Seat} {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {σ₁ σ₂ : Strategy (Letter K)}
variable {s₁ : Strategy (Letter κ.toZFSet)} {p₁ p₂ : Play (Letter κ.toZFSet)}
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "U₀" => sequences M K
variable {b₀ : List (Letter K)} {d₀ : List (Letter κ.toZFSet)}
variable {i₀ : Seat} {w : Z}

theorem length_of_func (a : i ∈ omegaZ) (h : IsFunc i K (posZ b₀)) :
    i = natZ b₀.length := by
  obtain ⟨n,rfl⟩ := omegaZ_cases a
  obtain ⟨l,t,e⟩ := posZ_onto h
  obtain rfl := posZ_injective e
  exact congrArg natZ t.symm

theorem Family.gate_iff (d : Family M K Y) :
    Gate M w₀ o₀ K Y H₀ U₀ (rounds seat) (posZ b₀) z ↔ Safe M K Y seat b₀ z := by
  have m := d.model.1
  have k := d.alphabet
  constructor
  · rintro ⟨n,i,u,v,y,_,t,q⟩
    obtain rfl := length_of_func i u
    obtain rfl := (doubling_iff m _ _).mp t
    constructor
    · intro a e
      obtain ⟨j,l,rfl⟩ := List.mem_iff_getElem.mp e
      exact v _ (natZ_lt.mpr l) _ b₀[j].property (posZ_at _ _ _)
    intro j l σ h x w p r a
    have e : natZ j ∈ natZ (2*b₀.length) ∨ natZ j = natZ (2*b₀.length) :=
      (lt_or_eq_of_le l).imp natZ_lt.mpr (congrArg natZ)
    exact q _ (natZ_in_omega j) e (mine_iff.mpr r) _ h _ (all_sequences x w)
      ((acts_iff m k _ _ _).mpr p) (allowed_iff.mpr a) _ (x j).property ((at_nat _ _).mpr rfl)
  rintro ⟨p,r⟩
  refine ⟨_,natZ_in_omega _,posZ_isFunc _,?_,_,natZ_in_omega _,
    (doubling_iff m _ _).mpr rfl,?_⟩
  · intro i l a _ w
    obtain ⟨j,v,rfl⟩ := natZ_cases l
    obtain ⟨_,rfl⟩ := (posZ_iff _ _ _).mp w
    exact p _ (List.getElem_mem v)
  intro i l q b S e F f h w y _ a
  obtain ⟨j,rfl⟩ := omegaZ_cases l
  obtain ⟨σ,rfl⟩ := d.members _ e
  obtain ⟨x,v,rfl⟩ := as_play f
  obtain rfl := (at_nat x j).mp a
  have t : j ≤ 2*b₀.length :=
    q.elim (fun u => (natZ_lt.mp u).le) (fun u => (natZ_inj.mp u).le)
  exact r _ t σ e x v ((acts_iff m k _ _ _).mp h) (mine_iff.mp b) (allowed_iff.mp w)

theorem extend_pos (b : List (Letter K)) (a : Letter K) :
    posZ (b ++ [a]) = insert (pair (natZ b.length) a.val) (posZ b) := by
  ext z
  rw [posZ_mem_iff,mem_insert_iff,posZ_mem_iff]
  constructor
  · rintro ⟨i,h,rfl⟩
    by_cases x : i < b.length
    · exact .inr ⟨i,x,by rw [List.getElem_append_left x]⟩
    have y : i = b.length := by simp at h; omega
    subst i
    exact .inl (by simp)
  rintro (rfl|⟨i,h,rfl⟩)
  · exact ⟨b.length,by simp,by simp⟩
  exact ⟨i,by simp; omega,by rw [List.getElem_append_left h]⟩

end
end CanonicalContinuum.OwnMoves
