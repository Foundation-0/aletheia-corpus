import Continuum.BranchBar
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
variable {f₀ : Z → Play (Letter K)}
local notation "ww" => space M omegaZ
local notation "s₁" => natZ 1


theorem children (m : ModelsZF M) (a : A ∈ re) (n : ℕ) :
    ∃ B ∈ re, ∃ C ∈ re, Agree A B n ∧ Agree A C n ∧
      natZ n ∉ B ∧ natZ n ∈ C := by
  let T := ({natZ n} : Z)
  have t : T ∈ M := m.sing (natZ_mem m n)
  obtain ⟨i,j⟩ := in_space.mp a
  have v : A \ T ∈ re := in_space.mpr ⟨fun _ p => i (mem_sdiff.mp p).1,m.difference j t⟩
  have w : A ∪ T ∈ re := by
    refine in_space.mpr ⟨?_,m.un j t⟩
    intro x p
    rcases mem_union.mp p with b|b
    · exact i b
    rw [mem_singleton.mp b]; exact natZ_in_omega _
  refine ⟨_,v,_,w,?_,?_,fun b => (mem_sdiff.mp b).2 (mem_singleton.mpr rfl),
    mem_union.mpr (.inr (mem_singleton.mpr rfl))⟩
  · intro l h
    rw [mem_sdiff,and_iff_left (show natZ l ∉ T from fun p => h.ne (natZ_inj.mp (mem_singleton.mp p)))]
  intro l h
  rw [mem_union,or_iff_left (show natZ l ∉ T from fun p => h.ne (natZ_inj.mp (mem_singleton.mp p)))]

theorem two_children (m : ModelsZF M) (a : A ∈ re) (n : ℕ) :
    ∃ B ∈ re, ∃ C ∈ re, Agree A B n ∧ Agree A C n ∧ B ≠ C ∧
      ∀ D, Agree A D n → Agree B D (n+1) ∨ Agree C D (n+1) := by
  obtain ⟨B,b,C,c,p,q,s,t⟩ := children m a n
  refine ⟨B,b,C,c,p,q,fun h => s (h.symm ▸ t),?_⟩
  intro D h
  by_cases d : natZ n ∈ D
  · right
    intro i l
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with e|rfl
    · exact (q.symm.trans h) i e
    exact iff_of_true t d
  left
  intro i l
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with e|rfl
  · exact (p.symm.trans h) i e
  exact iff_of_false s d

theorem bad_next (m : ModelsZF M) (a : A ∈ re) (h : pair (natZ n) A ∈ bad M Y G U) :
    ∃ B ∈ re, Agree A B n ∧ pair (natZ (n+1)) B ∈ bad M Y G U := by
  obtain ⟨B,b,C,c,p,q,_,w⟩ := two_children m a n
  by_contra v
  have t (D) (d : D ∈ re) (e : Agree A D n) : Bar w₀ re Y G U (natZ (n+1)) D :=
    Classical.byContradiction (fun i => v ⟨_,d,e,(bad_iff d).mpr i⟩)
  obtain ⟨_,i,s⟩ := t B b p
  obtain ⟨_,j,u⟩ := t C c q
  obtain ⟨k,rfl⟩ := omegaZ_cases i
  obtain ⟨l,rfl⟩ := omegaZ_cases j
  apply (bad_iff a).mp h
  refine ⟨_,natZ_in_omega (max k l),?_⟩
  intro D d e
  rcases w D (links_iff.mp e) with r|r
  · exact (s D d (links_iff.mpr r)).mono (le_max_left _ _)
  exact (u D d (links_iff.mpr r)).mono (le_max_right _ _)

end
end CanonicalContinuum.Branches
