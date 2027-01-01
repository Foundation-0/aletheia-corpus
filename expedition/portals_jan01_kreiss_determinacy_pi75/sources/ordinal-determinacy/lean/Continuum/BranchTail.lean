import Continuum.BranchRoute
namespace CanonicalContinuum.Branches
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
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

def SameTail (A B : Z) := ∃ n : ℕ, ∀ j > n, natZ j ∈ A ↔ natZ j ∈ B

def Reads (R X Y : Z) := SameTail R (comparison X Y) ∨ SameTail R (omegaZ \ comparison X Y)

theorem finite_cut (m : ModelsZF M) (A : Z) (n : ℕ) : A ∩ natZ n ∈ M := by
  induction n with
  | zero =>
    have e : A ∩ natZ 0 = ∅ := by
      ext z
      exact iff_of_false (fun h => by
        obtain ⟨_,i,_⟩ := natZ_cases (mem_inter.mp h).2
        omega) (notMem_empty _)
    rw [e]; exact m.empty
  | succ n ih =>
    have u (x : Z) : x ∈ natZ (n+1) ↔ x ∈ natZ n ∨ x = natZ n := by
      constructor
      · intro h
        obtain ⟨i,l,rfl⟩ := natZ_cases h
        rw [natZ_lt,natZ_inj]; omega
      rintro (j|rfl)
      · obtain ⟨i,l,rfl⟩ := natZ_cases j
        exact natZ_lt.mpr (by omega)
      exact natZ_lt.mpr (by omega)
    by_cases t : natZ n ∈ A
    · have e : A ∩ natZ (n+1) = (A ∩ natZ n) ∪ ({natZ n} : Z) := by
        ext x; rw [mem_inter,u,mem_union,mem_inter,mem_singleton]
        constructor
        · rintro ⟨p,h|rfl⟩
          · exact .inl ⟨p,h⟩
          exact .inr rfl
        rintro (⟨p,h⟩|rfl)
        · exact ⟨p,.inl h⟩
        exact ⟨t,.inr rfl⟩
      rw [e]; exact m.un ih (m.sing (natZ_mem m n))
    have e : A ∩ natZ (n+1) = A ∩ natZ n := by
      ext x; rw [mem_inter,u,mem_inter]
      exact and_congr_right fun g => or_iff_left (fun a => t (a ▸ g))
    rwa [e]

theorem SameTail.inside (h : SameTail A B) (m : ModelsZF M) (a : A ⊆ omegaZ)
    (b : B ⊆ omegaZ) (v : B ∈ M) : A ∈ M := by
  obtain ⟨n,q⟩ := h
  have e : A = (A ∩ natZ (n+1)) ∪ (B \ natZ (n+1)) := by
    ext z
    rw [mem_union,mem_inter,mem_sdiff]
    by_cases t : z ∈ omegaZ
    · obtain ⟨i,rfl⟩ := omegaZ_cases t
      rw [natZ_lt]
      by_cases g : i < n+1
      · simp [g]
      simp [g,q _ (by omega : n < i)]
    simp [mt (fun h => a h) t,mt (fun h => b h) t]
  rw [e]
  exact m.un (finite_cut m _ _) (m.difference v (natZ_mem m _))

theorem Reads.inside (h : Reads R X Y) (m : ModelsZF M) (r : R ⊆ omegaZ)
    (i : X ∈ M) (j : Y ∈ M) : R ∈ M := by
  have c := comparison_in m i j
  exact h.elim (fun v => v.inside m r (fun _ p => (mem_sep.mp p).1) c)
    (fun v => v.inside m r (fun _ p => (mem_sdiff.mp p).1) (m.difference m.omega_mem c))

end
end CanonicalContinuum.Branches
