import Continuum.RefereeSplit
namespace CanonicalContinuum.RefereePlay
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule

theorem merge (m : ModelsZF M) (k : K ∈ M) (t : seqZ f ∈ M) (d : ℕ → ℕ)
    (v : ∀ n, n < d n) (a : ∀ n, IsFunc (natZ (d n)) K (f n))
    (b : ∀ n, f n ⊆ f (n+1)) :
    ∃ x : Play (Letter K), playZ x ∈ M ∧ ∀ n, f n = posZ (prefixAt x (d n)) := by
  have h (n) : f n ∈ H₀ := by
    obtain ⟨l,_,q⟩ := posZ_onto (a n)
    exact q ▸ position m k l
  let L := (prod omegaZ K).sep fun z => ∃ i ∈ omegaZ, ∃ p ∈ H₀, pair i p ∈ seqZ f ∧ z ∈ p
  have e : Expressible (fun _ (w : Option (Fin 3) → Z) =>
      ∃ i ∈ w (some 0), ∃ p ∈ w (some 1), pair i p ∈ w (some 2) ∧ w none ∈ p) := by firstOrder
  have l : L ∈ M := e.sep m (m.product m.omega_mem k) ![omegaZ,H₀,seqZ f]
    (by intro i; fin_cases i; exact m.omega_mem; exact positions_in m k; exact t)
  have p (n) : f n ⊆ L := fun _ j => mem_sep.mpr
    ⟨(by
      obtain ⟨_,i,_,q,rfl⟩ := mem_prod.mp ((a n).1 j)
      obtain ⟨_,_,rfl⟩ := natZ_cases i
      exact pair_mem_prod.mpr ⟨natZ_in_omega _,q⟩),_,natZ_in_omega n,_,h n,(seqZ_apply _ _ _).mpr rfl,j⟩
  have u {x} (i : x ∈ L) : ∃ n, x ∈ f n := by
    obtain ⟨_,_,v,_,_,c,r⟩ := mem_sep.mp i
    obtain ⟨n,rfl⟩ := omegaZ_cases v
    obtain rfl := (seqZ_apply f n _).mp c
    exact ⟨n,r⟩
  have s {i j} (w : i ≤ j) : f i ⊆ f j := by
    induction j,w using Nat.le_induction with
    | base => exact fun _ r => r
    | succ n _ ih => exact fun _ r => b n (ih r)
  have w : UniqueValues L := by
    intro x y z i j
    obtain ⟨r,h⟩ := u i
    obtain ⟨t,q⟩ := u j
    exact isFunc_unique (a (max r t)) (s (le_max_left _ _) h) (s (le_max_right _ _) q)
  have g : IsFunc omegaZ K L := by
    refine ⟨sep_subset,?_⟩
    intro i j
    obtain ⟨n,rfl⟩ := omegaZ_cases j
    obtain ⟨_,q,_⟩ := (a n).2 _ (natZ_lt.mpr (v n))
    exact ⟨_,p n q,fun _ e => w e (p n q)⟩
  obtain ⟨x,j⟩ := isFunc_iff_play.mp g
  refine ⟨x,j.symm ▸ l,?_⟩
  intro n
  ext z
  rw [Match.history_mem]
  constructor
  · intro i
    obtain ⟨_,b,_,_,rfl⟩ := mem_prod.mp ((a n).1 i)
    obtain ⟨k,h₁,rfl⟩ := natZ_cases b
    exact ⟨k,h₁,congrArg (pair (natZ k)) ((at_nat x k).mp (j.symm ▸ p n i)).symm⟩
  rintro ⟨u,i,rfl⟩
  obtain ⟨_,b,_⟩ := (a n).2 _ (natZ_lt.mpr i)
  have z := (at_nat x u).mp (j.symm ▸ p n b)
  rw [z]; exact b

end
end CanonicalContinuum.RefereePlay
