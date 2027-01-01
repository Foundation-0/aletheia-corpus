import Continuum.RefereeMissing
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
local notation "game" => OwnMoves.payoff
open UniversalDet.Search.Code.Collapse
local notation "Γ" => γ.toZFSet
local notation "𝟚" => natZ 2
local notation "St" => strings M K

theorem reals_from_plays (m : ModelsZF I) (v : ModelsZF J) (b : omegaZ ⊆ T)
    (q : sequences J T ⊆ sequences I T) (a : A ∈ J) (h : A ⊆ omegaZ) : A ∈ I := by
  by_cases n : A.Nonempty
  · obtain ⟨t,p⟩ := n
    obtain ⟨F,i,f,r⟩ := (mem_sep.mp (Fixed.count_sub v (omega_countable v) a h)).2.resolve_left
      (fun e => e ⟨t,p,rfl⟩)
    obtain ⟨x,rfl⟩ := isFunc_iff_play.mp (widen (fun _ j => b (h j)) f)
    obtain ⟨_,u,d⟩ := as_play (q (all_sequences x i))
    have z : playZ x ∈ I := d ▸ u
    have e : Expressible (fun _ (w : Option (Fin 2) → Z) =>
        ∃ i ∈ w (some 0), pair i (w none) ∈ w (some 1)) := by firstOrder
    have y : A = omegaZ.sep fun t => ∃ i ∈ omegaZ, pair i t ∈ playZ x := by
      ext t
      rw [mem_sep]
      exact ⟨fun p => ⟨h p,r _ p⟩,fun ⟨_,_,_,l⟩ => (pair_mem_prod.mp (f.1 l)).2⟩
    rw [y]
    exact e.sep m m.omega_mem ![omegaZ,playZ x] (by intro j; fin_cases j; exact m.omega_mem; exact z)
  have e : A = ∅ := ZFSet.ext fun _ =>
    ⟨fun i => (n ⟨_,i⟩).elim,fun i => (notMem_empty _ i).elim⟩
  exact e.symm ▸ m.empty

theorem not_countable_down (s : I ⊆ J) (a : ¬ Omega.CofOmega J γ) :
    ¬ Omega.CofOmega I γ := by
  rintro ⟨l,_,v,c⟩
  exact a ⟨l,_,s v,c⟩

structure Context (J D I V W : Z) (γ κ : UniversalDet.Ord) : Prop where
  full : ModelsZF J
  ambient : Forcing.DC J
  ad : Star.AD J
  ta : Weak.Universal J
  ground : ModelsZFC D
  localZF : ModelsZF I
  localDC : Forcing.DC I
  outer : ModelsZFC W
  left : D ⊆ I
  right : I ⊆ J
  theta : γ.toZFSet ∈ D
  infinite : Ordinal.omega0 ≤ γ
  limit : Order.IsSuccLimit γ
  cofinality : ¬ Omega.CofOmega J γ
  lists : sequences J γ.toZFSet ⊆ sequences I γ.toZFSet
  successor : Next D γ κ
  force : Step I V
  bits : BinaryStep V W γ.toZFSet
  covers : CoversMaps D W κ

end
end CanonicalContinuum.RefereePlay
