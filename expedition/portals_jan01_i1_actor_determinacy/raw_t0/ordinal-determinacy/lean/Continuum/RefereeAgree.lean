import Continuum.RefereePull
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

def InitialMaps (I K T : Z) :=
  ∀ y ∈ K, ∃ F ∈ I, IsFunc y T F ∧ Collapse.One y F

theorem bounded (_m : ModelsZF I) (v : ModelsZF J) (s : I ⊆ J) (k : Λ ∈ I)
    (l : Order.IsSuccLimit κ) (a : ¬ Omega.CofOmega J κ) (F : Z)
    (h : F ∈ J) (f : IsFunc omegaZ Λ F) :
    ∃ y ∈ Λ, IsFunc omegaZ y F := by
  obtain ⟨y,u,d⟩ := (uncountable_iff v (s k) l).mpr a F h (isFunc_iff.mp f).2.1
  refine ⟨_,u,?_,f.2⟩
  intro x i
  obtain ⟨_,j,_,r,rfl⟩ := mem_prod.mp (f.1 i)
  exact pair_mem_prod.mpr ⟨j,d _ j _ r i⟩

theorem agrees (m : ModelsZF I) (v : ModelsZF J) (s : I ⊆ J) (k : Λ ∈ I)
    (l : Order.IsSuccLimit κ) (t : T ∈ I) (u : InitialMaps I Λ T)
    (q : sequences J T ⊆ sequences I T) (a : ¬ Omega.CofOmega J κ) :
    sequences J Λ = sequences I Λ := by
  ext F
  constructor
  · intro i
    obtain ⟨x,h,rfl⟩ := as_play i
    obtain ⟨y,b,f⟩ := bounded m v s k l a _ h (play_isFunc x)
    obtain ⟨_,r,p,j⟩ := u _ b
    exact all_sequences x (pull_list m v s (m.trans _ k b) t r p j h f q)
  intro i
  obtain ⟨x,h,rfl⟩ := as_play i
  exact all_sequences _ (s h)

theorem equal_iff (m : ModelsZF I) (v : ModelsZF J) (s : I ⊆ J) (k : Λ ∈ I)
    (t : T ∈ I) (u : InitialMaps I Λ T) (q : sequences J T ⊆ sequences I T)
    (w : ModelsZF W) (p : I ⊆ W) (e : OldPlays I W) (b : Omega.Big W κ) :
    (sequences J Λ = sequences I Λ ∧ sequences I Λ = sequences W Λ) ↔
      ¬ Omega.CofOmega J κ := by
  constructor
  · rintro ⟨j,i⟩ ⟨l,F,h,f,a⟩
    apply uncountable b
    obtain ⟨x,rfl⟩ := isFunc_iff_play.mp f
    have c := all_sequences x h
    rw [j,i] at c
    obtain ⟨_,r,d⟩ := as_play c
    exact ⟨l,_,d ▸ r,f,a⟩
  exact fun a => ⟨agrees m v s k (b.limit w) t u q a,no_extra p e k⟩

end
end CanonicalContinuum.RefereePlay
