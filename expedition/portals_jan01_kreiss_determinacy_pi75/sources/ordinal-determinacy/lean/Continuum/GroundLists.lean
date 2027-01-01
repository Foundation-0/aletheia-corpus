import Continuum.NewList
namespace CanonicalContinuum.Obstruction
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
open CanonicalContinuum.Width
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

local notation "M₀" => rankIn M θ
local notation "D₀" => rankIn M ζ
variable {μ ρ ν : UniversalDet.Ord}

open CanonicalContinuum.Stationary hiding turn
variable {ξ₁ σ τ : UniversalDet.Ord}
local notation "Σ₀" => σ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Ω₀" => ξ₁.toZFSet
open CanonicalContinuum.Definition
variable {Ξ : Z → Prop}
open CanonicalContinuum.Validation UniversalDet.Companion
open UniversalDet.Search.Code.Small
variable {σ₁ σ₂ : Strategy (Letter K)} {U₁ : Z}

open UniversalDet.ClubGame
variable {x₁ x₂ : Play (Letter K)}

local notation "Τ₀" => τ.toZFSet
variable {s₁ : Strategy (Letter κ.toZFSet)} {r₁ : Play (Letter η.toZFSet)}
local notation "S₀" => Ordinal.toZFSet (Order.succ σ)
variable {n₁ n₂ : ℕ} {a₁ a₂ b₁ b₂ : Z}

theorem reverse_map (m : ModelsZF M) (i : I ∈ M) (y : Y ∈ M) (f : F ∈ M)
    (u : Approx.Surjects I Y F) (j : Collapse.One I F) :
    ∃ H ∈ M, IsFunc Y I H ∧ ∀ x ∈ Y, ∀ a ∈ I, pair a x ∈ F → pair x a ∈ H := by
  let H := filterPairs (prod Y I) fun x a => pair a x ∈ F
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 1))) → Z) =>
      pair (v none) (v (some none)) ∈ v (some (some (some 0)))) := by firstOrder
  have t := m.product y i
  have q : InModel M (fun _ : Fin 1 => F) := fun _ => f
  have h : H ∈ M := by
    obtain ⟨φ,p⟩ := e
    apply m.filter t _ _ q φ
    exact fun _ a _ b _ w => p _ m.trans (fun _ => False) _ (((q.cons (m.trans _ t w)).cons a).cons b)
  have g : ∀ x ∈ Y, ∀ a ∈ I, pair a x ∈ F → pair x a ∈ H :=
    fun _ x _ y r => pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨x,y⟩,r⟩
  refine ⟨H,h,isFunc_iff.mpr ⟨sep_subset,?_,?_⟩,g⟩
  · intro x a b p r
    obtain ⟨v,v'⟩ := pair_filterPairs.mp p
    obtain ⟨w,w'⟩ := pair_filterPairs.mp r
    exact j _ (pair_mem_prod.mp v).2 _ (pair_mem_prod.mp w).2 _ v' w'
  intro x v
  obtain ⟨a,w,r⟩ := u.2 _ v
  exact ⟨a,w,g _ v _ w r⟩

theorem all_plays (g : Geology.Ground M V) (u : Often V) : OldPlays M V := by
  intro Y y x h
  have n : Y.Nonempty := ⟨_,(x 0).property⟩
  obtain ⟨η,d⟩ := Collapse.size_exists g.1 y n
  obtain ⟨F,f,q,t⟩ := d.bijection g.1 y n
  obtain ⟨H,a,r,w⟩ := reverse_map g.1.1 d.mem y f q t
  let L := compose omegaZ Y η.toZFSet (playZ x) H
  have i : L ∈ V := g.zfc.1.compose_mem g.zfc.1.omega_mem (g.sub y) (g.sub d.mem) h (g.sub a)
  have z : IsFunc omegaZ η.toZFSet L := compose_function (play_isFunc x) r
  have b : L ∈ M := by
    obtain ⟨s,e⟩ := isFunc_iff_play.mp z
    rw [← e] at i ⊢
    exact old_play g u (g.sub d.mem) i
  have c := compose_function z q.1
  suffices playZ x = compose omegaZ η.toZFSet Y L F by
    rw [this]; exact g.1.1.compose_mem g.1.1.omega_mem d.mem y b f
  refine Match.agree (play_isFunc x) c (isFunc_unique c) ?_ (fun _ i => i)
  intro z p
  obtain ⟨j,v,k,l,rfl⟩ := mem_prod.mp ((play_isFunc x).1 p)
  obtain ⟨s,e,t⟩ := q.2 k l
  exact pair_mem_compose.mpr ⟨v,l,s,e,
    pair_mem_compose.mpr ⟨v,e,k,l,p,w _ l _ e t⟩,t⟩

def mantle (V : Z) := V.sep fun x => ∀ M, Geology.Ground M V → x ∈ M

theorem ground_lists (g : Geology.Ground M V) (u : Often V)
    (x : ℕ → Z) (i : seqZ x ∈ V) (h : ∀ n, x n ∈ M) : seqZ x ∈ M :=
  old_lists g.1.1 g.zfc.1 (all_plays g u) (fun _ => g.ordinal) x i h

theorem mantle_lists (u : Often V) (x : ℕ → Z)
    (i : seqZ x ∈ V) (h : ∀ n, (x n).IsOrdinal) : seqZ x ∈ mantle V := by
  refine mem_sep.mpr ⟨i,fun _ g => ground_lists g u x i ?_⟩
  intro n
  have j := g.zfc.1.trans _ i ((seqZ_apply x n _).mpr rfl)
  have p := g.zfc.1.trans _ j (show ({natZ n,x n} : Z) ∈ pair (natZ n) (x n) by simp [pair])
  have t := g.zfc.1.trans _ p (show x n ∈ ({natZ n,x n} : Z) by simp)
  rw [← (h n).toZFSet_rank_eq] at t ⊢
  exact g.ordinal t

end
end CanonicalContinuum.Obstruction
