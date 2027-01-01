import Continuum.IntervalRow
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

def Later (T C F G : Z) := ∀ i ∈ T, ∀ y ∈ C, pair i y ∈ G → Exceeds T C F y

def later (D T C : Z) := filterPairs (prod D D) (Later T C)

theorem later_mem (m : ModelsZF M) (d : D ∈ M) (t : T ∈ M) (c : C ∈ M) :
    later D T C ∈ M := by
  let w := fun i : Fin 2 => some (some (some i))
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 2))) → Z) =>
    Later (v (w 0)) (v (w 1)) (v (some none)) (v none)) := by
    unfold Later Exceeds; firstOrder
  have u : InModel M ![T,C] := by intro i; fin_cases i; exact t; exact c
  have z := m.product d d
  obtain ⟨φ,g⟩ := e
  apply m.filter z _ _ u φ
  exact fun _ x _ y _ i => g _ m.trans (fun _ => False) _ (((u.cons (m.trans _ z i)).cons x).cons y)

structure Stack (M K T C D F : Z) : Prop where
  inside : D ∈ M
  graph : F ∈ M
  sub : C ⊆ K
  rows : ∀ R ∈ D, Row T C R
  fn : IsFunc omegaZ D F
  lt : ∀ n m : ℕ, n < m → ∀ R ∈ D, ∀ S ∈ D,
    pair (natZ n) R ∈ F → pair (natZ m) S ∈ F → Later T C R S

theorem stack (m : ModelsZFC M) (b : Omega.Big M κ) (c : Omega.Club M κ C)
    (l : τ < κ) (n : (Τ₀).Nonempty) : ∃ D F, Stack M Λ Τ₀ C D F := by
  have t := m.1.trans _ b.card.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  let D := rows M Τ₀ C
  have d := rows_mem m.1 t c.mem
  have o := isOrdinal_toZFSet κ
  have step : ∀ x ∈ D, ∃ y ∈ D, pair x y ∈ later D Τ₀ C := by
    intro x v
    obtain ⟨z,q⟩ := mem_sep.mp v
    obtain ⟨a,j,u⟩ := row_bound m b c l (mem_inter.mp z).2 (isFunc_unique q.1)
    obtain ⟨y,w,p⟩ := make_row m b c l j
    exact ⟨y,w,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨v,w⟩,
      fun _ i _ s r _ h _ k t => (o.mem (c.sub s)).mem_trans (u _ h _ k t) (p _ i _ s r)⟩⟩
  obtain ⟨a,j,_⟩ := make_row m b c l (sub b.uncountable.le (natZ_in_omega 0))
  obtain ⟨f,u,_,v⟩ := dc_zfc m _ d _ (later_mem m.1 d t c.mem) step ⟨a,j⟩
  have next (k : ℕ) := (pair_filterPairs.mp (v k)).2
  have both (i k : ℕ) (h : i < k) : Later Τ₀ C (f i).val (f k).val := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases e : i = k
      · subst i; exact next k
      intro j j' y y' p l l' x x' r
      obtain ⟨s,s'⟩ := n
      obtain ⟨z,z',g⟩ := (isFunc_iff.mp (mem_sep.mp (f k).property).2.1).2.2 _ s'
      exact (o.mem (c.sub y')).mem_trans (ih (by omega) _ s' _ z' g _ l' _ x' r)
        (next k _ j' _ y' p _ s' _ z' g)
  refine ⟨D,_,d,u,c.sub,fun _ y => (mem_sep.mp y).2,play_isFunc f,?_⟩
  intro i k h R _ S _ a b
  obtain rfl := (seqZ_apply _ _ _).mp a
  obtain rfl := (seqZ_apply _ _ _).mp b
  exact both _ _ h

end
end CanonicalContinuum.Obstruction
