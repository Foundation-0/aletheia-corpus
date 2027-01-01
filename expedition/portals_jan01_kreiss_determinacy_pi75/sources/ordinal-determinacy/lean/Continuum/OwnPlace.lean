import Continuum.OwnIntervals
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
variable {f g : ℕ → ℕ} {c : Play (Letter K)} {c₁ : Play (Letter κ.toZFSet)}

theorem own_mem (m : ModelsZF M) (k : K ∈ M) (h : playZ x₁ ∈ M) : playZ (own x₁) ∈ M := by
  let A := filterPairs (prod omegaZ K) fun i x =>
    ∃ j ∈ omegaZ, Doubling M omegaZ (natZ 0) i j ∧ pair j x ∈ playZ x₁
  let f := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun M (v : Three (Fin 3) → Z) => ∃ j ∈ v (f 0),
      Doubling M (v (f 0)) (v (f 1)) (v (some none)) j ∧ pair j (v none) ∈ v (f 2)) := by
    unfold Doubling Succ
    firstOrder
  have a : A ∈ M := Long.filter_in m (m.product m.omega_mem k) e
    (i := ![omegaZ,natZ 0,playZ x₁]) (by
      intro i; fin_cases i; exact m.omega_mem; exact natZ_mem m 0; exact h) (fun _ _ _ => Iff.rfl)
  have l : A = playZ (own x₁) := by
    ext z
    constructor
    · intro t
      have s : A ⊆ prod omegaZ K := by unfold A filterPairs; exact sep_subset
      obtain ⟨i,b,x,_,rfl⟩ := mem_prod.mp (s t)
      obtain ⟨n,rfl⟩ := omegaZ_cases b
      obtain ⟨_,j,_,a,w⟩ := pair_filterPairs.mp t
      obtain rfl := (doubling_iff m _ _).mp a
      exact (at_nat (own x₁) _).mpr ((at_nat x₁ _).mp w)
    intro t
    obtain ⟨n,rfl⟩ := mem_range.mp t
    exact pair_filterPairs.mpr ⟨(play_isFunc _).1 t,_,natZ_in_omega _,
      (doubling_iff m n _).mpr rfl,(at_nat x₁ _).mpr rfl⟩
  rwa [← l]

theorem place (m : ModelsZF M) (k : K ∈ M) (w : WinsWith M K X .first σ₁)
    (p : Bounds M K Y .first c) (a : strategyZ σ₁ ∈ Y)
    (r : StrictMono f) (v : playZ (c ∘ f) ∈ M) :
    Placed M K X c f (own (followsInput σ₁ c f)) := by
  have h : playZ (followsInput σ₁ c f) ∈ M :=
    Match.internal m k w.1 (enum_mem m k _ v)
  have i : Follows .first σ₁ (followsInput σ₁ c f) := against_first _ _
  obtain ⟨l,b⟩ := first_wins m (w.2 _ h i) (fun _ => prescribed_good p a h r)
  refine ⟨own_mem m k h,b,fun x y e => l (2*x) (2*y) (by omega),?_,?_,response_bound p a h r⟩
  · exact p.reply (x₂ := followsInput σ₁ c f) (n := 0) a h i rfl le_rfl (fun _ j => (Nat.not_lt_zero _ j).elim)
  intro n
  rw [← supplied σ₁ c f n]
  exact l (2*n+1) (2*(n+1)) (by omega)

theorem Placed.less (a : Placed M K X c f x₁) (b : Placed M K X c g x₂)
    (o : K.IsOrdinal) (k : Increasing c) (l : f n < g h) :
    (x₁ (n+1)).val ∈ (x₂ (h+1)).val := by
  have e := o.mem (x₂ (h+1)).property
  have w : (c (f n+1)).val ∈ (x₂ (h+1)).val := by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt l) with r|r
    · exact e.mem_trans (k _ _ r) (b.above h)
    rw [show f n + 1 = g h from r]
    exact b.above h
  exact e.mem_trans (a.below n) w

end
end CanonicalContinuum.OwnMoves
