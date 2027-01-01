import Continuum.LowBounded
namespace CanonicalContinuum.Low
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
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open UniversalDet.Successor UniversalDet.Search.Code.Small
local notation "BoxP" => prod P Q
local notation "BoxR" => pairOrder P R Q (prod P Q)
open UniversalDet.Foundations
open CanonicalContinuum.Positions
variable {ρ : UniversalDet.Ord}
local notation "I₀" => ρ.toZFSet
local notation "Y₀" => η.toZFSet
theorem compose_lists (a : ListsFrom K M ρ) (b : ListsFrom M V ρ) :
    ListsFrom K V ρ := by
  refine ⟨a.ground,b.outer,fun _ h => b.sub (a.sub h),a.width,a.infinite,?_⟩
  intro F h g
  apply a.closed F _ g
  refine b.closed F h ⟨?_,g.2⟩
  intro t v
  obtain ⟨_,x,_,y,rfl⟩ := mem_prod.mp (g.1 v)
  exact pair_mem_prod.mpr ⟨x,a.sub y⟩

theorem compare_tests (h : Criterion V I Y) (a : ListsFrom K V ρ)
    (b : ListsFrom K M ρ) (i : I ∈ K) (l : I ⊆ I₀) (u : Y ∈ K) :
    Positions.Test V I Y X ↔ Positions.Test M I Y X :=
  h.shared a.outer.1 b.outer.1 (a.sub i) (a.sub u) (b.sub i) (b.sub u)
    ((Positions.Shared.trace_eq a i l).trans (Positions.Shared.trace_eq b i l).symm)
    ((Positions.Shared.functions a i l u).trans (Positions.Shared.functions b i l u).symm)

theorem from_stable (w : Reflection.World M α) (s : Seeds.Stable M α)
    (b : Base M P R) (a : IsTop P R t) (d : Directed.Bounded M P R α)
    (l : LiteralClosed M P R) (g : Forcing.Generic M P R G) (y : Y₀ ∈ M) :
    result V₁ A₀ Y₀ = Berkeley.sets M Y₀ := by
  have r : Reflection.Step M P R t α := ⟨w,b,a,l⟩
  have u := r.outer g
  have z := unbounded_supercompacts u.model.1 u.high
  have h := Seeds.reduce u.model u.count z u.first (s.2 _ _ _ _ b a d l g)
  have v := Seeds.criterion u.model u.count z u.first h (b.ground g y)
  exact (v.full u.model.1 u.first.mem (b.ground g y)).trans ((r.agree g).letters η y).symm

theorem stable_product (w : Reflection.World M α) (s : Seeds.Stable M α)
    (b : Base M P R) (a : IsTop P R t) (d : Directed.Bounded M P R α)
    (l : LiteralClosed M P R) (g : Forcing.Generic M P R G)
    (q : Base M Q (reverse Q)) (top : IsTop Q (reverse Q) u)
    (z : Directed.Bounded M Q (reverse Q) α) (v : LiteralClosed M Q (reverse Q))
    (h : Forcing.Generic V₁ Q (reverse Q) H) (y : Y₀ ∈ M) :
    result (extension V₁ H) A₀ Y₀ = Berkeley.sets M Y₀ := by
  have j := Reflection.product_step (show Reflection.Step M P R t α from ⟨w,b,a,l⟩)
    (show Reflection.Step M Q (reverse Q) u α from ⟨w,q,top,v⟩)
  have k := q.order.conditions
  rw [← extension_product b k g h]
  exact from_stable w s j.base j.top (bounded_product b k w.first.mem d z)
    j.closed (product_generic b k g h) y

end
end CanonicalContinuum.Low
