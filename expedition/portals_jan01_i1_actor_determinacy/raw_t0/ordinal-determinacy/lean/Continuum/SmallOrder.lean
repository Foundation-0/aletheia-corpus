import Continuum.RankPair
namespace CanonicalContinuum.Reflection
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G
open UniversalDet.Foundations.OrderTest
variable {φ : Form (Fin 4)} {σ : Z → Z}
local notation "Κ" => ρ.toZFSet
local notation "K₁" => extension K G
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Gap
namespace Bounds
variable (w : ListsFrom K V ρ)

def SmallSet (K : Z) (ρ : UniversalDet.Ord) (X : Z) := X ∈ K ∧ Lists K ρ.toZFSet X

include w

theorem below (h : α ≤ ρ) : SmallSet K ρ Λ := by
  have a : Λ ∈ K := by
    rcases h.eq_or_lt with rfl|t
    · exact w.width
    exact w.ground.trans _ w.width (Ordinal.toZFSet_mem_toZFSet_iff.mpr t)
  exact ⟨a,(Lists.idle w.ground w.width).adjust (fun _ i => i) (Limit.Packing.sub h)⟩

theorem product (a : SmallSet K ρ X) (b : SmallSet K ρ Y) :
    SmallSet K ρ (prod X Y) :=
  ⟨w.ground.product a.1 b.1,list_product w.ground w.width w.infinite a.1 b.1 a.2 b.2⟩

theorem take (a : SmallSet K ρ X) (b : Y ⊆ X) (v : Y ∈ V) : SmallSet K ρ Y := by
  have l := a.2.adjust (fun _ j => j) b
  exact ⟨w.sets v (fun _ j => w.ground.trans _ a.1 (b j)) (Gap.enlarge l w.sub),l⟩

theorem code (a : SmallSet K ρ X) (b : Y ⊆ X) : Y ∈ V ↔ Y ∈ K :=
  ⟨fun v => (take w a b v).1,fun v => w.sub v⟩

theorem orders (b : Base K P R) : Base V P R :=
  ⟨w.outer.1,(Validation.ordered_iff (w.sub b.order.conditions) (w.sub b.order.order)).mp
    ((Validation.ordered_iff b.order.conditions b.order.order).mpr b.order)⟩

theorem generics (a : SmallSet K ρ P) :
    Forcing.Generic V P R G ↔ Forcing.Generic K P R G := by
  constructor
  · intro g
    exact ⟨g.nonempty,g.cond,g.upward,g.directed,fun D d => g.meet D (w.sub d)⟩
  intro g
  exact ⟨g.nonempty,g.cond,g.upward,g.directed,fun D d e =>
    g.meet D ((code w a (fun _ j => e.1 _ j)).mp d) e⟩

theorem same_nice (a : SmallSet K ρ P) (b : Base K P R)
    (g : Forcing.Generic K P R G) (l : SmallSet K ρ X) (s : Y ⊆ X) :
    Y ∈ extension V G ↔ Y ∈ K₁ := by
  rw [nice_iff (orders w b) ((generics w a).mpr g) (w.sub l.1) s,nice_iff b g l.1 s]
  have eq : (prod X P).powerset ∩ V = (prod X P).powerset ∩ K := by
    ext t
    rw [mem_inter,mem_inter,mem_powerset]
    exact ⟨fun h => ⟨h.1,(code w (product w l a) h.1).mp h.2⟩,
      fun h => ⟨h.1,w.sub h.2⟩⟩
  rw [eq]

end Bounds
end
end CanonicalContinuum.Reflection
