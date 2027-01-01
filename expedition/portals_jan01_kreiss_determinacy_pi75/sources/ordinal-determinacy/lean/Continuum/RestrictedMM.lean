import Continuum.SameSSP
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

def Restricted (M : Z) (α ρ : UniversalDet.Ord) :=
  Next M Ω₀ α ∧ ∀ P R, P ⊆ ρ.toZFSet → Base M P R → P.Nonempty → OnOrder M P R α

def BoundedFormula (M I J : Z) :=
  Rows.NextTest M omegaZ I ∧ ∀ P ∈ M, (∀ p ∈ P, p ∈ J) → ∀ R ∈ M, Instance M omegaZ I P R

theorem bounded_iff (m : ModelsZF M) (cnt : (M : Set Z).Countable) (i : Λ ∈ M) :
    BoundedFormula M Λ Κ ↔ Restricted M α ρ := by
  constructor
  · rintro ⟨n,u⟩
    exact ⟨(Rows.next_iff i).mp n,fun P R d b =>
      (instance_iff m cnt i b.order.conditions b.order.order).mp
        (u P b.order.conditions (fun _ a => d a) R b.order.order) b⟩
  rintro ⟨n,u⟩
  exact ⟨(Rows.next_iff i).mpr n,fun P p s R r =>
    (instance_iff m cnt i p r).mpr (u P R (fun _ a => s _ a))⟩

include w
theorem order_iff (a : SmallSet K ρ P) (b : Base K P R) (o : α ≤ ρ) :
    OnOrder V P R α ↔ OnOrder K P R α := by
  have l := below w o
  have d := product w l a
  have y := product w l d
  have h (S) : Stationary V α S ↔ Stationary K α S :=
    station (fun _ t => code w l t)
  constructor
  · intro e k D u s j F f t g
    obtain ⟨H,i,v,r,z⟩ := e ((ssp_iff w a b o).mpr k) D (w.sub u) s j F (w.sub f) t
      (fun G p q x => (positive_iff w a b ((generics w a).mp p) o).mpr
        (g G ((generics w a).mp p) q x))
    exact ⟨H,(code w a v.2.1).mp i,v,r,fun q x => (h _).mp (z q x)⟩
  intro e k D u s j F f t g
  obtain ⟨H,i,v,r,z⟩ := e ((ssp_iff w a b o).mp k) D ((code w d s).mp u) s j
    F ((code w y t).mp f) t
    (fun G p q x => (positive_iff w a b p o).mp (g G ((generics w a).mpr p) q x))
  exact ⟨H,w.sub i,v,r,fun q x => (h _).mpr (z q x)⟩

theorem restricted_iff (o : α ≤ ρ) : Restricted V α ρ ↔ Restricted K α ρ := by
  have e := w.successor w.ground.omega_mem w.infinite (β := α)
  have c : SmallSet K ρ Κ := below w le_rfl
  constructor
  · rintro ⟨n,h⟩
    refine ⟨e.mpr n,fun P R s b u => ?_⟩
    have a := take w c s (w.sub b.order.conditions)
    exact (order_iff w a b o).mp (h P R s (orders w b) u)
  rintro ⟨n,h⟩
  refine ⟨e.mp n,fun P R s b u => ?_⟩
  have a := take w c s b.order.conditions
  have r := (code w (product w a a) b.order.domain).mp b.order.order
  have z : Base K P R :=
    ⟨w.ground,a.1,r,b.order.domain,b.order.refl,b.order.trans⟩
  exact (order_iff w a z o).mpr (h P R s z u)

theorem transfer (y : ListsFrom K B ρ) (o : α ≤ ρ) (mm : MMPlusPlus V α) :
    Restricted B α ρ :=
  (restricted_iff y o).mpr ((restricted_iff w o).mp
    ⟨mm.1,fun P R _ => mm.2 P R⟩)

end Bounds
end
end CanonicalContinuum.Reflection
