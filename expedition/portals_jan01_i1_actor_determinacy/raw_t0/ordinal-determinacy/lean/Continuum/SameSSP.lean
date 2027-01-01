import Continuum.SmallOrder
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

theorem countable_to (u : ModelsZF U) (v : ModelsZF V) (x : X ∈ U)
    (same : ∀ t, t ⊆ prod omegaZ X → t ∈ U → t ∈ V) (l : Lists U omegaZ X) :
    Lists V omegaZ X := by
  by_cases n : X.Nonempty
  · obtain ⟨F,h,k,e⟩ := l
    obtain ⟨T,p,q,r⟩ := Columns.total u u.omega_mem x n h k e
    exact ⟨T,same _ q.1 p,isFunc_unique q,r⟩
  exact (Lists.idle v v.omega_mem).adjust (fun _ i => i) (fun _ i => (n ⟨_,i⟩).elim)

theorem club_to (same : ∀ t, t ⊆ Λ → t ∈ U → t ∈ V)
    (c : Omega.Club U α C) : Omega.Club V α C :=
  ⟨same _ c.sub c.mem,c.sub,c.unbounded,c.closed⟩

theorem station (same : ∀ t, t ⊆ Λ → (t ∈ U ↔ t ∈ V)) :
    Stationary U α S ↔ Stationary V α S :=
  ⟨fun a _ c => a _ (club_to (fun t l => (same t l).mpr) c),
   fun a _ c => a _ (club_to (fun t l => (same t l).mp) c)⟩

include w
variable (a₀ : SmallSet K ρ P) (b₀ : Base K P R) (g₀ : Forcing.Generic K P R G)
include a₀ b₀ g₀

theorem countable_iff (o : α ≤ ρ) :
    Lists (extension V G) omegaZ Λ ↔ Lists K₁ omegaZ Λ := by
  have m := orders w b₀
  have h := (generics w a₀).mpr g₀
  have l := below w o
  have z := product w (below w w.infinite) l
  exact ⟨countable_to (m.zf h) (b₀.zf g₀) (m.ground h (w.sub l.1))
      (fun _ t => (same_nice w a₀ b₀ g₀ z t).mp),
    countable_to (b₀.zf g₀) (m.zf h) (b₀.ground g₀ l.1)
      (fun _ t => (same_nice w a₀ b₀ g₀ z t).mpr)⟩

theorem first_iff (o : α ≤ ρ) :
    Next (extension V G) Ω₀ α ↔ Next K₁ Ω₀ α := by
  have l := (below w o).1
  have h := (generics w a₀).mpr g₀
  exact ⟨fun n => ⟨b₀.ground g₀ l,fun t => n.large ((countable_iff w a₀ b₀ g₀ o).mpr t),
      fun β k => (countable_iff w a₀ b₀ g₀ (k.le.trans o)).mp (n.small β k)⟩,
    fun n => ⟨(orders w b₀).ground h (w.sub l),
      fun t => n.large ((countable_iff w a₀ b₀ g₀ o).mp t),
      fun β k => (countable_iff w a₀ b₀ g₀ (k.le.trans o)).mpr (n.small β k)⟩⟩

theorem positive_iff (o : α ≤ ρ) :
    Stationary (extension V G) α S ↔ Stationary K₁ α S :=
  station (fun _ t => same_nice w a₀ b₀ g₀ (below w o) t)

omit g₀ in
theorem ssp_iff (o : α ≤ ρ) :
    SSP V P R α ↔ SSP K P R α := by
  have l := below w o
  have h (S) : Stationary V α S ↔ Stationary K α S :=
    station (fun _ t => code w l t)
  constructor
  · intro r G g
    obtain ⟨j,u⟩ := r _ ((generics w a₀).mpr g)
    exact ⟨(first_iff w a₀ b₀ g o).mp j,fun S s t z =>
      (positive_iff w a₀ b₀ g o).mp (u S (w.sub s) t ((h S).mpr z))⟩
  intro r G g
  have k := (generics w a₀).mp g
  obtain ⟨j,u⟩ := r _ k
  exact ⟨(first_iff w a₀ b₀ k o).mpr j,fun S s t z =>
    (positive_iff w a₀ b₀ k o).mpr (u S ((code w l t).mp s) t ((h S).mp z))⟩

end Bounds
end
end CanonicalContinuum.Reflection
