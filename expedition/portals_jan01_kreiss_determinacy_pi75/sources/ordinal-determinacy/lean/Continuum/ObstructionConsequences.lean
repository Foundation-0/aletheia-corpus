import Continuum.GroundLists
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

open CanonicalContinuum.Collapse

theorem first_preserved (g : Geology.Ground M V) (u : Often V)
    (n : Next M Ordinal.omega0 κ) : Next V Ordinal.omega0 κ := by
  have h := g.sub n.mem
  refine ⟨h,?_,?_⟩
  · rintro ⟨F,k,v,r⟩
    have ne : (Λ).Nonempty :=
      ⟨_,sub (n.above g.1.1 g.1.1.omega_mem).le (natZ_in_omega 0)⟩
    obtain ⟨f,b,a⟩ := Columns.total g.zfc.1 g.zfc.1.omega_mem h ne k v r
    obtain ⟨x,rfl⟩ := isFunc_iff_play.mp a.1
    exact n.large ⟨_,old_play g u h b,isFunc_unique a.1,a.2⟩
  intro β t
  obtain ⟨_,h,v,r⟩ := n.small _ t
  exact ⟨_,g.sub h,v,r⟩

theorem same_first (g : Geology.Ground M V) (u : Often V) :
    Next M Ordinal.omega0 κ ↔ Next V Ordinal.omega0 κ := by
  refine ⟨first_preserved g u,fun h => ?_⟩
  obtain ⟨δ,v⟩ := next_exists g.1.1 g.1.1.omega_mem
  have j := first_preserved g u v
  rcases lt_trichotomy δ κ with l|l|l
  · exact (j.large (h.small _ l)).elim
  · exact l ▸ v
  exact (h.large (j.small _ l)).elim

theorem same_reals (g : Geology.Ground M V) (u : Often V) : reals V = reals M :=
  reals_eq g.1.1 g.zfc.1 g.sub (all_plays g u)

theorem mantle_reals (u : Often V) : reals V = reals (mantle V) := by
  ext x
  constructor
  · intro t
    refine mem_inter.mpr ⟨(mem_inter.mp t).1,mem_sep.mpr ⟨(mem_inter.mp t).2,fun _ g => ?_⟩⟩
    rw [same_reals g u] at t
    exact (mem_inter.mp t).2
  intro t
  exact mem_inter.mpr ⟨(mem_inter.mp t).1,(mem_sep.mp (mem_inter.mp t).2).1⟩

theorem same_cofinality (g : Geology.Ground M V) (u : Often V) (h : a ∈ V)
    (o : a.IsOrdinal) : Omega.Count V omegaZ a ↔ Omega.Count M omegaZ a :=
  ⟨keeps_of_plays (fun _ => g.ordinal) (all_plays g u) _ h o,count_up g.sub⟩

theorem ch_kept (g : Geology.Ground M V) (u : Often V) (h : CH M) : CH V := by
  obtain ⟨κ,n,F,f,w⟩ := h
  refine ⟨_,first_preserved g u n,F,g.sub f,?_⟩
  rw [same_reals g u]
  exact w

theorem fails_of_new_real (g : Geology.Ground M V) (h : x ∈ V)
    (t : x ⊆ omegaZ) (n : x ∉ M) : ¬ Often V := by
  intro u
  have w : x ∈ reals V := mem_inter.mpr ⟨mem_powerset.mpr t,h⟩
  rw [same_reals g u] at w
  exact n (mem_inter.mp w).2

theorem fails_of_two (g : Geology.Ground M V) (h : CH M) (t : Canonical.ContinuumTwo V) :
    ¬ UniversalOD V :=
  fun u => Canonical.two_not_ch g.zfc.1 t (ch_kept g (often g.zfc u) h)

theorem joint_ground {Ω : Cardinal.{0}} (w : Integration.Joint Ω D K W) (g : Geology.Ground M W) :
    OldPlays M W ∧ reals W = reals M ∧ reals W = reals (mantle W) ∧
      Stationary.Keeps M W ∧ ∀ κ, Next M Ordinal.omega0 κ ↔ Next W Ordinal.omega0 κ := by
  have u := often w.zfc w.determinate
  exact ⟨all_plays g u,same_reals g u,mantle_reals u,
    keeps_of_plays (fun _ => g.ordinal) (all_plays g u),fun _ => same_first g u⟩

end
end CanonicalContinuum.Obstruction
