import Continuum.LowCuts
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

open CanonicalContinuum.Coding (Short PowerBound small_ordinal)
open UniversalDet.Search.Code.Small
local notation "HH" => Star.hereditary V₁ Γ
local notation "KD" => rankIn K ε
open UniversalDet.Foundations UniversalDet.Comparison.Hull
open CanonicalContinuum.Reuse
open UniversalDet.Limit
variable {ρ μ : UniversalDet.Ord} {high : Bool} {φ ψ : Form (Fin 1)} {χ : Form (Fin 2)}
local notation "WW" => Long.targetWidth high α β
local notation "RR" => Long.targetWidth high β δ
local notation "XX" => extension K H
theorem identical (d : ListsFrom K V ρ) (n : Next V ρ γ) (e : E₀ ∈ K) :
    conditions V Γ E₀ = conditions K Γ E₀ := by
  have k := (d.successor d.width le_rfl).mpr n
  have p := graph_mem d.ground k.mem e
  ext t
  rw [member,member]
  constructor
  · rintro ⟨a,b,u,i,h,f⟩
    have r := n.small i h
    have v := low d.ground k.mem h
    have x := d.sets a (fun _ l => d.ground.trans _ p (b l))
      (r.chain f d.outer.1 (d.sub d.width) (d.sub v) a)
    exact ⟨x,b,u,i,h,(d.listing_iff v x r).mpr f⟩
  rintro ⟨a,b,u,i,h,f⟩
  exact ⟨d.sub a,b,u,i,h,Gap.enlarge f d.sub⟩

include w

theorem directed (l : α < γ) : Directed.Closed M P₀ R₀ α := by
  intro F k f d
  have m := w.model
  have i := low m w.row l
  have a := (base w).order.conditions
  have z : Columns.joint P₀ A₀ F ∈ P₀ := by
    apply member.mpr
    refine ⟨joint_in m a i k,?_,?_,?_⟩
    · intro t e
      obtain ⟨_,b,_,_,_,r⟩ := joint_mem.mp e
      exact (member.mp b).2.1 r
    · intro t x y g h
      obtain ⟨_,p,j,r,q,u⟩ := joint_mem.mp g
      obtain ⟨_,b,n,v,s,o⟩ := joint_mem.mp h
      obtain ⟨_,_,_,e,_,g',h'⟩ := d j r n v _ p _ b q s
      exact (member.mp e).2.2.1 ((reverse_mem.mp g').2.2 u) ((reverse_mem.mp h').2.2 o)
    apply small_union m w.row (short_choice m w.row w.dc) w.regular
      w.rectangles l a k f
    · intro j q e
      exact (member.mp (pair_mem_prod.mp (f.1 e)).2).2.2.2
    intro t e
    obtain ⟨p,_,j,_,u,r⟩ := joint_mem.mp e
    exact ⟨j,p,u,r⟩
  exact ⟨_,z,fun j u p v e => reverse_mem.mpr ⟨z,v,fun _ r => joint_mem.mpr ⟨p,v,j,u,e,r⟩⟩⟩

theorem directed_bound (l : α < γ) : Directed.Bounded M P₀ R₀ α :=
  Directed.bounded w.model (low w.model w.row l) ⟨_,(top w).1⟩ (directed w l)

end
end CanonicalContinuum.Low
