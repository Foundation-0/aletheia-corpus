import Continuum.LowTruth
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

open UniversalDet.Foundations UniversalDet.Successor UniversalDet.Search.Code.Small
open UniversalDet.Comparison.Hull UniversalDet.Foundations.Construct
variable {n : ℕ} {w₀ Z₀ : Z}

structure Sound (D H V : Z) : Prop extends Bridge D H V where
  inside : ∀ {X}, X ∈ D → Assignments D H X

theorem Window.sound (j : Window H M V α τ ε) : Sound (rankIn M ε) H V := by
  have b := j.sides
  refine ⟨b,fun {X} x => ⟨b.inner.trans,b.up,?_⟩⟩
  intro f k i y h
  have n := b.inner.trans _ b.inner.omega_mem i
  have a := j.lists
  have s : k ⊆ τ.toZFSet := fun _ e => Limit.Packing.sub a.infinite
    ((isOrdinal_toZFSet Ω₀).isTransitive _ i e)
  exact j.old.graph n x (a.graphs (j.old.sub x) (j.old.sub n) (b.sub y) h
    ((Lists.idle a.outer.1 (a.sub a.width)).adjust (fun _ u => u) s)) h

namespace Sound
variable (r₀ : Sound D H V)
include r₀

theorem outside (x : X ∈ D) : Assignments H V X := by
  refine ⟨r₀.trans,r₀.sub,?_⟩
  intro f k i y h
  exact r₀.graph (r₀.inner.trans _ r₀.inner.omega_mem i) x y (fun _ j => j) (fun _ j => j) h

theorem test (x : X ∈ D) (f : F ∈ D) : FiniteTest H omegaZ X F B ↔ Definable X F B :=
  ⟨fun h => (finite_iff r₀.outer (r₀.lift x) (r₀.lift f)).mp ((r₀.outside x).eval h),
    fun h => (r₀.inside x).eval ((finite_iff r₀.inner x f).mpr h)⟩
end Sound

def Interprets (D H C F : Z) (ξ : Form (Fin 2)) :=
  ∀ x ∈ D, Holds H ξ ![C,x] ↔ x ∈ F

def Part (ξ : Form (Fin 2)) (H C X T : Z) :=
  ∀ x ∈ H, x ∈ T ↔ Holds H ξ ![C,x] ∧ x ∈ X

theorem part_code (ξ : Form (Fin 2)) (c x t : ι) :
    Expressible (fun H v => Part ξ H (v c) (v x) (v t)) := by
  unfold Part
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply Expressible.conj
  · obtain ⟨q,k⟩ := pure_expr ξ (β := Option ι) ![some c,none]
    refine ⟨q,?_⟩
    intro M m P v h
    exact (k M m P v h).trans
      (Iff.of_eq (congrArg (Holds M ξ) (funext fun i => by fin_cases i <;> rfl)))
  firstOrder

theorem part_iff {ξ : Form (Fin 2)} (r : Sound D H V) (a : Interprets D H C F ξ)
    (x : X ∈ D) (t : T ∈ H) : Part ξ H C X T ↔ T = F ∩ X := by
  constructor
  · intro p
    ext y
    rw [mem_inter]
    exact ⟨fun k => by
      obtain ⟨w,j⟩ := (p y (r.trans _ t k)).mp k
      exact ⟨(a y (r.inner.trans _ x j)).mp w,j⟩,
      fun ⟨w,j⟩ => (p y (r.trans _ (r.up x) j)).mpr ⟨(a y (r.inner.trans _ x j)).mpr w,j⟩⟩
  rintro rfl
  intro y _
  rw [mem_inter]
  exact and_congr_left (fun j => (a _ (r.inner.trans _ x j)).symm)

end
end CanonicalContinuum.Low
