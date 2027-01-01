import Continuum.LowAccurate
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

def Built (ξ : Form (Fin 2)) (H C X x : Z) :=
  ∃ w ∈ H, Seed.Omega w ∧ ∃ I ∈ H, Listing.OrdinalTest I ∧
  ∃ L ∈ H, Levels ξ H w C X I L ∧ ∃ i ∈ I, ∃ Y ∈ H, pair i Y ∈ L ∧ x ∈ Y

theorem built_code (ξ : Form (Fin 2)) (c x z : ι) :
    Expressible (fun H v => Built ξ H (v c) (v x) (v z)) := by
  unfold Built
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bound
  apply Expressible.conj
  · unfold Listing.OrdinalTest
    firstOrder
  apply Expressible.bound
  apply Expressible.conj (levels_code _ _ _ _ _ _)
  firstOrder

def ShortOrd (H D : Z) := ∀ {α : UniversalDet.Ord}, α.toZFSet ∈ H → α.toZFSet ∈ D

theorem Window.ordinals (j : Window H M V α τ ε) : ShortOrd H (rankIn M ε) :=
  fun {_} i => j.ordinal ((j.ord _).mp i)

theorem built_iff {ξ : Form (Fin 2)} (r : Sound D H V) (o : ShortOrd H D)
    (a : Interprets D H C F ξ) (m : X ∈ D) (f : F ∈ D) :
    Built ξ H C X x ↔ RelL D X F x := by
  rw [rel_iff r.inner m f]
  constructor
  · rintro ⟨_,_,s,I,k,t,L,_,p,i,j,Y,y,h,l⟩
    obtain rfl := Seed.omega_iff.mp s
    rw [← (Listing.ordinal_iff.mp t).toZFSet_rank_eq] at k p j
    obtain ⟨β,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp j
    obtain rfl := (levels_iff r a m f (o k)).mp p β j Y y |>.mp h
    exact ⟨_,r.inner.trans _ (o k) j,l⟩
  rintro ⟨β,k,h⟩
  have d := Flat.Shift.succ_mem r.inner k
  obtain ⟨L,l,p⟩ := levels_exist r a m f d
  have y := r.up (stage_value r.inner m f k).1
  have j : β.toZFSet ∈ (β+1).toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ β)
  exact ⟨_,r.up r.inner.omega_mem,Seed.omega_iff.mpr rfl,_,r.up d,
    Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),_,l,p,_,j,_,y,
    ((levels_iff r a m f d).mp p _ j _ y).mpr rfl,h⟩

theorem in_rel (m : ModelsZF D) (u : X ∈ D) (f : F ∈ D) (t : RelL D X F x) : x ∈ D := by
  obtain ⟨α,k,h⟩ := (rel_iff m u f).mp t
  exact m.trans _ (stage_value m u f k).1 h

end
end CanonicalContinuum.Low
