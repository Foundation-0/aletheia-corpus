import Continuum.NarrowContinuum

namespace CanonicalContinuum.Star.Iterate
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Matrix
local notation "Ord" => UniversalDet.Ord
variable {M N K V B W U T H X Y P Q R G F I J D A x y z p i j : Z}
variable {ρ α β γ δ κ : Ord} {ι : Type}
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => α.toZFSet
local notation "Κ" => ρ.toZFSet
open UniversalDet.Search.Code
open CanonicalContinuum.Star
variable {E A₀ Z₀ L O L₁ D₁ B₁ k e q f g a b c t u v w h r : Z}

/- The generic iteration test for the amenable-predicate convention.
   The ideal can be external to the model M it is on. -/
def Sub (x y : Z) := ∀ z ∈ x, z ∈ y

def Positive (M I L x : Z) := x ∈ M ∧ Sub x L ∧ x ∉ I

def Dense (M I L D : Z) :=
  (∀ x ∈ D, Positive M I L x) ∧
  ∀ x ∈ M, Positive M I L x → ∃ y ∈ D, Sub y x

def GenericOn (M I L g : Z) :=
  (∃ x ∈ g, x = x) ∧ (∀ x ∈ g, Positive M I L x) ∧
  (∀ x ∈ g, ∀ y ∈ M, Positive M I L y → Sub x y → y ∈ g) ∧
  (∀ x ∈ g, ∀ y ∈ g, ∃ z ∈ g, Sub z x ∧ Sub z y) ∧
  ∀ D ∈ M, Dense M I L D → ∃ x ∈ D, x ∈ g

theorem generic_code (m i l g : ι) : Expressible (fun _ v =>
    GenericOn (v m) (v i) (v l) (v g)) := by
  unfold GenericOn Dense Positive Sub
  firstOrder

def First (M w L : Z) :=
  Listing.OrdinalTest L ∧ w ∈ L ∧ (¬ ∃ F ∈ M, Approx.Surjects w L F) ∧
    ∀ b ∈ L, (∃ x ∈ b, x = x) → ∃ F ∈ M, Approx.Surjects w b F

theorem first_code (m w l : ι) :
    Expressible (fun _ v => First (v m) (v w) (v l)) := by
  unfold First Listing.OrdinalTest Approx.Surjects
  firstOrder

theorem first_iff (m : ModelsZF M) (k : Λ ∈ M) :
    First M omegaZ Λ ↔ Next M Ω₀ α := by
  constructor
  · rintro ⟨_,p,l,b⟩
    refine ⟨k,?_,?_⟩
    · rintro ⟨F,f,u,c⟩
      exact l (Columns.total m m.omega_mem k ⟨_,p⟩ f u c)
    intro β h
    by_cases y : β.toZFSet.Nonempty
    · obtain ⟨x,r⟩ := y
      obtain ⟨F,f,u,c⟩ := b _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr h) ⟨x,r,rfl⟩
      exact ⟨F,f,isFunc_unique u,c⟩
    exact (Lists.idle m m.omega_mem).adjust (fun _ j => j) (fun _ j => (y ⟨_,j⟩).elim)
  intro n
  refine ⟨Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (n.above m m.omega_mem),?_,?_⟩
  · rintro ⟨F,f,u,c⟩
    exact n.large ⟨F,f,isFunc_unique u,c⟩
  rintro y i ⟨x,h,_⟩
  obtain ⟨β,p,rfl⟩ := Ordinal.mem_toZFSet_iff.mp i
  obtain ⟨F,f,u,c⟩ := n.small _ p
  exact Columns.total m m.omega_mem (m.trans _ k i) ⟨x,h⟩ f u c

end
end CanonicalContinuum.Star.Iterate
