module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiniteLengthLattices
public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGradings

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace FiniteLengthSystem
variable {R : Type} [CommRing R] {M N P : FiniteLengthSystem.{u} R}
open HCone
section MapF
variable (φ : M.toPP.Hom N.toPP) (h : ∀ A : M.Sub Unit, lg (M := N) (φ.app Unit A) = lg A)
@[simp] theorem mapFiltration_step (x : M.F) (a : ℝ) : (mapFiltration₂ φ h x).step a = φ.app Unit (x.step a) := rfl
theorem isometry_mapFiltration₂ : Isometry (mapFiltration₂ φ h) := .of_dist_eq (Fil.dist_mapVal _ _ _ φ.app_inf)
theorem mapFiltration_box (x y : M.F) : mapFiltration₂ φ h (x ⊞₂ y) = mapFiltration₂ φ h x ⊞₂ mapFiltration₂ φ h y :=
  Fil.mapVal_box_of_inf _ _ _ φ.app_inf x y
theorem mapFiltration_smul₂ (t : ℝ≥0) (x : M.F) : mapFiltration₂ φ h (t • x) = t • mapFiltration₂ φ h x := Fil.mapVal_smul _ _ _ t x
theorem mapFiltration_zero₂ : mapFiltration₂ φ h 0 = 0 := Fil.mapVal_zero _ _ _
theorem product_mapF (x y : M.F) : ip (mapFiltration₂ φ h x) (mapFiltration₂ φ h y) = ip x y := Fil.product_mapVal _ _ _ φ.app_inf x y
theorem law_mapFiltration (x : M.F) : (mapFiltration₂ φ h x).law = x.law := Fil.law_mapVal _ _ _ x
theorem mapFiltration_clip (A : ℝ≥0) (x : M.F) : mapFiltration₂ φ h (x.clip A) = (mapFiltration₂ φ h x).clip A := Fil.mapVal_clip_comm _ _ _ A x
theorem opp_mapFiltration {x x' : M.F} (e : Fil.Opp x x') : Fil.Opp (mapFiltration₂ φ h x) (mapFiltration₂ φ h x') :=
  e.mapVal _ _ _ ((isometry_mapFiltration₂ φ h).dist_eq x x')
end MapF

structure Act (G : Type) [Group G] (M : FiniteLengthSystem.{u} R) extends PP.Act G M.toPP where
  lg : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteLengthSystem.lg (M := M) ((hom g).app ι S) = FiniteLengthSystem.lg S
namespace Act
variable {G : Type} [Group G] (a : Act G M)
theorem keepsLg (g : G) : PreservesLength (a.hom g) := a.lg g
def fil (g : G) (x : M.F) : M.F := mapFiltration₂ (a.hom g) (a.lg g Unit) x
@[simp] theorem fil_step (g : G) (x : M.F) (c : ℝ) : (a.fil g x).step c = (a.hom g).app Unit (x.step c) := rfl
theorem fil_one (x : M.F) : a.fil 1 x = x := Fil.ext (funext fun _ => a.one Unit _)
theorem fil_mul (g h : G) (x : M.F) : a.fil (g * h) x = a.fil g (a.fil h x) :=
  Fil.ext (funext fun _ => a.mul g h Unit _)
@[reducible] def mulAction : MulAction G M.F where
  smul := a.fil
  one_smul := a.fil_one
  mul_smul := a.fil_mul
theorem fil_box (g : G) (x y : M.F) : a.fil g (x ⊞₂ y) = a.fil g x ⊞₂ a.fil g y := mapFiltration_box _ _ x y
theorem fil_zero (g : G) : a.fil g 0 = 0 := mapFiltration_zero₂ _ _
def comap {H : Type} [Group H] (f : H →* G) : Act H M := ⟨a.toAct.comap f, fun h => a.lg (f h)⟩
@[simp] theorem comap_fil {H : Type} [Group H] (f : H →* G) (h : H) (x : M.F) :
    (a.comap f).fil h x = a.fil (f h) x := rfl
end Act
end FiniteLengthSystem

end AbcFoundations
