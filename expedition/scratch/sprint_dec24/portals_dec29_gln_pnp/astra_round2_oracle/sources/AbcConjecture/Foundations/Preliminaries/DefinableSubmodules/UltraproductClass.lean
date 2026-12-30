module

public import AbcConjecture.Foundations.HadamardValuedLattices.Ultraproduct
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace PP
variable {R : Type} [CommRing R] {I : Type} {M : I → PP.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def famSub (S : ∀ i, (M i).Sub ι) : Submodule R (ι → ∀ i, (M i).W) :=
  ⨅ i, (S i).1.comap (LinearMap.compLeft (LinearMap.proj i) ι)
omit [Fintype ι] in
theorem mem_famSub {S : ∀ i, (M i).Sub ι} {x} : x ∈ famSub S ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf _
def famPi (S : ∀ i, (M i).Sub ι) : (PP.pi M).Sub ι := ⟨famSub S, S, fun _ => mem_famSub⟩
omit [Fintype ι] in
theorem mem_famPi {S : ∀ i, (M i).Sub ι} {x} : x ∈ (famPi S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := mem_famSub
end PP

namespace FiniteLengthSystem.IsUltra
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteLengthSystem.{u} R} {N : FiniteLengthSystem.{u} R}
  (U : IsUltra 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

def clsHom (ι : Type) [Fintype ι] : BoundedLatticeHom (∀ i, (M i).Sub ι) (N.Sub ι) where
  toFun := U.cls
  map_sup' := U.cls_sup
  map_inf' := U.cls_inf
  map_top' := U.cls_top
  map_bot' := U.cls_bot
theorem cls_iInf {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.cls (fun i => ⨅ j, S j i) = ⨅ j, U.cls (S j) := by
  have e : (fun i => ⨅ j, S j i) = Finset.univ.inf S := by
    rw [Finset.inf_univ_eq_iInf]
    exact funext fun i => (iInf_apply).symm
  rw [e, ← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (U.clsHom ι) _ S
theorem cls_iSup {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.cls (fun i => ⨆ j, S j i) = ⨆ j, U.cls (S j) := by
  have e : (fun i => ⨆ j, S j i) = Finset.univ.sup S := by
    rw [Finset.sup_univ_eq_iSup]
    exact funext fun i => (iSup_apply).symm
  rw [e, ← Finset.sup_univ_eq_iSup]
  exact map_finset_sup (U.clsHom ι) _ S
def rkUltra {C : ℝ} (hC : ∀ i, (M i).mass ≤ C) : RkLat.IsUltra 𝒰 (fun i => (M i).Sub Unit) (N.Sub Unit) where
  cls := (U.clsHom Unit).toLatticeHom
  surj := U.cls_surjective
  val_cls := U.length_cls
  bdd := ⟨C, .of_forall hC⟩
end FiniteLengthSystem.IsUltra

end AbcFoundations
