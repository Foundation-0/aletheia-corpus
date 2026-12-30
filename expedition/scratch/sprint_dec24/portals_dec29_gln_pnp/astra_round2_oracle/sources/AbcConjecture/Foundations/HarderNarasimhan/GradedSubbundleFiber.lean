module

public import AbcConjecture.Foundations.HarderNarasimhan.Contact
import AbcConjecture.Foundations.HarderNarasimhan.SubbundleGradedFiber.Functoriality
import AbcConjecture.Foundations.HarderNarasimhan.SubbundleGradedFiber.RelativePosition
import AbcConjecture.Foundations.HarderNarasimhan.SubbundleGradedFiber.NearLattices

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

def Splits (A B S : M.Sub Unit) : Prop := S = (S ⊓ A) ⊔ (S ⊓ B)

namespace Subbundle₂
set_option linter.unusedSectionVars false
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : Subbundle₂ M) (c : Cells M)
include hg
theorem length_subbundleGradedFiber : FiniteLengthSystem.lg (𝔟.subbundleGradedFiber g c) = 𝔟.rk := GradedFiberBundle.length_gradedFiber hg 𝔟 c
omit hg in
theorem subbundleGradedFiber_mono {𝔟 𝔟' : Subbundle₂ M} (h : 𝔟 ≤ 𝔟') : 𝔟.subbundleGradedFiber g c ≤ 𝔟'.subbundleGradedFiber g c := GradedFiberBundle.gradedFiber_mono h g c
theorem subbundleGradedFiber_const (S : M.Sub Unit) : (const S).subbundleGradedFiber g c = c.grSub Unit S := GradedFiberBundle.gradedFiber_const₃ hg c S
theorem keeps_subbundleGradedFiber : Fil.KeepsSub c.z c.z' (𝔟.subbundleGradedFiber g c) := GradedFiberBundle.keeps_gradedFiber 𝔟 g c
theorem subbundleGradedFiber_inf_sup (j : ℕ) (hj : j ≤ 2 * c.R) :
    (𝔟.subbundleGradedFiber g c ⊓ c.z.step (c.R - j)) ⊔ c.z.step (c.R - j + 1) = 𝔟.cell g c.z c.R j := by
  rw [GradedFiberBundle.step_eq_st c.z (m := c.R - j) (by simp), GradedFiberBundle.step_eq_st c.z (m := c.R - j + 1) (by simp)]
  exact GradedFiberBundle.gradedFiber_inf_sup 𝔟 g c ⟨j, Nat.lt_succ_of_le hj⟩
theorem subbundleGradedFiber_congr {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (c' : Cells M)
    (m : ℤ) (hz : c'.z = c.z.addConst m) (hz' : c'.z' = c.z'.addConst (-m)) : 𝔟.subbundleGradedFiber g' c' = 𝔟.subbundleGradedFiber g c :=
  (GradedFiberBundle.gradedFiber_shift hz hz' hg' 𝔟).trans (GradedFiberBundle.gradedFiber_congr_row hg hg' h 𝔟 c)
theorem subbundleGradedFiber_zero (hz : c.z = 0) : 𝔟.subbundleGradedFiber g c = 𝔟.fib (zeroPt g) := GradedFiberBundle.gradedFiber_zero hg 𝔟 hz
theorem subbundleGradedFiber_mobius (γ : GL (Fin 2) K) : (𝔟.subbundleMobius γ).subbundleGradedFiber (g * γ) c = 𝔟.subbundleGradedFiber g c := by
  simp only [subbundleGradedFiber, cell, mobius_jet]
theorem subbundleGradedFiber_hom {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) (c' : Cells N)
    (hz : c'.z = FiniteLengthSystem.mapFiltration₂ φ hφ c.z) (hz' : c'.z' = FiniteLengthSystem.mapFiltration₂ φ hφ c.z') :
    (𝔟.hom φ).subbundleGradedFiber g c' = φ.app Unit (𝔟.subbundleGradedFiber g c) := GradedFiberBundle.gradedFiber_hom φ hg 𝔟 c hφ c' hz hz'
omit hg in
theorem subbundleGradedFiber_pull (Λ : Lev K) (s : OnePoint K) :
    (𝔟.pull Λ).subbundleGradedFiber (nodeMat s) (c.smul Λ.q) = 𝔟.subbundleGradedFiber (nodeMat (Λ.up 1 s)) c := GradedFiberBundle.gradedFiber_pull 𝔟 c Λ s
theorem contact_sub_le_inner_subbundleGradedFiber (y : M.F) :
    𝔟.con g y - 𝔟.con g c.z ≤ ip (Fil.ind (𝔟.subbundleGradedFiber g c)) (c.degen.fil y ⊞₂ c.z') := GradedFiberBundle.contact_sub_le_inner_gradedFiber hg 𝔟 c y
theorem dist_subbundleGradedFiber_le (c' : Cells M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, Splits A B (c.z.step a) ∧ Splits A B (c.z'.step a) ∧ Splits A B (c'.z.step a) ∧
      Splits A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    ValLat.d1 (𝔟.subbundleGradedFiber g c) (𝔟.subbundleGradedFiber g c') ≤ 4 * FiniteLengthSystem.lg B :=
  GradedFiberBundle.dist_gradedFiber_le₂ hg 𝔟 c c' hAB (fun a => by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Splits] using hs a) he
end Subbundle₂

theorem Curve.isFiltration_gradedFiber (b : Curve M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : Cells M) :
    IsFil fun a => (b.step a).subbundleGradedFiber g c :=
  b.isFil_map (·.subbundleGradedFiber g c) (fun _ _ h => Subbundle₂.subbundleGradedFiber_mono c h) ((Subbundle₂.subbundleGradedFiber_const hg c _).trans (c.grSub_top _))
    ((Subbundle₂.subbundleGradedFiber_const hg c _).trans (c.grSub_bot _))
def Curve.curveGradedFiber (b : Curve M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (c : Cells M) : M.F :=
  (b.isFiltration_gradedFiber hg c).fil
end HarderNarasimhan
end AbcFoundations
