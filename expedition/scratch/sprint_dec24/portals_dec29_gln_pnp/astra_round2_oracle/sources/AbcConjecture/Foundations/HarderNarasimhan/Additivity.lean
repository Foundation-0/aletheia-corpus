module

public import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabelInvariance
public import AbcConjecture.Foundations.Models.FiltrationModel
import AbcConjecture.Foundations.HarderNarasimhan.SectionProducts.Sections

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ}

def Indep (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), PP.Word 𝒰 ι S → PP.Word 𝒰' κ T →
    FiniteLengthSystem.lg (M := M) (S.tens T) = FiniteLengthSystem.lg S * FiniteLengthSystem.lg T
theorem add [Infinite K] {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') (E E' E'' : Data M k)
    (hE : ∀ v a, PP.Word 𝒰 Unit ((E.z v).step a)) (hE' : ∀ v a, PP.Word 𝒰' Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : K × K) (hp : p ≠ 0) :
    E''.hn.fib p = E.hn.fib p ⊞₂ E'.hn.fib p := by
  let D : Data M k :=
    { E'' with R := fun v => E.R v + E'.R v, int := fun v => hz v ▸ (E.int v).box (E'.int v) }
  have ranges : E''.hn.fib p = D.hn.fib p := by
    simpa [Fil.addConst_zero] using hnCurve_fiber_congr D E'' (.refl _) 0 (fun v => ⟨1, (one_smul K _).symm⟩)
      (fun v => by simp [D, Fil.addConst_zero]) (by simp) p 1 one_ne_zero
  exact ranges.trans (SectionProducts.Setting.add (D := E) (D' := E') (D'' := D) ⟨@h, hE, hE', hg.1, hg.2, hz, fun _ => rfl⟩ hp)
end HarderNarasimhan
end AbcFoundations
