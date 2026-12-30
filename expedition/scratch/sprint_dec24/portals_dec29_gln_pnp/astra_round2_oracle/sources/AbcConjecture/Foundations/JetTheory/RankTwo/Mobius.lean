module

public import AbcConjecture.Foundations.JetTheory.RankTwo.Defs
import AbcConjecture.Foundations.HarderNarasimhan.BinaryForms.MobiusSubstitution
import AbcConjecture.Foundations.HarderNarasimhan.BinaryForms.FieldExtension

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory

variable {k : Type} [Field k] [DecidableEq k] {ι : Type}
def mobiusSubst (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (D + 1), C (q.coeff i) * (C (γ 0 0) * X + C (γ 0 1)) ^ i * (C (γ 1 0) * X + C (γ 1 1)) ^ (D - i)
omit [DecidableEq k] in
private theorem mobiusSubst_eq (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : mobiusSubst γ D q = BinaryForms.sub γ D q :=
  (BinaryForms.form_eq_sum D q _ _).symm
theorem gapAt_lineVal_mobius_base (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) {f g : k[X]}
    (h : IsCoprime f g) : IsCoprime (mobiusSubst γ (lineDegree₂ f g) f) (mobiusSubst γ (lineDegree₂ f g) g) ∧
      gapAt a N b l (mobiusSubst γ (lineDegree₂ f g) f) (mobiusSubst γ (lineDegree₂ f g) g) = gapAt a N (fun v => γ • b v) l f g ∧
      ∀ s, lineVal (mobiusSubst γ (lineDegree₂ f g) f) (mobiusSubst γ (lineDegree₂ f g) g) s = lineVal f g (γ • s) := by
  simp only [mobiusSubst_eq]
  refine ⟨BinaryForms.isCoprime_sub γ h, ?_, BinaryForms.lineVal_sub γ h⟩
  simp only [gapAt, BinaryForms.contact_sub γ _ _ _ h, BinaryForms.lineDegree_mobius_subst γ h]
theorem gapAt_lineVal_mobius_fiber (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) {f g : k[X]}
    (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) ∧
      gapAt a N b (fun v => γ • l v) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) =
        gapAt a N b l f g ∧
      ∀ s, lineVal (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • lineVal f g s := by
  refine ⟨BinaryForms.isCoprime_fibre γ h, ?_, BinaryForms.lineVal_fibre γ h⟩
  simp only [gapAt, BinaryForms.contact_fibre γ _ _ _ h, BinaryForms.lineDegree_linear_combination γ h]
omit [DecidableEq k] in
theorem gapAt_map {k' : Type} [Field k'] (φ : k →+* k') (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    (f g : k[X]) : gapAt a N (fun v => (b v).map φ) (fun v => (l v).map φ) (f.map φ) (g.map φ) = gapAt a N b l f g ∧
      ∀ s, lineVal (f.map φ) (g.map φ) (s.map φ) = (lineVal f g s).map φ := by
  refine ⟨?_, BinaryForms.lineVal_map φ f g⟩
  simp only [gapAt, BinaryForms.contact_map, BinaryForms.lineDegree_map]
end AbcFoundations.JetTheory
