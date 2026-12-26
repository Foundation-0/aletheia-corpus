/- Reading edition
Uses local realizability to show that derivatives of weighted functions belong to the
local ring and establishes compatibility of derivative matrices under germ extension.
-/

import P.Vojta.G.GermMatrixTransferInterfaces

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
open ArithmeticCore.V.AtlasAssembly

namespace DerivativeMatrixExtension

theorem deriv_mem_of_locally_realizable (hRLtL : GermBasicProperties) {F₀ : Type} [Field F₀] [CharZero F₀] (𝒢 : Germ F₀) {a X L : ℕ}
    (hR : 𝒢.Admissible4 a X L 2) {f : 𝒢.K} (hf : 𝒢.weightedSimplex X L f) (i : Fin 𝒢.s) : 𝒢.D i f ∈ 𝒢.z.A := by
  obtain ⟨-, hDerivSpec, -, -, -, hderiv, -⟩ := hRLtL F₀ 𝒢 a X L
  have hX : 2 ≤ X := hR.2.2.1
  exact (hderiv f (𝒢.D i) hR hf fun k => (hDerivSpec hX).1.2 i k).1

end DerivativeMatrixExtension

open DerivativeMatrixExtension in
theorem derivative_matrix_extension : DerivativeMatrixExtension := by
  intro hRLtL F₀ F _ _ _ _ 𝒢 𝒢' ε a X L ι g hR hg
  refine ⟨fun l => (ε.val (g l) (hg l).1).2, ?_⟩
  ext i l
  simp only [Germ.derivationEvalMatrix, Matrix.of_apply, Matrix.map_apply, Function.comp_apply]
  rw [(ε.deriv (g l)).1 i]
  exact (ε.val _ (deriv_mem_of_locally_realizable hRLtL 𝒢 hR (hg l) i)).2

end ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
