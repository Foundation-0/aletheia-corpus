import Mathlib

namespace AbcNumberFields.D
open Polynomial

theorem leftMulMatrix_powerBasis'_apply {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) (H : R[X])
    (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G H) i j =
      ((H * X ^ (j : ℕ)) %ₘ G).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
    ← AdjoinRoot.mk_X]
  simp only [← map_pow, ← map_mul]
  show (AdjoinRoot.powerBasisAux' hG).repr _ i = _
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans
    (congrArg (fun q => q.coeff i) (AdjoinRoot.modByMonicHom_mk hG _))

theorem norm_mk_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {G : R[X]} (hG : G.Monic)
    (H : R[X]) :
    f (Algebra.norm R (AdjoinRoot.mk G H)) = Algebra.norm S (AdjoinRoot.mk (G.map f) (H.map f)) := by
  nontriviality S
  have hG' : (G.map f).Monic := hG.map f
  have hdeg : (G.map f).natDegree = G.natDegree := hG.natDegree_map f
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG).basis,
    Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG').basis, RingHom.map_det]
  let e : Fin (AdjoinRoot.powerBasis' hG).dim ≃ Fin (AdjoinRoot.powerBasis' hG').dim := finCongr hdeg.symm
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    leftMulMatrix_powerBasis'_apply, leftMulMatrix_powerBasis'_apply, ← Polynomial.coeff_map,
    Polynomial.map_modByMonic f hG, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  rfl

end AbcNumberFields.D
