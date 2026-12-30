module
public import AbcConjecture.NumberFields.BinaryForm.Certificate.AuxiliaryPolynomialStatement

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.Cert
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace FramePointMap

theorem map_map_C {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S] [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end FramePointMap

theorem framePointMap : FramePointMap := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [framePoint, lineMatrix, WittJetsTheory.act, WittJetsTheory.cst, Matrix.mulVec, dotProduct, Pt.map, Fin.sum_univ_two]
  · simp [framePoint, lineMatrix, WittJetsTheory.act, WittJetsTheory.cst, Matrix.mulVec, dotProduct, Pt.map, Fin.sum_univ_two,
      FramePointMap.map_map_C]
    ring

end AbcNumberFields.BinaryForm.Cert
