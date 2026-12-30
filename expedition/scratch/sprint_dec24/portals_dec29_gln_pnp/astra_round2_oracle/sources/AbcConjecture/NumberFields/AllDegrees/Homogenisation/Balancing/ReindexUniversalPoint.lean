import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.NullSpaceStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace RelPoint

theorem map_uni (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι') (l : ι) :
    WittVector.map (renameLetters K n f).toRingHom (uni p (fun _ : ι => n) K l) = uni p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, uni, WittVector.coeff_mk]
  split_ifs with h
  · simp only [renameLetters, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp

theorem map_const (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (renameLetters K n f).toRingHom (WittVector.map (C : K →+* O K fun _ : ι => n) a) =
      WittVector.map (C : K →+* O K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, renameLetters]

end RelPoint

theorem relPointRename : RelPointRename := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, RelPoint.map_const]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, RelPoint.map_uni]

end AbcNumberFields.DegreeFree.Homog.Balance
