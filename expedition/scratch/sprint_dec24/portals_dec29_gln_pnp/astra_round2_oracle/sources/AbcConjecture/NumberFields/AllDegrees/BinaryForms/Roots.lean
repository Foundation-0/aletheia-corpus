import AbcConjecture.NumberFields.AllDegrees.BinaryForms.Statement
import AbcConjecture.NumberFields.BinaryForm.RootsAtGoodPrime
import AbcConjecture.NumberFields.BinaryForm.NumberField.AffineCoefficients

noncomputable section
namespace AbcNumberFields.DegreeFree.Form
open MvPolynomial AbcNumberFields.BinaryForm

namespace RootsOne

theorem eval_map_zero_one {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

end RootsOne

open RootsOne in
theorem rootsOne : RootsOne := by
  intro F _ _ p _ σ q G Δ₀ u w hq hG hrel hg hΔ
  have hev : formEval (map σ G) 0 1 = σ (eval ![0, 1] G) := eval_map_zero_one σ G
  have hmap : u.map σ * affinePart (map σ G) + w.map σ * Polynomial.derivative (affinePart (map σ G)) =
      Polynomial.C (σ Δ₀) := by
    rw [AffineCoeff.affinePart_map, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := rootsAt p q (map σ G) hq (hG.map σ) (hev ▸ hg) (σ Δ₀) (u.map σ) (w.map σ) hΔ hmap
  exact ⟨θ, hinj, by rw [hfac, hev]; rfl⟩

end AbcNumberFields.DegreeFree.Form
