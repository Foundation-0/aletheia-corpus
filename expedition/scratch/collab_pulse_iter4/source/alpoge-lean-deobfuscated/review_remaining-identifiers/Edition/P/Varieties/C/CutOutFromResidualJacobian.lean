/- Reading edition
Expresses evaluation of a Jacobian minor as a matrix determinant of partial derivatives,
then derives the generator cut-out reduction from the residual Jacobian statement.
-/

import P.Varieties.I.IntegralOrbitIngredientList
import P.Varieties.R.ResidueSpecializationTools

set_option autoImplicit false
noncomputable section
open MvPolynomial IsLocalRing

namespace ProjectiveVarieties2.W

theorem ResidueSpecialization.eval_jacobian_minor3 {N c : ℕ} {A k J : Type} [CommRing A] [CommRing k] (φ : A →+* k) (x : Fin N → k) (G : J → Poly2 N A) (ι : Fin c → J) (κ : Fin c → Fin N) :
    eval₂ φ x (jacobianMinor G ι κ) = (Matrix.of fun i j => eval₂ φ x (pderiv (κ j) (G (ι i)))).det := (eval₂Hom φ x).map_det _

theorem cut_out_of_residual_jacobian : DirectionsIncluded → SmoothHypersurfaces2.Vojta.ArithmeticComputability2 → SmoothnessLaws → residualJacobianWitness → generatorsCutOutReduction := by
  rintro o - lw ⟨c, cc, h⟩
  refine ⟨c, cc, fun σ => ⟨(h σ).1, fun N n d a b K _ _ O I s m hMem q G _ hG => ?_⟩⟩
  have key : ∀ (k : Type) [Field k] (φ : O →+* k) x, On2 (gen G) φ x → On2 (I.comap (map O.subtype)) φ x ∧
      ∃ (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), eval₂ φ x (jacobianMinor G ι κ) ≠ 0 := by
    intro k _ φ x hx
    obtain ⟨L, _, hEmb, _, O', f, y, hf, hy⟩ := ResidueSpecialization.exists_algClosed_lift_of_residue O φ x
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    have hSat : hom_isSaturated I = I := by
      have e : I = hom_isSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
      exact ((congrArg hom_isSaturated e).trans (o.sat N K _).2.1).trans e.symm
    have m' : importedIsModel n d a b (I.map (map (algebraMap K L))) := by
      have := ((o.sat N K I).2.2.2.2.2.2 L (algebraMap K L)).2.2.2.2 n d a b m
      rwa [(o.field N K L I).2.1, hSat] at this
    have cl := (o.closure N K L O O' f I hf).2
    have r := (h σ).2 N n d a b L O' _ s m' (by rw [cl]; exact ((lw N n O _).2 hMem).2.1 O' f) hEmb y
    rw [cl] at r
    have ev : ∀ g, eval₂ (residue O') y (map f g) = 0 ↔ eval₂ φ x g = 0 := fun g => by rw [eval₂_map]; exact hy g
    have hSpanCover : ∀ g ∈ (I.comap (map O.subtype)).map (map f), g.IsHomogeneous (c σ) → ∃ u : Fin q → O', ∑ j, u j • map f (G j) = g := fun g hg d' =>
      ResidueSpecialization.forms2 f (fun p hp => (hG _).2 ⟨by
        rw [Ideal.mem_comap, ← ResidueSpecialization.homogeneousComponent_map]
        exact ((lw N n K I).1 d a b m).2.1 _ hp _, homogeneousComponent_isHomogeneous ..⟩) hg d'
    have hyNeZero : y ≠ 0 := fun e => hx.1 (funext fun i => by
      have := hy (X i)
      rw [eval₂_X, eval₂_X, e] at this
      exact this.1 rfl)
    obtain ⟨on, G', κ, hG', hSpan⟩ := r hyNeZero fun g hg d' => by
      obtain ⟨u, rfl⟩ := hSpanCover g hg d'
      rw [eval₂_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [smul_eq_C_mul, eval₂_mul, (ev _).2 (hx.2 _ (Ideal.subset_span ⟨j, rfl⟩)), mul_zero]
    refine ⟨⟨hx.1, fun g hg => (ev g).1 (on.2 _ (Ideal.mem_map_of_mem _ hg))⟩, ?_⟩
    choose u hu using fun j => hSpanCover _ (hG' j).1 (hG' j).2
    obtain ⟨ι, hι⟩ := ResidueSpecialization.exists_nonzero_minor_of_mul_det_ne_zero (fun i l => residue O' (u i l)) (fun l j => eval₂ ((residue O').comp f) y (pderiv (κ j) (G l))) fun e => hSpan (by
      refine (ResidueSpecialization.eval_jacobian_minor3 (residue O') y G' id κ).trans (Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_)) e)
      rw [Matrix.of_apply, Matrix.of_apply, id, ← hu i]
      exact ResidueSpecialization.eval_pderiv_sum_map f (residue O') y (u i) G (κ j))
    exact ⟨ι, κ, fun e => hι ((ResidueSpecialization.eval_jacobian_minor3 ((residue O').comp f) y G ι κ).symm.trans ((hy (jacobianMinor G ι κ)).2 e))⟩
  exact ⟨fun k _ φ x hx => (key k φ x hx).2, fun k _ φ x hx => (key k φ x hx).1⟩

end ProjectiveVarieties2.W
