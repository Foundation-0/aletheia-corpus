/- Reading edition
Shows that integral homogeneous generators of an ideal give a complete intersection whose
residue zero loci sit inside those of the ideal, using lifting of nonzero residue points.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.C.CutOutFromResidualJacobian

set_option autoImplicit false
open MvPolynomial IsLocalRing ProjectiveVarieties2.W
namespace ProjectiveVarieties2.D
theorem integral_generators_of_residue_lift : CoreHypotheses → SmoothOrbitRelationClosed → residueGeneratorsClosed := by
  rintro o -
  have lw := o.additionLawsExistIff
  obtain ⟨c, cc, h⟩ := o.baseData5
  refine ⟨c, cc, fun σ => ⟨(h σ).1, fun N n d a b K _ _ O I s m hMSpec q G hG => ?_⟩⟩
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
    have r := (h σ).2 N n d a b L O' _ s m' (by rw [cl]; exact ((lw N n O _).2 hMSpec).2.1 O' f) hEmb y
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
  exact ⟨fun k _ φ x hx => (key k φ x hx).2, fun k _ _ x hx => (key k _ x hx).1⟩

end ProjectiveVarieties2.D
