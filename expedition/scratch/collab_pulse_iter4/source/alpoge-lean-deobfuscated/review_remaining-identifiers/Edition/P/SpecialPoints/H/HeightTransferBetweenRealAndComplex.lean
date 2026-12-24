/- Reading edition
Assembles the coordinate height transfer statement over ℂ and ℝ, showing heights pass to
algebraic dependents and that real parts of bounded-height complex numbers keep controlled
height.
-/

import P.SpecialPoints.A.AlgebraicHeightPropertiesAssembly
import P.SpecialPoints.I.ImaginaryUnitAndRealPartFormulas
import P.SpecialPoints.B.BoundedAlgebraicInterface

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.K.EqualityExpansion
open MvPolynomial PureShimuraBounds2.AlgebraicHeight

theorem mem_roots_map_of_eval_eq_zero (K : Type) [Field K] : On2 K fun α β _ _ R => ∀ (a : α) (b : β), hasBoundedCoords K R a → firstRadius K R a b → hasBoundedCoords K (A 1 R) b := by
  intro α β _ _ R g n _ a b h r j
  obtain ⟨P, s, e, t, e'⟩ := r j
  have l : R + 2 ≤ scale2 R := (Nat.le_mul_self _).trans (square_le_bound R)
  have q := boundedPoly_bind (σ := Unit) (τ := FiniteCoords.ι K α ⊕ Unit) (R := scale2 R) (f := Sum.elim (fun i => C (FiniteCoords.e (K := K) a i)) X) (T := P)
    (by simp; omega) (by unfold lexKey at n; simp; omega) (by omega)
    (Sum.forall.2 ⟨fun i => boundedPoly_C (alg_bound_mono (h i) (scale_le_level_bound R)), poly_bound_X (by omega)⟩) (permutation_expansion_mono s (scale_le_level_bound R))
  obtain ⟨p, p1, p2, hpProp⟩ := wittVariables (bind₁ (Sum.elim (fun i => C (FiniteCoords.e (K := K) a i)) X) (P : MvPolynomial (FiniteCoords.ι K α ⊕ Unit) K))
  have v : ∀ u : K, p.eval u = ev (a, u) P := fun u => (hpProp u).trans ((eval₂Hom_bind₁ _ _ _ _).trans
    (congrArg (eval₂Hom _ · P) (funext (Sum.forall.2 ⟨fun i => eval₂Hom_C _ _ _, fun i => eval₂Hom_X' _ _ _⟩))))
  have := bounded_of_root ((show 2 ≤ scale2 R by omega).trans (ground_le_iterated_scale 28 _)) (fun z => e' (by rw [← v, z, Polynomial.eval_zero])) (p1.trans q.1)
    (fun i => p2 i ▸ q.2 _) ((v _).trans e)
  rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply] at this
  exact alg_bound_mono this (iterate_le_A_one_of_large g)
theorem withTensor {R : ℕ} {z : ℂ} (l : 2 ≤ R) (h : flagWeightsSatisfy R z) : flagWeightsSatisfy (scale2^[4] (scale2^[4] R)) z.re :=
  bound_of_injective_map Complex.ofRealHom ((re_eq_add_conj_mul_inv z).symm.subst (motive := flagWeightsSatisfy _) (bounded_mul6 (bounded_add4 h (height_bound_map _ h) l)
    (alg_bound_mono (bounded_inv (of_int_cast_abs_le (by simpa using Int.ofNat_le.2 l) (by omega))) (ground_le_iterated_scale 4 R)) (l.trans (ground_le_iterated_scale 4 R))))
theorem coordinate_height_transfer : coordinateHeightTransfer := ⟨mem_roots_map_of_eval_eq_zero ℂ, mem_roots_map_of_eval_eq_zero ℝ, fun R z g => by
  have l : 2 ≤ R := by unfold ScaleAtLeast65536 at g; omega
  have i : flagWeightsSatisfy R Complex.I := exists_poly_root_I l
  refine ⟨fun h => Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun h => ?_⟩
  · have := withTensor l h
    rw [← Function.iterate_add_apply] at this
    exact alg_bound_mono this (iterate_le_A_one_of_large g)
  · have := withTensor (l.trans (ground_le_iterated_scale 4 R)) (bounded_mul6 h (height_bound_map (starRingEnd ℂ) i) l)
    rw [← projectiveImage_eq, ← Function.iterate_add_apply, ← Function.iterate_add_apply] at this
    exact alg_bound_mono this (iterate_le_A_one_of_large g)
  · have := bounded_add4 (alg_bound_mono (height_bound_map Complex.ofRealHom (h (0 : Fin 2))) (ground_le_iterated_scale 4 R))
      (bounded_mul6 (height_bound_map Complex.ofRealHom (h (1 : Fin 2))) i l) (l.trans (ground_le_iterated_scale 4 R))
    rw [← Function.iterate_add_apply] at this
    exact alg_bound_mono ((Complex.re_add_im z).subst (motive := flagWeightsSatisfy _) this) (iterate_le_A_one_of_large g)⟩

end PureShimuraBounds2.K.EqualityExpansion
