/- Reading edition
Shows that the elliptic parametrization commutes with field embeddings. Descending from the algebraic
closure leaves only finitely many octic points with last coordinate −32 outside the parametrized image.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace algebraic_closure_transfer

theorem plane_octic_form_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    planeOcticForm (fun i => f (u i)) = f (planeOcticForm u) := by
  simp only [planeOcticForm, octicAuxiliaryPolynomial, map_sub, map_mul, map_add, map_pow, map_ofNat]

theorem curvePointMap_map_eq {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (P : R × R) :
    ellipticToOctic (f P.1, f P.2) = fun i => f (ellipticToOctic P i) := by
  funext i
  fin_cases i <;> simp [ellipticToOctic, map_ofNat]

end algebraic_closure_transfer

theorem algebraic_closure_transfer : FiniteExceptionsOfRightInverseBirational := by
  intro fieldValue hEquiv F _ _
  obtain ⟨d, hDNe, hd⟩ := hEquiv
  let f : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  set R : Set (AlgebraicClosure F) := {x | (d.map (algebraMap ℚ (AlgebraicClosure F))).IsRoot x}
    with hR
  have hRFinite : R.Finite := Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero hDNe)
  set T : Set (AlgebraicClosure F) :=
    ⋃ x ∈ R, {y | (Polynomial.X ^ 2 - Polynomial.C (x ^ 3 + x + 2)).IsRoot y} with hT
  have hTFinite : T.Finite := hRFinite.biUnion fun x _ =>
    Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero two_pos _)
  apply Set.Finite.of_finite_image (f := fun u : Fin 4 → F => fun i => f (u i))
  · apply ((hRFinite.prod hTFinite).image ellipticToOctic).subset
    rintro _ ⟨u, ⟨h3, hsum, hOcticZero, hnot⟩, rfl⟩
    have hs : ∑ i, f (u i) = 0 := by rw [← map_sum, hsum, map_zero]
    have ho : planeOcticForm (fun i => f (u i)) = 0 := by
      rw [algebraic_closure_transfer.plane_octic_form_map, hOcticZero, map_zero]
    obtain ⟨c, hc | ⟨P, hP, hPEq22⟩⟩ := (fieldValue (AlgebraicClosure F) _).1 ⟨hs, ho⟩
    · exfalso
      have h := congrFun hc 3
      simp [h3] at h
    · have hc1 : c = 1 := by
        have h := congrFun hPEq22 3
        simp [h3, ellipticToOctic, map_ofNat] at h
        exact h
      subst hc1
      rw [one_smul] at hPEq22
      have hPc : P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 := hP
      have hMemR : P.1 ∈ R := by
        by_contra hnr
        have hEvalNe : Polynomial.aeval P.1 d ≠ 0 := by
          rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        obtain ⟨hx, hy⟩ := hd (AlgebraicClosure F) f.fieldRange P hP hEvalNe
          (fun i => by rw [← congrFun hPEq22 i]; exact RingHom.mem_fieldRange_self f (u i))
        obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 hx
        obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 hy
        apply hnot
        refine ⟨(x, y), ?_, ?_⟩
        · apply f.injective
          show f (y ^ 2) = f (x ^ 3 + x + 2)
          simp only [map_pow, map_add, map_ofNat, hx, hy]
          exact hPc
        · funext i
          apply f.injective
          have h := congrFun (algebraic_closure_transfer.curvePointMap_map_eq f (x, y)) i
          simp only at h
          rw [← h, hx, hy]
          exact (congrFun hPEq22 i).symm
      refine ⟨P, ⟨hMemR, ?_⟩, hPEq22.symm⟩
      rw [hT, Set.mem_iUnion₂]
      exact ⟨P.1, hMemR, by simp [Polynomial.IsRoot, hPc]⟩
  · intro u _ v _ h
    funext i
    exact f.injective (congrFun h i)

end ArithmeticCore.PlaneOctic2
