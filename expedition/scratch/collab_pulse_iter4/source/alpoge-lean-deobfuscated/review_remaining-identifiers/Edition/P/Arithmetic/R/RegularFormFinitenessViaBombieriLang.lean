/- Reading edition
Derives point finiteness for regular forms from the imported Bombieri–Lang hypothesis and
verifies that converting integer polynomials preserves evaluation.
-/

module
public import P.Arithmetic.B.BigDivisorialFormsUnderFieldEquivalence
public import P.Vojta.L.LocalToGlobalPolynomialHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open MvPolynomial ArithmeticCore.V.SchemeSetting2 ArithmeticCore.V.Vojta NumberField Height Module Filter ConeFunctionField

def integerToBinaryPolynomial (H : MvPolynomial (Fin 2) ℤ) : BivariateRatPolynomial := aeval ![(Polynomial.C Polynomial.X : BivariateRatPolynomial), Polynomial.X] H

theorem aeval_integer_to_binary_polynomial {A : Type} [CommRing A] [Algebra ℚ A] (u v : A) (H : MvPolynomial (Fin 2) ℤ) :
    Polynomial.aevalAeval u v (integerToBinaryPolynomial H) = aeval ![u, v] H := by
  have := comp_aeval_apply (f := ![(Polynomial.C Polynomial.X : BivariateRatPolynomial), Polynomial.X])
    ((Polynomial.aevalAeval u v : BivariateRatPolynomial →ₐ[ℚ] A).restrictScalars ℤ) H
  rw [AlgHom.restrictScalars_apply] at this
  rw [integerToBinaryPolynomial, this]
  congr 2
  funext i
  fin_cases i <;> simp

theorem regular_forms_from_bombieri_lang : RegularFormsFromBombieriLang := by
  intro G hGProp K _ _ P s m φ hK hind hreg
  classical
  set a : Fin 4 → K := ![1, P.x, P.y, s] with ha
  have h0 : a 0 = 1 := rfl
  have hb := first_variable_not_mem_cone_ideal a h0
  let V := cone2 a h0
  let L := V.functionField2
  let w := indeterminateValues2 V (1 : ℚ) hb
  let T : Fin 2 → Fin (V.M + 1) := ![1, 2]
  let t : Fin 2 → L := fun l => w (some (T l))
  let e : L ≃+* K := RingEquiv.ofBijective (functionFieldEmbedding a h0) (function_field_embedding_bijective a h0 hK)
  have he : ∀ o, e (w o) = o.elim 1 a := embedding_indeterminate_values a h0 hb
  have het : ∀ l, e (t l) = ![P.x, P.y] l := fun l => by
    fin_cases l
    exacts [he (some 1), he (some 2)]
  have hPointSpec := plane_coords_transcendence_basis P
  have htop : IntermediateField.adjoin ℚ (Set.range fun o => e (w o)) = ⊤ := by
    rw [eq_top_iff, ← hK, IntermediateField.adjoin_le_iff]
    rintro _ (rfl | rfl | rfl) <;> apply IntermediateField.subset_adjoin
    exacts [⟨some 1, he _⟩, ⟨some 2, he _⟩, ⟨some 3, he _⟩]
  have hCoordEq : (fun l => e (t l)) = ![P.x, P.y] := funext het
  have hq := fun i => eventually_quot_of_size_of_map_adjoin e w htop (e.symm (φ i))
  have hr := fun o => eventually_alg_of_size_of_map_alg e t (w o) (by rw [hCoordEq]; exact hPointSpec.isAlgebraic.isAlgebraic _)
  obtain ⟨g, hGLarge, hgr, hgq⟩ :=
    ((eventually_ge_atTop (V.M + m)).and ((eventually_all.2 hr).and (eventually_all.2 hq))).exists
  have hS := finite_bounded_mv_polynomials (Fin 2) (G g)
  let nonzeroPolys : Finset (MvPolynomial (Fin 2) ℤ) := hS.toFinset.filter (· ≠ 0)
  have hIndepInt := P.independent.restrictScalars (algebraMap ℤ ℚ).injective_int
  refine ⟨∏ H ∈ nonzeroPolys, integerToBinaryPolynomial H, fun h => ?_, fun F _ _ => ?_⟩
  · have := congrArg (Polynomial.aevalAeval P.x P.y) h
    rw [map_zero, map_prod] at this
    obtain ⟨H, hH, hz⟩ := Finset.prod_eq_zero_iff.1 this
    rw [aeval_integer_to_binary_polynomial] at hz
    exact (Finset.mem_filter.1 hH).2 (hIndepInt.eq_zero_of_aeval_eq_zero H hz)
  have hθ : IntermediateField.adjoin ℚ {(1 : ℚ)} = ⊤ := eq_top_iff.2 fun q _ => by
    simpa using IntermediateField.algebraMap_mem (IntermediateField.adjoin ℚ {(1 : ℚ)}) q
  set H₀ : ℝ := G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F
  have hfin := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H₀
  refine (Set.Finite.pi (t := fun _ : Fin 3 => {z : F | logHeight₁ z ≤ H₀}) fun _ => hfin).subset ?_
  rintro p ⟨hPMem, hProdNeZero⟩
  rw [Set.mem_univ_pi]
  intro j
  let x : Fin (V.M + 1) → F := Fin.cons 1 p
  have hXProperty : V.IsPoint2 x := by
    refine ⟨fun h => one_ne_zero (congrFun h 0), fun R hR => ?_⟩
    have hR' : aeval ![P.x, P.y, s] (aeval (Fin.cons 1 X : Fin 4 → MvPolynomial (Fin 3) ℚ) R) = 0 :=
      (aeval_dehomogenize_first ![P.x, P.y, s] R).trans (aeval_eq_zero_of_cone_subst_eq_zero a R hR)
    exact (aeval_dehomogenize_first p R).symm.trans (hPMem _ hR')
  rcases hGProp g ℚ 1 V 0 hb 2 m T (fun i => e.symm (φ i)) hθ hGLarge
      (algebraic_independent_of_equiv_comp e (by rw [← hCoordEq] at hPointSpec; exact hPointSpec.1)) hgr hgq
      (big_divisorial_of_regular_forms P e t het m φ hind hreg) F x hXProperty one_ne_zero with ⟨H, hFilter7, hMem217, hEq113⟩ | hineq
  · exfalso
    have hxy : (fun l => x (T l) / x 0) = ![p 0, p 1] := funext fun l => by fin_cases l <;> exact div_one _
    rw [hxy] at hEq113
    rw [map_prod] at hProdNeZero
    have hmem : H ∈ nonzeroPolys := Finset.mem_filter.2 ⟨hS.mem_toFinset.2 hMem217, hFilter7⟩
    exact Finset.prod_ne_zero_iff.1 hProdNeZero H hmem (by rw [aeval_integer_to_binary_polynomial]; exact hEq113)
  · have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    rw [div_le_iff₀ hd] at hineq
    exact (ArithmeticCore.V.Northcott3.logHeight_coord_le_cons_one       p j).trans hineq

end ArithmeticCore.Deduction2.RationalValues2
