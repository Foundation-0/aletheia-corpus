/- Reading edition
Constructs universal polynomial parametrizations of homogeneous families and forms
transformed by invertible matrices and scalars, preserving good reduction over valuation
subrings when transformations are integral.
-/

import P.Varieties.G.GeneralTypeSpecializationStatements
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties2.D.HomogeneousFormTransformations
open MvPolynomial Matrix SmoothHypersurfaces2 ProjectiveVarieties2.B
variable {K A B : Type} [Field K] [CommRing A] [CommRing B] {N q c d s : ℕ}

theorem exists_GL_lift_of_dyadic_inverse [CharZero K] (O : ValuationSubring K) (t : (2 : K)⁻¹ ∈ O) {g : Matrix (Fin N) (Fin N) ℚ}
    (h : ∃ g', g * g' = 1 ∧ ∀ i j, g i j ∈ Subring.closure {(2 : ℚ)⁻¹} ∧ g' i j ∈ Subring.closure {(2 : ℚ)⁻¹}) : ∃ u : GL (Fin N) O, ∀ i j, (u.val i j : K) = g i j := by
  obtain ⟨g', e, h⟩ := h
  have m : ∀ x ∈ Subring.closure {(2 : ℚ)⁻¹}, (x : K) ∈ O := (Subring.closure_le (t := O.toSubring.comap (Rat.castHom K))).2 (by
    rintro _ rfl
    simpa using t)
  have k : (Matrix.of fun i j => (⟨g i j, m _ (h i j).1⟩ : O)) * (Matrix.of fun i j => (⟨g' i j, m _ (h i j).2⟩ : O)) = 1 := Matrix.map_injective O.subtype_injective
    (((map_mul O.subtype.mapMatrix _ _).trans ((map_mul (Rat.castHom K).mapMatrix g g').symm.trans (by rw [e, map_one]))).trans (map_one O.subtype.mapMatrix).symm)
  exact ⟨⟨_, _, k, mul_eq_one_comm.1 k⟩, fun _ _ => rfl⟩
theorem span_GL_combination_eq (v : GL (Fin q) A) (H : Fin q → Poly2 N A) : gen (fun j => ∑ j', C (v.val j j') * H j') = gen H := by
  have l : ∀ (M : Matrix (Fin q) (Fin q) (Poly2 N A)) H, gen (M *ᵥ H) ≤ gen H := fun M H => Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact (gen H).sum_mem (t := Finset.univ) fun i _ => (gen H).mul_mem_left (M j i) (Ideal.subset_span (s := Set.range H) ⟨i, rfl⟩))
  refine (l (v.val.map C) H).antisymm (le_of_eq_of_le ?_ (l ((v⁻¹).val.map C) (v.val.map C *ᵥ H)))
  rw [mulVec_mulVec, ← Matrix.map_mul, v.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
theorem map_sum_C_mul_subst (specializeParams4 : SubstitutionLaws) (f : A →+* B) (g : Matrix (Fin N) (Fin N) A) (v : Fin q → A) (G : Fin q → Poly2 N A) :
    map f (∑ j, C (v j) * subst g (G j)) = ∑ j, C (f (v j)) * subst (g.map f) (map f (G j)) := by
  simp only [map_sum, map_mul, map_C, ((specializeParams4 N A _).2.2.2.2.2.1 B f).1]
theorem map_homogeneousOfCoeffs (f : A →+* B) (x : degreeMonomials N d → A) : map f (formOfCoefficients x) = formOfCoefficients fun α => f (x α) := (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)
theorem coeff_homogeneousOfCoeffs (x : degreeMonomials N d → A) (β : Fin N →₀ ℕ) : (formOfCoefficients x).coeff β = if h : β ∈ degreeMonomials N d then x ⟨β, h⟩ else 0 := by
  rw [formOfCoefficients, coeff_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨β, h⟩ : degreeMonomials N d) (fun α _ n => by rw [coeff_monomial, if_neg fun e => n (Subtype.ext e)]) (by simp), coeff_monomial, if_pos rfl]
  · exact Finset.sum_eq_zero fun α _ => by rw [coeff_monomial, if_neg fun e : α.1 = β => h (e ▸ α.2)]
theorem mem_degreeMonomials_iff {β : Fin N →₀ ℕ} : β ∈ degreeMonomials N d ↔ β.degree = d := by simp [degreeMonomials, Finsupp.degree_eq_sum]
theorem hom (x : degreeMonomials N d → A) : (formOfCoefficients x).IsHomogeneous d := .sum _ _ _ fun α _ => isHomogeneous_monomial _ (mem_degreeMonomials_iff.1 α.2)
theorem homogeneousOfCoeffs_coeff_eq_self {F : Poly2 N A} (h : F.IsHomogeneous d) : formOfCoefficients (fun α : degreeMonomials N d => F.coeff α.1) = F := MvPolynomial.ext _ _ fun β => by
  rw [coeff_homogeneousOfCoeffs]
  split_ifs with k
  exacts [rfl, (h.coeff_eq_zero (mt mem_degreeMonomials_iff.2 k)).symm]

def transformedGenericFamily (z : (Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × degreeMonomials N d → A) (j : Fin q) : Poly2 N A :=
  ∑ j', C (z (.inl (.inr (j, j')))) * subst (Matrix.of fun k k' => z (.inl (.inl (k, k')))) (formOfCoefficients fun α => z (.inr (j', α)))
attribute [local irreducible] degreeMonomials formOfCoefficients subst in
theorem localAction (specializeParams4 : SubstitutionLaws) (hSmoothInvariance : SmoothMoveInvariance) (hMoveLaws2 : MoveLaws) (hIntegralityCerts : IntegralityCertificatesExist) (N c d q : ℕ) (U : Fin q → Poly2 N (MvPolynomial (Fin q × degreeMonomials N d) ℚ)) (hU : ∀ j, U j = formOfCoefficients fun α => X (j, α)) :
    ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (Fin q × degreeMonomials N d) ℚ) (a : Fin q × degreeMonomials N d → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × degreeMonomials N d) ℚ) (e : Fin N × Fin N ⊕ Fin q × Fin q → ℚ),
      ∀ (K : Type) [Field K] [CharZero K], (∀ G : Fin q → Poly2 N K, (∀ j, (G j).IsHomogeneous d) → ∃ y, eval2 U y = G) ∧ ∀ y : _ → K, (fun i => aeval (Sum.elim (Rat.cast ∘ e) y) (a i)) = y ∧
        (∀ O : ValuationSubring K, ((∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) ↔ hasIntegralModel c O (eval2 U y)) ∧ ∀ γ, (∀ j, eval2 U (fun i => aeval (Sum.elim γ y) (a i)) j =
          ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (eval2 U y j')) ∧ ∀ (O : ValuationSubring K) (u : GL (Fin N) O) (v : GL (Fin q) O),
            (∀ i j, (u.val i j : K) = γ (.inl (i, j))) → (∀ i j, (v.val i j : K) = γ (.inr (i, j))) → hasIntegralModel c O (eval2 U y) → hasIntegralModel c O (eval2 U fun i => aeval (Sum.elim γ y) (a i)) := by
  obtain ⟨E⟩ := hIntegralityCerts N c d (Fin q)
  obtain ⟨F, hF⟩ : ∃ F : Fin q → Poly2 N (MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × degreeMonomials N d) ℚ), ∀ j, F j = transformedGenericFamily X j := ⟨_, fun _ => rfl⟩
  simp only [transformedGenericFamily] at hF
  refine ⟨E.t, fun l => coeffEval2 U (E.φ l), fun i => (F i.1).coeff i.2.1, Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun k => if k.1 = k.2 then 1 else 0, fun K _ _ => ?_⟩
  have f : ∀ (y : _ → K) j, eval2 U y j = formOfCoefficients fun α => y (j, α) := fun y j => by
    rw [eval2, quarterMin, hU, map_homogeneousOfCoeffs]; exact congrArg formOfCoefficients (funext fun α => aeval_X (R := ℚ) y (j, α))
  have m : ∀ (y : _ → K) γ j, eval2 U (fun i : Fin q × degreeMonomials N d => aeval (Sum.elim γ y) ((F i.1).coeff i.2.1)) j =
      ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (eval2 U y j') := fun y γ j => by
    rw [f]
    refine (map_homogeneousOfCoeffs (aeval (Sum.elim γ y) : _ →ₐ[ℚ] K).toRingHom fun α : degreeMonomials N d => (F j).coeff α.1).symm.trans ?_
    rw [homogeneousOfCoeffs_coeff_eq_self (by rw [hF]; exact .sum _ _ _ fun j' _ => ((specializeParams4 N _ _).2.2.1 _ d (hom _)).C_mul _), hF, map_sum_C_mul_subst specializeParams4]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [f, map_homogeneousOfCoeffs]
    congr 2
    exacts [aeval_X (R := ℚ) _ _, Matrix.ext fun _ _ => aeval_X (R := ℚ) _ _, congrArg formOfCoefficients (funext fun α => aeval_X (R := ℚ) (Sum.elim γ y) (.inr (j', α)))]
  refine ⟨fun G h => ⟨fun i => (G i.1).coeff i.2.1, funext fun j => (f _ j).trans (homogeneousOfCoeffs_coeff_eq_self (h j))⟩, fun y => ⟨funext fun i => ?_, fun O => ?_, fun γ => ⟨m y γ, ?_⟩⟩⟩
  · have k := congrArg (·.coeff i.2.1) (m y (Rat.cast ∘ Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun k => if k.1 = k.2 then 1 else 0) i.1)
    rw [show (Matrix.of fun k k' => ((Rat.cast : ℚ → K) ∘ Sum.elim (fun k : Fin N × Fin N => if k.1 = k.2 then 1 else 0) fun k : Fin q × Fin q => if k.1 = k.2 then 1 else 0) (.inl (k, k'))) = 1 from
      Matrix.ext fun k k' => by simp [one_apply, apply_ite (Rat.cast : ℚ → K)], Finset.sum_eq_single i.1 (fun j _ n => by simp [n.symm]) (by simp), (specializeParams4 N K _).1, f, f] at k
    simpa [coeff_homogeneousOfCoeffs] using k
  · rw [E.good K O _ fun j => f y j ▸ hom _]
    refine and_congr ⟨fun h j α => ?_, fun h i => by simpa [f, coeff_homogeneousOfCoeffs] using h i.1 i.2.1⟩ (exists_congr fun l => Eq.congr_left (congrArg O.valuation (RingHom.congr_fun
      (show (aeval y : _ →ₐ[ℚ] K).toRingHom.comp (coeffEval2 U) = coeffEval2 (eval2 U y) from ringHom_ext (fun r => by simp) fun i => by simp [coeffEval2, quarterMin, coeff_map]) (E.φ l))))
    rw [f, coeff_homogeneousOfCoeffs]
    split_ifs
    exacts [h _, O.zero_mem]
  · rintro O u v hu hWitness ⟨G, e, r⟩
    refine ⟨fun j => ∑ j', C (v.val j j') * subst u.val (G j'), funext fun j => ?_, (hSmoothInvariance N c O _ _ G _ u ((span_GL_combination_eq v _).trans ((hMoveLaws2 N O ⊥ u).2.2.2.2.1 _ G))).1 r⟩
    rw [m, ← e, quarterMin, map_sum_C_mul_subst specializeParams4]
    exact Finset.sum_congr rfl fun j' _ => by rw [← hWitness, show (Matrix.of fun i i' => γ (.inl (i, i'))) = u.val.map O.subtype from Matrix.ext fun i i' => (hu i i').symm]; rfl

theorem goodReduction_unit_mul (tb : SlicePolynomialLaws) (hSmoothInvariance : SmoothMoveInvariance) (hMoveLaws2 : MoveLaws) (O : ValuationSubring K) {a : O} (u : IsUnit a) {F : MultiForm s N K} (h : ProjectiveVarieties2.GoodReduction3 c d O F) : ProjectiveVarieties2.GoodReduction3 c d O (C (a : K) * F) := by
  obtain ⟨F, rfl, r, I, k⟩ := h
  obtain ⟨⟨e, -, t⟩, -⟩ := tb s N d
  have p : ∀ β, components3 d (C a * F) β = C a * components3 d F β := fun β => MvPolynomial.ext _ _ fun α => by rw [t, coeff_C_mul, coeff_C_mul, t]
  refine ⟨C a * F, by rw [map_mul, map_C]; rfl, (hSmoothInvariance N c O _ _ _ _ 1 (Eq.trans (le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)) (hMoveLaws2 N O _ 1).1.symm)).1 r, I, ?_⟩
  · rintro _ ⟨β, rfl⟩
    exact p β ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨β, rfl⟩)
  · rintro _ ⟨β, rfl⟩
    exact (Ideal.unit_mul_mem_iff_mem _ (u.map C)).1 (Ideal.subset_span ⟨β, p β⟩)
  · rw [show jacobianCoeffMatrix I (C a * F) = a • jacobianCoeffMatrix I F from Matrix.ext fun x y => by
      simp only [jacobianCoeffMatrix, of_apply, Matrix.smul_apply, pderiv_C_mul, mul_left_comm _ (C a), ← Finset.mul_sum, coeff_C_mul, smul_eq_mul], det_smul]
    exact (u.pow _).mul k

theorem map_ofCoeffs4 (f : A →+* B) (x : multiDegreeSupport s N d → A) : map f (ofCoeffs2 x) = ofCoeffs2 fun α => f (x α) := (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)
def hShiftNondeg2 (z : (Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ multiDegreeSupport s N d → A) : MultiForm s N A :=
  C (z (.inl (.inr (0, 0)))) * linearSubst4 (Matrix.of fun i j => z (.inl (.inl (i, j)))) (ofCoeffs2 fun α => z (.inr α))
attribute [local irreducible] multiDegreeSupport ofCoeffs2 linearSubst4
theorem fullBoxFactor (ms : ActionLaws) (tb : SlicePolynomialLaws) (hSmoothInvariance : SmoothMoveInvariance) (hMoveLaws2 : MoveLaws) (hScaleLaw : GoodReductionGLInvariant) (s N c d : ℕ) :
    ∃ (a : multiDegreeSupport s N d → MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ multiDegreeSupport s N d) ℚ) (e : Fin N × Fin N ⊕ Fin 1 × Fin 1 → ℚ), ∀ (K : Type) [Field K] [CharZero K] (y : multiDegreeSupport s N d → K),
      (fun i => aeval (Sum.elim (Rat.cast ∘ e) y) (a i)) = y ∧ ∀ γ, ofCoeffs2 (fun i => aeval (Sum.elim γ y) (a i)) = C (γ (.inr (0, 0))) * linearSubst4 (Matrix.of fun i j => γ (.inl (i, j))) (ofCoeffs2 y) ∧
        ∀ (O : ValuationSubring K) (u : GL (Fin N) O) (v : GL (Fin 1) O), (∀ i j, (u.val i j : K) = γ (.inl (i, j))) → (∀ i j, (v.val i j : K) = γ (.inr (i, j))) →
          ProjectiveVarieties2.GoodReduction3 c d O (ofCoeffs2 y) → ProjectiveVarieties2.GoodReduction3 c d O (ofCoeffs2 fun i => aeval (Sum.elim γ y) (a i)) := by
  obtain ⟨F, hF⟩ : ∃ F : MultiForm s N (MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ multiDegreeSupport s N d) ℚ), F = hShiftNondeg2 X := ⟨_, rfl⟩
  rw [hShiftNondeg2] at hF
  have mu : IsMultihomogeneous d F := fun α k => by
    rw [mem_support_iff, hF, coeff_C_mul] at k
    exact ((ms s N _ _).2.2.2.1 d ((ms s N _ 0).2.2.2.2.1 d _).1).1 _ (mem_support_iff.2 (right_ne_zero_of_mul k))
  refine ⟨fun i => F.coeff i.1, Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun _ => 1, fun K _ _ y => ?_⟩
  have m : ∀ γ, ofCoeffs2 (fun i : multiDegreeSupport s N d => aeval (Sum.elim γ y) (F.coeff i.1)) = C (γ (.inr (0, 0))) * linearSubst4 (Matrix.of fun i j => γ (.inl (i, j))) (ofCoeffs2 y) := fun γ => by
    refine (map_ofCoeffs4 (aeval (Sum.elim γ y) : _ →ₐ[ℚ] K).toRingHom fun i : multiDegreeSupport s N d => F.coeff i.1).symm.trans ?_
    rw [((ms s N _ F).2.2.2.1 d mu).2.2.2, hF, map_mul, map_C, ((ms s N _ _).2.2.2.2.2.1 K _).1, map_ofCoeffs4]
    congr 2
    exacts [aeval_X (R := ℚ) _ _, Matrix.ext fun _ _ => aeval_X (R := ℚ) _ _, congrArg ofCoeffs2 (funext fun α => aeval_X (R := ℚ) (Sum.elim γ y) (.inr α))]
  refine ⟨funext fun i => ?_, fun γ => ⟨m γ, fun O u v hu hWitness h => ?_⟩⟩
  · have k := congrArg (·.coeff i.1) (m (Rat.cast ∘ Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun _ => 1))
    rw [show (Matrix.of fun k k' => ((Rat.cast : ℚ → K) ∘ Sum.elim (fun k : Fin N × Fin N => if k.1 = k.2 then 1 else 0) fun _ : Fin 1 × Fin 1 => 1) (.inl (k, k'))) = 1 from
      Matrix.ext fun k k' => by simp [one_apply, apply_ite (Rat.cast : ℚ → K)], (ms s N K _).1] at k
    simpa [((ms s N K 0).2.2.2.2.1 d _).2] using k
  · rw [m, ← hWitness, show (Matrix.of fun i i' => γ (.inl (i, i'))) = (Matrix.GeneralLinearGroup.map O.subtype u).val from Matrix.ext fun i i' => (hu i i').symm]
    exact goodReduction_unit_mul tb hSmoothInvariance hMoveLaws2 O (by simpa using (Matrix.isUnit_iff_isUnit_det _).1 v.isUnit) (hScaleLaw s N c d K O _ _ ((ms s N K 0).2.2.2.2.1 d y).1 (fun i j => ⟨(u.val i j).2, ((u⁻¹).val i j).2⟩) h)
end ProjectiveVarieties2.D.HomogeneousFormTransformations
