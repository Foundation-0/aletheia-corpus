/- Reading edition
Combines denominator clearing, invertibility of integers prime to p and truncated Witt
substitution to express coordinates of evaluated number field polynomial relations.
-/

module
public import P.Arithmetic.W.WittSubstitutionAndScalarRestrictionPart2
public import P.CoordinateModels.W.WittPolynomialEvaluationAndDerivatives
public import P.CoordinateModels.W.WittCoordinateVariableCoefficients

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
namespace WittRelationEvaluation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

theorem eval_cleared_mul_inv_pow {A S σ' : Type} [CommRing A] [CommRing S] (g : A →+* S) (Δ : A) (u : S)
    (hu : u * g Δ = 1) (e : ℕ) (P : MvPolynomial σ' A) (hP : P.totalDegree ≤ e) (Y : σ' → S) :
    u ^ e * eval₂ g Y (scaleByComplementaryDegree Δ e P) = eval₂ g (fun l => u * Y l) P := by
  unfold scaleByComplementaryDegree
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂_monomial, eval₂_monomial, map_mul, map_pow]
  have hs : (m.sum fun _ t => t) ≤ e := (le_totalDegree hm).trans hP
  have hProdFactor : (m.prod fun l t => (u * Y l) ^ t) = u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t := by
    simp only [mul_pow]
    rw [Finsupp.prod_mul]
    congr 1
    unfold Finsupp.prod Finsupp.sum
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hProdFactor]
  have he : u ^ e = u ^ (m.sum fun _ t => t) * u ^ (e - m.sum fun _ t => t) := by
    rw [← pow_add, Nat.add_sub_cancel' hs]
  have h1 : u ^ (e - m.sum fun _ t => t) * g Δ ^ (e - m.sum fun _ t => t) = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [he]
  linear_combination (g (P.coeff m) * u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t) * h1

theorem eval_of_cleared_coordinate_relation {A S ι : Type} [CommRing A] [CommRing S] {d k : ℕ} (θ : A) (Δ : ℤ)
    (ρ' : Fin d → MvPolynomial (ι × Fin d) ℤ) (P : MvPolynomial ι A)
    (g : A →+* S) (U : ι × Fin d → S) (u : S) (hu : u * (Δ : S) = 1) (hP : P.totalDegree ≤ k)
    (hrel : ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (scaleByComplementaryDegree (Δ : A) (k + 1) P)) :
    eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P =
      u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
  have hu' : u * g (Δ : A) = 1 := by rw [map_intCast]; exact hu
  have h := congrArg (eval₂Hom g U) hrel
  have hL : eval₂Hom g U (∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b)) =
      ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, eval₂Hom_C, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 2
    exact Subsingleton.elim _ _
  have hR : eval₂Hom g U (aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (scaleByComplementaryDegree (Δ : A) (k + 1) P)) =
      eval₂ g (fun l => ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) (scaleByComplementaryDegree (Δ : A) (k + 1) P) := by
    rw [aeval_def, hom_eval₂, MvPolynomial.algebraMap_eq, eval₂Hom_comp_C]
    congr 1
    funext l
    simp only [map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
  rw [hL, hR] at h
  calc eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P
      = u ^ (k + 1) * eval₂ g (fun l => ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) (scaleByComplementaryDegree (Δ : A) (k + 1) P) :=
        (eval_cleared_mul_inv_pow g (Δ : A) u hu' (k + 1) P (hP.trans (Nat.le_succ k)) _).symm
    _ = u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by rw [h]

variable {p : ℕ} [Fact p.Prime]

theorem is_unit_witt_int_of_not_dvd (Δ : ℤ) (h : ¬ (p : ℤ) ∣ Δ) : IsUnit (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)).coeff 0 = (Δ : PrimeCoordinates.PrimeFieldClosure p) := by
    have := map_intCast (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) Δ
    rwa [WittVector.constantCoeff_apply] at this
  rw [h0]
  intro hz
  exact h ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p Δ).1 hz)

theorem witt_map_algebra_endomorphism2 {K σ' : Type} [CommRing K] (ψ : MvPolynomial σ' K →ₐ[K] MvPolynomial σ' K) :
    (WittVector.map (p := p) ψ.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ' K)) =
      WittVector.map C := by
  refine RingHom.ext fun x => WittVector.ext fun m => ?_
  rw [RingHom.comp_apply, WittVector.map_coeff, WittVector.map_coeff]
  have := ψ.commutes (x.coeff m)
  rw [MvPolynomial.algebraMap_eq] at this
  exact this

theorem truncate_eval_of_map_eq {A R ι : Type} [CommRing A] [CommRing R] (n : ℕ) (g : A →+* WittVector p R)
    (φ : WittVector p R →+* WittVector p R) (hφ : φ.comp g = g) (x y : ι → WittVector p R)
    (hxy : ∀ l, WittVector.truncate n (φ (x l)) = WittVector.truncate n (y l)) (P : MvPolynomial ι A) :
    WittVector.truncate n (φ (eval₂ g x P)) = WittVector.truncate n (eval₂ g y P) := by
  rw [hom_eval₂ P g φ x, hφ, hom_eval₂, hom_eval₂]
  congr 1
  funext l
  exact hxy l

theorem truncate_witt_matrix_subst (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (l : ι) (q : Fin d) :
    WittVector.truncate n (WittVector.map (wittLinearSubstitution p K ι d n c).toRingHom (wittVariables p (fun _ : ι × Fin d => n) K (l, q))) =
      WittVector.truncate n (∑ a : Fin d, WittVector.map (C : K →+* CoordPolynomial K (fun _ : ι × Fin d => n)) (c q a) *
        wittVariables p (fun _ : ι × Fin d => n) K (l, a)) :=
by
  have h := truncate_map_ev_genericWitt (K := K) (dep := fun _ : ι × Fin d => n)
    (fun q' : ι × Fin d => ∑ a : Fin d, WittVector.map (C : K →+* CoordPolynomial K (fun _ : ι × Fin d => n)) (c q'.2 a) *
      wittVariables p (fun _ : ι × Fin d => n) K (q'.1, a)) (l, q)
  unfold wittLinearSubstitution
  exact h

end WittRelationEvaluation

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField WittRelationEvaluation in
theorem witt_coordinate_relation_eval : RestrictedScalarsRelations := by
  intro F _ _ d ι κ n k θ f Δ co ρ' ρ p _ σ _hT hRhoSpec hSigmaSpec hrel i q j hj
  have hunit := is_unit_witt_int_of_not_dvd (p := p) Δ hRhoSpec
  have hu : WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n))
      (Ring.inverse (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) *
      (Δ : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n))) = 1 := by
    rw [← map_intCast (WittVector.map (p := p) (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n))) Δ,
      ← map_mul, Ring.inverse_mul_cancel _ hunit, map_one]
  have hE := eval_of_cleared_coordinate_relation θ Δ (fun b => ρ' (i, b)) (ρ i)
    ((WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n))).comp (σ q))
    (wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p)) _ hu (hSigmaSpec i) (hrel i)
  beta_reduce at hE
  refine AdditionPullback.truncate_eq_iff_coeff.1 ?_ j hj
  have hR : (∑ b : Fin d, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ' (i, b))) =
      WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) ^ (k + 1) *
        ∑ b : Fin d, ((WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n))).comp
          (σ q)) (θ ^ (b : ℕ)) * aeval (wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ' (i, b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_pow, RingHom.comp_apply, mul_assoc]
  rw [hR, ← hE]
  refine truncate_eval_of_map_eq n _ _ ?_ _ _ (fun l => ?_) (ρ i)
  · rw [← RingHom.comp_assoc, witt_map_algebra_endomorphism2]
  · rw [truncate_witt_matrix_subst]
    refine congrArg (WittVector.truncate (p := p) n) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, RingHom.comp_apply, mul_assoc]

end ArithmeticCore
