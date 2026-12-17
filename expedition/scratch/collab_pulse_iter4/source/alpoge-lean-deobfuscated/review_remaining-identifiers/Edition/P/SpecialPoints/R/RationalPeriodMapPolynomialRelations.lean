/- Reading edition
Builds sparse polynomials with prescribed exponents, computes their coefficients and maps,
describes vanishing ideals of associated root loci, and constructs new rational period
maps from scaled homogeneous coordinate families.
-/

import P.SpecialPoints.F.FactorCoefficientDefinability
import P.SpecialPoints.E.EffectiveModelAndReductionSpecs
import P.PureShimura.T.ThetaCoordinateTransferAlongAffineMaps
import P.PureShimura.W.WeightedQuotientsUnderReduction

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M.ThetaRatiosAndUnitValues
open Polynomial PureShimuraBounds2.K AlgebraicHeight PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.Lattice3
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext
open PureShimura2.FrobeniusNorm.B (ev_smul_of_homogeneous)
section
variable {κ A B : Type} [Fintype κ] [CommRing A] [CommRing B] (e : κ → ℕ) (v : κ → A)
def polyOfCoeffs7 : A[X] := ∑ i, monomial (e i) (v i)
theorem map_sparsePoly_eq_C_mul (φ : A →+* B) {s : B} {u : κ → B} (h : ∀ i, φ (v i) = s * u i) : (polyOfCoeffs7 e v).map φ = C s * polyOfCoeffs7 e u := by
  simp only [polyOfCoeffs7, Polynomial.map_sum, map_monomial, h, Finset.mul_sum, C_mul_monomial]
variable {e} (k : Function.Injective e)
include k
theorem coeff_sparsePoly (i : κ) : (polyOfCoeffs7 e v).coeff (e i) = v i := by classical simp [polyOfCoeffs7, coeff_monomial, k.eq_iff]
theorem content_ne_zero {v : κ → A} (h : ∃ i, v i ≠ 0) : polyOfCoeffs7 e v ≠ 0 := fun z => h.elim fun i n => n (by rw [← coeff_sparsePoly v k i, z, coeff_zero])
end
variable {T T' : AuxiliaryBounds} (m : T.termModel) (m' : T'.termModel) (L : RationalPeriodMap T T') (e : m.κ → ℕ) {ξ : T'.X} {R n : ℕ}
theorem weightedHomogeneous_of_scaling (g : GeneralPosition2 ξ) {f j} (h : ∀ s : ℂˣ, T'.ev (s • ξ) f = s.1 ^ j * T'.ev ξ f) : T'.extendedDegree j f := by
  have : T'.indicatorWeight f = monomial j f := map_injective (T'.ev ξ : T'.R →+* ℂ) g (eq_of_infinite_eval_eq _ _
    ((Set.finite_singleton 0).infinite_compl.mono fun s q => (eval_map _ _).trans ((torusCoaction_eval f ξ (.mk0 s q)).trans ((h _).trans (by simp [mul_comm])))))
  have k := coeff_torusCoaction_homogeneous f j
  rwa [this, coeff_monomial_same] at k
theorem truncatedPoint (a i x) : T'.ev x (L.lam a (m.z i)) = L.s a x * hCrossIntegral m (L.l x) i := ((L.ev.2 a 1 _ (m.hOneLeZ2 i)).2 x).trans (by rw [pow_one]; rfl)
theorem dyadicScale (a i) : T'.extendedDegree L.b (L.lam a (m.z i)) := mul_one L.b ▸ (L.ev.2 a 1 _ (m.hOneLeZ2 i)).1
def LogarithmicSupports : Set (m'.κ ⊕ Unit → ℂ) := {v | ∃ x, v ∘ .inl = hCrossIntegral m' x ∧ (polyOfCoeffs7 e (hCrossIntegral m (L.l x))).eval (v (.inr ())) = 0}
def castMap2 : MvPolynomial (m'.κ ⊕ Unit) AlgNumbers →ₐ[AlgNumbers] T'.R[X] := MvPolynomial.aeval (Sum.elim (fun i => C (m'.z i)) fun _ => X)
theorem map_specializePoly_eq (g x) : (castMap2 m' g).map (T'.ev x : T'.R →+* ℂ) = lineSpecialize (hCrossIntegral m' x) (g.map (algebraMap AlgNumbers ℂ)) :=
  (MvPolynomial.comp_aeval_apply _ (mapAlgHom (T'.ev x)) g).trans ((congrArg (MvPolynomial.aeval · g)
    (funext (Sum.rec (fun _ => map_C _) fun _ => map_X _))).trans (MvPolynomial.aeval_map_algebraMap ℂ _ g).symm)
theorem mem_integer {g} : g ∈ MvPolynomial.vanishingIdeal ℂ (LogarithmicSupports m m' L e) ↔ ∀ x t, (polyOfCoeffs7 e (hCrossIntegral m (L.l x))).eval t = 0 → (lineSpecialize (hCrossIntegral m' x) g).eval t = 0 :=
  ⟨fun h x t q => (eval_specialize5 _ _ _).trans (h _ ⟨x, rfl, q⟩), fun h v ⟨x, p, q⟩ => Eq.trans (by
    rw [eval_specialize5, ← p]; exact congrArg (MvPolynomial.eval · g) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))) (h x _ q)⟩
theorem exists_preimage_of_coeffs_mem {N : T'.R[X]} (h : ∀ j, N.coeff j ∈ T'.fixedPoints m'.Γ) : ∃ f, castMap2 m' f = N := by
  choose P p using fun j => (MvPolynomial.aeval m'.z).mem_range.1 ((Algebra.adjoin_range_eq_range_aeval _ _).le ((m'.full _).1 (h j)))
  refine ⟨∑ j ∈ N.support, (P j).rename .inl * .X (.inr ()) ^ j, (map_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) N.as_sum_support.symm)⟩
  rw [map_mul, map_pow, castMap2, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, ← C_mul_X_pow_eq_monomial, ← p]
  exact congrArg (· * X ^ j) (MvPolynomial.comp_aeval_apply m'.z (CAlgHom (R := AlgNumbers)) (P j)).symm
variable {e} (k : Function.Injective e)
include k
theorem exists_vanishing_nonzero (y : T'.X) : ∃ f ∈ MvPolynomial.vanishingIdeal ℂ (LogarithmicSupports m m' L e), lineSpecialize (hCrossIntegral m' y) f ≠ 0 := by
  obtain ⟨Q, q⟩ : ∃ Q : T'.R[X], ∀ x, Q.map (T'.ev x : T'.R →+* ℂ) = polyOfCoeffs7 Fin.val (L.s · x) * polyOfCoeffs7 e (hCrossIntegral m (L.l x)) :=
    ⟨∑ a, X ^ a.1 * polyOfCoeffs7 e fun i => L.lam a (m.z i), fun x => by
      rw [Polynomial.map_sum, polyOfCoeffs7, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Polynomial.map_mul, map_sparsePoly_eq_C_mul _ _ (T'.ev x : T'.R →+* ℂ) (truncatedPoint m L a · x), Polynomial.map_pow, map_X, ← C_mul_X_pow_eq_monomial]; ring⟩
  obtain ⟨ι, _, γ, ⟨i, u⟩, fx⟩ := m'.norm Q
  obtain ⟨f, z⟩ := exists_preimage_of_coeffs_mem m' fx
  replace z : ∀ x, lineSpecialize (hCrossIntegral m' x) (f.map (algebraMap AlgNumbers ℂ)) = ∏ i, (Q.map (T'.ρ (γ i) : T'.R →+* T'.R)).map (T'.ev x : T'.R →+* ℂ) := fun x => by
    rw [← map_specializePoly_eq, z, Polynomial.map_prod]
  refine ⟨_, (mem_integer m m' L e).2 fun x t r => ?_, (z y).trans_ne (Finset.prod_ne_zero_iff.2 fun j _ => ?_)⟩
  · rw [z, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [u, q, eval_mul, r, mul_zero])
  · rw [Polynomial.map_map, show (T'.ev y : T'.R →+* ℂ).comp (T'.ρ (γ j) : T'.R →+* T'.R) = (T'.ev ((γ j).1⁻¹ • y) : T'.R →+* ℂ) from
      RingHom.ext (ev_rho (γ j).1 y), q]
    exact mul_ne_zero (content_ne_zero Fin.val_injective (L.cast_val_of_dvd _)) (content_ne_zero k (m.exists_ev_ne_zero _))
theorem cast_val_of_dvd (g : GeneralPosition2 ξ) (l : ∀ i, e i ≤ n) (l' : n ≤ R) (c : Fintype.card (m'.κ ⊕ Unit) ≤ R) {D} (d : scale2^[8] (scale2^[8] (scale2^[8] (R + 2))) ≤ D)
    (h : MvPolynomial.vanishingIdeal ℂ (LogarithmicSupports m m' L e) ≤ .span {f ∈ MvPolynomial.vanishingIdeal ℂ (LogarithmicSupports m m' L e) | productCoeff R f}) (y : T'.X) :
    ∃ W : m.κ → T'.R, (∃ i, T'.ev y (W i) ≠ 0) ∧ ∃ s, ∀ i, T'.extendedDegree ((R + 1) * n) (W i) ∧ T'.ev ξ (W i) = s * hCrossIntegral m (L.l ξ) i ∧
      subringFilter D (hCrossIntegral m' ξ, T'.ev ξ (W i)) := by
  obtain ⟨f, ⟨f1, f2⟩, hNonzeroEval⟩ : ∃ f ∈ {f ∈ MvPolynomial.vanishingIdeal ℂ (LogarithmicSupports m m' L e) | productCoeff R f}, lineSpecialize (hCrossIntegral m' y) f ≠ 0 := by
    by_contra! z
    obtain ⟨f, p, q⟩ := exists_vanishing_nonzero m m' L k y
    exact q ((Ideal.span_le (I := RingHom.ker (lineSpecialize (hCrossIntegral m' y)))).2 z (h p))
  obtain ⟨δ, d1, f, p1, p2, hDegLe, hRel⟩ := coordinateSubmodule f2 hNonzeroEval
  obtain ⟨⟨j, hjCoord⟩, a, a0⟩ := And.intro (m'.exists_ev_ne_zero y) (L.cast_val_of_dvd ξ)
  have hEvalSmul : ∀ (s : ℂˣ) x, hCrossIntegral m' (s • x) = s.1 • hCrossIntegral m' x := fun s x => funext (ev_smul_z s x)
  have pm := fun a x => map_sparsePoly_eq_C_mul e _ (T'.ev x : T'.R →+* ℂ) (truncatedPoint m L a · x)
  have hEvalScale := fun a (s : ℂˣ) => (map_sparsePoly_eq_C_mul e _ (T'.ev (s • ξ) : T'.R →+* ℂ) fun i => ev_smul_of_homogeneous (dyadicScale m L a i) s ξ).trans (congrArg _
    ((one_mul _).symm.trans (map_sparsePoly_eq_C_mul e _ (T'.ev ξ : T'.R →+* ℂ) fun i => (one_mul _).symm).symm))
  have P0 := (pm a ξ).trans_ne (mul_ne_zero (C_ne_zero.2 a0) (content_ne_zero k (m.exists_ev_ne_zero _)))
  have c' := c.trans (Nat.le_add_right R 2)
  have hScaleChain := permutation_expansion_mono (productCoeff_pow ((c'.trans (ground_le_iterated_scale 8 _)).trans (ground_le_iterated_scale 8 _)) (boundedPoly_mul (c'.trans (ground_le_iterated_scale 8 _)) (productCoeff_pow c' (poly_bound_X (by omega) (.inl j))
    (e := R + 1 - δ) (by omega)) (permutation_expansion_mono p1 ((Nat.le_add_right R 2).trans (ground_le_iterated_scale 8 _))) ((Nat.le_add_left 2 R).trans (ground_le_iterated_scale 8 _)))
    (e := n) (((l'.trans (Nat.le_add_right R 2)).trans (ground_le_iterated_scale 8 _)).trans (ground_le_iterated_scale 8 _))) d
  obtain ⟨G, hGMap⟩ := (MvPolynomial.mem_range_map_iff_coeffs_subset (f := algebraMap AlgNumbers ℂ)).2 fun c q => by
    obtain ⟨μ, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 q
    obtain ⟨P, n, -, -, z⟩ := hScaleChain.2 μ
    exact ⟨⟨_, mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars Int.cast_injective ⟨P, n, z⟩)⟩, rfl⟩
  have hEvalG : ∀ x, (castMap2 m' G).map (T'.ev x : T'.R →+* ℂ) = (C (hCrossIntegral m' x j) ^ (R + 1 - δ) * lineSpecialize (hCrossIntegral m' x) f) ^ n := fun x => by
    rw [map_specializePoly_eq, hGMap]; simp [lineSpecialize]
  rw [← hGMap] at hScaleChain
  have coordWeight := dvd_pow_of_roots_subset P0 (n := n) (natDegree_map_le.trans (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (l i)))
    (g := C (hCrossIntegral m' ξ j) ^ (R + 1 - δ) * lineSpecialize (hCrossIntegral m' ξ) f) fun t z => by
      rw [eval_mul, hRel _ t fun s s0 => ?_, mul_zero]
      obtain ⟨b, exists_injective_family_of_distinct_fibers⟩ := L.cast_val_of_dvd (Units.mk0 s s0 • ξ)
      have := congrArg (eval t) ((pm b _).symm.trans (hEvalScale b (.mk0 s s0)))
      rw [pm, eval_mul, eval_C, mul_eq_zero_iff_left a0] at z
      simp only [pm, eval_mul, eval_C, z, mul_zero, mul_eq_zero_iff_left exists_injective_family_of_distinct_fibers] at this
      exact (congrArg (fun u => (lineSpecialize u _).eval t) (hEvalSmul (.mk0 s s0) ξ)).symm.trans ((mem_integer m m' L e).1 f1 _ t this)
  rw [← hEvalG] at coordWeight
  choose H hPolyEq5 using fun i => kroneckerHom T'.Ω g coordWeight (e i)
  simp only [coeff_sparsePoly _ k] at hPolyEq5
  obtain ⟨h, coordWeight⟩ := coordWeight
  have hMapMul := fun i x => (Polynomial.map_mul _).symm.trans ((congrArg (Polynomial.map (T'.ev x : T'.R →+* ℂ)) (hPolyEq5 i).symm).trans
    ((Polynomial.map_mul _).trans (congrArg (· * _) (map_C _))))
  have hx : ∀ i μ, T'.ev ξ ((H i).coeff μ) = T'.ev ξ (L.lam a (m.z i)) * h.coeff μ := fun i μ => (coeff_map (T'.ev ξ : T'.R →+* ℂ) μ).symm.trans
    ((congrArg (coeff · μ) (mul_left_cancel₀ P0 ((hMapMul i ξ).trans ((congrArg _ coordWeight).trans (mul_left_comm _ _ _))))).trans (coeff_C_mul _))
  have hNonzero := (hEvalG y).trans_ne (pow_ne_zero n (mul_ne_zero (pow_ne_zero _ (C_ne_zero.2 hjCoord)) p2))
  obtain ⟨i, μ, n0⟩ : ∃ i μ, T'.ev y ((H i).coeff μ) ≠ 0 := by
    by_contra! z
    rw [show castMap2 m' G = ∑ i, X ^ e i * H i from mul_left_cancel₀ (a := polyOfCoeffs7 e fun i => L.lam a (m.z i)) (fun z => P0 (by rw [z, Polynomial.map_zero])) (by
      simp only [Finset.mul_sum, mul_left_comm _ (X ^ _), ← hPolyEq5]
      simp only [polyOfCoeffs7, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, mul_assoc, mul_left_comm]), Polynomial.map_sum] at hNonzero
    exact hNonzero (Finset.sum_eq_zero fun i _ => (Polynomial.map_mul _).trans (mul_eq_zero_of_right _ (Polynomial.ext fun μ => (coeff_map _ μ).trans (z i μ))))
  have h0 := right_ne_zero_of_mul ((hx i μ).symm.trans_ne fun z => n0 (by rw [g (z.trans (map_zero _).symm), map_zero]))
  refine ⟨fun i => (H i).coeff μ, ⟨i, n0⟩, L.s a ξ * h.coeff μ, fun i => ⟨weightedHomogeneous_of_scaling g fun s => ?_, by rw [hx, truncatedPoint]; ring, ?_⟩⟩
  · have : (H i).map (T'.ev (s • ξ) : T'.R →+* ℂ) = C (s.1 ^ ((R + 1) * n)) * (H i).map (T'.ev ξ : T'.R →+* ℂ) :=
      mul_left_cancel₀ ((hEvalScale a s).trans_ne (mul_ne_zero (C_ne_zero.2 (pow_ne_zero _ s.ne_zero)) P0)) (by
        rw [hMapMul, hEvalScale, mul_mul_mul_comm, hMapMul, hEvalG, hEvalG, hEvalSmul, hDegLe, ← Nat.sub_add_cancel (d1.trans (R.le_add_right 1))]
        simp only [RingHom.coe_coe, ev_smul_of_homogeneous (dyadicScale m L a i), Pi.smul_apply, smul_eq_mul, map_mul, map_pow, Nat.add_sub_cancel]; ring)
    exact (coeff_map (T'.ev _ : T'.R →+* ℂ) μ).symm.trans ((congrArg (coeff · μ) this).trans ((coeff_C_mul _).trans (congrArg _ (coeff_map _ μ))))
  · have := factor_coeff_product_mem hScaleChain ((map_specializePoly_eq m' G ξ).symm.trans_ne (coordWeight.trans_ne (mul_ne_zero P0 fun z => h0 (by rw [z, coeff_zero])))) (coordWeight.symm.trans (map_specializePoly_eq m' G ξ))
      ((l i).trans (((((l'.trans (Nat.le_add_right R 2)).trans (ground_le_iterated_scale 8 _)).trans (ground_le_iterated_scale 8 _)).trans (ground_le_iterated_scale 8 _)).trans d)) h0
    rwa [coeff_map, coeff_sparsePoly _ k, RingHom.coe_coe, ← hx] at this
omit k
theorem mk (g : GeneralPosition2 ξ) {N b : ℕ} (exists_injective_family_of_distinct_fibers : 0 < b) (W : Fin N → m.κ → T'.R) (h : ∀ a, ∃ s, ∀ i, T'.extendedDegree b (W a i) ∧ T'.ev ξ (W a i) = s * hCrossIntegral m (L.l ξ) i)
    (c : ∀ y, ∃ a i, T'.ev y (W a i) ≠ 0) : ∃ L' : RationalPeriodMap T T', L'.l = L.l ∧ L'.b = b ∧ L'.N = N ∧ ∀ a i, ∃ a', W a' i = L'.lam a (m.z i) := by
  choose s h using h
  choose ι n0 using fun y => m.exists_ev_ne_zero (L.l y)
  choose α a0 using L.cast_val_of_dvd
  let Λ (a) : T.R →ₐ[AlgNumbers] ℂ := (eval₂AlgHom (T.ev (L.l ξ)) (s a) fun _ => .all _ _).comp T.indicatorWeight
  have ev : ∀ a j f, T.extendedDegree j f → Λ a f = s a ^ j * T.ev (L.l ξ) f := fun a j f d =>
    (congrArg (eval₂ _ _) (torusCoaction_homogeneous d)).trans ((eval₂_monomial _ _).trans (mul_comm _ _))
  have hLamEval : ∀ a i, Λ a (m.z i) = T'.ev ξ (W a i) := fun a i => by rw [ev a 1 _ (m.hOneLeZ2 i), (h a i).2, pow_one]; rfl
  have id : ∀ a j f, T.extendedDegree j f → ∀ u i, T'.ev ξ (L.lam u (m.z i) ^ j) * Λ a f = T'.ev ξ (W a i ^ j * L.lam u f) := fun a j f d u i => by
    rw [ev a j f d, map_mul, map_pow, map_pow, truncatedPoint, (h a i).2, (L.ev.2 u j f d).2]; ring
  have hEvalNeZero : ∀ y j, T'.ev y (L.lam (α y) (m.z (ι y)) ^ j) ≠ 0 := fun y j => by rw [map_pow, truncatedPoint]; exact pow_ne_zero _ (mul_ne_zero (a0 y) (n0 y))
  let ψ := (AlgEquiv.ofInjective (T'.ev ξ) g).symm
  have hEvalPsi : ∀ u, T'.ev ξ (ψ u) = u := fun u => congrArg Subtype.val (ψ.symm_apply_apply u)
  have r : ∀ a f, Λ a f ∈ (T'.ev ξ).range := fun a f => by
    have u : ∀ f ∈ m.A ⊤ ⊤, Λ a f ∈ (T'.ev ξ).range := m.aLeM (S := ((T'.ev ξ).range.comap (Λ a)).toSubring)
      (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => ⟨_, (hLamEval a i).symm⟩
    obtain ⟨n, f, d, rfl⟩ := T.inducedMap f
    letI := (T'.ev ξ).toRingHom.toAlgebra
    refine map_sum (Λ a) _ _ ▸ sum_mem fun j _ => ?_
    obtain ⟨P, p, q⟩ := (m.isIntegral_over_A_top (f j)).map_of_comp_eq (ψ.toAlgHom.toRingHom.comp
      (((Λ a).toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict (T'.ev ξ).range fun f => u f f.2)) (Λ a).toRingHom (RingHom.ext fun f => hEvalPsi ⟨_, u f f.2⟩)
    obtain ⟨v, z⟩ := AdmissibleData3.dvd_of_scaleRoots_eval_zero (.id _) p (fun z => hEvalNeZero ξ j ((congrArg _ z).trans (map_zero _))) (g ((eval₂_at_apply (T'.ev ξ).toRingHom _).symm.trans
      ((eval₂_congr rfl (id a j _ (d j) _ _).symm rfl).trans ((scaleRoots_eval₂_mul _ _ _).trans ((mul_eq_zero_of_right _ q).trans (map_zero _).symm)))))
    exact ⟨v, mul_left_cancel₀ (hEvalNeZero ξ j) ((map_mul _ _ _).symm.trans ((congrArg _ z).symm.trans (id a j _ (d j) _ _).symm))⟩
  obtain ⟨l, el⟩ : ∃ l : Fin N → T.R →ₐ[AlgNumbers] T'.R, ∀ a f, T'.ev ξ (l a f) = Λ a f :=
    ⟨fun a => ψ.toAlgHom.comp ((Λ a).codRestrict _ (r a)), fun a f => hEvalPsi _⟩
  replace id := fun a j f d u i x => (map_mul _ _ _).symm.trans (congrArg (T'.ev x) (g ((map_mul _ _ _).trans ((congrArg _ (el a f)).trans (id a j f d u i)))))
  have hEvalL : ∀ a j f, T.extendedDegree j f → ∀ y, T'.ev y (l a f) = (T'.ev y (W a (ι y)) / hCrossIntegral m (L.l y) (ι y)) ^ j * T.ev (L.l y) f := fun a j f d y =>
    mul_left_cancel₀ (hEvalNeZero y j) (by
      rw [id a j f d, map_mul, map_pow, map_pow, truncatedPoint, (L.ev.2 _ j f d).2, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, mul_assoc (L.s _ _),
        mul_div_cancel₀ (b := hCrossIntegral m (L.l y) (ι y)) _ (n0 y), mul_comm (L.s _ _)])
  have hCancel := fun a i => g ((el a _).trans (hLamEval a i))
  refine ⟨⟨L.l, N, l, _, b, ⟨exists_injective_family_of_distinct_fibers, fun a j f d => ⟨weightedHomogeneous_of_scaling g fun t => mul_left_cancel₀ ((ev_smul_of_homogeneous (extended_degree_pow (dyadicScale m L _ _) j) t ξ).trans_ne
    (mul_ne_zero (pow_ne_zero _ t.ne_zero) (hEvalNeZero ξ j))) ?_, hEvalL a j f d⟩⟩, fun y => (c y).imp fun a ⟨i, n⟩ z => n ?_⟩, rfl, rfl, rfl, fun a i => ⟨a, (hCancel a i).symm⟩⟩
  · rw [id a j f d, ev_smul_of_homogeneous (degree_mul4 (extended_degree_pow (h a _).1 j) (L.ev.2 _ j f d).1), ev_smul_of_homogeneous (extended_degree_pow (dyadicScale m L _ _) j), mul_mul_mul_comm, id a j f d, add_comm, pow_add]
  · rw [← hCancel, hEvalL a 1 _ (m.hOneLeZ2 i), z, pow_one, zero_mul]
end PureShimuraBounds2.M.ThetaRatiosAndUnitValues
