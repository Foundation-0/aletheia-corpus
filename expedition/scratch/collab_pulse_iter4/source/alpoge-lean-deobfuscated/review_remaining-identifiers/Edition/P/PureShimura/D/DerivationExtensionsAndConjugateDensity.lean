/- Reading edition
Builds finite field extensions compatible with derivation integrality bounds, shows
derivations vanish on algebraic elements over constant subfields, factors a Jacobian
determinant, and finds small exceptional sets for conjugate bounds.
-/

import P.PureShimura.L.LocalToGlobalHeightStatement
import P.PureShimura.D.DerivationsOnCoordinateFields
import P.PureShimura.A.AlgebraicDegreeTransitivity

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H.Y
open MvPolynomial W K MeasureTheory IntermediateField
open BoundedIntegralClosure (AlgebraicIntegers)
open Siegel2.F (AlgNumbers)

variable {e Q μ : ℕ} {t x : Fin e → ℂ} {δ : Fin e → Derivation ℚ ℂ ℂ}
theorem finiteDimensional_and_logDerivIntegral_adjoin (d : Dual t δ) (E : IntermediateField (codeBit_closed t) ℂ) [FiniteDimensional (codeBit_closed t) E] (l : SubdataAndModularForms.logDerivIntegral t δ μ E.toSubfield)
    {κ : Type} {y : κ → ℂ} (m : ∀ j, y j ∈ E) {f : ℂ} (r : firstRadius Q y f) :
    FiniteDimensional E E⟮f⟯ ∧ SubdataAndModularForms.logDerivIntegral t δ (μ * Q.factorial) E⟮f⟯.toSubfield := by
  obtain ⟨R, hRFirst, r1, r2, hREval⟩ := r
  obtain ⟨P, p1⟩ := (Polynomial.mem_lifts (f := algebraMap E ℂ) (R.map (eval y))).1
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, eval₂_mem (s := E) (f := RingHom.id ℂ) (fun μ _ =>
      E.algebraMap_mem ⟨_, le_sup_left (a := AlgNumbers) ((r2 n).2 μ)⟩) m⟩, (Polynomial.coeff_map (eval y) n).symm⟩)
  have p2 := (Polynomial.natDegree_map (algebraMap E ℂ)).symm.trans (congrArg _ p1)
  have z : P ≠ 0 := fun o => hRFirst (by rw [← p1, o, Polynomial.map_zero])
  have a : Polynomial.aeval f P = 0 := by rw [← Polynomial.eval_map_algebraMap, p1, Polynomial.eval_map, hREval]
  have i : IsIntegral E f := IsAlgebraic.isIntegral ⟨P, z, a⟩
  exact ⟨adjoin.finiteDimensional i, (ValuationDerivations.main5 e t δ d).2 E μ _ _ inferInstance (adjoin.finiteDimensional i) l (.inr
    (Nat.factorial_dvd_factorial ((adjoin.finrank i).trans_le ((Polynomial.natDegree_le_natDegree
      (minpoly.degree_le_of_ne_zero E f z a)).trans (p2.trans_le (Polynomial.natDegree_map_le.trans r1))))))⟩
theorem bigraded_power_criterion (d : Dual t δ) {r ν : ℕ} {b : Fin r → ℂ} {F : Subfield ℂ} (E : IntermediateField F ℂ) (hF : F = codeBit_closed t ⊔ .closure (.range b))
    (h : ∀ i, firstRadius Q t (b i)) (fd : FiniteDimensional F E) (g : IsGalois F E) (n : Module.finrank F E ∣ ν) : ∃ E' : IntermediateField (codeBit_closed t) ℂ,
      FiniteDimensional (codeBit_closed t) E' ∧ (∀ a ∈ E, a ∈ E') ∧ SubdataAndModularForms.logDerivIntegral t δ (Q.factorial ^ r * ν) E'.toSubfield := by
  have k : ∀ s : Finset (Fin r), ∃ G : IntermediateField (codeBit_closed t) ℂ, FiniteDimensional (codeBit_closed t) G ∧ G.toSubfield ≤ F ∧
      (∀ p ∈ s, b p ∈ G) ∧ SubdataAndModularForms.logDerivIntegral t δ (Q.factorial ^ s.card) G.toSubfield := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have : (⊥ : IntermediateField (codeBit_closed t) ℂ).toSubfield ≤ codeBit_closed t := fun _ v => (mem_bot.1 v).elim fun a y => y ▸ a.2
      exact ⟨⊥, inferInstance, this.trans (le_sup_left.trans hF.ge), nofun, fun O o f v => (ValuationDerivations.main5 e t δ d).1 O o f (this v)⟩
    | insert p s v ih =>
      obtain ⟨G, _, f1, f2, hCombined3⟩ := ih
      obtain ⟨_, l⟩ := finiteDimensional_and_logDerivIntegral_adjoin d G hCombined3 (fun j => G.algebraMap_mem ⟨t j, le_sup_right (a := AlgNumbers) (Subfield.subset_closure ⟨j, rfl⟩)⟩) (h p)
      exact ⟨G⟮b p⟯.restrictScalars _, FiniteDimensional.trans (codeBit_closed t) G G⟮b p⟯, Subfield.closure_le.2
        (Set.union_subset (Set.range_subset_iff.2 fun a => f1 a.2) (Set.singleton_subset_iff.2 (hF.ge (le_sup_right (a := codeBit_closed t)
          (Subfield.subset_closure ⟨p, rfl⟩))))), (Finset.forall_mem_insert _ _ _).2 ⟨mem_adjoin_simple_self G _, fun p' v' =>
            G⟮b p⟯.algebraMap_mem ⟨_, f2 p' v'⟩⟩, by rw [Finset.card_insert_of_notMem v, pow_succ]; exact l⟩
  obtain ⟨G, fg, f1, f2, hCombined3⟩ := k Finset.univ
  obtain rfl : G.toSubfield = F := f1.antisymm (hF.trans_le (sup_le (fun a v => G.algebraMap_mem ⟨a, v⟩)
    (Subfield.closure_le.2 (Set.range_subset_iff.2 fun p => f2 p (Finset.mem_univ p)))))
  rw [Finset.card_fin] at hCombined3
  have tr : ∀ E : IntermediateField G ℂ, FiniteDimensional G E → FiniteDimensional (codeBit_closed t) (E.restrictScalars (codeBit_closed t)) := fun E _ =>
    FiniteDimensional.trans (codeBit_closed t) G E
  exact ⟨_, tr E fd, fun _ => id, (ValuationDerivations.main5 e t δ d).2 G _ _ E fg fd hCombined3 (.inl ⟨g, n⟩)⟩
theorem map_filter_compl (d : Derivation ℚ ℂ ℂ) (K : Subfield ℂ) (h : ∀ a ∈ K, d a = 0) {r : ℂ} (a : IsAlgebraic K r) : d r = 0 := by
  have := (Derivation.mk' (R := K) ⟨⟨d, map_add d⟩, fun c z => (d.leibniz c z).trans (by rw [h _ c.2, smul_zero, add_zero]; rfl)⟩
    d.leibniz).comp_aeval_eq r (minpoly K r)
  rw [minpoly.aeval, map_zero, smul_eq_mul, zero_eq_mul] at this
  exact this.resolve_left ((minpoly.irreducible a.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K r))
theorem degree_blockSum_ge {q : Fin e → MvPolynomial (Fin e) AlgebraicIntegers} (h : ∀ j, evalAlgebraic x (q j) ≠ 0 ∧ ∀ i, j < i → (q j).degreeOf i = 0) {f} (r : IsRootTuple q x f) :
    ∃ ε : ℤ, |ε| ≤ 1 ∧ (Matrix.of fun i j => δ i (x j)).det = ε * ((∏ j, f j) * logDerivMatrixDet δ f) := by
  have hNeZero : ∀ j, f j ≠ 0 := fun j z => (h j).1 (by simpa [z] using r j)
  rw [logDerivMatrixDet, ← Matrix.det_mul_row]
  simp only [Matrix.of_apply, mul_div_cancel₀ _ (hNeZero _)]
  generalize hM : (Matrix.of fun i j => δ i (x j)) = M
  rcases eq_or_ne M.det 0 with z | z
  · exact ⟨0, by simp, by simp [z]⟩
  have k : ∀ k j, j ≤ k → (M⁻¹ * Matrix.of fun i j => δ i (f j)) k j = -(1 : Matrix _ _ ℂ) k j := fun k j l => by
    have s : ∀ a, (∑ i, M⁻¹ k i • δ i) a = ∑ i, M⁻¹ k i * δ i a := fun a =>
      (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := ℂ) (M := ℂ)) _ _) a).trans (Finset.sum_apply _ _ _)
    have s' : ∀ i, (∑ i, M⁻¹ k i • δ i) (x i) = (1 : Matrix _ _ ℂ) k i := fun i => by
      rw [s, ← M.nonsing_inv_mul z.isUnit, Matrix.mul_apply, ← hM]; rfl
    refine (s _).symm.trans ?_
    generalize ∑ i, M⁻¹ k i • δ i = d at s'
    let K : Subfield ℂ :=
      { d.toLinearMap.toAddMonoidHom.ker with
        one_mem' := d.map_one_eq_zero
        mul_mem' := fun {a b} (u : d a = 0) (v : d b = 0) => show d _ = 0 by rw [d.leibniz, u, v, smul_zero, smul_zero, add_zero]
        inv_mem' := fun a (u : d a = 0) => show d _ = 0 by rw [d.leibniz_inv, u, smul_zero] }
    let P : Polynomial K := eval₂ (Polynomial.C.comp (AlgebraicIntegers.subtype.codRestrict K fun c => map_filter_compl d K (fun _ => id)
      (IsIntegral.tower_top (R := ℤ) c.2).isAlgebraic)) (fun i => if v : i < j then .C ⟨x i, (s' i).trans
        (Matrix.one_apply_ne (v.trans_le l).ne')⟩ else .X) (q j)
    have p : ∀ a, Polynomial.aeval (x j + a) P = evalAlgebraic (x + Pi.single j a) (q j) := fun a =>
      (eval₂_comp_left (Polynomial.aeval (x j + a) : Polynomial K →ₐ[K] ℂ).toRingHom _ _ _).trans (eval₂Hom_congr'
        (RingHom.ext fun c => Polynomial.aeval_C _ _) (fun i v _ => by
          rcases (not_lt.1 fun y => mem_vars_iff_degreeOf_ne_zero.1 v ((h j).2 i y)).eq_or_lt with rfl | y
          · simp
          · simp [y, y.ne]; rfl) rfl)
    have := map_filter_compl d K (fun _ => id) ⟨P, fun y => (h j).1 (by simpa [y] using (p 0).symm), (p _).trans (r j)⟩
    rwa [map_add, s', add_comm, add_eq_zero_iff_eq_neg] at this
  have := Matrix.det_of_upperTriangular (M := M⁻¹ * Matrix.of fun i j => δ i (f j)) fun i j (l : j < i) => by
    rw [k i j l.le, Matrix.one_apply_ne l.ne', neg_zero]
  simp only [k _ _ le_rfl, Matrix.one_apply_eq, Fin.prod_const, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    inv_mul_eq_iff_eq_mul₀ z] at this
  exact ⟨(-1) ^ e, by simp, by rw [this]; push_cast; rw [mul_left_comm, ← mul_pow]; simp⟩
theorem exists_small_exceptional_set {ι : Type} (s : Finset ι) {a : ι → ℂ} {L N : ℕ} {C : ℝ} (n : s.card ≤ N) (h : ∀ i ∈ s, IsMaximalFiber t (L * N) C (a i))
    (σ : ℂ ≃+* ℂ) : ∃ S : Set (Fin e → ℂ), L * volume S ≤ 1 ∧ ∀ φ : ℂ ≃+* ℂ, (∀ x ∈ AlgNumbers, φ x = σ x) → ‖φ ∘ t‖ ≤ 1 → φ ∘ t ∉ S →
      ∀ i ∈ s, ‖φ (a i)‖ ≤ C := by
  choose! S s1 s2 using fun i m => h i m σ
  refine ⟨⋃ i ∈ s, S i, ?_, fun φ u v w i m => s2 i m φ u v fun y => w (Set.mem_biUnion m y)⟩
  rcases s.eq_empty_or_nonempty with rfl | o
  · simp
  obtain ⟨i, m, l⟩ := s.exists_max_image (fun i => volume (S i)) o
  refine le_trans ?_ (s1 i m)
  rw [Nat.cast_mul, mul_assoc]
  gcongr
  refine (measure_biUnion_finset_le s S).trans ((Finset.sum_le_card_nsmul _ _ _ l).trans ?_)
  rw [nsmul_eq_mul]
  gcongr

theorem uniformPeriodBound_holds (ld : logDerivValencyBound) (tb : zeroTubeVolumeBound) : UniformPeriodBound := fun e => by
  classical
  obtain ⟨c₁, ar⟩ := LogDerivativeHeights.heights_bound ld tb e
  obtain ⟨c₂, rk⟩ := AlgebraicTransitivity.algebraic_transitivity e
  obtain ⟨c, hc⟩ := ((Place2.const e.factorial).mul ((((((Place2.identity5.add (.const 2)).pow c₂).add ((Place2.const 2).mul ((Place2.const e).mul
    ((Place2.const e).mul .identity5)))).add (.const 2)).pow c₁).pow e)).exists
  refine ⟨c, fun n Q Q₁ w ν B t x δ b F E₀ q g d hF hb fd hdFirst hdSecond h₀ dim => ?_⟩
  obtain ⟨E, _, m, l⟩ := bigraded_power_criterion d E₀ hF hb fd hdFirst hdSecond
  have h := fun j => And.intro (h₀ j).2.2.2.1 (And.intro (h₀ j).2.2.1 (h₀ j).2.2.2.2)
  have z : ∀ j, (shiftedPolynomial j (q j)).map (evalAlgebraic x) ≠ 0 := fun j y => (h j).2.1 ((shift_coeff_zero2 _ x).symm.trans (by rw [y, Polynomial.coeff_zero]))
  have hRootImpliesBound : ∀ j f, ((shiftedPolynomial j (q j)).map (evalAlgebraic x)).eval f = 0 → firstRadius Q x f := fun j f =>
    isAlgebraicOverCoords_of_poly (z j) (shiftedPolynomial_degree_le.1.trans (h j).1) fun n => (shiftedPolynomial_degree_le.2 n).trans (h j).1
  refine ⟨fun O o => ?_, fun σ => ?_⟩
  · obtain ⟨f, r, a⟩ := dim.1 O
    obtain ⟨ε, -, y⟩ := degree_blockSum_ge (δ := δ) (fun j => (h j).2) r
    have : (((Q.factorial ^ n * ν * Q.factorial : ℕ) : ℂ) • Matrix.of fun i j => δ i (f j) / f j).det ∈ O := by
      rw [Matrix.det_apply']
      exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => (finiteDimensional_and_logDerivIntegral_adjoin d E l (fun j => m _ (h₀ j).1)
        (hRootImpliesBound j _ ((shift_eval_eq _ _ _).trans (r j)))).2 O o _ (mem_adjoin_simple_self E _) _)
    rw [Matrix.det_smul, Fintype.card_fin] at this
    convert mul_mem (mul_mem a (pow_mem this w)) (pow_mem (intCast_mem O ε) w) using 1
    rw [y, logDerivMatrixDet]
    push_cast
    ring
  let R := Finset.univ.biUnion fun j => ((shiftedPolynomial j (q j)).map (evalAlgebraic x)).roots.toFinset
  refine (exists_small_exceptional_set (Finset.univ ×ˢ R) (a := fun i => δ i.1 i.2 / i.2) (N := e * (e * Q)) (by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Finset.card_biUnion_le_card_mul _ _ Q fun j _ => (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (shiftedPolynomial_degree_le.1.trans (h j).1)))).trans (by simp)))
    (fun i v => ar t δ _ _ _ _ d (rk _ t x (Q + Q₁) _ (fun j => isAlgebraicOverCoords_mono5 (h₀ j).2.1 le_add_self) ((Finset.mem_biUnion.1 (Finset.mem_product.1 v).2).elim fun j y =>
      isAlgebraicOverCoords_mono5 (hRootImpliesBound j _ (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 y.2))) le_self_add))) σ).imp fun S s => ⟨s.1, fun φ u v w' => ?_⟩
  obtain ⟨f, r, a⟩ := dim.2 φ
  obtain ⟨ε, e1, y⟩ := degree_blockSum_ge (δ := δ) (fun j => (h j).2) r
  have := Matrix.det_le (A := φ.toRingHom.mapMatrix (Matrix.of fun i j => δ i (f j) / f j)) (abv := NormedField.toAbsoluteValue ℂ)
    fun i j => s.2 φ u v w' (i, f j) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (z j)).2 ((shift_eval_eq _ _ _).trans (r j)))⟩⟩)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at this
  rw [y, show g * (ε * ((∏ j, f j) * logDerivMatrixDet δ f)) ^ w = g * (∏ j, f j) ^ w * (ε * logDerivMatrixDet δ f) ^ w by ring, map_mul, norm_mul, map_pow φ (_ * _),
    norm_pow, map_mul φ (ε : ℂ), norm_mul, map_intCast, Complex.norm_intCast, pow_mul]
  refine mul_le_mul a (pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast e1)).trans
    (this.trans (le_trans ?_ ((le_abs_self _).trans (hc (Q + Q₁) (by positivity)))))) w) (by positivity) (by positivity)
  have hQLeAdd : (Q : ℝ) ≤ Q + Q₁ := le_add_of_nonneg_right Q₁.cast_nonneg
  push_cast
  gcongr

end PureShimura2.ModelValuationsAndHeights.H.Y
