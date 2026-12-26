/- Reading edition
Relates iterated Frobenius-twisted matrix products to period data, showing powers of a
fixed element preserve the basepoint and level set, and that compatible lifts produce
positive-level conjugate bounds.
-/

import P.PureShimura.D.DerivationLiftsAndAdjointRelations
import P.PureShimura.P.PadicChartAndGaugeBasicLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.DualNumberAndFrobeniusLifts
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex PreservesIntegralityOnKernel BoxTagIndex SchemeClass)

theorem iterated_product_intertwine {n : ℕ} {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A] {x : R →+* A} {x' : R' →+* A} {φ φ' σ} {G G'} {Γ : SquareMatrix n A}
    (h : x.comp φ = RingHom.comp σ x) (h' : x'.comp φ' = σ.comp x') (c : Intertwining2 σ (G.map x) (G'.map x') Γ) (j : ℕ) :
    (iterate_shifted_ack_le φ' G' j).map x' * Γ = Γ.map (σ ^ j : A →+* A) * (iterate_shifted_ack_le φ G j).map x := by
  induction j with
  | zero => simp [iterate_shifted_ack_le, map_one4]
  | succ j ih =>
    have u : ∀ g : SquareMatrix n R, (g.map φ).map x = (g.map x).map σ := fun g => Matrix.ext fun i j => RingHom.congr_fun h _
    have u' : ∀ g : SquareMatrix n R', (g.map φ').map x' = (g.map x').map σ := fun g => Matrix.ext fun i j => RingHom.congr_fun h' _
    rw [iterate_shifted_ack_le, iterate_shifted_ack_le, Matrix.map_mul, Matrix.map_mul, u, u', mul_assoc, c, ← mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul, mul_assoc, pow_succ']
    rfl
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L N d k : ℕ} {α β : SquareMatrix D.n ℚ} {y y' : Vec2 D.n ℝ} {E E' : EnvironmentMatrix e}
  {κ κ' : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
theorem height_pow_of_coprime_integral (h : IsBoundedIsogeny D D (d * p ^ k) α) (c : d.Coprime p) (u : ∀ q, densityProperty q 1 (auxWidth p α)) (u' : ∀ q, densityProperty q 1 (auxWidth p α⁻¹)) : IsBoundedIsogeny D D (p ^ k) α := by
  have t : ∀ α : SquareMatrix D.n ℚ, (∃ A, Transfer4.queryKey A = ((d * p ^ k : ℕ) : ℚ) • α) → (∀ q, densityProperty q 1 (auxWidth p α)) → ∃ A, Transfer4.queryKey A = ((p ^ k : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ i => mem_all_valuation_iff_integral.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
    by_cases z : l = p
    · have e' : (p ^ k : ℕ) * α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast (Nat.pos_of_mul_pos_left (three_mul_pos_of_coprime c)).ne'), mul_comm, ← mul_assoc]
        exact_mod_cast (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · refine not_dvd_den_of_norm_le_one (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
      rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]
      exact mul_le_one₀ (norm_natCast_le_one5 _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := absoluteHeight_iff.1 h
  exact absoluteHeight_iff.2 ⟨pow_pos fact_prime.pos k, h1, h2, h3, t _ h4 u, t _ h5 u'⟩
theorem one_le_valuation_of_isUnit {a : e.w.V} (h : IsUnit a) : 1 ≤ e.v.ν a.1 := by
  obtain ⟨u, h⟩ := h.exists_right_inv
  have := congrArg (fun z : e.w.V => e.v.ν z.1) h
  simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
  exact this ▸ mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.hMemIff14 _).1 u.2)
theorem exists_congruence_element_of_same_point {a : LevelStructure2 e L} {ξ} (h : a.On2 ξ y E) (h' : a.On2 ξ y' E') : ∃ γ ∈ D.level2 L, E' * ratMatrixToComplex (castMap2 γ) = E :=
  let ⟨γ, g, _, u⟩ := ((a.fr _ _ _ h).2.2 _ _).1 h'; ⟨γ, g, complexCast_castInt γ ▸ u⟩
theorem hSqrtLe4 {A : Type} [CommRing A] (G : SquareMatrix e.s.N A) : weightOneMinor e.H e.μ G = (of fun i j : {c // e.s.w c = 2} => G i.1 j.1).det :=
  det_submatrix_equiv_self (Equiv.subtypeEquivRight fun i => by
    have := e.hH.2.2 i
    rw [Fin.ext_iff]
    show _ ↔ _ = 2
    omega) (of fun i j : {c // e.s.w c = 2} => G i.1 j.1)
theorem delta_pow_mem_levelSet (N : ℕ) : auxWidth p (e.δ ^ N) ∈ levelCongruenceSet D p 3 := by
  induction N with
  | zero => rw [pow_zero, adelic_map_one]; exact one_mem_levelSet
  | succ N u => rw [pow_succ, adelic_map_mul]; exact levelSet_mul_mem u (e.exists_iterated_contraction.bounded_equiv_of_indep_specialization.1.elim fun _ h => padic_mem_levelSet_of_pPower h e.exists_iterated_contraction.bounded_equiv_of_indep_specialization.2.2.1)
theorem delta_pow_fixes_basepoint (N : ℕ) : translateWitt (e.δ ^ N) D.y₀ = D.y₀ := by
  induction N with
  | zero => exact rational_action_one _
  | succ N u => rw [pow_succ, rational_action_mul, translate_basepoint_eq e.exists_iterated_contraction.bounded_equiv_of_indep_specialization.2.1, u]
variable (e) in
abbrev complexEmbedding2 : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem embed_frobenius_pow_comm (n : ℕ) (w) : complexEmbedding2 e ((e.frobeniusOnValuationRing ^ n) w) = (e.v.σ.toRingHom ^ n) (complexEmbedding2 e w) :=
  RingHom.congr_fun (comp_pow_eq_pow_comp (x := complexEmbedding2 e) (φ := e.frobeniusOnValuationRing) (σ := e.v.σ.toRingHom) (RingHom.ext fun w => e.hK.1 w.1) n) w
section
variable {a a' : LevelStructure2 e L} {ξ baseHom2 Γ}
theorem eq_of_scaled_period_eq (hBranch6 : PureShimura2.E.SourceSlot D) (o : a.On2 ξ y E) (h : (p : ℂ) ^ k • (E * ratMatrixToComplex α) = (p : ℂ) ^ k • (E * ratMatrixToComplex β)) : α = β := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => congrFun (hBranch6 (fun i => (α - β) i j) fun y' m => funext fun r => ?_) i)
  have := ((a.fr _ _ _ o).2.1.2.2.1 (permutationTags (countable_algebraicClosure_rat fun i => (α - β) i j))).1 (funext fun r => by
    simpa [mulVec, dotProduct, mul_apply, permutationTags, countable_algebraicClosure_rat, mul_sub, sub_eq_zero] using congrFun₂ (smul_right_injective _ (projection_zero_of_neg_eigenvector (K := ℂ) (p := p) k) h) r j) y' m
  rw [complexAdjoint, PureShimura2.L.ad_complexify] at this
  exact Complex.ofReal_eq_zero.1 ((Complex.ofRealHom.map_mulVec _ _ r).trans (congrFun this r))
theorem complex_rho_grade_one_blocks (hBranch6 : PureShimura2.E.SourceSlot D) (t : IsSplitGadget e N a a' κ α y ξ baseHom2 Γ) (t' : IsSplitGadget e N a a' κ' β y' ξ baseHom2 Γ) (o : PreservesIntegralityOnKernel e.w D β) : PreservesIntegralityOnKernel e.w D α := by
  obtain ⟨-, -, E, E', u, u', t⟩ := t
  obtain ⟨h, -, F, F', v, v', t'⟩ := t'
  obtain ⟨γ, g, rfl⟩ := exists_congruence_element_of_same_point u v
  obtain ⟨γ', g', rfl⟩ := exists_congruence_element_of_same_point v' u'
  rw [eq_of_scaled_period_eq (α := α) (β := castMap2 γ' * β * castMap2 γ) (k := 2 * N) hBranch6 u' (by
    rw [t, ← Matrix.mul_assoc, ← t', rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc])]
  exact renamingAway_mul (height_of_mem_congruence g) (renamingAway_mul h (renamingAway_of_primeToP ⟨1, Nat.coprime_one_left p, height_of_mem_congruence g'⟩) o) (renamingAway_of_primeToP ⟨1, Nat.coprime_one_left p, height_of_mem_congruence g⟩)
variable (output : boundedFiberWitnesses) {φ : a.R →+* a.R} (l : normProduct.Lift a φ) {x : a.R →+* e.W}
include output l
theorem comp_frobenius_and_symplectic (K : Witness.KeyAssumptions p e.H e.μ ⊤) (m : a ∈ e.𝒜 L) (f : normProduct.isWeightTriangular (e.Φ a φ)) (h : ∀ G, IsLiftedFrobeniusMatrix e a e.frobeniusOnValuationRing x G → isWeightTriangular e.H e.μ G) :
    x.comp φ = e.frobeniusOnValuationRing.comp x ∧ IsLiftedFrobeniusMatrix e a e.frobeniusOnValuationRing x ((e.Φ a φ).map x) := by
  obtain ⟨-, P, -, hProp7, -⟩ := output.2 p e.toLoc
  have o := Witness.selectedChart_withinBounds e m l
  have d := Witness.dividedPowerCond_span_prime K.hp.1 K.hp.2 P
  have q := Witness.frobeniusLift_comp_congr_mod_p (x := x) l hProp7
  obtain ⟨⟨Y, t, -⟩, -⟩ := K.ty _ _ _ o _ _ _ _ _ d q
  obtain ⟨g, hGMem, eg⟩ := o.wn
  have r := K.torsion_card_eq_of_base_change o d q t (weightLowerTriangular_of_mul_right (isWeightTriangular_map (triangular_iff.1 f) x) (by
    rw [show e.Φ a φ = _ from eg, Matrix.map_mul, pScaling_map, det_mul, hCofWeight, det_diagonal]
    exact (IsRegular.prod fun _ _ => P.1.pow _).mul (bounded_det2 (map_ringHom2 hGMem x)).isRegular) (h _ ⟨φ, l, Y, t, rfl⟩))
  exact ⟨r, φ, l, 1, r ▸ K.one2 o d _, (one_mul _).symm⟩
theorem exists_fixed_of_contracting (h : x.comp φ = e.frobeniusOnValuationRing.comp x) : ∃ n, 0 < n ∧ ∀ r, (e.frobeniusOnValuationRing ^ n) (x r) = x r := by
  obtain ⟨-, P, -, -, hPSpec, -⟩ := output.2 p e.toLoc
  obtain ⟨f, intervalProjection2, -⟩ := a.intervalProjection2
  obtain ⟨n, n0, u⟩ := exists_pow_periodic _ (pIdeal p e.W) f intervalProjection2 x (IsPrimrecBoundedIndex.span_le_comap x) e.frobeniusOnValuationRing (IsPrimrecBoundedIndex.span_le_comap _) fun w => by
    obtain ⟨b, hb, l⟩ := (e.hK.2 w.1.1).1 w.1.2 1 one_pos
    obtain ⟨n, n0, hn⟩ := exists_pow_fix_primeToP_cyclotomic e.v.σ.toRingHom fact_prime hb
    have ν : ∀ n c, e.v.ν ((e.v.σ.toRingHom ^ n) c) = e.v.ν c := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n u => exact fun c => pow_succ e.v.σ.toRingHom n ▸ (u _).trans (e.v.fr c).1
    refine ⟨n, n0, by_contra fun k => (one_le_valuation_of_isUnit ((isUnit_of_not_p_dvd P (exists_rat_point_near output _).2.2.1 (mt Ideal.mem_span_singleton.2 k)).map e.ι)).not_gt ?_⟩
    show e.v.ν (complexEmbedding2 e _) < 1
    rw [map_sub, embed_frobenius_pow_comm, ← sub_add_sub_cancel _ b]
    nth_rw 1 [← hn]
    exact (e.v.add7 _ _).trans_lt (max_lt (by rwa [← map_sub, ν]) (by rwa [e.v.ν.map_sub]))
  have := P.2
  exact ⟨n, n0, RingHom.congr_fun (torsion_card_eq_of_base_change fact_prime hPSpec l (x := (e.frobeniusOnValuationRing ^ n).comp x) (by
    rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, ← RingHom.comp_assoc, ← RingHom.mul_def, ← RingHom.mul_def, pow_mul_comm']) h
    fun r => Ideal.mem_span_singleton.1 (u r))⟩
end
variable {a a' : LevelStructure2 e 3} {φ : a.R →+* a.R} (h3 : 3 < p) (hδ : IsBoundedIsogeny D D p e.δ ∧ PreservesIntegralityOnKernel e.w D e.δ) (m : a ∈ e.𝒜 3) (l : normProduct.Lift a φ)
  (f : normProduct.isWeightTriangular (e.Φ a φ))
include h3 hδ m l f
theorem exists_iterate_height_transport (o : Prop) (c : d.Coprime p) (N : ℕ) : ∀ x β E, (o → IsBoundedIsogeny D D d β) → a.On2 x (translateWitt β D.y₀) E → ∃ α β' E', IsBoundedIsogeny D D (p ^ N) α ∧
    auxWidth p α ∈ levelCongruenceSet D p 3 ∧ (o → IsBoundedIsogeny D D d β') ∧ α * β = β' * e.δ ^ N ∧ a.On2 (x.comp (φ ^ N)) (translateWitt α (translateWitt β D.y₀)) E' ∧
    (p : ℂ) ^ N • (E' * ratMatrixToComplex α) = ((iterate_shifted_ack_le φ (e.Φ a φ) N).map x).map e.w.V.subtype * E := by
  induction N with
  | zero => exact fun x β E h u => ⟨1, β, E, absoluteHeight_self, pow_zero e.δ ▸ delta_pow_mem_levelSet 0, h, by simp, by rwa [rational_action_one], by
      rw [iterate_shifted_ack_le, map_one4, map_one4, rat_cast_single_one, pow_zero, one_smul, Matrix.mul_one, Matrix.one_mul]⟩
  | succ N ih =>
    intro x β E h u
    obtain ⟨γ, g, β₁, h₁, r, F, F', v, v', w⟩ : ∃ γ ∈ D.level2 3, ∃ β', (o → IsBoundedIsogeny D D d β') ∧ e.δ * castMap2 γ * β = β' * e.δ ∧
        normProduct.FieldInequalityAt a a p φ (e.Φ a φ) (e.δ * castMap2 γ) x (translateWitt β D.y₀) := by
      by_cases n : o
      · obtain ⟨γ, g, β', k⟩ := e.approxData.exists_congruence_height_bound a m φ d β x E l f c (h n) u
        exact ⟨γ, g, β', fun _ => k.1, k.2⟩
      · obtain ⟨γ, g, -, k⟩ := e.approxData.ord a m φ l f x _ E u
        exact ⟨γ, g, e.δ * castMap2 γ * β * e.δ⁻¹, fun z => (n z).elim, by rw [mul_assoc _ _ e.δ, admissible_inv_mul hδ.1, mul_one], k⟩
    obtain rfl := onChart_matrix_unique h3 dvd_rfl v u
    have t : translateWitt (e.δ * castMap2 γ) (translateWitt β D.y₀) = translateWitt β₁ D.y₀ := by rw [← rational_action_mul, r, rational_action_mul, translate_basepoint_eq e.exists_iterated_contraction.bounded_equiv_of_indep_specialization.2.1]
    obtain ⟨α, β', E', a1, a2, a3, hHead2, hMid2, hTail15⟩ := ih _ β₁ F' h₁ (t ▸ v')
    refine ⟨α * (e.δ * castMap2 γ), β', E', by simpa only [pow_succ, mul_one] using isogeny_trans a1 (isogeny_trans hδ.1 (height_of_mem_congruence g)), by
      rw [adelic_map_mul, adelic_map_mul]; exact levelSet_mul_mem a2 (levelSet_mul_mem (pow_one e.δ ▸ delta_pow_mem_levelSet 1) (levelSet_three_of_mem_closure h3 (mem_closure_of_mem_level3 g))), a3,
      by rw [mul_assoc, r, ← mul_assoc, hHead2, mul_assoc, pow_succ], by rwa [rational_action_mul, t, pow_succ'], ?_⟩
    rw [rat_cast_int_matrix_mulVec, pow_succ', mul_smul, ← Matrix.mul_assoc, ← Matrix.smul_mul, hTail15, Matrix.mul_assoc, ← Matrix.mul_smul, w, iterate_shifted_ack_le,
      Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
    rfl
omit h3 hδ m l f in
theorem map_inl_coordinateEval (G : SquareMatrix e.s.N a.R) {ξ} {baseHom2 : a'.R →+* e.w.V} {Γ} : (G.map fun r => .X (.inl r)).map (coordinateEval e.ι ξ baseHom2 Γ) = G.map ξ :=
  Matrix.ext fun _ _ => coordinateEval_X_inl ..
theorem compatible_lift_of_tagged_point {ξ baseHom2 Γ} (g : congruentModAwayFromP 3 κ (auxWidth p 1)) (o : IsInvariantFamily e N α y) (t : IsSplitGadget e N a a' κ α y ξ baseHom2 Γ) : HasCompatibleGaloisLift k (SchemeClass e.w D 3 N False 1) MvPolynomial.C
    (fun r => .X (.inl ((φ ^ N) r))) (fun r => .X (.inr (.inl r))) ((p : LatticeModel.IsTranslationBound e a a') ^ N • (iterate_shifted_ack_le φ (e.Φ a φ) N).map fun r => .X (.inl r))
    ((p : LatticeModel.IsTranslationBound e a a') ^ k • genericMatrix2 a a') (coordinateEval e.ι ξ baseHom2 Γ) := by
  obtain ⟨d, β, β', τ, -, cd, b, b', rfl, -, hτ, -, -, r⟩ := o
  obtain ⟨t1, t2, E, E', o, o', t⟩ := t
  obtain ⟨α₁, β₁, F, a1, a2, a3, hHead2, hMid2, hTail15⟩ := exists_iterate_height_transport h3 hδ m l f True cd N ξ β E (fun _ => b) o
  have hk := isogeny_trans (isogeny_trans b' hτ) (admissible_inv (a3 trivial))
  have q : β' * τ * β₁⁻¹ * α₁ = α := by
    rw [← mul_one α, ← mul_one α₁, ← admissible_mul_inv b, ← mul_assoc α, ← mul_assoc α₁, r, hHead2, mul_assoc β₁, mul_assoc _ β₁⁻¹, ← mul_assoc β₁⁻¹,
      admissible_inv_mul (a3 trivial), one_mul, ← mul_assoc, ← mul_assoc]
  generalize β' * τ * β₁⁻¹ = θ at q hk
  subst q
  have hGResult := padic_mem_levelSet_of_pPower t1 (eqv_of_congr three_pos (sameValueAt_trans t2 g))
  rw [adelic_map_mul] at hGResult
  replace hGResult := mem_level_of_mul_mem h3 a2 hGResult
  have hKAux := levelSet_inv_mem h3 hGResult
  rw [padic_inv_eq_of_admissible hk] at hKAux
  rw [mul_right_comm] at hk
  have u := det_unit_and_eq_inv_mul_vec hMid2 a1 hTail15
  rw [rational_action_mul] at o'
  rw [two_mul, pow_add, rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc] at t
  have w := (smul_mul_smul_comm ((p : ℂ) ^ k / p ^ N) _ ((p : ℂ) ^ N) _).trans
    (congrArg₂ (· • ·) (div_mul_cancel₀ _ (projection_zero_of_neg_eigenvector N)) (nonsing_inv_mul_cancel_right _ (Γ.map e.w.V.subtype) u))
  refine ⟨coordinateEval_comp_C .., θ, ⟨height_pow_of_coprime_integral hk (cd.mul_left cd) (fun _ => entry_bound_one_of_mem_levelSet hGResult) fun _ => entry_bound_one_of_mem_levelSet hKAux, eqv_of_congr three_pos ?_, False.elim⟩,
    ξ.comp (φ ^ N), baseHom2, _, F, E', _, funext fun r => (coordinateEval_X_inl e.ι ξ baseHom2 Γ _).symm, funext fun r => (coordinateEval_X_inr_inl e.ι ξ baseHom2 Γ r).symm, hMid2, o',
    (smul_mul_eq_iff_of_inv (projection_zero_of_neg_eigenvector N) (projection_zero_of_neg_eigenvector k) (ratMatrix_mul_inv_of_isogeny a1) hTail15 w).2 t, ?_⟩
  · rw [adelic_map_one]; exact hGResult.2.1
  · rw [map_pow_smul, map_pow_smul, map_pow_smul, map_pow_smul, genericMatrix_map_coordinateEval, map_inl_coordinateEval, w]
variable (hBranch6 : PureShimura2.E.SourceSlot D) (m' : a' ∈ e.𝒜 3)
include hBranch6 m'
theorem complex_rho_grade_two_blocks {ξ baseHom2 Γ} (g : congruentModAwayFromP 3 κ (auxWidth p 1)) (t : IsSplitGadget e N a a' κ α (translateWitt 1 D.y₀) ξ baseHom2 Γ) (h : ∀ f, (∀ α y ζ ζ' Γ', IsInvariantFamily e N α y →
    IsSplitGadget e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ baseHom2 Γ f = 0) : IsBoundedIsogeny D D (p ^ N) (α * (e.δ ^ N)⁻¹) := by
  have c1 := Nat.coprime_one_left p
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ : ∃ (B : Type) (_ : CommRing B), ∃ ι ι' ω ζ k c, BoxTagIndex a a' (SchemeClass e.w D 3 N False 1) B ι ι' ω ζ k c :=
    e.approxData.tg 1 c1 a m a' m' N False 1
  obtain ⟨-, β, u, x, x', y, F, F', c', h1, h2, o, o', hFCond, hFPrimeCond⟩ := compatible_lift_of_vanishing_condition T (coordinateEval e.ι ξ baseHom2 Γ) (coordinateEval_comp_C e.ι ξ baseHom2 Γ) fun f' u =>
    h f' fun α y ξ baseHom2 Γ o t => u _ (compatible_lift_of_tagged_point h3 hδ m l f g o t)
  obtain rfl : x = ξ.comp (φ ^ N) := RingHom.ext fun r => (congrFun h1 r).trans (coordinateEval_X_inl ..)
  obtain rfl : x' = baseHom2 := RingHom.ext fun r => (congrFun h2 r).trans (coordinateEval_X_inr_inl ..)
  obtain ⟨-, -, E, E', v, v', t⟩ := t
  obtain ⟨α₁, β₁, F₁, a1, -, a3, hHead2, hMid2, hTail15⟩ := exists_iterate_height_transport h3 hδ m l f True c1 N ξ 1 E (fun _ => absoluteHeight_self) v
  obtain ⟨γ, g, rfl⟩ := exists_congruence_element_of_same_point hMid2 o
  obtain ⟨γ', g', rfl⟩ := exists_congruence_element_of_same_point o' v'
  rw [map_pow_smul, map_pow_smul, map_pow_smul, map_pow_smul, genericMatrix_map_coordinateEval, map_inl_coordinateEval] at hFPrimeCond
  have := (smul_mul_eq_iff_of_inv (F := E' * ratMatrixToComplex (castMap2 γ' * β * castMap2 γ)) (projection_zero_of_neg_eigenvector N) (projection_zero_of_neg_eigenvector k) (ratMatrix_mul_inv_of_isogeny a1) hTail15 hFPrimeCond).1 (by
    rw [← Matrix.mul_assoc c', ← hFCond, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc])
  rw [← pow_add, ← two_mul, ← t, Matrix.mul_assoc, ← rat_cast_int_matrix_mulVec] at this
  rw [← eq_of_scaled_period_eq hBranch6 v' this, ← mul_one α₁, hHead2, ← mul_assoc, mul_assoc _ (e.δ ^ N), admissible_mul_inv (pow_height_and_renaming hδ.1 hδ.2 N).1, mul_one]
  simpa only [one_mul, mul_one] using isogeny_trans (isogeny_trans (isogeny_trans (height_of_mem_congruence g') u.1) (height_of_mem_congruence g)) (a3 trivial)
theorem hComp10 (output : boundedFiberWitnesses) {φ'} (l' : normProduct.Lift a' φ') (f' : normProduct.isWeightTriangular (e.Φ a' φ')) {x : a.R →+* e.W} {x' : a'.R →+* e.W} {Γ : MatrixGroup e}
    (t : IsSplitGadget e N a a' κ α (translateWitt 1 D.y₀) (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι)) (h : x.comp φ = e.frobeniusOnValuationRing.comp x) (h' : x'.comp φ' = e.frobeniusOnValuationRing.comp x')
    (c : Intertwining2 e.frobeniusOnValuationRing ((e.Φ a φ).map x) ((e.Φ a' φ').map x') Γ) : ∃ j, 0 < j ∧ IsBoundedIsogeny D D (p ^ j) (α * e.δ ^ j * α⁻¹) := by
  have c1 := Nat.coprime_one_left p
  obtain ⟨n, n0, hn⟩ := exists_fixed_of_contracting output l h
  have hc : upperHalf e N a a' κ (complexEmbedding2 e) ((complexEmbedding2 e).comp x) ((complexEmbedding2 e).comp x') (Γ.map (complexEmbedding2 e)) := fun f u =>
    (map_val9 e.w.V.subtype e.ι (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι) f).symm.trans (congrArg Subtype.val (u _ _ _ _ _ t))
  have al : ∀ i j, IsAlgebraic ((complexEmbedding2 e).comp x).range (complexEmbedding2 e (Γ i j)) := (curve_valuation_ratio_cases (M := 1) c1 m m' ℂ _ _ _ _ hc).2.1
  obtain ⟨j, hJCond, hj⟩ := exists_common_pos_of_additive (fun (s : Bool ⊕ _ × _) j => ∀ w ∈ s.elim (cond · (Set.range x) (Set.range x')) fun i => {Γ i.1 i.2},
      (e.frobeniusOnValuationRing ^ j) w = w) (Sum.rec (Bool.rec ((exists_fixed_of_contracting output l' h').imp fun _ u => ⟨u.1, Set.forall_mem_range.2 u.2⟩)
      ⟨n, n0, Set.forall_mem_range.2 hn⟩) fun i => by
    obtain ⟨s, s0, u⟩ := exists_pow_fixed (e.v.σ.toRingHom ^ n) (RingHom.injective _) Subtype.val_injective (RingHom.ext fun ⟨_, r, z⟩ => by
      subst z
      exact (embed_frobenius_pow_comm n (x r)).symm.trans (congrArg (complexEmbedding2 e) (hn r))) (al i.1 i.2)
    exact ⟨n * s, Nat.mul_pos n0 s0, fun _ z => z ▸ iota_injective2 e.toLoc (Subtype.ext ((embed_frobenius_pow_comm _ _).trans (pow_mul e.v.σ.toRingHom n s ▸ u)))⟩)
    fun _ b c u v w z => by rw [pow_add, RingHom.mul_def, RingHom.comp_apply, v w z, u w z]
  have i := congrArg (complexEmbedding2 e).mapMatrix (iterated_product_intertwine h h' c j)
  rw [show Γ.map (e.frobeniusOnValuationRing ^ j : _ →+* _) = Γ from Matrix.ext fun r s => hj (.inr (r, s)) _ rfl, map_mul, map_mul] at i
  obtain ⟨hα, -, E, E', v, v', t⟩ := t
  obtain ⟨α₁, β₁, F, -, a2, a3, hHead2, hMid2, hTail15⟩ := exists_iterate_height_transport h3 hδ m l f True c1 j _ 1 E (fun _ => absoluteHeight_self) v
  obtain ⟨α₂, -, F', hFPrimeSpec, -, -, -, hAlphaTwoAux, hAlphaTwoSpec⟩ := exists_iterate_height_transport h3 hδ m' l' f' False c1 j _ α E' False.elim (rational_action_one D.y₀ ▸ v')
  rw [RingHom.comp_assoc, comp_pow_eq_pow_comp h, show RingHom.comp _ x = x from RingHom.ext fun r => hj (.inl true) _ ⟨r, rfl⟩] at hMid2
  rw [RingHom.comp_assoc, comp_pow_eq_pow_comp h', show RingHom.comp _ x' = x' from RingHom.ext fun r => hj (.inl false) _ ⟨r, rfl⟩] at hAlphaTwoAux
  rw [mul_one] at hHead2
  subst hHead2
  obtain ⟨γ, g, rfl⟩ := exists_congruence_of_height (a3 trivial) c1 three_pos (finiteness_branch_of_auxiliary_results h3) (mem_level_of_mul_mem h3 (delta_pow_mem_levelSet j) (adelic_map_mul (p := p) β₁ _ ▸ a2))
  rw [rational_action_one, rational_action_mul, delta_pow_fixes_basepoint, mulVec_castInt_eq] at hMid2
  rw [rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, onChart_matrix_unique h3 dvd_rfl (chart_of_action g hMid2) (rational_action_one D.y₀ ▸ v)] at hTail15
  obtain ⟨γ', g', rfl⟩ := exists_congruence_element_of_same_point hAlphaTwoAux v'
  refine ⟨j, hJCond, ?_⟩
  rw [eq_of_scaled_period_eq (α := α * e.δ ^ j) (β := castMap2 γ' * α₂ * α) (k := j + 2 * N) hBranch6 v' ?_, mul_assoc, admissible_mul_inv hα, mul_one]
  · simpa only [one_mul] using isogeny_trans (height_of_mem_congruence g') hFPrimeSpec
  rw [pow_add, mul_smul, mul_smul, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, ← Matrix.smul_mul, t, Matrix.mul_assoc, ← Matrix.mul_smul, hTail15,
    smul_comm, ← Matrix.mul_assoc E', ← Matrix.mul_assoc E', ← Matrix.smul_mul, hAlphaTwoSpec, Matrix.mul_assoc, ← Matrix.mul_smul, t,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * E) i.symm
omit h3 hδ m l f hBranch6 m' in
theorem intervalGrading (output : boundedFiberWitnesses) (ty : UniqueFrobeniusLift) (nat : TransportNaturalUnderChartMaps) (hgZero2 : HasInvariantPlacementSize) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) (mem_roots_map_of_eval_eq_zero : ExistsRigidFrame) (quasiperiodic_lift_properties_of_inputs : QuasiperiodicLiftProperties) (algebraic_of_fiber_relation : scaledIntegralityTransitivity) : GoodReductionBound2 := fun D 𝒞 g s => by
  obtain ⟨c1, _, mem_roots_map_of_eval_eq_zero⟩ := mem_roots_map_of_eval_eq_zero D 𝒞 g s
  obtain ⟨c2, -, quasiperiodic_lift_properties_of_inputs⟩ := quasiperiodic_lift_properties_of_inputs D 𝒞 g s
  obtain ⟨finiteness_branch_of_auxiliary_results, -, algebraic_of_fiber_relation⟩ := algebraic_of_fiber_relation D 𝒞 g s
  obtain ⟨eWitness, -, K⟩ := toE (toP (Witness.codeBit_closed ty nat hgZero2)) D 𝒞 g s
  refine ⟨c1 + c2 + finiteness_branch_of_auxiliary_results + eWitness, by omega, fun p _ e u l N α hAlpha => ?_⟩
  have c := Nat.coprime_one_left p
  have one : SubmoduleModel D p 1 := ⟨1, c, absoluteHeight_self⟩
  replace K : Witness.KeyAssumptions p e.H e.μ ⊤ := K p e u (by omega)
  obtain ⟨E₀, ⟨F, -, -, intervalProjection2, -⟩, mem_roots_map_of_eval_eq_zero⟩ := mem_roots_map_of_eval_eq_zero p e u (by omega)
  replace quasiperiodic_lift_properties_of_inputs := quasiperiodic_lift_properties_of_inputs p e u (by omega) 1 c
  obtain ⟨ev, _, -, _, -, _, -, _, _, _, _, -, _, -, hα, -, _, _, o₁, hOrbitAux, -⟩ := id hAlpha
  replace algebraic_of_fiber_relation := algebraic_of_fiber_relation p e u (by omega) N α D.y₀ 1 1 α hAlpha one one (by simp) hα 1 c
  have hBranch6 := (model_bound_of_growth_and_coordinates D _ s e.hundred_le_lam).1
  obtain ⟨-, P, -, hProp7, -⟩ := output.2 p e.toLoc
  obtain ⟨a₀, m₀, x₀, F₀, u₀⟩ := e.approxData.cover 1 (translateWitt 1 D.y₀) c (by rw [rational_action_one]; exact inChart_of_onChart o₁)
  obtain ⟨φ₀, l₀⟩ := Witness.exists_frobeniusLift e m₀
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨E, o⟩, -, l, f⟩ := e.approxData.can _ a₀ m₀ φ₀ x₀ _ F₀ l₀ u₀ (e.approxData.hs _ a₀ m₀ φ₀ 1 1 x₀ F₀ l₀ c absoluteHeight_self u₀)
  obtain ⟨a₁, m₁, x₁, F₁, u₁⟩ := e.approxData.cover 1 (translateWitt α (translateWitt 1 D.y₀)) c (by rw [rational_action_one]; exact inChart_of_onChart hOrbitAux)
  obtain ⟨φ₁, l₁⟩ := Witness.exists_frobeniusLift e m₁
  obtain ⟨U, x, x', Γ, fa, z, -, -, rfl, -⟩ := algebraic_of_fiber_relation a m a₁ m₁ ξ x₁ E F₁ o u₁
  obtain ⟨a', m', -, -, baseHom2, φ', -, ⟨E', o'⟩, -, l', f'⟩ := e.approxData.can _ a₁ m₁ φ₁ _ _ F₁ l₁ u₁ (by
    rw [← hSqrtLe4, RingHom.comp_apply, ← weightMinor_map]
    exact ((quasiperiodic_lift_properties_of_inputs a m a₁ m₁ N _ U x x' Γ fa).2.2.2.1 φ₁ l₁).map _)
  obtain ⟨U, x, x', Γ, fa, z, hZCompJ, rfl, rfl, t⟩ := algebraic_of_fiber_relation a m a' m' ξ baseHom2 E E' o o'
  obtain ⟨extensionWitness, hExtensionCond, cm, -, off, -⟩ := quasiperiodic_lift_properties_of_inputs a m a' m' N _ U x x' Γ fa
  have hIotaCompZCompJ : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp hZCompJ
  obtain ⟨_, _, v, t'⟩ := off _ hIotaCompZCompJ
  obtain ⟨w, ε, k, hWCond, hEpsilonCond, -, hKSpec⟩ := mem_roots_map_of_eval_eq_zero 1 c a m 1 _ E one o
  obtain rfl : z.comp x = w := RingHom.ext fun r => iota_injective2 e.toLoc (RingHom.congr_fun k r)
  obtain ⟨h, b⟩ := comp_frobenius_and_symplectic output l K m f fun G b => lowerTriangular_of_commutesWithCalc hWCond.1 hEpsilonCond (diagonal_isWeightLowerTriangular _) (hKSpec G b)
  obtain ⟨h', b'⟩ := comp_frobenius_and_symplectic output l' K m' f' (x := z.comp x') fun G b' => weightLowerTriangular_of_mul_right (isWeightTriangular_map hExtensionCond z) (IsRegular.of_ne_zero fun n => by
    obtain ⟨t1, -, _, _, -, q, t⟩ := t
    exact (det_unit_and_eq_inv_mul_vec q t1 t).ne_zero (((complexEmbedding2 e).map_det (Γ.map z)).symm.trans (by rw [n, map_zero])))
    ((show G * _ = _ from cm _ _ z _ G P hProp7 b b') ▸ isWeightTriangular_mul (isWeightTriangular_map (isWeightTriangular_map hExtensionCond z) _) (isWeightTriangular_map (triangular_iff.1 f) _))
  exact ⟨complex_rho_grade_one_blocks hBranch6 t t' v, complex_rho_grade_two_blocks K.hp.2 intervalProjection2.del m l f hBranch6 m' (congruentMod_of_eqv fact_prime ev) t fun r k => by
    have := map_val9 (e.ι.comp z) U.j x x' Γ r
    rw [hIotaCompZCompJ] at this
    rw [← this, eq_zero_of_dvd_all_pow U.pad fun i => extensionWitness i r fun α y _ _ _ o t => k α y _ _ _ o t ▸ dvd_zero _, map_zero],
    hComp10 K.hp.2 intervalProjection2.del m l f hBranch6 m' output l' f' t h h' (cm _ _ z _ _ P hProp7 b b')⟩

end PureShimura2.FrobeniusChartsAndTransfer.DualNumberAndFrobeniusLifts
