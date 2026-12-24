/- Reading edition
Studies compatible retraction data between Lie lattices, relating cast vectors, Killing
forms and rational isomorphisms of subspaces, and shows the resulting projector is
integral at a controlled level and Galois-invariant.
-/

import P.PureShimura.M.MinimalIdealProjectorsOfKillingForm
import P.PureShimura.R.RootSystemBlocksAndLocalBounds
import P.PureShimura.R.RealSpectrumAndIntegrality

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.exponentialTransportMatrix
open Matrix
open L (ad_mul_vec_antisymm killing_det_ne_zero matrix_ext_of_dot_mul_vec pos_coeff)
open LT (hLowBound3 galois_symm_cancel ad_ratToComplex ratToComplex_ad_mulVec galois_smul map_ne_zero3)
open E.Estimates31 (adCentralizer mem_centralizer_iff3 ratCastMatrix_mem_adCentralizer killingForm_centralizer_symm adjoin_eq_ev)
open GeometricPointStabilizers (toFamily2 ExplicitAbc IsEquivariantEmbedding AllIntegral)
open GeometricPointStabilizers.R (RestIndex hasBoundedSpanningSet monoElt bounded_generated_field_properties localRelation_iff_minimalProjector semisimple_commutantSpan transpose_killing_comm_iff toFamily_le_iff le_commutantSpan complex_commutant_preserves_span span_le_of_real_mem conj_mem_degreeBlock bracket_mem_complexSpan mem_degreeBlock2 complexMatrix_mulVec_ratToComplex map_mulVec2 complexMatrix_map_ringEquiv ringEquiv_mem_complexSpan forall_of_forall_conj)
open SubdataAndModularForms (hMem8)
section
variable {n n' : ℕ} {L : LieLattice2 n} {L' : LieLattice2 n'} {S : Submodule ℂ (Vec2 n ℂ)} {e : SquareMatrix n ℂ} {e' : SquareMatrix n' ℂ}
  {ψ : Matrix (Fin n') (Fin n) ℂ}
theorem block_statements_of_torsion_inputs (h : RestIndex L S e) (s : hasBoundedSpanningSet L S) : Condition L e := by
  refine ⟨h.id, transpose_killing_comm_iff.2 h.haStep, fun a u => ext_iff_mulVec.2 fun x => ?_, by_contra fun z => ?_,
    fun V l i => or_iff_not_imp_left.2 fun d => le_antisymm l ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (h.mul_eq_smul_one_of_reverse s (s.sub a (u ▸ h.le a)) x).symm
  · obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := h.ex
    refine scaled_C_zero_add_beta_le_C_zero_aux (h.eq_zero_of_bracket_zero_on_range s x1 fun b u => ?_)
    rw [monoElt, ← u, ← x1, mulVec_mulVec x, not_not.1 (not_exists.1 z b), zero_mulVec]
  · obtain ⟨x, m, x0⟩ := (Submodule.ne_bot_iff _).1 d
    obtain ⟨y, rfl⟩ := l m
    rintro _ ⟨b, rfl⟩
    exact h.min V (fun a u b v w => by rw [h.act2 s (s.sub a u) w]; exact i a b v) _ m (h.hIdem4 y) x0 b
theorem normalize_permutation_endpoints (p : ψ * e = ψ) {a b : Vec2 n ℂ} (h : e *ᵥ a = e *ᵥ b) : ψ *ᵥ a = ψ *ᵥ b := by
  rw [← p, ← mulVec_mulVec, ← mulVec_mulVec, h]
theorem inj (p : productCoeff L L' e e' ψ) (a : Vec2 n ℂ) (h : ψ *ᵥ a = 0) : e *ᵥ a = 0 := by
  obtain ⟨⟨i, -, c, -, m⟩, ⟨-, -, -, ⟨x, d⟩, -⟩, p, r, k⟩ := p
  refine (m (_ ⊓ LinearMap.ker ψ.mulVecLin) inf_le_left ?_).elim (fun z => z.le ⟨⟨a, rfl⟩, show ψ *ᵥ e *ᵥ a = 0 by
    rw [mulVec_mulVec, p, h]⟩) fun z => (d (ext_iff_mulVec.2 fun y => ?_)).elim
  · rintro b _ ⟨⟨y, rfl⟩, u⟩
    refine ⟨⟨ad L ℂ (e *ᵥ b) *ᵥ y, show e *ᵥ ad L ℂ (e *ᵥ b) *ᵥ y = ad L ℂ (e *ᵥ b) *ᵥ e *ᵥ y from ?_⟩,
      show ψ *ᵥ ad L ℂ (e *ᵥ b) *ᵥ e *ᵥ y = 0 from ?_⟩
    · rw [mulVec_mulVec, mulVec_mulVec, c _ (by rw [mulVec_mulVec, i])]
    · rw [mulVec_mulVec, k, ← mulVec_mulVec, show ψ *ᵥ e *ᵥ y = 0 from u, mulVec_zero]
  · obtain ⟨b, q⟩ := r.ge ⟨y, rfl⟩
    rw [← mulVec_mulVec, ← show ψ *ᵥ b = e' *ᵥ y from q, ← p, ← mulVec_mulVec, show ψ *ᵥ e *ᵥ b = 0 from (z.ge ⟨b, rfl⟩).2,
      mulVec_zero, zero_mulVec]
theorem compat_refl (h : Condition L e) : productCoeff L L e e e := ⟨h, h, h.1, rfl, fun a => (h.2.2.1 _ (by rw [mulVec_mulVec, h.1])).symm⟩
theorem killingForm_ratCast (a b : Vec2 n ℚ) : bounded_generated_field_properties L (hLowBound3 n a) (hLowBound3 n b) = ((a ⬝ᵥ killingMatrix2 L ℚ *ᵥ b : ℚ) : ℂ) := by
  simp [killingMatrix2, mulVec, dotProduct, hLowBound3]
theorem cast_single_eq_single2 (j : Fin n) : hLowBound3 n (matrixCentralizer (Pi.single j 1)) = Pi.single j 1 := funext fun k => by
  show ((((Pi.single j 1 : Vec2 n ℤ) k : ℤ) : ℚ) : ℂ) = _
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp
end
theorem idempotent_integral_of_compat {n : ℕ} {L : LieLattice2 n} {D : Datum2} {W : RationalSubspace D.n} {e : SquareMatrix n ℂ} {e' : SquareMatrix D.n ℂ} {ψ : Matrix (Fin D.n) (Fin n) ℂ} {N q q' c : ℕ}
    (p : productCoeff L D.L e e' ψ) (f : RestIndex D.L (degreeBlock W) e') (s : hasBoundedSpanningSet D.L (degreeBlock W)) (d : D.PrimePowerOrbitLocalSpec W N) (k : ∀ a b, (q : ℂ) * (ψ *ᵥ a) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ ψ *ᵥ b =
      q' * (ad L ℂ (e *ᵥ a) * ad L ℂ (e *ᵥ b) * e).trace) (v : q * (killingMatrix2 D.L ℤ).det.natAbs ∣ c) : IsIntegralWithDenom (c * N ^ 2) e' := by
  choose π pivotElem hPiMap using d.2
  have h1 : ∀ a, e' *ᵥ hLowBound3 D.n (matrixCentralizer (π a)) = (N : ℂ) • e' *ᵥ hLowBound3 D.n (matrixCentralizer a) := fun a => by
    rw [eq_comm, ← mulVec_smul, ← sub_eq_zero, ← mulVec_sub, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_sub,
      ← Nat.cast_smul_eq_nsmul ℚ]
    refine s.auxNode fun b => (f.haStep _ _).trans ((toBilin'_apply' _ _ _).symm.trans ((span_le_of_real_mem (S := LinearMap.ker (toBilin' (killingMatrix2 D.L ℂ) _))).2
      (fun x m => (toBilin'_apply' _ _ _).trans ((killingForm_ratCast _ _).trans ?_)) (f.le b)))
    rw [hPiMap a x m, Rat.cast_zero]
  have h2 : ∀ a, matrixCentralizer a ∈ W → ∃ a₀, ψ *ᵥ a₀ = e' *ᵥ hLowBound3 D.n (matrixCentralizer a) ∧
      ψ * ad L ℂ (e *ᵥ a₀) = (ad D.L ℤ a).map (algebraMap ℤ ℂ) * ψ := fun a m => by
    obtain ⟨a₀, w⟩ := p.2.2.2.1.ge ⟨hLowBound3 D.n (matrixCentralizer a), rfl⟩
    refine ⟨a₀, w, (p.2.2.2.2 a₀).trans (ext_iff_mulVec.2 fun x => ?_)⟩
    obtain ⟨y, u⟩ := p.2.2.2.1.le ⟨x, rfl⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, show ψ *ᵥ a₀ = e' *ᵥ hLowBound3 D.n (matrixCentralizer a) from w, ← show e' *ᵥ y = ψ *ᵥ x from u]
    refine (f.act2 s (s.sub _ (mem_degreeBlock2 m)) (f.hIdem4 y)).symm.trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => ?_))
    simp [ad, Matrix.sum_apply, hLowBound3, matrixCentralizer, -zsmul_eq_mul]
  have h3 : ∀ a b, IsIntegral ℤ (((q * N ^ 2 : ℕ) : ℂ) * bounded_generated_field_properties D.L (hLowBound3 D.n (matrixCentralizer a)) (e' *ᵥ hLowBound3 D.n (matrixCentralizer b))) := fun a b => by
    obtain ⟨a₀, a1, a2⟩ := h2 _ (pivotElem a)
    obtain ⟨b₀, hbMem, hbSpec⟩ := h2 _ (pivotElem b)
    have := (isIntegral_intCast4 q').mul (isIntegral_trace4 (integral_of_monic_relation (X := ad L ℂ (e *ᵥ a₀) * ad L ℂ (e *ᵥ b₀) * e)
      (isIntegral_map_algebraMap (ad D.L ℤ (π a) * ad D.L ℤ (π b))) (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a2, Matrix.mul_assoc _ ψ, hbSpec, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_assoc, p.2.2.1]) fun x z => by rw [← mulVec_mulVec, inj p x z, mulVec_zero]))
    rw [Int.cast_natCast, ← k, a1, hbMem, h1, h1, mulVec_smul, smul_dotProduct, dotProduct_smul,
      show _ ⬝ᵥ _ = _ from f.haStep _ (e' *ᵥ hLowBound3 D.n (matrixCentralizer b)), f.hIdem4] at this
    convert this using 1
    simp only [smul_eq_mul]
    push_cast
    ring
  intro i j
  obtain ⟨m, hm⟩ : (q : ℤ) * (killingMatrix2 D.L ℤ).det ∣ c := Int.natAbs_dvd_natAbs.1 (by rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast])
  have hKillingCast : (killingMatrix2 D.L ℤ).map (Int.cast : ℤ → ℂ) = killingMatrix2 D.L ℂ := Matrix.ext fun i j => by simp [killingMatrix2]
  have := intMatrix_mulVec_isIntegral (killingMatrix2 D.L ℤ).adjugate (x := (killingMatrix2 D.L ℤ).map (Int.cast : ℤ → ℂ) *ᵥ (((q * N ^ 2 : ℕ) : ℂ) • e' *ᵥ Pi.single j 1))
    (fun t => by
      have := h3 (Pi.single t 1) (Pi.single j 1)
      rwa [cast_single_eq_single2, cast_single_eq_single2, bounded_generated_field_properties, single_one_dotProduct, ← smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul, ← hKillingCast] at this) i
  rw [← adjoin_eq_ev] at this
  convert (isIntegral_intCast4 m).mul this using 1
  have hc : (c : ℂ) = q * ((killingMatrix2 D.L ℤ).det : ℤ) * m := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hm
  show ((c * N ^ 2 : ℕ) : ℂ) * e' i j = (m : ℂ) * (((killingMatrix2 D.L ℤ).det : ℤ) * (((q * N ^ 2 : ℕ) : ℂ) * (e' *ᵥ Pi.single j 1) i))
  rw [mulVec_single_one, col_apply, Nat.cast_mul, Nat.cast_mul, hc]
  ring
variable {D D' : Datum2} {U : RationalSubspace D.n} {U' : RationalSubspace D'.n} {β : GeometricPointStabilizers.SymplecticGrowth D D'} {e : SquareMatrix D.n ℂ} {e' : SquareMatrix D'.n ℂ} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ}
theorem jet_block_map_eq_top {g : SquareMatrix D.n ℂ} (h : ∀ ω ∈ adCentralizer D.L ℚ, ∃ z : ℂ, g * hMem8 ω = z • g) : ∀ b ∈ degreeBlock (toFamily2 D U), ∃ a ∈ degreeBlock U, g *ᵥ a = g *ᵥ b :=
  conj_mem_degreeBlock (V := (degreeBlock U).map g.mulVecLin) ((toFamily_le_iff (V := ((((degreeBlock U).map g.mulVecLin).comap g.mulVecLin).restrictScalars
    ℚ).comap (hLowBound3 D.n))).2 fun ω u a v => (h ω u).elim fun z w => ⟨z • hLowBound3 D.n a, Submodule.smul_mem _ _ (mem_degreeBlock2 v),
      show g *ᵥ _ = g *ᵥ _ by rw [← complexMatrix_mulVec_ratToComplex, mulVec_mulVec, w, smul_mulVec, mulVec_smul]⟩)
theorem real_ceiling_bound {ω : SquareMatrix D.n ℚ} (u : ω ∈ adCentralizer D.L ℚ) {z : ℂ} (m : z ∈ spectrum ℂ (hMem8 ω)) : star z = z := by
  have c : ω.map (Rat.cast : ℚ → ℝ) ∈ adCentralizer D.L ℝ := ratCastMatrix_mem_adCentralizer u
  refine spectrum_real_of_rat_posDef_symm (pos_coeff D.mem.2) ?_ m
  generalize ω.map (Rat.cast : ℚ → ℝ) = r at c
  have k : rᵀ * killingMatrix2 D.L ℝ = killingMatrix2 D.L ℝ * r := matrix_ext_of_dot_mul_vec fun a b => by
    rw [← mulVec_mulVec, dotProduct_mulVec a rᵀ, vecMul_transpose, killingForm_centralizer_symm c, mulVec_mulVec]
  rw [mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, ((Commute.one_right r).add_right
    (((show Commute r (ad D.L ℝ D.y₀) from mem_centralizer_iff3.1 c _).pow_right 2).smul_right (2 : ℝ))).eq, mul_assoc]
variable (t : ExplicitAbc ψ U U' β e e')
include t
theorem ratIso_maps_span : ∀ a ∈ degreeBlock U, hMem8 β *ᵥ a ∈ degreeBlock U' := conj_mem_degreeBlock fun a u => complexMatrix_mulVec_ratToComplex β a ▸ mem_degreeBlock2 (t.iso.1.le ⟨a, u, rfl⟩)
theorem ratIso_surjective_on_span : ∀ b ∈ degreeBlock U', ∃ a ∈ degreeBlock U, hMem8 β *ᵥ a = b := (span_le_of_real_mem (S := (degreeBlock U).map (hMem8 β).mulVecLin)).2 fun b v => by
  obtain ⟨a, u, rfl⟩ := t.iso.1.ge v
  exact ⟨hLowBound3 D.n a, mem_degreeBlock2 u, complexMatrix_mulVec_ratToComplex β a⟩
theorem ratIso_intertwines_ad : ∀ b ∈ degreeBlock U, ∀ a ∈ degreeBlock U, hMem8 β *ᵥ ad D.L ℂ b *ᵥ a = ad D'.L ℂ (hMem8 β *ᵥ b) *ᵥ hMem8 β *ᵥ a := by
  have k : ∀ b, (∀ a ∈ U, hMem8 β *ᵥ ad D.L ℂ b *ᵥ hLowBound3 D.n a = ad D'.L ℂ (hMem8 β *ᵥ b) *ᵥ hMem8 β *ᵥ hLowBound3 D.n a) →
      ∀ a ∈ degreeBlock U, hMem8 β *ᵥ ad D.L ℂ b *ᵥ a = ad D'.L ℂ (hMem8 β *ᵥ b) *ᵥ hMem8 β *ᵥ a := fun b =>
    (span_le_of_real_mem (S := ((hMem8 β).mulVecLin ∘ₗ (ad D.L ℂ b).mulVecLin).eqLocus ((ad D'.L ℂ (hMem8 β *ᵥ b)).mulVecLin ∘ₗ (hMem8 β).mulVecLin))).2
  refine fun b v => k b fun a u => ?_
  rw [ad_mul_vec_antisymm b, mulVec_neg, k _ (fun b v => by rw [← ratToComplex_ad_mulVec, complexMatrix_mulVec_ratToComplex, complexMatrix_mulVec_ratToComplex, complexMatrix_mulVec_ratToComplex, ← ratToComplex_ad_mulVec, (t.iso.2 a u).2 b v]) b v, ← ad_mul_vec_antisymm]
theorem compatibility_holds (hU : D.Sub U) (s : hasBoundedSpanningSet D.L (degreeBlock (toFamily2 D U))) (s' : hasBoundedSpanningSet D'.L (degreeBlock (toFamily2 D' U'))) : productCoeff D.L D'.L e e' ψ := by
  have f := localRelation_iff_minimalProjector.1 t.fac.1
  have f' := localRelation_iff_minimalProjector.1 t.fac.2
  have l : ∀ {D : Datum2} {U : RationalSubspace D.n} {a}, a ∈ degreeBlock U → a ∈ degreeBlock (toFamily2 D U) := fun m => span_le_of_real_mem.2 (fun a u => mem_degreeBlock2 (le_commutantSpan u)) m
  refine ⟨block_statements_of_torsion_inputs f s, block_statements_of_torsion_inputs f' s', t.psi.1, le_antisymm ?_ ?_, fun a => ext_iff_mulVec.2 fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, m, k⟩ := f.jet_block_map_eq_top s x
    exact ⟨hMem8 β *ᵥ a, (t.psi.2 a m).symm.trans (normalize_permutation_endpoints t.psi.1 k)⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨b, m, k⟩ := f'.jet_block_map_eq_top s' x
    obtain ⟨a, u, rfl⟩ := ratIso_surjective_on_span t b m
    exact ⟨a, (t.psi.2 a u).trans k⟩
  · obtain ⟨a₀, m, k⟩ := f.jet_block_map_eq_top s a
    obtain ⟨x₀, m', k'⟩ := f.jet_block_map_eq_top s x
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← normalize_permutation_endpoints t.psi.1 k, ← normalize_permutation_endpoints t.psi.1 k', t.psi.2 _ m, t.psi.2 _ m',
      normalize_permutation_endpoints t.psi.1 (b := monoElt D.L a₀ x₀) ((f.hom s (s.sub _ (f.le a)) x).trans (by rw [f.hom s (s.sub _ (l m)), f.hIdem4, k, k'])),
      t.psi.2 _ (bracket_mem_complexSpan hU _ m _ m'), monoElt, ratIso_intertwines_ad t _ m _ m']
    exact f'.hom s' (s'.sub _ (l (ratIso_maps_span t _ m))) _
theorem is_galois_of_algebraic_alg_closed (hU : D.Sub U) (s : hasBoundedSpanningSet D.L (degreeBlock (toFamily2 D U))) (s' : hasBoundedSpanningSet D'.L (degreeBlock (toFamily2 D' U'))) (σ : ℂ ≃+* ℂ) (a : e.map σ = e) {T : Set (SquareMatrix D'.n ℚ)}
    (hT : Submodule.span ℚ T = Subalgebra.toSubmodule (adCentralizer D'.L ℚ)) (o : ∀ ω ∈ T, ∀ z ∈ spectrum ℂ (hMem8 ω), σ z = z) : ψ.map σ = ψ := by
  have f := localRelation_iff_minimalProjector.1 t.fac.1
  have f' := localRelation_iff_minimalProjector.1 t.fac.2
  have g' := f'.map σ fun τ _ => ringEquiv_mem_complexSpan τ
  have t' : ExplicitAbc (ψ.map σ) U U' β e (e'.map σ) := ⟨⟨t.fac.1, localRelation_iff_minimalProjector.2 g'⟩, t.iso, by rw [← a, ← Matrix.map_mul, t.psi.1],
    forall_of_forall_conj σ fun a m => by rw [← complexMatrix_map_ringEquiv σ, ← map_mulVec2, ← map_mulVec2, ← map_mulVec2, t.psi.2 a (galois_symm_cancel σ.symm a ▸ ringEquiv_mem_complexSpan σ.symm m)]⟩
  have q : e'.map σ = e' := by_contra fun d => by
    obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := f'.ex
    have hZeroMul := g'.trace_zero_on_real_span s' f' d
    have hMapMulZero : e'.map σ *ᵥ x = 0 := by rw [← x1, mulVec_mulVec, hZeroMul, zero_mulVec]
    refine (jet_block_map_eq_top (U := U') (g := e' + e'.map σ) (fun ω u => ?_) x (x1 ▸ f'.le x)).elim fun b ⟨m, k⟩ => ?_
    swap
    · obtain ⟨b, u, rfl⟩ := ratIso_surjective_on_span t b m
      have k' := congrArg (e'.map σ *ᵥ ·) k
      simp only [add_mulVec, mulVec_add, x1, hMapMulZero, g'.hIdem4, mulVec_mulVec _ (e'.map σ) e', hZeroMul, zero_mulVec, mulVec_zero, zero_add] at k'
      have z := normalize_permutation_endpoints t.psi.1 ((inj (compatibility_holds t' hU s s') b ((t'.psi.2 b u).trans k')).trans (mulVec_zero e).symm)
      rw [add_mulVec, add_mulVec, k', hMapMulZero, x1, ← t.psi.2 b u, z, mulVec_zero, add_zero, add_zero] at k
      exact scaled_C_zero_add_beta_le_C_zero_aux k.symm
    · replace u : ω ∈ Submodule.span ℚ T := hT.ge u
      induction u using Submodule.span_induction with
      | mem ω u =>
        have c : ω ∈ adCentralizer D'.L ℚ := hT.le (Submodule.subset_span u)
        obtain ⟨z, hzSpec, hzEq⟩ := f'.lieCenter s' (ω := hMem8 ω) (ratCastMatrix_mem_adCentralizer c) (complex_commutant_preserves_span c)
        have hO := o ω u z (mem_spectrum_iff_exists_eigenvector3.2 ⟨x, scaled_C_zero_add_beta_le_C_zero_aux, by rw [← x1, mulVec_mulVec, hzSpec, smul_mulVec]⟩)
        refine ⟨z, ?_⟩
        rw [add_mul, smul_add, hzEq, ← complexMatrix_map_ringEquiv σ, ← Matrix.map_mul, hzEq]
        exact congrArg _ (Matrix.ext fun i j => (map_mul σ _ _).trans (congrArg (· * _) hO))
      | zero => exact ⟨0, by rw [zero_smul, show hMem8 (0 : SquareMatrix D'.n ℚ) = 0 from Matrix.ext fun _ _ => Rat.cast_zero, mul_zero]⟩
      | add a b _ _ p q =>
        obtain ⟨z, p⟩ := p
        obtain ⟨w, q⟩ := q
        exact ⟨z + w, by rw [show hMem8 (a + b) = hMem8 a + hMem8 b from Matrix.ext fun _ _ => Rat.cast_add _ _, mul_add, p, q, add_smul]⟩
      | smul c a _ p =>
        obtain ⟨z, p⟩ := p
        exact ⟨c * z, by rw [show hMem8 (c • a) = (c : ℂ) • hMem8 a from Matrix.ext fun _ _ => Rat.cast_mul _ _, mul_smul_comm, p, smul_smul]⟩
  refine ext_iff_mulVec.2 fun b => ?_
  obtain ⟨a, m, k⟩ := f.jet_block_map_eq_top s b
  rw [← normalize_permutation_endpoints t.psi.1 k, ← normalize_permutation_endpoints t'.psi.1 k, t.psi.2 a m, t'.psi.2 a m, q]
omit t
theorem energy (hStructProps : structureProperties) (minLie : F.MinimalLieDomainProperties) : RetractionForLocalCharts := fun D D' => by
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (Subalgebra.toSubmodule (adCentralizer D'.L ℚ))
  obtain ⟨F₀, f1, f2, hFZero⟩ := kerFixedField (⋃ ω ∈ T, spectrum ℂ (hMem8 ω)) (T.finite_toSet.biUnion fun ω _ => finite_spectrum _) fun z m => by
    obtain ⟨ω, u, m⟩ := Set.mem_iUnion₂.1 m
    refine ⟨isIntegral_of_mem_spectrum (isIntegral_map_algebraMap ω) m, real_ceiling_bound (hT.le (Submodule.subset_span u)) m, fun σ => Set.mem_iUnion₂.2 ⟨ω, u, ?_⟩⟩
    obtain ⟨x, d, e⟩ := mem_spectrum_iff_exists_eigenvector3.1 m
    exact mem_spectrum_iff_exists_eigenvector3.2 ⟨σ ∘ x, map_ne_zero3 σ d, by rw [← complexMatrix_map_ringEquiv σ, ← map_mulVec2, e, galois_smul]⟩
  have hKillingDetPos : ∀ D : Datum2, 0 < (killingMatrix2 D.L ℤ).det.natAbs := fun D => Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem (by
    rw [show killingMatrix2 D.L ℚ = (killingMatrix2 D.L ℤ).map (Int.cast : ℤ → ℚ) from Matrix.ext fun i j => by simp [killingMatrix2], ← Int.cast_det, z, Int.cast_zero])
  refine ⟨(4 * D.n).factorial * ((killingMatrix2 D.L ℤ).det.natAbs * (killingMatrix2 D'.L ℤ).det.natAbs), F₀, f1, f2,
    fun y y' U U' β e e' ψ N N' h h' t d d' => ?_⟩
  have s := semisimple_commutantSpan minLie h
  have s' := semisimple_commutantSpan minLie h'
  have p := compatibility_holds t h.1.2.1 s s'
  refine ⟨p, fun σ a b => is_galois_of_algebraic_alg_closed t h.1.2.1 s s' σ b hT fun ω u z m => a z (hFZero (Set.mem_iUnion₂.2 ⟨ω, u, m⟩)), fun T R sl =>
    ⟨mul_pos (Nat.factorial_pos _) (mul_pos (hKillingDetPos D) (hKillingDetPos D')), ?_, ?_⟩⟩
  · obtain ⟨-, ⟨q, q', q0, cartanForm_map_one, -, -, k⟩, -⟩ := hStructProps _ _ _ _ ℂ T R e e e (killing_det_ne_zero D.mem) (killing_det_ne_zero D.mem) (compat_refl p.1) sl
    exact idempotent_integral_of_compat (compat_refl p.1) (localRelation_iff_minimalProjector.1 t.fac.1) s d k (mul_dvd_mul (Nat.dvd_factorial q0 cartanForm_map_one) (dvd_mul_right _ _))
  · obtain ⟨-, ⟨q, q', q0, cartanForm_map_one, -, -, k⟩, -⟩ := hStructProps _ _ _ _ ℂ T R e e' ψ (killing_det_ne_zero D.mem) (killing_det_ne_zero D'.mem) p sl
    exact idempotent_integral_of_compat p (localRelation_iff_minimalProjector.1 t.fac.2) s' d' k (mul_dvd_mul (Nat.dvd_factorial q0 cartanForm_map_one) (dvd_mul_left _ _))
end PureShimura2.PadicLevelBounds.exponentialTransportMatrix
