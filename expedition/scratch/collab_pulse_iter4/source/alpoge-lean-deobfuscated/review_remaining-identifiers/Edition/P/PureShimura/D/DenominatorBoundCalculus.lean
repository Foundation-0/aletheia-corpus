/- Reading edition
Develops monotonicity, product, transpose and inverse rules for denominator bounds on
rational matrices, and transports spread-gain and sub-family height conditions along
invertible automorphisms.
-/

import P.PureShimura.Z.ZilberPinkInputStatements
import P.PureShimura.L.LieIntertwinerTransport
import P.PureShimura.S.SpanProjectionOfDomain
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.GaloisTransferData
open Matrix PureShimura2.L PureShimura2.scaleFactor5.SpanProjection PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily)

section
variable {a b c N M : ℕ} {α α' : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ}
theorem den_dvd_iff_mul_mem_range : hasBoundedDenominator N α ↔ ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∀ i j, (q : ℚ) * α i j ∈ (⊥ : Subring ℚ) :=
  exists_congr fun q => and_congr_right fun q0 => and_congr_right fun _ => forall₂_congr fun i j => by
    rw [Subring.mem_bot]
    refine ⟨fun ⟨k, h⟩ => ⟨(α i j).num * k, by rw [h]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, h⟩ => ?_⟩
    have : α i j = Rat.divInt z q := by
      rw [Rat.divInt_eq_div, h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne')]
    exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)
theorem denomBound_mono (h : hasBoundedDenominator N α) (l : N ≤ M) : hasBoundedDenominator M α := h.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩
theorem denomBound_mul (h : hasBoundedDenominator N α) (k : hasBoundedDenominator M β) : hasBoundedDenominator (N * M) (α * β) := by
  obtain ⟨q, q0, cartanForm_map_one, h⟩ := den_dvd_iff_mul_mem_range.1 h
  obtain ⟨p, p0, p1, k⟩ := den_dvd_iff_mul_mem_range.1 k
  refine den_dvd_iff_mul_mem_range.2 ⟨q * p, Nat.mul_pos q0 p0, Nat.mul_le_mul cartanForm_map_one p1, fun i j => ?_⟩
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact sum_mem fun l _ => by rw [Nat.cast_mul, mul_mul_mul_comm]; exact mul_mem (h i l) (k l j)
theorem heightDominated_add (h : hasBoundedDenominator N α) (k : hasBoundedDenominator M α') : hasBoundedDenominator (N * M) (α + α') := by
  obtain ⟨q, q0, cartanForm_map_one, h⟩ := den_dvd_iff_mul_mem_range.1 h
  obtain ⟨p, p0, p1, k⟩ := den_dvd_iff_mul_mem_range.1 k
  refine den_dvd_iff_mul_mem_range.2 ⟨q * p, Nat.mul_pos q0 p0, Nat.mul_le_mul cartanForm_map_one p1, fun i j => ?_⟩
  convert add_mem (mul_mem (natCast_mem _ p) (h i j)) (mul_mem (natCast_mem _ q) (k i j)) using 1
  rw [Matrix.add_apply]; push_cast; ring
theorem denomBound_intCast (A : Matrix (Fin a) (Fin b) ℤ) : hasBoundedDenominator 1 (A.map (Int.cast : ℤ → ℚ)) := ⟨1, one_pos, le_rfl, fun _ _ => by simp⟩
theorem denomBound_transpose (h : hasBoundedDenominator N α) : hasBoundedDenominator N αᵀ := h.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩
theorem denomBound_exists_scaled_lift (h : hasBoundedDenominator N α) : ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∀ x, ∃ y, matrixCentralizer y = (q : ℚ) • α *ᵥ matrixCentralizer x := by
  obtain ⟨q, q0, cartanForm_map_one, h⟩ := den_dvd_iff_mul_mem_range.1 h
  choose A hA using fun i j => Subring.mem_bot.1 (h i j)
  exact ⟨q, q0, cartanForm_map_one, fun x => ⟨of A *ᵥ x, funext fun i => by simp [matrixCentralizer, mulVec, dotProduct, hA, Finset.mul_sum, mul_assoc]⟩⟩
theorem scale_le_level_bound (K X : ℕ) : K ≤ (X + 2) ^ K := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) K)
end
variable {D₀ D : Datum2} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ}
theorem slotOf {ω : SquareMatrix D.n ℚ} (h : ω ∈ boundedIntegralGeneratorData D) : IsAdCompatible D ω := fun z => (h z).symm
theorem sq_le_mul_self (D : Datum2) : killingMatrix2 D.L ℚ = (killingMatrix2 D.L ℤ).map (Int.cast : ℤ → ℚ) := rfl
theorem gen (b : AdmissibleExtension D₀ D ι N X) {P : RationalSubspace D.n} (h : ∀ ω ∈ boundedIntegralGeneratorData D, ∀ x, ω *ᵥ ι *ᵥ x ∈ P) (v : Vec2 D.n ℚ) : v ∈ P :=
  (b.2.2.2.2.2.trans (Submodule.span_le.2 (by rintro _ ⟨ω, x, w, rfl⟩; exact h ω w x))) trivial
theorem unique_of_compatible (b : AdmissibleExtension D₀ D ι N X) {s t : SquareMatrix D.n ℚ} (hs : ∀ ω ∈ boundedIntegralGeneratorData D, ω * s = s * ω) (ht : ∀ ω ∈ boundedIntegralGeneratorData D, ω * t = t * ω)
    (e : s * ι = t * ι) : s = t := mulVec_injective (funext (gen b (P := LinearMap.eqLocus s.mulVecLin t.mulVecLin) fun ω w x => by
  change s *ᵥ _ = t *ᵥ _
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, ← hs ω w, ← ht ω w]
  rw [Matrix.mul_assoc, e, Matrix.mul_assoc]))
theorem ext (s₀ : isIrreducibleDatum D₀) {s : SquareMatrix D₀.n ℚ} (h : ∀ ω ∈ boundedIntegralGeneratorData D₀, ω * s = s * ω) : ∃ c : ℕ, ∀ D ι N X, AdmissibleExtension D₀ D ι N X →
    ∃ t, t * ι = ι * s ∧ (∀ ω ∈ boundedIntegralGeneratorData D, ω * t = t * ω) ∧ hasBoundedDenominator ((N + 2) ^ c) t := by
  let R := Algebra.adjoin ℚ (Set.range fun x => toLinAlgEquiv' (ad D₀.L ℚ x))
  haveI : Nontrivial (Vec2 D₀.n ℚ) := by
    obtain ⟨i, -⟩ := Function.ne_iff.1 s₀.1
    haveI : Nonempty (Fin D₀.n) := ⟨i⟩
    infer_instance
  haveI : IsSimpleModule R (Vec2 D₀.n ℚ) :=
    { eq_bot_or_eq_top := fun U => Or.imp (Submodule.restrictScalars_eq_bot_iff _ _ _).1
        (Submodule.restrictScalars_eq_top_iff _ _ _).1
        (s₀.2 (U.restrictScalars ℚ) fun x y m => U.smul_mem (⟨_, Algebra.subset_adjoin ⟨x, rfl⟩⟩ : R) m) }
  obtain ⟨⟨r, hr⟩, e⟩ := jacobson_density (R := R) ⟨s.mulVecLin.toAddHom, fun φ v => by
    have k : ∀ v, LinearMap.toMatrix' (φ.restrictScalars ℚ) *ᵥ v = φ v := fun v => LinearMap.toMatrix'_mulVec _ v
    have := h (LinearMap.toMatrix' (φ.restrictScalars ℚ)) fun z => mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, k, k]
      exact φ.map_smul (⟨_, Algebra.subset_adjoin ⟨z, rfl⟩⟩ : R) v)
    change s *ᵥ φ v = φ (s *ᵥ v)
    rw [← k, ← k, mulVec_mulVec, mulVec_mulVec, this]⟩ (Finset.univ.image fun i => Pi.single i 1)
  obtain rfl : s = toLinAlgEquiv'.symm r := Matrix.ext fun i j => by
    have := congrFun (e _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) i
    change (s *ᵥ _) i = r _ i at this
    rw [mulVec_single_one] at this
    refine this.trans (congrFun (congrArg r (funext fun k => by simp [Pi.single_apply])) i)
  clear e h
  induction hr using Algebra.adjoin_induction with
  | mem r m =>
    obtain ⟨x, rfl⟩ := m
    refine ⟨1 + ∏ k, (x k).den, fun D ι N X b => ⟨ad D.L ℚ (ι *ᵥ x), by rw [AlgEquiv.symm_apply_apply, b.2.2.1], fun ω w => w _, ?_⟩⟩
    obtain ⟨q, q0, cartanForm_map_one, k⟩ := den_dvd_iff_mul_mem_range.1 (denomBound_mul b.1 (β := of fun k (_ : Fin 1) => x k)
      ⟨_, Finset.prod_pos fun k _ => (x k).pos, le_rfl, fun i _ => Finset.dvd_prod_of_mem (fun k => (x k).den) (Finset.mem_univ i)⟩)
    refine den_dvd_iff_mul_mem_range.2 ⟨q, q0, cartanForm_map_one.trans (by rw [pow_add, pow_one]; exact Nat.mul_le_mul (by omega) (scale_le_level_bound _ _)), fun i j => ?_⟩
    rw [ad, Matrix.sum_apply, Finset.mul_sum]
    exact sum_mem fun l _ => by
      rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc]; exact mul_mem (k l 0) (intCast_mem _ _)
  | algebraMap q => exact ⟨q.den, fun D ι N X b => ⟨q • 1, by simp [Algebra.algebraMap_eq_smul_one], fun ω _ => by simp,
      q.den, q.pos, scale_le_level_bound _ _, fun i j => by rw [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp⟩⟩
  | add r r' _ _ p q =>
    obtain ⟨⟨c, p⟩, d, q⟩ := p, q
    refine ⟨c + d, fun D ι N X b => ?_⟩
    obtain ⟨⟨t, p1, p2, hStep16⟩, t', cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := p D ι N X b, q D ι N X b
    exact ⟨t + t', by rw [map_add, Matrix.add_mul, Matrix.mul_add, p1, cartanForm_map_one], fun ω w => by rw [mul_add, add_mul, p2 ω w, complement_mul_add ω w],
      pow_add (N + 2) c d ▸ heightDominated_add hStep16 theta_structure_properties⟩
  | mul r r' _ _ p q =>
    obtain ⟨⟨c, p⟩, d, q⟩ := p, q
    refine ⟨c + d, fun D ι N X b => ?_⟩
    obtain ⟨⟨t, p1, p2, hStep16⟩, t', cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := p D ι N X b, q D ι N X b
    exact ⟨t * t', by rw [map_mul, Matrix.mul_assoc, cartanForm_map_one, ← Matrix.mul_assoc, p1, Matrix.mul_assoc],
      fun ω w => by rw [← mul_assoc, p2 ω w, mul_assoc, complement_mul_add ω w, mul_assoc], pow_add (N + 2) c d ▸ denomBound_mul hStep16 theta_structure_properties⟩
theorem exists_commuting_lifts : ExponentVectorLiftExists := fun D₀ D ι N X t₀ s₀ _ b h => by
  choose c hc using fun i => ext s₀ (h i)
  choose t h1 h2 _ using fun i => hc i D ι N X b
  exact ⟨t, fun i => ⟨h1 i, h2 i⟩⟩
theorem exists_centralizer_transport (s₀ : isIrreducibleDatum D₀) (b : AdmissibleExtension D₀ D ι N X) {gen3 : SquareMatrix D₀.n ℚ} (h : gen3 ∈ boundedIntegralGeneratorData D₀) : ∃ ω ∈ boundedIntegralGeneratorData D, ι * gen3 = ω * ι := by
  obtain ⟨c, k⟩ := ext s₀ fun ω w => (slotOf w).mul_eq_smul_one_of_reverse (slotOf h)
  obtain ⟨t, h1, h2, -⟩ := k D ι N X b
  refine ⟨t, gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ t ∘ₗ adLinear D.L ℚ) (LinearMap.mulRight ℚ t ∘ₗ adLinear D.L ℚ))
    fun ω w x => ?_, h1.symm⟩
  change t * ad D.L ℚ _ = ad D.L ℚ _ * t
  rw [(slotOf w).ad, ← mul_assoc, ← h2 ω w, mul_assoc, mul_assoc]
  refine congrArg _ (unique_of_compatible b (fun ω w => by rw [← mul_assoc, h2 ω w, mul_assoc, w, mul_assoc])
    (fun ω w => by rw [← mul_assoc, w, mul_assoc, h2 ω w, mul_assoc]) ?_)
  rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, b.2.2.1]
theorem scaleParameter {α : SquareMatrix D.n ℚ} : α.rank = D.n ↔ IsUnit α := ⟨fun e => mulVec_surjective_iff_isUnit.1
  (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range α.mulVecLin)
    (e.trans (Module.finrank_fin_fun ℚ).symm))), fun u => (rank_of_isUnit α u).trans (Fintype.card_fin _)⟩
theorem basisChange_mul {α β : SquareMatrix D.n ℚ} (a : D.EquivariantBasisChanges D α) (b : D.EquivariantBasisChanges D β) : D.EquivariantBasisChanges D (α * β) :=
  ⟨scaleParameter.2 ((scaleParameter.1 a.1).mul (scaleParameter.1 b.1)), rfl, harm.mul a.2.2.1 b.2.2.1, fun y h =>
    ((congrArg (· *ᵥ y) (ratMatrixToReal_mul α β)).trans (mulVec_mulVec y _ _).symm).symm ▸ a.2.2.2 _ (b.2.2.2 y h)⟩
theorem mul_inv_cancel2 {α : SquareMatrix D.n ℚ} (a : D.EquivariantBasisChanges D α) : α * α⁻¹ = 1 := mul_nonsing_inv α ((isUnit_iff_isUnit_det α).1 (scaleParameter.1 a.1))
theorem cast_isAutomorphism {α : SquareMatrix D.n ℚ} (a : D.EquivariantBasisChanges D α) : Is D.L D.L (realMatrix α) (realMatrix α⁻¹) := ⟨by rw [← ratMatrixToReal_mul, mul_inv_cancel2 a, realMatrix_one], realMatrix_mul_ad_eq_ad_mul a.2.2⟩
theorem basisChange_inv {α : SquareMatrix D.n ℚ} (a : D.EquivariantBasisChanges D α) : D.EquivariantBasisChanges D α⁻¹ := ⟨scaleParameter.2 (isUnit_nonsing_inv_iff.2 (scaleParameter.1 a.1)), rfl,
  harm.inv2 a.2.2.1 (mul_inv_cancel2 a), fun y h => by
    obtain ⟨x, m, rfl⟩ := (basis_change_bijective_surjective a).2 h
    exact ((cast_isAutomorphism a).mulVec_mulVec_cancel2 x).symm ▸ m⟩
theorem denomBound_inv {α : SquareMatrix D.n ℚ} (a : D.EquivariantBasisChanges D α) (k : |(killingMatrix2 D.L ℤ).det| ≤ X) (h : hasBoundedDenominator N α) : hasBoundedDenominator (X * N) α⁻¹ := by
  have u := killing_det_ne_zero (R := ℚ) D.mem
  have e : (killingMatrix2 D.L ℚ).det = ((killingMatrix2 D.L ℤ).det : ℤ) := ((Int.castRingHom ℚ).map_det _).symm
  have : hasBoundedDenominator X (killingMatrix2 D.L ℚ)⁻¹ := den_dvd_iff_mul_mem_range.2 ⟨(killingMatrix2 D.L ℤ).det.natAbs, Int.natAbs_pos.2 fun z => u (by rw [e, z, Int.cast_zero]),
    by rwa [← Int.ofNat_le, Int.natCast_natAbs], fun i j => by
      have hAdjugateCastEq : adjugate (killingMatrix2 D.L ℚ) i j = ((adjugate (killingMatrix2 D.L ℤ) i j : ℤ) : ℚ) :=
        (congrFun (congrFun ((Int.castRingHom ℚ).map_adjugate (killingMatrix2 D.L ℤ)) i) j).symm
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hAdjugateCastEq, Nat.cast_natAbs, Int.cast_abs, ← e]
      refine mul_mem ?_ (intCast_mem _ _)
      rcases abs_choice (killingMatrix2 D.L ℚ).det with c | c <;> simp [c, u]⟩
  rw [inv_eq_left_inv (show (killingMatrix2 D.L ℚ)⁻¹ * αᵀ * killingMatrix2 D.L ℚ * α = 1 by
    rw [mul_assoc, mul_assoc, ← mul_assoc αᵀ, harm.killingMatrix2 a.2.2.1 (mul_inv_cancel2 a), nonsing_inv_mul _ u.isUnit])]
  exact mul_one (X * N) ▸ denomBound_mul (denomBound_mul this (denomBound_transpose h)) (denomBound_intCast (killingMatrix2 D.L ℤ))
theorem ratCast_smul {n : ℕ} (c : ℚ) (x : Vec2 n ℚ) : countable_algebraicClosure_rat (c • x) = (c : ℝ) • countable_algebraicClosure_rat x := funext fun _ => Rat.cast_mul _ _
theorem domainPairMatrix_nonneg {y : Vec2 D.n ℝ} (h : y ∈ D.X) (v : Vec2 D.n ℝ) : 0 ≤ hPolar D y v := (hodgeMetric_posDef2 (mem_periods_of_mem_domain h)).posSemidef.dotProduct_mulVec_nonneg v
theorem spreadGain_mono {T T' : ℕ} {y : Vec2 D.n ℝ} (h : IsReduced2 D T y) (l : T ≤ T') : IsReduced2 D T' y :=
  ⟨h.1, fun a n => (h.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (domainPairMatrix_nonneg h.1 _))⟩
theorem mono27 {T T' : ℕ} {y : Vec2 D.n ℝ} (h : SubFamily D T y) (l : T ≤ T') : SubFamily D T' y :=
  ⟨spreadGain_mono h.1 l, h.2.1, h.2.2.imp fun _ k => ⟨k.1.trans l, k.2⟩⟩
theorem spreadGain_transport {α : SquareMatrix D.n ℚ} {T : ℕ} {y : Vec2 D.n ℝ} (a : D.EquivariantBasisChanges D α) (k : hasBoundedDenominator N α⁻¹) (h : IsReduced2 D T y) :
    IsReduced2 D (T * N ^ 2) (reindexRat α y) := by
  obtain ⟨q, q0, cartanForm_map_one, k⟩ := denomBound_exists_scaled_lift k
  refine spreadGain_mono ⟨a.2.2.2 y h.1, fun x n => ?_⟩ (Nat.mul_le_mul_left T (Nat.pow_le_pow_left cartanForm_map_one 2))
  obtain ⟨z, e⟩ := k x
  have e' : α *ᵥ matrixCentralizer z = (q : ℚ) • matrixCentralizer x := by rw [e, mulVec_smul, mulVec_mulVec, mul_inv_cancel2 a, one_mulVec]
  have := h.2 z fun o => n (funext fun i => by simpa [o, matrixCentralizer, q0.ne', mulVec, dotProduct] using congrFun e' i)
  change 1 ≤ T * hPolar D y _ at this
  rw [← (cast_isAutomorphism a).hPolar (m' := D.mem), realMatrix_mulVec_cast, e', ratCast_smul] at this
  refine this.trans_eq ?_
  simp only [hPolar, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [pow_two, mul_assoc, mul_assoc]
  rfl
theorem subFamily_transport {α : SquareMatrix D.n ℚ} {T M : ℕ} {y : Vec2 D.n ℝ} (a : D.EquivariantBasisChanges D α) (k' : hasBoundedDenominator M α) (k : hasBoundedDenominator N α⁻¹) (h : SubFamily D T y) :
    SubFamily D (T * N ^ 2 * M) (reindexRat α y) := by
  obtain ⟨h1, h2, T', l, U, u1, hUProp, hUSpec, u4⟩ := h
  obtain ⟨p, p0, p1, k'⟩ := denomBound_exists_scaled_lift k'
  obtain ⟨-, -, m1, hmProp, -⟩ := lie_domain_transport_by_isomorphism2 D D α _ y a (compatible_of_admissible (admissible_minimal_subspace h1.1))
  have n := (lie_domain_transport_by_isomorphism2 D D α U y a (compatible_of_admissible u1)).1
  refine ⟨spreadGain_mono (spreadGain_transport a k h1) (Nat.le_mul_of_pos_right _ (by omega)), (congrArg (D.hFinMod · _) hmProp).trans (m1.trans h2), ?_⟩
  obtain ⟨q, q0, cartanForm_map_one, k⟩ := denomBound_exists_scaled_lift k
  refine ⟨T' * q * p, Nat.mul_le_mul (Nat.mul_le_mul l (cartanForm_map_one.trans (Nat.le_self_pow two_ne_zero N))) p1, U.map α.mulVecLin,
    ⟨n.1, n.2.1, map_real_span_mem α ▸ Submodule.mem_map_of_mem u1.2.2⟩, ?_, by positivity, fun x => ?_⟩
  · rintro _ ⟨x, m, rfl⟩ _ ⟨x', m', rfl⟩
    exact hmProp.ge ⟨_, hUProp x m x' m', harm.monoElt a.2.2.1 x x'⟩
  obtain ⟨z, e⟩ := k x
  obtain ⟨w, hwProp, hwSpec⟩ := u4 z
  obtain ⟨v, e'⟩ := k' w
  refine ⟨v, e' ▸ Submodule.smul_mem _ _ ⟨_, hwProp, rfl⟩, ?_⟩
  rintro _ ⟨u, m, rfl⟩
  have : ((T' * q * p : ℕ) : ℚ) • matrixCentralizer x - matrixCentralizer v = (p : ℚ) • α *ᵥ ((T' : ℚ) • matrixCentralizer z - matrixCentralizer w) := by
    rw [e', e, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec, mul_inv_cancel2 a, one_mulVec]; push_cast; module
  rw [this, smul_dotProduct, mulVecLin_apply, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    harm.killingMatrix2 a.2.2.1 (mul_inv_cancel2 a), hwSpec u m, smul_zero]
theorem hEqOn : DomainModelTransitionAndLift := fun _ => ⟨6, fun D X _ _ k B α y T a h => by
  have i := denomBound_inv a k h
  have l : T * (X * B) ^ 2 * B ≤ (X + B + T + 2) ^ 6 := by
    rw [show ∀ S : ℕ, S ^ 6 = S * (S * S) ^ 2 * S from fun S => by ring]
    gcongr <;> omega
  have hBPos : 0 < B := h.elim fun _ k => k.1.trans_le k.2.1
  refine ⟨⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (cast_isAutomorphism a).e), (cast_isAutomorphism a).h⟩, a.2.2.2⟩, basisChange_inv a, denomBound_mono i ?_,
    fun t => spreadGain_mono (spreadGain_transport a i t) ((Nat.le_mul_of_pos_right _ hBPos).trans l), fun t => mono27 (subFamily_transport a h i t) l,
    fun e j => ⟨fun t => by simpa using spreadGain_transport a j t, fun t => by simpa [e] using subFamily_transport a h j t⟩⟩
  exact (Nat.mul_le_mul (by omega) (by omega)).trans ((pow_two (X + B + 2)).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩
end PureShimura2.ModularFunctionBounds.GaloisTransferData
