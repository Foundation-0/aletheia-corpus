/- Reading edition
Collects denominator and p-adic norm facts for rational matrices, showing closure of the
arithmetic set under products and inverses, and that elements p-adically close to identity
come from congruence subgroups.
-/

import P.PureShimura.F.FreeAlgebraEvaluationBounds
import P.PureShimura.R.ReductionCellsPeakFormsAndFourierVanishing
import P.PureShimura.G.GramFactorContinuityAndBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.M
open Matrix Filter Topology PureShimura2.L PureShimura2.E PureShimura2.E.TorsionApproximation
open W (FrameworkConditions realSquareMatrix reindexRat hasBoundedDenominator IsReduced2)
variable {D : Datum2} {r M : ℕ} [hr : Fact r.Prime] {α β : SquareMatrix D.n ℚ}

theorem den_dvd_of_mul_eq_int2 {x : ℚ} {q : ℕ} {z : ℤ} (q0 : 0 < q) (h : q * x = z) : x.den ∣ q := by
  have := Rat.den_dvd z q
  rwa [Rat.divInt_eq_div, ← h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne'), Int.natCast_dvd_natCast] at this
theorem exists_int_of_den_dvd4 {x : ℚ} {q : ℕ} (h : x.den ∣ q) : ∃ z : ℤ, q * x = z :=
  h.elim fun c e => ⟨c * x.num, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]; push_cast; ring⟩
theorem ad_map4 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Vec2 D.n R) : (ad D.L R x).map φ = ad D.L S (φ ∘ x) := by
  ext; simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp]
theorem padicCast_injective {n : ℕ} : Function.Injective (toPadicSquareMatrix (l := r) (n := n)) := Matrix.map_injective Rat.cast_injective
theorem mul_mem18 (a : α ∈ UniformResiduesBelowDepth D r M) (b : β ∈ UniformResiduesBelowDepth D r M) : α * β ∈ UniformResiduesBelowDepth D r M :=
  let ⟨_, c, e⟩ := (modular_uniform_below_budget r D M).mul_mem ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
  padicCast_injective (r := r) ((map_mul (ratMatrixCastHom ℚ_[r]) α β).trans e) ▸ c
theorem exists_inverse_mem (a : α ∈ UniformResiduesBelowDepth D r M) : ∃ β ∈ UniformResiduesBelowDepth D r M, α * β = 1 := by
  obtain ⟨h, β, B, i, a1, a2, a3, e⟩ := (mem_congruence_iff2 hr.1.pos).1 a
  have i' : realMatrix α * realMatrix β = 1 := by rw [← ratMatrixToReal_mul, i, realMatrix_one]
  refine ⟨β, (mem_congruence_iff2 hr.1.pos).2 ⟨⟨harm.inv2 h.1 i, (inv_eq_right_inv i' ▸ EntrywiseAnalyticAt.P.inv_of_admissible ⟨⟨isUnit_det_of_right_inverse i', realMatrix_mul_ad_eq_ad_mul h⟩, h.2⟩).2⟩,
    α, -(B * β), mul_eq_one_comm.1 i, a2, a1, fun p q => neg_mem (a3.mul a2 p q), ?_⟩, i⟩
  rw [← i, e, add_mul, one_mul, smul_mul_assoc, smul_neg, add_neg_cancel_right]
theorem realMatrix_mem_framework_of_mem (hPowLe45 : 3 < r) (inner_frame_apply_eq_matrix_sum : ∀ α (q : ℕ), D.EquivariantBasisChanges D α → q.Coprime 3 → IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → realSquareMatrix α ∈ FrameworkConditions D)
    (a : α ∈ UniformResiduesBelowDepth D r 3) : realSquareMatrix α ∈ FrameworkConditions D := by
  obtain ⟨j, A, e⟩ := a.2.2
  refine inner_frame_apply_eq_matrix_sum α (r ^ j) (equivariant_of_uniformResidues a) (((Nat.coprime_primes hr.1 Nat.prime_three).2 hPowLe45.ne').pow_left j) ?_
  rw [div_eq_inv_mul, mul_smul, Nat.cast_pow, e, Nat.cast_ofNat, inv_smul_smul₀ three_ne_zero]
  exact A.isIntegral.map (domainActionMatrix ℚ).toIntAlgHom
theorem bounded_denominator_of_norm_le (a : α ∈ UniformResiduesBelowDepth D r M) {B : ℕ} (hBNeZero : B ≠ 0) (h : ‖toPadicSquareMatrix (l := r) α‖ ≤ B) : hasBoundedDenominator (B * r) α := by
  obtain ⟨-, _, _, -, a1, -⟩ := (mem_congruence_iff2 hr.1.pos).1 a
  refine ⟨r ^ (Nat.log r B + 1), pow_pos hr.1.pos _, Nat.mul_le_mul_right r (Nat.pow_log_le_self r hBNeZero), fun p q =>
    (exists_int_of_norm_le_one (mul_mem (natCast_mem _ _) (a1 p q)) ?_).elim fun z => den_dvd_of_mul_eq_int2 (pow_pos hr.1.pos _)⟩
  rw [Rat.cast_mul, norm_mul, Rat.cast_natCast, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_one₀ (pow_pos (Nat.cast_pos.2 hr.1.pos) _)]
  exact ((matrix_norm_le_iff (Nat.cast_nonneg B)).1 h p q).trans (by exact_mod_cast (Nat.lt_pow_succ_log_self hr.1.one_lt B).le)
theorem norm_sub_one_le_of_mem_congruence {j : ℕ} {γ : IntGL D.n} (m : γ ∈ D.level2 (3 * r ^ j)) : ‖toPadicSquareMatrix (l := r) (queryKey γ) - 1‖ ≤ ‖(r : ℚ_[r])‖ ^ j := by
  choose B hB using (((canonical_heights_holds3 D _).1 γ).1 m).2
  have e : γ.1 - 1 = ((r : ℤ) ^ j) • ((3 : ℤ) • of B) := Matrix.ext fun p q => (hB p q).trans (by simp; ring)
  rw [show toPadicSquareMatrix (queryKey γ) = domainActionMatrix ℚ_[r] γ.1 from LevelThreeApproximation.ratCast_intCast_eq_cast γ, ← (domainActionMatrix ℚ_[r]).map_one, ← map_sub, e, map_zsmul2, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (nz _)).trans_eq (by simp)
theorem exists_congruence_preimage_of_close (hPowLe45 : 3 < r) (a : α ∈ UniformResiduesBelowDepth D r 3) {j : ℕ} (h : ‖toPadicSquareMatrix (l := r) α - 1‖ < ‖(r : ℚ_[r])‖ ^ j) : ∃ γ ∈ D.level2 (3 * r ^ j), queryKey γ = α := by
  obtain ⟨β, b, i⟩ := exists_inverse_mem a
  obtain ⟨-, _, B, -, a1, -, a3, e⟩ := (mem_congruence_iff2 hr.1.pos).1 a
  obtain ⟨-, _, _, -, b1, -⟩ := (mem_congruence_iff2 hr.1.pos).1 b
  obtain ⟨v, hvPos, n1, neg_one_zpow_mul_self3⟩ := exists_inverse_norm_le_one (h.trans_le (pow_le_one₀ hrZeroCond.le trace_duality_and_real_span.le))
  obtain rfl : v = toPadicSquareMatrix β := (inv_eq_right_inv hvPos).symm.trans (inv_eq_right_inv ((map_mul (ratMatrixCastHom ℚ_[r]) α β).symm.trans (by rw [i, map_one])))
  choose A hA using fun p q => exists_int_of_norm_le_one (a1 p q) ((matrix_norm_le_iff zero_le_one).1 n1 p q)
  choose A' hA' using fun p q => exists_int_of_norm_le_one (b1 p q) ((matrix_norm_le_iff zero_le_one).1 neg_one_zpow_mul_self3 p q)
  obtain rfl : α = domainActionMatrix ℚ (of A) := Matrix.ext hA
  obtain rfl : β = domainActionMatrix ℚ (of A') := Matrix.ext hA'
  have hCastInjective : Function.Injective (domainActionMatrix ℚ (n := D.n)) := Matrix.map_injective Int.cast_injective
  have i' : of A * of A' = 1 := hCastInjective (by rw [map_mul, i, map_one])
  have c : ∀ x, domainActionMatrix ℚ (ad D.L ℤ x) = ad D.L ℚ (Int.castRingHom ℚ ∘ x) := ad_map4 _
  have iR : domainActionMatrix ℝ (of A) * realMatrix (domainActionMatrix ℚ (of A')) = 1 :=
    (congrArg (· * realMatrix (domainActionMatrix ℚ (of A'))) (ratCast_intCast_matrix (K := ℝ) _).symm).trans ((ratMatrixToReal_mul _ _).symm.trans (by rw [i, realMatrix_one]))
  refine ⟨⟨_, _, i', mul_eq_one_comm.1 i'⟩, ((canonical_heights_holds3 D _).1 _).2 ⟨⟨?_, subset_antisymm ?_ ?_⟩, ?_⟩, rfl⟩
  · refine fun x => hCastInjective ?_
    rw [map_mul, map_mul, c, c, a.1.1]
    exact congrArg (ad D.L ℚ · * _) (funext fun k => (RingHom.map_mulVec _ _ x k).symm)
  · rintro _ ⟨y, m, rfl⟩
    exact Set.mem_of_eq_of_mem (congrArg (· *ᵥ y) (ratCast_intCast_matrix (K := ℝ) _).symm) (a.1.2 y m)
  · exact fun y m => ⟨_, b.1.2 y m, (mulVec_mulVec y _ _).trans ((congrArg (· *ᵥ y) iR).trans (one_mulVec y))⟩
  intro p q
  have e1 : (((of A - 1 : SquareMatrix D.n ℤ) p q : ℤ) : ℚ) = (3 : ℕ) * B p q :=
    congrFun₂ (show domainActionMatrix ℚ (of A - 1) = ((3 : ℕ) : ℚ) • B by rw [map_sub, map_one, e, add_sub_cancel_left]) p q
  have e2 := ((norm_lt_iff_entries (pow_pos hrZeroCond j)).1 h p q).le
  rw [show toPadicSquareMatrix (domainActionMatrix ℚ (of A)) = domainActionMatrix ℚ_[r] (of A) from ratCast_intCast_matrix _, ← (domainActionMatrix ℚ_[r]).map_one, ← map_sub] at e2
  obtain ⟨k, z, hCoprimeRep⟩ := a3 p q
  have cp : ∀ k, IsCoprime ((3 : ℕ) : ℤ) (r ^ k) := fun k =>
    (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Nat.prime_three hr.1).2 hPowLe45.ne)).pow_right
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (cp j).mul_dvd ((cp k).dvd_of_dvd_mul_left ⟨z, Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, e1, Int.cast_mul, ← hCoprimeRep]; push_cast; ring)⟩) (coordWeight e2)

omit hr in
theorem squareThickening (num : NumericalBounds) (tr : HasPairedFlagTransfer) (coordForm : EmbeddingConjugacy) {D₀ : Datum2} (s₀ : W.isIrreducibleDatum D₀) {y₀} (hy : y₀ ∈ D₀.X) (n : ℕ) : ∃ d : ℕ, ∀ D ι (X : ℕ),
    W.isIrreducibleDatum D → D.n ≤ n → W.AdmissibleExtension D₀ D ι X X → IsReduced2 D (2 * (d * X) ^ 2) (reindexRat ι y₀) := by
  obtain ⟨c, c0, num⟩ := num n
  have ev : ∀ m : Fin (n + 1), ∀ᶠ t in 𝓝 y₀, ∀ D ι (X : ℕ), W.isIrreducibleDatum D → D.n = m → W.AdmissibleExtension D₀ D ι X X →
      256 * c * hPolar D (reindexRat ι y₀) (reindexRat ι (t - y₀)) < 1 := fun m => by
    by_cases! h : ∀ D ι (X : ℕ), W.isIrreducibleDatum D → D.n = m → ¬ W.AdmissibleExtension D₀ D ι X X
    · exact .of_forall fun _ D ι X a b c => (h D ι X a b c).elim
    obtain ⟨D', ι', X', a', b', c'⟩ := h
    have k : Continuous fun t => reindexRat ι' (t - y₀) := continuous_const.matrix_mulVec (continuous_sub_right y₀)
    filter_upwards [(((k.dotProduct ((continuous_const (y := D'.twistedKillingForm (reindexRat ι' y₀))).matrix_mulVec k)).const_mul (256 * c : ℝ)).tendsto
      y₀).eventually_lt_const (u := 1) (by simp [reindexRat])] with t l D ι X a b d
    obtain ⟨g, g1, g2, -⟩ := coordForm D₀ D ι D' ι' _ _ _ _ s₀ a a' d c' (b.trans b'.symm)
    have e : ∀ v, g *ᵥ reindexRat ι v = reindexRat ι' v := fun v => (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) g2)
    rwa [← (tr D D' g g1).2.1, e, e]
  obtain ⟨t, ht⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds (eventually_all.2 ev)
  refine ⟨∏ i, (t i).den, fun D ι X sp le hDataSpec => ⟨hDataSpec.2.2.2.1 _ hy, fun a a0 => ?_⟩⟩
  replace ht : 256 * c * hPolar D (reindexRat ι y₀) (realMatrix ι *ᵥ (countable_algebraicClosure_rat t - y₀)) < 1 := ht ⟨D.n, Nat.lt_succ_of_le le⟩ D ι X sp rfl hDataSpec
  obtain ⟨⟨q, q0, hqSpec, hqBound⟩, -, -, m, -⟩ := hDataSpec
  obtain ⟨-, -, -, -, -, -, n1, neg_one_zpow_mul_self3⟩ := num D le _ (m _ hy) _ (m _ hy)
  have pd : ∀ v, v ≠ 0 → 0 < hPolar D (reindexRat ι y₀) v := fun v => (mem_periods_of_mem_domain (m _ hy)).2.dotProduct_mulVec_pos
  have nn : ∀ v, 0 ≤ hPolar D (reindexRat ι y₀) v := fun v => (mem_periods_of_mem_domain (m _ hy)).2.posSemidef.dotProduct_mulVec_nonneg v
  choose u hu using fun i k => exists_int_of_den_dvd4 (hqBound i k)
  choose w hw using fun k => exists_int_of_den_dvd4 (Finset.dvd_prod_of_mem (fun i => (t i).den) (Finset.mem_univ k))
  have d0 : 0 < ∏ i, (t i).den := Finset.prod_pos fun i _ => (t i).pos
  generalize ∏ i, (t i).den = d at hw d0 ⊢
  have eT : countable_algebraicClosure_rat (matrixCentralizer (of u *ᵥ w)) = (d * q : ℝ) • (reindexRat ι y₀ + realMatrix ι *ᵥ (countable_algebraicClosure_rat t - y₀)) := by
    rw [mulVec_sub, show reindexRat ι y₀ = realMatrix ι *ᵥ y₀ from rfl, add_sub_cancel, realMatrix_mulVec_cast]
    refine funext fun i => (congrArg Rat.cast (show matrixCentralizer (of u *ᵥ w) i = d * q * (ι *ᵥ t) i from ?_)).trans (by simp [countable_algebraicClosure_rat])
    simp only [matrixCentralizer, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, of_apply, ← hu, ← hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hQuadCast : ∀ x : Vec2 D.n ℤ, countable_algebraicClosure_rat (matrixCentralizer x) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat (matrixCentralizer x) = (x ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ x : ℤ) := fun x => by
    simp [countable_algebraicClosure_rat, matrixCentralizer, killingMatrix2, mulVec, dotProduct]
  have hAdBound := hQuadCast (ad D.L ℤ (of u *ᵥ w) *ᵥ a)
  rw [show countable_algebraicClosure_rat (matrixCentralizer (ad D.L ℤ (of u *ᵥ w) *ᵥ a)) = ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer (of u *ᵥ w))) *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) from funext fun i =>
    (RingHom.map_mulVec ((Rat.castHom ℝ).comp (Int.castRingHom ℚ)) _ a i).trans (by rw [ad_map4]; rfl), eT, ad_smul, ad_add, smul_mulVec, add_mulVec,
    mulVec_smul, smul_dotProduct, dotProduct_smul, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    killing_symm (ad D.L ℝ (realMatrix ι *ᵥ _) *ᵥ _) (ad D.L ℝ (reindexRat ι y₀) *ᵥ _), smul_eq_mul, smul_eq_mul] at hAdBound
  have hPosDef := pd (countable_algebraicClosure_rat (matrixCentralizer a)) fun e => a0 (funext fun i => by simpa [countable_algebraicClosure_rat, matrixCentralizer] using congrFun e i)
  have hOneLe := hQuadCast a
  change 1 ≤ _ * hPolar D _ _
  generalize countable_algebraicClosure_rat (matrixCentralizer a) = b at hAdBound hOneLe hPosDef ⊢
  generalize realMatrix ι *ᵥ (countable_algebraicClosure_rat t - y₀) = v at hAdBound ht
  generalize reindexRat ι y₀ = y at *
  have f : hPolar D y b = -(b ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ b) + 2 * ((ad D.L ℝ y *ᵥ b) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ ad D.L ℝ y *ᵥ b) := by
    rw [killing_ad_mulVec_left, hPolar, show D.twistedKillingForm y = -(killingMatrix2 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) from rfl]
    simp only [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_smul, dotProduct_neg,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have c1 : (1 : ℝ) ≤ c := by exact_mod_cast c0
  have b1 := abs_le.1 (abs_le_of_sq_le_sq (b := hPolar D y b / 16) ((neg_one_zpow_mul_self3 _ _).2.trans ((mul_le_mul ((neg_one_zpow_mul_self3 y b).1.trans
    (mul_le_mul_of_nonneg_right n1 hPosDef.le)) (neg_one_zpow_mul_self3 v b).1 (nn _) (by positivity)).trans (by nlinarith [mul_pos hPosDef hPosDef]))) (by positivity))
  have hAbsBound := abs_le.1 ((abs_le_of_sq_le_sq ((neg_one_zpow_mul_self3 _ _).2.trans_eq (sq _).symm) (nn _)).trans ((neg_one_zpow_mul_self3 v b).1.trans
    (mul_le_mul_of_nonneg_right (show hPolar D y v ≤ 1 / 16 by nlinarith [nn v]) hPosDef.le)))
  have s0 : (0 : ℝ) < (d * q) ^ 2 := by positivity
  have z : (0 : ℝ) < (2 * ((ad D.L ℤ (of u *ᵥ w) *ᵥ a) ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ ad D.L ℤ (of u *ᵥ w) *ᵥ a) - (d * q) ^ 2 * (a ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ a) : ℤ) := by
    push_cast; rw [← hAdBound, ← hOneLe]; nlinarith
  have hOneLeCast := (Int.cast_one_le_of_pos (R := ℝ) (Int.cast_pos.1 z))
  have l : ((d : ℝ) * q) ^ 2 ≤ (d * X) ^ 2 := by gcongr
  push_cast at hOneLeCast ⊢
  rw [← hAdBound, ← hOneLe] at hOneLeCast
  nlinarith

end PureShimura2.SubdataAndModularForms.M
