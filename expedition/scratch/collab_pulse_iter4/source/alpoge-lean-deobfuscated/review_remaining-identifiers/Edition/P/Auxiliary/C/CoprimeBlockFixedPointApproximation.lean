/- Reading edition
Builds points fixed by disjoint coordinate stabilizers at pairwise coprime squarefree
levels of prescribed depth, lying near scaled block vectors, and derives Busemann pairing
and weighted Gram lower bounds that produce local approximation data.
-/

module
public import P.Auxiliary.L.LogarithmicGrowthBlockSizeLemmas

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels.ExpBounds
variable {R : GrowthScale} {a b c : ℕ → ℕ}

noncomputable def logDeriv2 (W : HeightEstimateModel R a b c) (d : HeightEstimateModel.Datum3 R) (k : d.ι) : W.X :=
  W.K (fun α : {α // d.matrixBlock α = k} => d.Z α) fun p => top R.n 1 p.2

def shiftedLogWidths (d : HeightEstimateModel.Datum3 R) : Set (ℕ → ℝ) :=
  Set.range fun p : d.σ × ℕ => fun i => d.z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem exists_coprime_block_fixed_points (W : HeightEstimateModel R a b c) (d : HeightEstimateModel.Datum3 R) {N : ℕ → ℕ} (hN : R.ExpBounded (constantLift N))
    (hNPos7 : ∀ i, 0 < N i) {m : ℕ} (l : Fin m → d.ι) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ β with l β = k, r * w < d.t k) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (Place2.fin (u β)).withinBounds R ∧ (Place2.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∀ β i, Nat.Coprime (u β i) (N i)) ∧
      (∃ H : Fin m → Set ProjectiveVarieties2, GrowthScale.DisjointCoordinateStabilizers H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • logDeriv2 W d (l β))) ≤ secondErrorBound R.n r * r * √W.toHeightModel.topGram := by
  classical
  obtain ⟨𝒢, h𝒢, hFamilySpec, hFamilyBound⟩ := W.good (shiftedLogWidths d) (Set.countable_range _)
  obtain ⟨Ps, hsub, hdisj, hN', hPsSpec⟩ := R.exists_disjoint_prime_products 𝒢 h𝒢 hFamilySpec N hN hNPos7 m hw
  have hPsSubset : ∀ β i, Ps β i ⊆ R.joinShiftedUnit i := fun β i => (hsub β i).trans (h𝒢 i)
  have hprime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (hPsSubset β i hP)).2
  set u : Fin m → ℕ → ℕ := fun β i => ∏ P ∈ Ps β i, P
  have huPos3 : ∀ β i, 0 < u β i := fun β i => Finset.prod_pos fun P hP => (hprime β i P hP).pos
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i) := fun i β β' hNonzero =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun Q hQ =>
      (Nat.coprime_primes (hprime β i P hP) (hprime β' i Q hQ)).2 fun hPQ =>
        Finset.disjoint_left.1 (hdisj i hNonzero) hP (hPQ ▸ hQ)
  obtain ⟨H, hH, hHSpec⟩ := exists_congruence_stabilizers d l huPos3 hw hPsSpec hcop hr ht
  have hExistsFixedPoint : ∀ β, ∃ p : W.B (.fin (u β)), (∀ g ∈ H β, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • logDeriv2 W d (l β))) ≤ secondErrorBound R.n r * r * √W.toHeightModel.topGram := by
    intro β
    obtain ⟨K, hK⟩ := hH.exists_subgroup β
    have hMemKIff : ∀ g, g ∈ K ↔ g ∈ H β := fun g => by rw [← SetLike.mem_coe, hK]
    obtain ⟨p, fix, controlled_approx_of_same_point⟩ := exists_fixed_point_approx W.toHeightModel (Ps := Ps β) (hPsSubset β)
      (fun P hP => hFamilyBound P (hP.mono fun i hi => hsub β i hi)) (fin_within_bounds_of_pos_log_limit hw (hPsSpec β))
      (σ := {α // d.matrixBlock α = l β}) (by rw [Fintype.card_subtype]; exact d.card _)
      (fun α => ⟨fun k => ⟨(α.1, k), rfl⟩, d.lowerLt α⟩) (d.hCoordFamily (l β)) hr K
      fun g hg α => hHSpec β g ((hMemKIff g).1 hg) α α.2
    exact ⟨p, fun g hg => fix g ((hMemKIff g).2 hg), controlled_approx_of_same_point⟩
  choose pt hfix hControlledApprox using hExistsFixedPoint
  refine ⟨u, pt, fun β => ⟨fin_within_bounds_of_pos_log_limit hw (hPsSpec β), GrowthScale.ultralimit_eq_of_tendsto (hPsSpec β)⟩, hcop, fun β i => ?_,
    fun β i => Nat.Coprime.prod_left fun P hP =>
      (Nat.Prime.coprime_iff_not_dvd (hprime β i P hP)).2 (hN' β i P hP),
    ⟨H, hH, hfix⟩, hControlledApprox⟩
  exact Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP Q hQ hNonzero =>
    Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hprime β i P hP) (hprime β i Q hQ)).2 hNonzero))
    fun P hP => (hprime β i P hP).squarefree

theorem local_pairing_lower_of_dist_le (W : HeightModel R) {𝔭 : Place2} (h : 𝔭.withinBounds R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (controlled_approx_of_same_point : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * pairing2 x ω - norm2 x * e ≤ W.busemannSlope 𝔭 x p := by
  have hb := W.gramLe 𝔭 x (r • ω) h
  have hl := W.pairing_sub_le_norm_mul_dist h x (W.ν 𝔭 (r • ω)) p
  rw [GramCone.gram_smul_right] at hb
  rw [dist_comm] at hl
  nlinarith [mul_le_mul_of_nonneg_left controlled_approx_of_same_point (show 0 ≤ norm2 x from dist_nonneg)]

theorem dist_local_zero_le_of_dist_le (W : HeightModel R) {𝔭 : Place2} (h : 𝔭.withinBounds R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (controlled_approx_of_same_point : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * norm2 ω + e := by
  have ht := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.busemann 𝔭 (r • ω) h, GramCone.normOf_smul] at ht
  linarith

theorem weighted_gram_lower_of_coeff_error (W : HeightEstimateModel R a b c) (d : HeightEstimateModel.Datum3 R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.heightFunctional d x - v * (∑ k, norm2 (logDeriv2 W d k)) * norm2 x ≤ ∑ k, s k * pairing2 x (logDeriv2 W d k) := by
  have key : ∀ k, d.t k * pairing2 x (logDeriv2 W d k) - v * norm2 (logDeriv2 W d k) * norm2 x ≤ s k * pairing2 x (logDeriv2 W d k) := fun k => by
    have h1 := (le_abs_self ((d.t k - s k) * pairing2 x (logDeriv2 W d k))).trans_eq (abs_mul _ _)
    have h2 := mul_le_mul (hs k) ((GramCone.abs_inner_le_norm_mul_norm x (logDeriv2 W d k)).trans_eq (mul_comm _ _)) (abs_nonneg _)
      ((abs_nonneg _).trans (hs k))
    nlinarith
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => key k
  rw [Finset.sum_sub_distrib] at this
  simpa [HeightEstimateModel.heightFunctional, logDeriv2, Finset.sum_mul, Finset.mul_sum, mul_assoc] using this

theorem exists_local_data_approx_blocks (W : HeightEstimateModel R a b c) (d : HeightEstimateModel.Datum3 R) {N : ℕ → ℕ} (hN : R.ExpBounded (constantLift N))
    (hNPos7 : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (hWitness : 0 < v) :
    ∃ τ : W.toHeightModel.LocalPointData, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, norm2 (logDeriv2 W d k) + secondErrorBound R.n r * √W.toHeightModel.topGram) ∧
      ∀ x, W.heightFunctional d x - (v * ∑ k, norm2 (logDeriv2 W d k) + (∑ k, d.t k) * (secondErrorBound R.n r * √W.toHeightModel.topGram)) * norm2 x ≤
        τ.weightedBusemannSlopeSum x := by
  classical
  choose B hB using fun k => exists_nat_mul_lt_le_add (d.t_pos k) hWitness
  obtain ⟨m, l, hl⟩ := exists_multiset_enumeration B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  set e := secondErrorBound R.n r * √W.toHeightModel.topGram with heDef2
  have he : 0 ≤ e := by rw [heDef2, secondErrorBound]; positivity
  have ht : ∀ k, ∑ β with l β = k, (r : ℝ) * (v / r) < d.t k := fun k => by
    have := hl fun k' => if k' = k then (r : ℝ) * (v / r) else 0
    rw [Finset.sum_filter, this, mul_div_cancel₀ _ hr'.ne']
    simpa using (hB k).1
  obtain ⟨u, pt, huPos, hcop, huBound, hN', hfix, hControlledApprox⟩ := exists_coprime_block_fixed_points W d hN hNPos7 l (div_pos hWitness hr') hr ht
  have hm : (m : ℝ) * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [this]
    exact Finset.sum_le_sum fun k _ => (hB k).1.le
  have hω : ∀ β, norm2 (logDeriv2 W d (l β)) ≤ ∑ k, norm2 (logDeriv2 W d k) := fun β =>
    Finset.single_le_sum (f := fun k => norm2 (logDeriv2 W d k)) (fun k _ => dist_nonneg) (Finset.mem_univ _)
  refine ⟨⟨m, u, pt, fun β => (huPos β).1, fun β β' hNonzero => Eventually.of_forall fun i => hcop i hNonzero, huBound, hfix,
      v * (∑ k, norm2 (logDeriv2 W d k) + e), fun β => ?_⟩, hN', hm, rfl, fun x => ?_⟩
  ·
    have h1 := dist_local_zero_le_of_dist_le W.toHeightModel (huPos β).1 (logDeriv2 W d (l β)) (r : ℝ≥0) (hControlledApprox β)
    push_cast at h1
    rw [(huPos β).2, div_mul_eq_mul_div, div_le_iff₀ hr']
    nlinarith [mul_le_mul_of_nonneg_left h1 hWitness.le, mul_le_mul_of_nonneg_left (hω β) (mul_nonneg hWitness.le hr'.le)]
  ·
    have hx : 0 ≤ norm2 x := dist_nonneg
    have hGramSubLeDepthMul : ∀ β, v * pairing2 x (logDeriv2 W d (l β)) - v * e * norm2 x ≤ (Place2.fin (u β)).depth R * W.busemannSlope _ x (pt β) := by
      intro β
      have h := local_pairing_lower_of_dist_le W.toHeightModel (huPos β).1 x (logDeriv2 W d (l β)) (r : ℝ≥0) (hControlledApprox β)
      push_cast at h
      rw [(huPos β).2, div_mul_eq_mul_div, le_div_iff₀ hr', heDef2]
      nlinarith [mul_le_mul_of_nonneg_left h hWitness.le]
    have hsum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => hGramSubLeDepthMul β
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hSumGramEq : ∑ β, v * pairing2 x (logDeriv2 W d (l β)) = ∑ k, (B k * v) * pairing2 x (logDeriv2 W d k) := by
      rw [hl fun k => v * pairing2 x (logDeriv2 W d k)]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hWeightedGramBound := weighted_gram_lower_of_coeff_error W d (s := fun k => B k * v) (v := v)
      (fun k => abs_le.2 ⟨by linarith [(hB k).1], by linarith [(hB k).2]⟩) x
    have hmul := mul_le_mul_of_nonneg_right hm (mul_nonneg he hx)
    change _ ≤ ∑ β, (Place2.fin (u β)).depth R * W.busemannSlope _ x (pt β)
    nlinarith [hsum, hSumGramEq, hWeightedGramBound, hmul]

end AuxiliaryTheory.GrowthScaleModels.ExpBounds
