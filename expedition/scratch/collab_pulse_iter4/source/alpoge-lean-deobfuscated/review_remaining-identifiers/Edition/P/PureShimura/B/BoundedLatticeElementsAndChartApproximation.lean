/- Reading edition
Studies matrices with bounded p-adic distortion, giving scaled inverses, bracket
preservation, lower triangularity, and formulates statements on integral automorphisms and
dense chart approximations for lifted lattice data.
-/

import P.PureShimura.E.EtaleChartsDensityAndFiniteCovers
import P.PureShimura.Q.QuasiperiodicLiftTransportLemmas
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.centralizerSet
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2 MvPowerSeries
open Lie (isAutomorphismMatrix)
open Transfer4 (WeightedLieData)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open Ideal (mem_span_singleton)
variable {p : ℕ} {A : Type} [CommRing A]
section
variable {n l N : ℕ} {H : WeightedLieData n l} {μ ν : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {g u x : SquareMatrix n A}
theorem eq_of_mul_right (r : IsRegular (p : A)) (h : Upper p H Λ N x) (e : g * x = u * x) : g = u := h.2.1.elim fun y k =>
  smul_left_cancel_of_isRegular (r.pow (2 * N)) (by rw [← mul_one g, ← mul_one u, ← mul_smul_comm, ← mul_smul_comm, ← k, ← mul_assoc, e, mul_assoc])
theorem exists_scaled_left_inverse (r : IsRegular (p : A)) (h : Upper p H Λ N x) : ∃ y, y * x = (p : A) ^ (2 * N) • 1 := h.2.1.imp fun y k =>
  smul_left_cancel_of_isRegular (isRegular_det_of_upper r h) (by
    rw [← one_mul (y * x), ← smul_mul_assoc, smul_comm x.det, ← adjugate_mul, mul_assoc, ← mul_assoc x, k, smul_mul_assoc, one_mul,
      mul_smul_comm])
theorem preserves_bracket_of_bounded_pair (r : IsRegular (p : A)) (h : Upper p H Λ N x) (k : Upper p H Λ N (g * x)) : L.harm H.L g := fun v => by
  obtain ⟨y, e⟩ := h.2.1
  have := k.1 (y *ᵥ v)
  rw [mul_assoc, ← mul_smul_comm, h.1, ← mulVec_mulVec _ g, mulVec_mulVec v, e, ← mul_assoc, ← mul_assoc] at this
  refine smul_left_cancel_of_isRegular (r.pow (2 * N)) ?_
  simpa only [smul_mulVec, one_mulVec, mulVec_smul, L.ad_smul, mul_smul_comm, smul_mul_assoc] using eq_of_mul_right r h this
theorem conj (P : TorsionApproximation p A) (h : Upper p H ⊤ (2 * N) x) (a : isAutomorphismMatrix H.L u) (c : tailComplementSum p (4 * N + 1) u 1) : ∃ g, isAutomorphismMatrix H.L g ∧ g * x = x * u := by
  obtain ⟨y, e⟩ := exists_scaled_left_inverse P.1 h
  choose v hWitness using fun i j => mem_span_singleton.1 (c i j)
  obtain rfl : u = 1 + (p : A) ^ (4 * N + 1) • of v := eq_add_of_sub_eq' (Matrix.ext hWitness)
  have k : (1 + (p : A) • (x * of v * y)) * x = x * (1 + (p : A) ^ (4 * N + 1) • of v) := by
    rw [add_mul, mul_add, smul_mul_assoc, mul_assoc, e, mul_smul_comm, mul_smul_comm, smul_smul, one_mul, mul_one, mul_one, ← pow_succ',
      show 2 * (2 * N) = 4 * N by ring]
  exact ⟨_, ⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_p_dvd_sub_unit P.2 isUnit_one (by
    rw [det_one_add_smul, add_assoc, add_sub_cancel_left]
    exact dvd_add (dvd_mul_left _ _) ((dvd_pow_self _ two_ne_zero).mul_left _))), preserves_bracket_of_bounded_pair P.1 h (k ▸ upper_mul h (upper_zero_of_automorphism (diagEntryForm a)))⟩, k⟩
theorem diagonal_pow_bounded (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : Upper p H ⊤ N (diagonal fun i => (p : A) ^ (N - H.wt i ⬝ᵥ ν).toNat) := by
  simp only [abs_le] at h
  refine ⟨fun x => ?_, ⟨diagonal fun i => (p : A) ^ (N + H.wt i ⬝ᵥ ν).toNat, ?_⟩, fun _ _ _ => trivial⟩
  · rw [← smul_mul_assoc, ← diagonal_smul]
    refine intervalGrading (μ := ν) _ _ _ (fun q i j e => ?_) x
    have := h q; have := h i; have := h j
    rw [Pi.smul_apply, smul_eq_mul, ← pow_add, ← pow_add]; congr 1; omega
  · rw [diagonal_mul_diagonal, smul_one_eq_diagonal]
    congr 1; funext i
    have := h i
    rw [← pow_add]; congr 1; omega
theorem diagScale_bounded (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : Upper p H ⊤ (2 * N) (diagScale p H μ N ν A) :=
  diagonal_pow_bounded (N := 2 * N) (ν := ν + (N : ℤ) • μ) fun i => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (w i) (Int.natCast_nonneg N)
    rw [abs_mul, Nat.abs_cast]; push_cast; linarith [h i]
theorem lowerTriangular_of_mem_G (h : g ∈ FiniteGrowthAlgebra.G H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) ⊤) : isWeightTriangular H μ g :=
  (sup_le (c := (⟨⟨{g | isWeightTriangular H μ g}, isWeightTriangular_mul⟩, Witness.isWeightTriangular_one⟩ : Submonoid (SquareMatrix n A))) (fun _ t => (exists_diagonal_of_mem_torus t).elim fun d e => e ▸ diagonal_isWeightLowerTriangular d)
    (Submonoid.closure_le.2 (by
      rintro _ ⟨i, -, m, a, -, rfl⟩
      have f : isWeightTriangular H μ (ad H.L A (Pi.single i 1)) := isWeightTriangular_iff_subFamily.2 (IsIrreducibleClosed.ad fun j u => by
        obtain rfl : j = i := by_contra fun k => u (Pi.single_eq_of_ne k _)
        exact (show H.wt j ⬝ᵥ μ = 0 from m.2).ge)
      intro j k q
      simp only [FiniteGrowthAlgebra.x, Matrix.add_apply, Matrix.smul_apply, sq, f j k q, isWeightTriangular_mul f f j k q, Witness.isWeightTriangular_one j k q, smul_zero, add_zero]))) h
end
def integralAutomorphismStatement : Prop := ForAllPrimes fun {p} e _ => (∀ g ∈ FiniteGrowthAlgebra.G e.H (FiniteGrowthAlgebra.hPrimeCase ⊤ e.μ) (⊤ : Subring e.W), isAutomorphismMatrix e.H.L g) ∧
  (∀ g ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing, ∃ g' ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing, g * g' = 1) ∧ ∀ N, ∀ x ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N, Upper p e.H ⊤ (2 * N) x ∧ isWeightTriangular e.H e.μ x
theorem integral_automorphism_statement_holds (w : boundedFiberWitnesses) (rel : FiniteGrowthAlgebra.BoundedSeminormKernelGenerators) : integralAutomorphismStatement := fun s => (rel _ _ s.H s.hH.1).imp fun c h => ⟨h.1, fun p e u l => by
  subst u
  obtain ⟨a, b, k⟩ := Nat.Coprime.cast (R := e.W) (e.v.hp.1.coprime_factorial_of_lt l)
  obtain ⟨d, o⟩ := (isUnit_of_mul_isUnit_right (isUnit_of_p_dvd_sub_unit (exists_rat_point_near w e).2.1.2 isUnit_one ⟨-a, by linear_combination k⟩ :
    IsUnit (b * c.factorial))).exists_left_inv
  have r := (h.2 (FiniteGrowthAlgebra.hPrimeCase ⊤ e.μ) e.W ⊤ ⟨d, trivial, o⟩).2.1
  refine ⟨fun g m => (r g m).1, fun g m => (r g m.1).2.2.imp fun g' q => ⟨⟨q.1, (r g m.1).1.1.mul_left_cancel ?_⟩, q.2⟩, ?_⟩
  · rw [q.2, ← m.2, ← Matrix.map_mul, q.2, Matrix.map_one _ (map_zero _) (map_one _)]
  · rintro N _ ⟨ν, g, m, q, rfl⟩
    exact ⟨upper_mul (diagScale_bounded (abs_weight_dot_le_one2 e.toTaggedSlotIndex) q) (upper_zero_of_automorphism (diagEntryForm (r g m.1).1)), isWeightTriangular_mul (diagonal_isWeightLowerTriangular _) (lowerTriangular_of_mem_G m.1)⟩⟩

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} [Fact p.Prime] {e : Environment D 𝒞 p} {α β : SquareMatrix D.n ℚ} {d k M N : ℕ}
theorem den_eq_one_of_coprime2 {x : ℚ} (c : d.Coprime p) (h : ((d * k : ℕ) * x).den = 1) (u : ∀ q : PrimesAwayFromP p, ‖(x : ℚ_[q.1.1])‖ ≤ 1) : (k * x).den = 1 := by
  by_contra n
  obtain ⟨q, hq, hQDvd⟩ := Nat.exists_prime_and_dvd n
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun z => (fact_prime (p := p)).ne_one (by simpa [z] using c)
  have := Rat.den_dvd ((d * k : ℕ) * x).num d
  rw [Rat.divInt_eq_div, (Rat.den_eq_one_iff _).1 h, Nat.cast_mul, mul_assoc, Int.cast_natCast, mul_div_cancel_left₀ _ d0] at this
  refine not_dvd_den_of_norm_le_one (p := p) (q := ⟨⟨q, hq⟩, fun z => hq.ne_one (Nat.eq_one_of_dvd_coprimes c ?_ ?_)⟩) ?_ hQDvd
  · exact hQDvd.trans (Int.natCast_dvd_natCast.1 this)
  · exact dvd_of_eq z
  · rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]; exact mul_le_one₀ (norm_natCast_le_one5 _ _) (norm_nonneg _) (u _)
theorem height_of_coprime2 (c : d.Coprime p) (h : IsBoundedIsogeny D D (d * k) α) (u : auxWidth p α ∈ levelCongruenceSet D p M) : IsBoundedIsogeny D D k α := by
  have v := congruent_one_zero_iff.1 u.2.2
  rw [padic_inv_eq_of_admissible h] at v
  obtain ⟨a, b, c1, c2, hIntegral, hIntegralAux⟩ := absoluteHeight_iff.1 h
  exact absoluteHeight_iff.2 ⟨Nat.pos_of_mul_pos_left a, b, c1, c2, mem_all_valuation_iff_integral.1 fun i j => den_eq_one_of_coprime2 c (mem_all_valuation_iff_integral.2 hIntegral i j) fun q => entry_bound_one_of_mem_levelSet u i j,
    mem_all_valuation_iff_integral.1 fun i j => den_eq_one_of_coprime2 c (mem_all_valuation_iff_integral.2 hIntegralAux i j) fun q => v q i j⟩
theorem weightLevelSet (D : Datum2) (L j : ℕ) : ∃ κ : SquareMatrix D.n (ZMod L) → SquareMatrix D.n (HasBoundedProjectiveCoords p), (∀ i, κ i ∈ levelCongruenceSet D p 3) ∧
    ∀ α, IsBoundedIsogeny D D (p ^ j) α → auxWidth p α ∈ levelCongruenceSet D p 3 → ∃ i, congruentModAwayFromP L (auxWidth p α) (κ i) := by
  have : ∀ i : SquareMatrix D.n (ZMod L), ∃ κ ∈ levelCongruenceSet D p 3, ∀ α B, Transfer4.queryKey B = ((p ^ j : ℕ) : ℚ) • α → auxWidth p α ∈ levelCongruenceSet D p 3 → B.map Int.cast = i →
      congruentModAwayFromP L (auxWidth p α) κ := fun i => by
    by_cases h : ∃ α B, Transfer4.queryKey B = ((p ^ j : ℕ) : ℚ) • α ∧ auxWidth p α ∈ levelCongruenceSet D p 3 ∧ B.map Int.cast = i
    · obtain ⟨β, B', hBeta, hBPrime, hBetaSpec⟩ := h
      refine ⟨_, hBPrime, fun α B a1 _ a3 => congruentMod_of_eqv fact_prime ?_⟩
      choose t ht using fun r s => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).1 (congrFun₂ (hBetaSpec.trans a3.symm) r s)
      refine ⟨j, of t, ?_⟩
      rw [smul_sub, ← Nat.cast_pow, ← a1, ← hBeta]
      exact Matrix.ext fun r s => by simpa [Transfer4.queryKey] using congrArg (Int.cast : ℤ → ℚ) (ht r s)
    · exact ⟨1, one_mem_levelSet, fun α B a b c => absurd ⟨α, B, a, b, c⟩ h⟩
  choose κ a b using this
  exact ⟨κ, a, fun α h u => (absoluteHeight_iff.1 h).2.2.2.2.1.elim fun B k => ⟨_, b _ α B k u rfl⟩⟩
def approxChartWitness {L : ℕ} {a : LevelStructure2 e L} (N : ℕ) (a' : LevelStructure2 e L) (κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)) (x : a.R →+* e.W) (x' : a'.R →+* e.W) (Γ : MatrixGroup e) : Prop :=
  ∃ α y, IsInvariantFamily e N α y ∧ IsSplitGadget e N a a' κ α y (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι)
def hOneLe11 : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ N, forAllLiftStructures e (4 * N + 1) fun {L _ U _} I => U.Db → ∀ n ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N,
  ∃ a' ∈ e.𝒜 L, ∃ κ ∈ levelCongruenceSet D p 3, U.Lower2 {z | ∃ x' g, isAutomorphismMatrix e.H.L g ∧ approxChartWitness N a' κ (z.comp I.x) x' (g * n * I.e.map z)}
theorem complex_rho_grade_one_blocks (w : boundedFiberWitnesses) (base15 : integralAutomorphismStatement) (mem_roots_map_of_eval_eq_zero : ExistsRigidFrame) (preserves_of_rel : MatchingSectionsDense) (inducedMap : compatibleLevelsExist) : hOneLe11 := forAllLargePrime_bind (toE base15) <| forAllLargePrime_bind mem_roots_map_of_eval_eq_zero <| forAllLargePrime_bind preserves_of_rel <| forAllLargePrime_bind inducedMap <|
    of_forall_large_prime fun D C p _ e _ h3 _ inducedMap _ preserves_of_rel _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ _ base15 N M c a m U φ I l nb index _ ⟨ν, g₀, m₀, hν, en⟩ => by
  subst en
  obtain ⟨g₁, m₁, i₁⟩ := base15.2.1 g₀ m₀
  obtain ⟨𝓕, f1, f2, hFamilySpec⟩ := e.approxData.fin M c
  obtain ⟨κ, hKappaSpec, hKappaBound⟩ := weightLevelSet (p := p) D (3 * M) (2 * N)
  haveI := f2.to_subtype
  haveI : NeZero (3 * M) := ⟨fun z => by
    obtain rfl : M = 0 := by omega
    simp at c; omega⟩
  refine (mem_ideal_of_weightedHomogeneous index (preserves_of_rel _ E₀ mem_roots_map_of_eval_eq_zero M c a m U φ I l nb g₁ m₁) (fun i : ↥𝓕 × SquareMatrix D.n (ZMod (3 * M)) => {z | ∃ x' g, isAutomorphismMatrix e.H.L g ∧
    approxChartWitness N i.1.1 (κ i.2) (z.comp I.x) x' (g * (diagScale p e.H e.μ N ν e.W * g₀) * I.e.map z)}) ?_).elim fun i h => ⟨i.1, f1 i.1.2, _, hKappaSpec i.2, h⟩
  rintro z - ⟨-, β, E, ε, ⟨d, cd, hb⟩, u, hUSpec, cp⟩
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := mem_roots_map_of_eval_eq_zero
  obtain ⟨τ, s, hs, ⟨h, hTauSpec, hTypeBound, hTypeCondition, hTypeCondition2⟩, v⟩ := f.ty2 N ν hν
  have k := isogeny_trans (isogeny_trans hTypeBound (pow_height_and_renaming f.del.1 f.del.2 N).1) (admissible_inv hb)
  obtain ⟨d', β', hDPrime, hb', hGraphRelation⟩ := (inducedMap.2.2.1 _ (mem_gen_of_admissible k)).2
  rw [padic_inv_eq_of_admissible hb', ← adelic_map_mul] at hGraphRelation
  replace hb' := admissible_inv hb'
  generalize β'⁻¹ = β' at hb' hGraphRelation
  have hCancelBeta : β' * (τ * e.δ ^ N * β⁻¹) * β = β' * (τ * e.δ ^ N) := by rw [mul_assoc, mul_assoc, admissible_inv_mul hb, mul_one]
  have ha : IsBoundedIsogeny D D (p ^ (2 * N)) _ := height_of_coprime2 (hDPrime.mul_left cd) (by convert isogeny_trans hb' k using 1; ring) hGraphRelation
  generalize β' * (τ * e.δ ^ N * β⁻¹) = α at hCancelBeta ha hGraphRelation
  obtain ⟨a', m', hAPrime, E', u'⟩ := hFamilySpec _ (e.rowSchedule _ _ _ ha (inChart_of_onChart u))
  obtain ⟨i, hi⟩ := hKappaBound α ha hGraphRelation
  obtain ⟨x, ε₀, -, e2, -, hEstimate, -⟩ := r M c a m β _ E ⟨d, cd, hb⟩ u
  obtain rfl : ε₀ = ε := Matrix.map_injective (e.w.V.subtype_injective.comp (iota_injective2 e.toLoc)) (left_cancel_of_onChart u (show netParams e ε₀ * E = netParams e ε * E by
    simpa only [Matrix.mul_assoc, ratMatrix_mul_inv_of_isogeny hb, Matrix.mul_one] using congrArg (fun x : EnvironmentMatrix e => x * ratMatrixToComplex β⁻¹) (hEstimate.trans hUSpec.symm)))
  obtain ⟨x', ε', rfl, f2, -, hEstimatePrime, -⟩ := r M c a' (f1 m') β' hAPrime E' ⟨d', hDPrime, hb'⟩ (translate_translate_basepoint_eq hTauSpec hCancelBeta ▸ u')
  have b := bounded_mul4 (diagEntryForm (base15.1 _ m₀.1)) (map_ringHom2 (diagEntryForm I.fr.1.1) z)
  obtain ⟨g, g2, hConjRelation⟩ := conj (exists_rat_point_near w _).2.1 (diagScale_bounded (abs_weight_dot_le_one2 e.toTaggedSlotIndex) hν) (bounded_mul4 (diagEntryForm e2) (nonsing_inv b)).1 fun i j => by
    rw [← mul_nonsing_inv _ (bounded_det2 b), ← sub_mul, ← one_mul ε₀, ← i₁, mul_assoc, ← mul_sub, mul_assoc]
    exact AuxiliaryHypothesis.mul_apply_mem (fun i j => by rw [← neg_sub]; exact neg_mem (cp i j)) _ _ i j
  refine ⟨(⟨a', m'⟩, i), x', _, (bounded_mul4 (nonsing_inv (diagEntryForm f2)) (bounded_mul4 (diagEntryForm (base15.1 s (Submonoid.mem_sup_left hs.1))) (diagEntryForm g2))).1, α, _,
    ⟨d * d', β, β', τ, h, cd.mul_left hDPrime, mul_one β ▸ isogeny_trans hb (admissible_one2 hb'.1), one_mul β' ▸ isogeny_trans (admissible_one2 hb.1) hb', rfl, hTauSpec, hTypeBound, hTypeCondition, hTypeCondition2, hCancelBeta⟩,
    ha, hi, E, E', u, u', ?_⟩
  rw [show ε'⁻¹ * (s * g) * (diagScale p e.H e.μ N ν e.W * g₀) * I.e.map z = ε'⁻¹ * (s * diagScale p e.H e.μ N ν e.W * ε₀) by
    rw [← nonsing_inv_mul_cancel_right _ ε₀ (bounded_det2 b), mul_assoc s, ← mul_assoc (diagScale _ _ _ _ _ _), ← hConjRelation]; simp only [mul_assoc]]
  obtain ⟨t, rfl⟩ := exists_diagonal_of_mem_torus ht
  obtain ⟨s, rfl⟩ := exists_diagonal_of_mem_torus hs.1
  have cm : diagonal t * netParams e (diagonal s * diagScale p e.H e.μ N ν e.W) = netParams e (diagonal s * diagScale p e.H e.μ N ν e.W) * diagonal t := by
    rw [diagScale, diagonal_mul_diagonal, show netParams e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : netParams e ε'⁻¹ * netParams e ε' = 1 := by
    rw [← complexify_mul2, nonsing_inv_mul _ (isUnit_det2 f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = netParams e _ * E
  rw [← mul_one α, ← admissible_mul_inv hb, ← mul_assoc, hCancelBeta, ← Matrix.one_mul E', ← i, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), hEstimatePrime, Matrix.mul_assoc _ (netParams e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, complexify_mul2 _ F, ← Matrix.mul_assoc _ _ (netParams e F), cm, Matrix.mul_assoc _ _ (netParams e F), ← hUSpec, complexify_mul2 ε'⁻¹, complexify_mul2 _ ε₀]
  simp only [Matrix.mul_assoc, ratMatrix_mul_inv_of_isogeny hb, Matrix.mul_one]

end PureShimura2.FrobeniusChartsAndTransfer.centralizerSet
