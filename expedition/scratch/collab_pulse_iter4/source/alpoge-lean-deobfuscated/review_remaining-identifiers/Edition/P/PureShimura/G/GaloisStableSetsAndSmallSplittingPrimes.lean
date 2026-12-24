/- Reading edition
Defines Galois-stable sets of complex numbers and inertia-unramified levels, then shows
finite stable algebraic sets have such levels and admit small good primes, or prime pairs,
with polylogarithmic bounds.
-/

import P.PureShimura.E.EigenvalueIntegralityAndDenominators
import P.PureShimura.A.ArithmeticHypothesesForFrobeniusTori
import P.Siegel.R.RamificationHeightStatements
import P.AdditionalResults.T.ThetaArithmeticAndTracePairingBounds
import P.Siegel.D.DyadicThetaDependenceHypotheses
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ZilberPinkStatement2
open Module IntermediateField NumberField
open Transfer4 (RulePiece)
open hasTranslationInvariantSize (One IsIntegralAutomorph)
open Top (TriBits)
variable {Y : Set ℂ} {M : ℕ}

theorem ext' (K : TriBits) [FiniteDimensional ℚ K] (ι : K →ₐ[ℚ] ℂ) : ∃ σ : IsIntegralAutomorph, ∀ a : K, σ a = ι a :=
  (Siegel2.F.complex_extensions_and_independence K.toSubfield (finBasis ℚ K).equivFun.injective.countable).1 ι.toRingHom
def isGaloisStable (Y : Set ℂ) : Prop := ∀ σ : IsIntegralAutomorph, ∀ a ∈ Y, σ a ∈ Y
def IsFixedByInertia (Y : Set ℂ) (M : ℕ) : Prop := 0 < M ∧ ∀ (l : ℕ) (O : ValuationSubring ℂ) σ, l.Prime → O.valuation l < 1 → Siegel2.uniformHeightOrSubspace.IsInertiaOnAlgebraic O σ →
  ¬ l ∣ M → ∀ a ∈ Y, σ a = a
theorem valuation_sub_lt_one_of_inertia {O σ} (h : Siegel2.uniformHeightOrSubspace.IsInertiaOnAlgebraic O σ) {a : ℂ} (i : IsIntegral ℤ a) : O.valuation (σ a - a) < 1 :=
  h a (i.tower_top (A := ℚ)).isAlgebraic (mem_of_isIntegral O i)
theorem exists_fixedByInertia (f : Y.Finite) (s : isGaloisStable Y) (h : ∀ a ∈ Y, IsAlgebraic ℚ a) : ∃ M, IsFixedByInertia Y M :=
  (exists_separating_denominator f h).imp fun M e => ⟨e.1, fun l O σ p v i d a m => ((e.2 a m).2 _ (s σ a m) O (by
    simpa using valuation_sub_lt_one_of_inertia i (e.2 a m).1)).resolve_left fun t => d (p.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1 (val_one2 O p v t)))⟩
theorem exists_iterated_contraction (f1 : ThetaMatrixArithmetic.pairedRowProduct) (hFieldBound7 : Siegel2.uniformHeightOrSubspace.FieldEnlargementBound) (hInertiaBound : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound) (ch : E.BoundedFrobeniusPrime) (pl : PadicFrobeniusLift.CoordinateDenominatorBound) (m : ℕ) : ∃ c : ℕ, ∀ Y M, Y.Finite →
    Y.ncard ≤ m → isGaloisStable Y → IsFixedByInertia Y M → FiniteDimensional ℚ (adjoin ℚ Y) ∧ IsGalois ℚ (adjoin ℚ Y) ∧ ∀ r, 0 < r → ∃ p,
      (¬ p ∣ M ∧ ∃ v : RulePiece p, One v (adjoin ℚ Y)) ∧ 0 < p ∧ ¬ p ∣ r ∧ (p : ℝ) ≤ (Real.log M + Real.log r + 2) ^ c := by
  classical
  obtain ⟨c, ch⟩ := ch
  obtain ⟨c', hFieldBound7⟩ := hFieldBound7
  refine ⟨((m + 1) ^ m + ((m + 1) ^ m) ^ c' + 1 + 1) * c, fun Y M f hm s ⟨M0, u⟩ => ?_⟩
  have := f.fintype
  obtain ⟨k, _, -, hChartBounds, hkAddTwo⟩ := f1 ⊥ Y Subtype.val (Fintype.piFinset fun _ => Y.toFinset) fun σ _ =>
    Fintype.mem_piFinset.2 fun a => Set.mem_toFinset.2 (s σ a a.2)
  have le : adjoin ℚ Y ≤ k := adjoin_le_iff.2 fun a m => hkAddTwo ⟨a, m⟩
  have : FiniteDimensional ℚ (adjoin ℚ Y) := .of_injective (inclusion le).toLinearMap (inclusion_injective le)
  have dg : (finrank ℚ (adjoin ℚ Y) : ℝ) ≤ ((m + 1) ^ m : ℕ) := Nat.cast_le.2 ((finrank_le_of_le_right le).trans (hChartBounds.trans (by
    rw [IntermediateField.finrank_bot, one_mul, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Set.toFinset_card,
      Set.fintypeCard_eq_ncard]
    exact (Nat.pow_le_pow_left (Nat.le_succ_of_le hm) _).trans (Nat.pow_le_pow_right m.succ_pos hm))))
  refine ⟨this, isGalois_of_stable2 _ fun ι a => ?_, fun r hrMem => ?_⟩
  · obtain ⟨σ, e⟩ := ext' _ ι
    exact e a ▸ adjoin_le_iff (T := (adjoin ℚ Y).comap σ.toRingHom.toRatAlgHom).2 (fun b m => subset_adjoin ℚ Y (s σ b m)) a.2
  have : NumberField (adjoin ℚ Y) := {}
  have hPrimeDvdM : ∀ l : ℕ, l.Prime → (l : ℤ) ∣ discr (adjoin ℚ Y) → l ∣ M := fun l p d => by_contra fun z =>
    let ⟨O, σ, a, b, x, x1, hFixField⟩ := hInertiaBound _ l p d
    hFixField (adjoin_le_iff (T := ((σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2
      (u l O σ p a b z) x1)
  generalize adjoin ℚ Y = L at *
  obtain ⟨p, Q, p1, p2, hBoundedPreds, hIntegrality, hEvalAdNeg, hTwoPowLe⟩ := ch L L 1 (M * r) (mul_pos M0 hrMem)
  obtain ⟨v, v1, -, -, v2⟩ := pl L L (algebraMap L ℂ) 1 p Q p1 (fun z => p2 ((hPrimeDvdM p p1 z).mul_right r)) hBoundedPreds hIntegrality hEvalAdNeg
  refine ⟨p, ⟨fun z => p2 (z.mul_right r), v, v1, fun a m => v2 ⟨a, m⟩⟩, p1.pos, fun z => p2 (z.mul_left M), hTwoPowLe.trans ?_⟩
  have d1 := hFieldBound7 L
  rw [← Real.log_prod fun l a => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors a).ne', ← Nat.cast_prod] at d1
  have d2 := d1.trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) dg c') (Real.log_le_log (Nat.cast_pos.2 (Finset.prod_pos
    fun l a => Nat.pos_of_mem_primeFactors a)) (Nat.cast_le.2 (Nat.le_of_dvd M0 (Finset.prod_primes_dvd M
      (fun l a => (Nat.prime_of_mem_primeFactors a).prime) fun l a => hPrimeDvdM l (Nat.prime_of_mem_primeFactors a)
        (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors a)))))) (Real.log_natCast_nonneg _) (by positivity))
  have d3 : 0 ≤ Real.log |(discr L : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have l1 := Real.log_natCast_nonneg M
  have hLogNonneg := Real.log_natCast_nonneg r
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 M0.ne') (Nat.cast_ne_zero.2 hrMem.ne'), pow_mul, pow_succ _ (_ + 1)]
  refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right (natCast_le_pow_of_two_le (by linarith) _) (by linarith))) c
  generalize (m + 1) ^ m = e at *
  push_cast
  have : (0 : ℝ) ≤ e := e.cast_nonneg
  have : (0 : ℝ) ≤ e ^ c' := by positivity
  nlinarith
theorem eq_zero_of_zsmul_eq_zero (dyadic_theta_dependence2 : Siegel2.ThetaAndLieBounds.ValuationBoundStatement) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (hFieldBound7 : Siegel2.uniformHeightOrSubspace.FieldEnlargementBound) (hInertiaBound : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound) (ch : E.BoundedFrobeniusPrime) (pl : PadicFrobeniusLift.CoordinateDenominatorBound) (m : ℕ) : ∃ c : ℕ, ∀ Y M,
    Y.Finite → Y.ncard ≤ m → isGaloisStable Y → IsFixedByInertia Y M → FiniteDimensional ℚ (adjoin ℚ Y) ∧ IsGalois ℚ (adjoin ℚ Y) ∧ ∀ k : TriBits,
      FiniteDimensional ℚ k → ∃ (p p' : ℕ) (v : RulePiece p) (v' : RulePiece p'), p ≠ p' ∧ (¬ p ∣ M ∧ One v (adjoin ℚ Y)) ∧
        (¬ p' ∣ M ∧ One v' (adjoin ℚ Y)) ∧ (∀ a ∈ k, v.σ a = v'.σ a) ∧ p * p' ≤ (⌈Real.log M⌉₊ + finrank ℚ k + 2) ^ c := by
  obtain ⟨c, h⟩ := exists_iterated_contraction f1 hFieldBound7 hInertiaBound ch pl m
  obtain ⟨b, g⟩ := dyadic_theta_dependence2.2 c
  refine ⟨b + b, fun Y M f hm s u => (h Y M f hm s u).imp_right (.imp_right fun h k _ => ?_)⟩
  obtain ⟨t, t1, t2⟩ := exists_finset_small_primes g (Real.log_natCast_nonneg M) h _ (le_refl (finrank ℚ k + 1))
  choose v hWitness using fun p : t => (t2 p p.2).1.2
  obtain ⟨p, p', d, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun p : t => (v p).σ.toRingHom.toRatAlgHom.comp k.val)
    (by rw [AlgHom.card, Fintype.card_coe, t1]; exact Nat.lt_succ_self _)
  exact ⟨p, p', v p, v p', Subtype.coe_ne_coe.2 d, ⟨(t2 p p.2).1.1, hWitness p⟩, ⟨(t2 p' p'.2).1.1, hWitness p'⟩,
    fun a m => AlgHom.congr_fun e ⟨a, m⟩, (Nat.mul_le_mul (t2 p p.2).2.2 (t2 p' p'.2).2.2).trans_eq (pow_add _ _ _).symm⟩
end PureShimura2.ZilberPinkStatement2
