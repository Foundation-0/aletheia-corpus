/- Reading edition
Tracks size bounds of polynomial expressions in independent coordinates under quotients
and division, and uses them to transfer membership in one valuation ring to another for
small elements.
-/

module
public import P.Arithmetic.T.TranscendenceBasisValuationInputs
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Arithmetic.P.PairHeightTransferPreliminaries

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.Complete2 ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

namespace IntegralityTransfer

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem aeval_mem_of_contains_coords {ι : Type} {O : ValuationSubring K} {z : ι → K} (hz : ContainsCoords O z) (c : MvPolynomial ι ℤ) :
    aeval z c ∈ O := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz.2 j)

theorem mem_of_mem_ring {O : ValuationSubring K} {z : Fin n → K} (hz : ContainsCoords O z) {s : K} (hs : s ∈ ring z) :
    s ∈ O := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hz.2 j
  | algebraMap q => rw [eq_ratCast]; exact hz.1 q
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem mem_of_monic_root {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    {p : Polynomial R} (hp : p.Monic) {b : K} (he : p.eval₂ φ b = 0) : b ∈ O := by
  let f : R →+* O := φ.codRestrict O hφ
  have hf : (algebraMap O K).comp f = φ := RingHom.ext fun _ => rfl
  have hint : IsIntegral O b := ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map, hf]; exact he⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact y.2

theorem mem_of_integral2 {O : ValuationSubring K} {z : Fin n → K} (hz : ContainsCoords O z) {b : K}
    (hb : IsIntegral (ring z) b) : b ∈ O := by
  obtain ⟨p, hp, he⟩ := hb
  exact mem_of_monic_root (algebraMap (ring z) K) (fun r => mem_of_mem_ring hz r.2) hp he

theorem eval₂_mem {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    (p : Polynomial R) {b : K} (hb : b ∈ O) : p.eval₂ φ b ∈ O := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun k _ => mul_mem (hφ _) (pow_mem hb _)

theorem valuation_mul_lt_one_of_mem_right {O : ValuationSubring K} {a b : K} (ha : O.valuation a < 1) (hb : b ∈ O) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 hb)).trans_lt ha

theorem derivation_aeval_eq_aeval_pderiv {D : Fin n → Derivation ℚ K K} {z : Fin n → K} (hD : isDualDerivationBasis D z) (j : Fin n)
    (p : MvPolynomial (Fin n) ℤ) : D j (aeval z p) = aeval z (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    have h1 : pderiv j (p * X k) = p * pderiv j (X k) + X k * pderiv j p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h1, map_mul, aeval_X, Derivation.leibniz, hp, hD j k, smul_eq_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp [pderiv_X_self]
    · simp [pderiv_X_of_ne (Ne.symm hjk), hjk]

theorem bounded_mod_monomial {h : ℕ} {c : MvPolynomial (Fin n) ℤ} (i : Fin n) (hc : Bounded2 h c) :
    Bounded2 h (modMonomial c (Finsupp.single i 1)) := by
  have hcoeff : ∀ m ∈ (modMonomial c (Finsupp.single i 1)).support,
      (modMonomial c (Finsupp.single i 1)).coeff m = c.coeff m := by
    intro m hm
    rw [mem_support_iff] at hm
    by_cases hle : Finsupp.single i 1 ≤ m
    · exact absurd (coeff_modMonomial_of_le _ hle) hm
    · exact coeff_modMonomial_of_not_le _ hle
  have hsub : (modMonomial c (Finsupp.single i 1)).support ⊆ c.support := by
    intro m hm
    have := hcoeff m hm
    rw [mem_support_iff] at hm ⊢
    rwa [← this]
  refine ⟨(Finset.sup_mono hsub).trans hc.1, le_trans ?_ hc.2⟩
  rw [Finset.sum_congr rfl fun m hm => congrArg Int.natAbs (hcoeff m hm)]
  exact Finset.sum_le_sum_of_subset hsub

theorem not_mem_vars_mod_monomial (c : MvPolynomial (Fin n) ℤ) (i : Fin n) :
    i ∉ (modMonomial c (Finsupp.single i 1)).vars := by
  rw [mem_vars]
  rintro ⟨d, hd, hi⟩
  rw [mem_support_iff] at hd
  apply hd
  apply coeff_modMonomial_of_le
  rw [Finsupp.single_le_iff]
  exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

def toIndependentFamily (z : Fin n → K) (hz : AlgebraicIndependent ℚ z) : IndependentParameterField :=
  { K := K, τ := Fin n, y := z, indep := hz }

theorem coordinate_small (z : Fin n → K) (l : Fin n) : AlgOfSize2 2 z (z l) := by
  obtain ⟨-, -, hX, -, hneg, -⟩ :=
    polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) 1 1 (X (some l)) (0 : MvPolynomial (Option (Fin n)) ℤ)
  obtain ⟨-, -, -, -, -, hAddBounded, -⟩ :=
    polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) 1 1 (-X (some l)) (X none)
  refine ⟨-X (some l) + X none, ?_, hAddBounded (hneg (hX _)) (hX _), by simp⟩
  rw [Ne, neg_add_eq_zero]
  exact fun h => Option.some_ne_none l (X_injective h)

variable {G : ℕ → ℕ}

theorem aeval_small (hL : Size2.BoxEstimates G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) {b : ℕ} (hb : 2 ≤ b)
    {c : MvPolynomial (Fin n) ℤ} (hc : Bounded2 b c) : AlgOfSize2 (G b) z (aeval z c) := by
  obtain ⟨-, -, -, hC, -⟩ := polynomial_bound_properties2 (Fin n) (Fin n) b b 0 0
  have h1 : Bounded2 b (1 : MvPolynomial (Fin n) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  exact (hL.2.1 (toIndependentFamily z hz) b (Fin n)).1 z (aeval z c) (fun l => alg_of_size_mono2 hb (coordinate_small z l))
    ⟨c, 1, hc, h1, by simp, by rw [map_one]; exact one_mul _⟩

theorem small_of_quotient (hL : Size2.BoxEstimates G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) {B : ℕ} (hB : 2 ≤ B) {y x : K}
    (hy : AlgOfSize2 B z y) (hx : QuotOfSize2 B (fun o : Option (Fin n) => o.elim y z) x) : AlgOfSize2 (G B) z x := by
  refine (hL.2.1 (toIndependentFamily z hz) B (Option (Fin n))).1 _ x (fun l => ?_) hx
  cases l with
  | none => exact hy
  | some j => exact alg_of_size_mono2 hB (coordinate_small z j)

theorem div_coordinate_small (hG : Good G) (hL : Size2.BoxEstimates G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n)
    {b : ℕ} {x : K} (hx : AlgOfSize2 b z x) : AlgOfSize2 (G^[3] b) z (x / z i) := by
  obtain ⟨-, -, -, -, hBoundE2, -⟩ := hL.1 (toIndependentFamily z hz) b x x hx hx
  obtain ⟨-, -, -, hinv, -⟩ := hL.1 (toIndependentFamily z hz) (G b) (z i) (z i) (hBoundE2 i) (hBoundE2 i)
  have hb : b ≤ G (G b) := (hG.lowerTail b).le.trans (hG.1 (hG.lowerTail b).le)
  obtain ⟨-, hmul, -⟩ := hL.1 (toIndependentFamily z hz) (G (G b)) x (z i)⁻¹ (alg_of_size_mono2 hb hx) hinv
  rw [div_eq_mul_inv]
  exact hmul

theorem coordinate_div_small (hG : Good G) (hL : Size2.BoxEstimates G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z)
    (i : Fin n) {b : ℕ} {x : K} (hx : AlgOfSize2 b z x) : AlgOfSize2 (G^[3] b) z (z i / x) := by
  obtain ⟨-, -, -, hinv, hBoundE2, -⟩ := hL.1 (toIndependentFamily z hz) b x x hx hx
  obtain ⟨-, hmul, -⟩ := hL.1 (toIndependentFamily z hz) (G b) (z i) x⁻¹ (hBoundE2 i) hinv
  rw [div_eq_mul_inv]
  exact alg_of_size_mono2 (hG.1 (hG.lowerTail (G b)).le) hmul

variable {O : ValuationSubring K} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

theorem div_coordinate_mem (hG : Good G) (hL : Size2.BoxEstimates G) (hz : AlgebraicIndependent ℚ z) (hD : isDualDerivationBasis D z) {b : ℕ}
    (hDerivMem23 : ∀ x ∈ O, AlgOfSize2 (G^[3] b) z x → ∀ j, D j x ∈ O) {x : K} (hxv : O.valuation x < 1)
    (hx : AlgOfSize2 b z x) : x / z i ∈ O := by
  by_contra hq
  have hx0 : x ≠ 0 := by rintro rfl; simp at hq
  have hu : z i / x ∈ O := by
    rcases O.mem_or_inv_mem (x / z i) with h | h
    · exact absurd h hq
    · rwa [inv_div] at h
  have hu1 : O.valuation (z i / x) < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hu) fun h1 => hq ?_
    rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
  have hxMem22 : x ∈ O := (O.valuation_le_one_iff x).1 hxv.le
  have h1 : D i (x * (z i / x)) = x * D i (z i / x) + z i / x * D i x := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hxz : x * (z i / x) = z i := by field_simp
  rw [hxz, hD i i, if_pos rfl] at h1
  have hlt : O.valuation (x * D i (z i / x) + z i / x * D i x) < 1 :=
    Valuation.map_add_lt _ (valuation_mul_lt_one_of_mem_right hxv (hDerivMem23 _ hu (coordinate_div_small hG hL hz i hx) i))
      (valuation_mul_lt_one_of_mem_right hu1 (hDerivMem23 x hxMem22 (alg_of_size_mono2 (hG.le_growth_iterate 3 b) hx) i))
  rw [← h1, map_one] at hlt
  exact lt_irrefl _ hlt

theorem adapted_of_small_derivatives (hG : Good G) (hL : Size2.BoxEstimates G) (hUnitDrop : DerivativeUnitDrop) (hz : AlgebraicIndependent ℚ z)
    (hD : isDualDerivationBasis D z) (hc : ContainsCoords O z) (hi : O.valuation (z i) < 1) {h : ℕ}
    (hDerivMem23 : ∀ x ∈ O, AlgOfSize2 (G^[3] (G (h * h + h + 2))) z x → ∀ j, D j x ∈ O) : isCoordinateDivisorialAt h O z i := by
  refine ⟨hc, hi, fun c hbc hdvd => ?_⟩
  have hzi : z i ≠ 0 := hz.ne_zero i
  have hsplit : aeval z c = z i * aeval z (divMonomial c (Finsupp.single i 1)) +
      aeval z (modMonomial c (Finsupp.single i 1)) := by
    conv_lhs => rw [← divMonomial_add_modMonomial_single c i]
    rw [map_add, map_mul, aeval_X]
  have hr1 : O.valuation (aeval z (modMonomial c (Finsupp.single i 1))) = 1 := by
    by_contra hNonzero
    have hlt := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (aeval_mem_of_contains_coords hc (modMonomial c (Finsupp.single i 1)))) hNonzero
    have hr0 : modMonomial c (Finsupp.single i 1) ≠ 0 := fun h0 => hdvd (X_dvd_iff_modMonomial_eq_zero.2 h0)
    obtain ⟨p, j, hp, hj, hpBound, hpd⟩ := hUnitDrop K O n h z _ hc hr0 (bounded_mod_monomial i hbc) hlt
    have hji : j ≠ i := by rintro rfl; exact not_mem_vars_mod_monomial c j hj
    have hx : AlgOfSize2 (G (h * h + h + 2)) z (aeval z p) :=
      aeval_small hL hz (by omega) (polynomial_bound_mono (by omega) hp)
    have hq := div_coordinate_mem (i := i) hG hL hz hD hDerivMem23 hpBound hx
    have hd := hDerivMem23 _ hq (div_coordinate_small hG hL hz i hx) j
    have heq : D j (aeval z p) = z i * D j (aeval z p / z i) := by
      have hp' : aeval z p = z i * (aeval z p / z i) := by field_simp
      conv_lhs => rw [hp']
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD j i, if_neg hji, mul_zero, add_zero]
    rw [← derivation_aeval_eq_aeval_pderiv hD j p, heq] at hpd
    exact (valuation_mul_lt_one_of_mem_right hi hd).ne hpd
  rw [hsplit, (O.valuation).map_add_eq_of_lt_right (by rw [hr1]; exact valuation_mul_lt_one_of_mem_right hi (aeval_mem_of_contains_coords hc _)), hr1]

theorem mem_of_adapted (hSmallSearch : ValuationIntegralityCriterion) {O' : ValuationSubring K} (hz : AlgebraicIndependent ℚ z) {h : ℕ}
    (hCoordDivisorial : isCoordinateDivisorialAt h O z i) (hc' : ContainsCoords O' z)
    (hValOne34 : ∀ b, IsIntegral (ring z) b → O.valuation b = 1 → O'.valuation b = 1) {a : K} (ha : a ∈ O)
    (hsize : AlgOfSize2 h z a) : a ∈ O' := by
  obtain ⟨b, hb, hba, hb1⟩ := hSmallSearch K O n h z i a hz hCoordDivisorial hsize ha
  have hbSpec := hValOne34 b hb hb1
  have hbNe : b ≠ 0 := by rintro rfl; simp at hb1
  have hbInvMem : b⁻¹ ∈ O' := by rw [← O'.valuation_le_one_iff, map_inv₀, hbSpec, inv_one]
  have hab : a = b * a * b⁻¹ := by field_simp
  rw [hab]
  exact mul_mem (mem_of_integral2 hc' hba) hbInvMem

end IntegralityTransfer

open IntegralityTransfer in
theorem integrality_transfer : IntegralityTransfer := by
  intro hApproximation hUnitDrop hSmallSearch hOrderBound hWeightStep hAD hAdjoinRoot hComp G G' hLift hL hRepr g K _ _ O n z D i hSpan hD hc hi hDerivMem23
  have hG : Good G := hLift.1
  have hz : AlgebraicIndependent ℚ z := hSpan.1
  have hzi : z i ≠ 0 := hz.ne_zero i
  have hSmallLeIter : ∀ {c m : ℕ}, c ≤ 1000 → 2 ≤ m → c ≤ G^[m] g := fun hc hm =>
    hG.up (hc.trans (hG.thousand_le_iterate g)) hm
  have hIterMono : ∀ {m m' : ℕ}, m ≤ m' → G^[m] g ≤ G^[m'] g := fun hm => hG.iterate_growth_le_tower hm le_rfl
  have star : ∀ m ≤ 99, ∀ x ∈ O, AlgOfSize2 (G^[m] g) z x → ∀ j, D j x ∈ O :=
    fun m hm x hx hs => hDerivMem23 x hx (alg_of_size_mono2 (hLift.le le_rfl hm) hs)
  obtain ⟨y, W, hgen, hW, hy⟩ := hRepr g K n z hSpan
  have hCompAll := fun k => hComp K n (G g) k z D i y W hD hgen hW
  have hGgGeTwo : 2 ≤ G g := (hG.add_two_le_growth g).trans' (by omega)
  have h4 : 4 * G g ≤ G^[5] g := hG.val_prod_le_add (hSmallLeIter (by norm_num) (by norm_num)) (hIterMono (m := 1) (m' := 4) (by norm_num))
  have hN : G (4 * G g) ≤ G^[6] g := hG.growth_le_step h4
  have hde : AlgOfSize2 (G (4 * G g)) z (evalRelation z y W.derivative) :=
    small_of_quotient hL hz (by omega) (alg_of_size_mono2 (by omega) hy) (hCompAll 0).2
  have hIterBounded : ∀ k ≤ G (4 * G g) + 1, AlgOfSize2 (G^[11] g) z ((D i)^[k] y) := by
    intro k hk
    have h2 : G (4 * G g) + 2 ≤ G^[7] g := hG.val_add_le hN (hSmallLeIter (by norm_num) (by norm_num))
    have ha : G g + (k + 1) ≤ G^[8] g := hG.val_add_le (hIterMono (m := 1) (m' := 7) (by norm_num)) (by omega)
    have hCubeLeIter : (G g + k + 1) ^ 3 ≤ G^[9] g := hG.twice_pow_le (by omega) (hSmallLeIter (by norm_num) (by norm_num))
    have hB : 30 * (G g + k + 1) ^ 3 ≤ G^[10] g := hG.val_prod_le_add (hSmallLeIter (by norm_num) (by norm_num)) hCubeLeIter
    have hle : G g + k + 1 ≤ (G g + k + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact alg_of_size_mono2 (hG.growth_le_step hB)
      (small_of_quotient hL hz (by omega) (alg_of_size_mono2 (by omega) hy) (hCompAll k).1)
  have hNestedLe : G^[3] (G (G^[11] g * G^[11] g + G^[11] g + 2)) ≤ G^[17] g := by
    have h1 : G^[11] g * G^[11] g ≤ G^[12] g := hG.val_prod_le_add le_rfl le_rfl
    have h2 : G^[11] g + 2 ≤ G^[12] g := hG.val_add_le le_rfl (hSmallLeIter (by norm_num) (by norm_num))
    have h3 : G^[11] g * G^[11] g + (G^[11] g + 2) ≤ G^[13] g := hG.val_add_le h1 h2
    have h5 : G^[11] g * G^[11] g + G^[11] g + 2 ≤ G^[13] g := by omega
    exact hG.iterate_mono_step 3 (hG.growth_le_step h5)
  have hOrderAux : isCoordinateDivisorialAt (G^[11] g) O z i :=
    adapted_of_small_derivatives hG hL hUnitDrop hz hD hc hi fun x hx hs => star 17 (by norm_num) x hx (alg_of_size_mono2 hNestedLe hs)
  obtain ⟨O', hOPrime, hunit⟩ := hWeightStep K O n z i hz hc hi
  have hc' : ContainsCoords O' z := (hOPrime 0).1
  have step : ∀ a ∈ O, AlgOfSize2 (G^[11] g) z a → a ∈ O' := fun a ha hs =>
    mem_of_adapted hSmallSearch hz hOrderAux hc' hunit ha hs
  have hyMem : y ∈ O := mem_of_monic_root (aeval z).toRingHom (fun r => aeval_mem_of_contains_coords hc r) hgen.1
    (show W.eval₂ (aeval z).toRingHom y = 0 from hgen.2.1)
  have hIterMem : ∀ k ≤ G (4 * G g) + 1, (D i)^[k] y ∈ O := by
    intro k hk
    induction k with
    | zero => exact hyMem
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact star 11 (by norm_num) _ (ih (by omega)) (hIterBounded k (by omega)) i
  have hyMemO : y ∈ O' := step y hyMem (alg_of_size_mono2 (hIterMono (m := 1) (by norm_num)) hy)
  have hDerivMem : W.derivative.eval₂ (aeval z).toRingHom y ∈ O' :=
    IntegralityTransfer.eval₂_mem (aeval z).toRingHom (fun r => aeval_mem_of_contains_coords hc' r) W.derivative hyMemO
  have hquot := (hOrderBound K O' n (G (4 * G g)) z i _ hz (hOPrime _) hde hgen.2.2.1).1 hDerivMem
  refine ⟨O', hAD K O' n z i hzi hOPrime,
    hAdjoinRoot K O' n (G (4 * G g)) z D i y W ((hApproximation K n z).1 g hSpan) hD hOPrime hgen hquot
      (fun k hk => step _ (hIterMem k hk) (hIterBounded k hk)),
    fun x hx => ⟨fun hxMem22 => step x hxMem22 (alg_of_size_mono2 (hG.le_growth_iterate 11 g) hx), fun hxv => ?_⟩⟩
  have hq : x / z i ∈ O := div_coordinate_mem hG hL hz hD (fun x hx hs => star 3 (by norm_num) x hx hs) hxv hx
  have hq' : x / z i ∈ O' := step _ hq (alg_of_size_mono2 (hIterMono (by norm_num)) (div_coordinate_small hG hL hz i hx))
  have hxz : x = z i * (x / z i) := by field_simp
  rw [hxz]
  exact valuation_mul_lt_one_of_mem_right (hOPrime 0).2.1 hq'

end ArithmeticCore.ProofSteps
