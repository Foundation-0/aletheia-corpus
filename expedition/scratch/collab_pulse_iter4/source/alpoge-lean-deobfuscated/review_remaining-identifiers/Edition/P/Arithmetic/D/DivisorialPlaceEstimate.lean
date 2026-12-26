/- Reading edition
Collects basic facts on specialized values, place norms, homogeneous evaluation, and unit
valuations, constructs families with controlled valuation at divisorial valuations, and
combines them into a place-by-place estimate.
-/

module
public import P.Arithmetic.U.UnitStepAndHeightInequalities
public import P.Arithmetic.P.PairHeightTransferPreliminaries

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.EffectiveHeights ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds Real

private theorem val_pow3 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a : K} (ha : a ∈ z.A) (e : ℕ) :
    z.val (a ^ e) = z.val a ^ e := by
  rw [val_eq_phi_of_mem23 z ha, val_eq_phi_of_mem23 z (z.A.pow_mem ha e)]
  exact map_pow z.φ ⟨a, ha⟩ e

private theorem val_zero3 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [val_eq_phi_of_mem23 z z.A.zero_mem]
  exact map_zero z.φ

private theorem val_one3 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 1 = 1 := by
  rw [val_eq_phi_of_mem23 z z.A.one_mem]
  exact map_one z.φ

private theorem val_inv2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a : K} (ha : a ∈ z.A)
    (hi : a⁻¹ ∈ z.A) (h0 : a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ := by
  have h := val_mul_of_mem z ha hi
  rw [mul_inv_cancel₀ h0, val_one3] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem norm_pow2 (hPL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 := (hl 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [mul_one] at h1
    rw [pow_zero, pow_zero]
    exact (mul_right_eq_self₀.mp h1.symm).resolve_right h0
  | succ k ih => rw [pow_succ, (hl _ _).1, ih, pow_succ]

private theorem bound_mono (hPL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) {a c : ℕ}
    (h : a ≤ c) : w.bound (factorialPNat a) ≤ w.bound (factorialPNat c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorialPNat c = factorialPNat a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (factorialPNat a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (factorialPNat a) 1).1) (hl ⟨m, hm0⟩ 1).1

private theorem aeval_smul_homogeneous2 {σ F : Type} [Field F] {p : MvPolynomial σ ℤ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : F) (x : σ → F) : aeval (fun i => c * x i) p = c ^ d * aeval x p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hp (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

private theorem bounded_X_pow {σ : Type} (s : σ) {k g : ℕ} (h : k ≤ g) : Bounded2 g (X s ^ k : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X_pow]; exact h, ?_⟩
  rw [support_X_pow]
  simp [X_pow_eq_monomial, Nat.one_le_two_pow]

private theorem aeval_mem2 {K ι : Type} [Field K] (O : ValuationSubring K) (w : ι → K) (hw : ∀ l, w l ∈ O)
    (p : MvPolynomial ι ℤ) : aeval w p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

private theorem one_le_valuation_inv {K : Type} [Field K] (O : ValuationSubring K) {c : K} (hc : c ∈ O)
    (h0 : c ≠ 0) : 1 ≤ O.valuation c⁻¹ := by
  have h1 := (O.valuation_le_one_iff c).2 hc
  have hm : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := hm.symm
    _ ≤ 1 * O.valuation c⁻¹ := by gcongr
    _ = O.valuation c⁻¹ := one_mul _

private theorem valuation_eq_one_of_unit {K : Type} [Field K] (O : ValuationSubring K) {c : K} (hc : c ∈ O) (hi : c⁻¹ ∈ O)
    (h0 : c ≠ 0) : O.valuation c = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff c).2 hc) ?_
  simpa using one_le_valuation_inv O hi (inv_ne_zero h0)

private theorem exists_family_valuation {P : Pair} {m k : ℕ} {f : P.K} (hf : IsDivisorialForm2 P m k f) (hfNeZero2 : f ≠ 0)
    (b : Fin (P.M + 1)) (O : ValuationSubring P.K) (hO : IsDivisorial2 ℚ P.n O) (ht : ∀ i, P.x i / P.x b ∈ O) :
    ∃ u : Fin P.n → P.K, P.logJacobian2 u ≠ 0 ∧ 1 ≤ O.valuation (P.x b ^ k / f * P.logJacobian2 u ^ m) ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1) := by
  obtain ⟨u, hIndexJ, hc, hu⟩ := hf O b hO ht
  refine ⟨u, hIndexJ, ?_, hu⟩
  have hc0 : f / (P.x b ^ k * P.logJacobian2 u ^ m) ≠ 0 :=
    div_ne_zero hfNeZero2 (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hIndexJ))
  have he : P.x b ^ k / f * P.logJacobian2 u ^ m = (f / (P.x b ^ k * P.logJacobian2 u ^ m))⁻¹ := by
    rw [inv_div]; ring
  rw [he]
  exact one_le_valuation_inv O hc hc0

private theorem local_term_le (hPL : ProductFormulaProperties) (P : Pair) {F ι : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (c : ι → F) (w : IndexSet F) (h : ¬ ∃ v, w = .inr v ∧ ¬ importedCharts.IsBadFinitePlace P y v) :
    nonUnitLogNorm w c ≤ chartPlaceLogWeight P y w := by
  have hn : 0 ≤ w.logNorm2 := ((hPL F).2.1 w 1 1).2.2.1
  have hc : nonUnitLogNorm w c ≤ w.logNorm2 := by
    unfold nonUnitLogNorm; split_ifs
    · exact le_rfl
    · exact hn
  rcases w with v | v
  · have h0 : chartPlaceLogWeight P y (.inl v) ≥ 0 := by
      unfold chartPlaceLogWeight; split_ifs
      · exact hn
      · exact le_rfl
    exact hc.trans ((show IndexSet.logNorm2 (Sum.inl v : IndexSet F) = 0 from rfl).le.trans h0)
  · have hm : importedCharts.IsBadFinitePlace P y v := by
      by_contra hm; exact h ⟨v, rfl, hm⟩
    unfold chartPlaceLogWeight
    rw [if_pos ⟨v, rfl, hm⟩]
    exact hc

theorem divisorial_place_estimate : LocalFormBoundStep := by
  intro hPL G G' hLift hS hPIn hPairing hWeight g P T m k N f hPartitionAux hT hDiv hfNeZero2 F _ _ z w hz
  have hG := hLift.1
  have hPartFirst := hPartitionAux.1
  have hPartSecond := hPartitionAux.2.1
  have hPInFirst := (hPIn g P T m k N f hPartitionAux hT).1
  let E : IndependentParameterField := ⟨P.K, Fin P.n, P.x ∘ T, hPartFirst.2.1⟩
  have hSFirst := hS.1
  have hSSecond := hS.2.1
  have hGLe : g + 2 ≤ G g := add_two_le_growth hG g
  have c0 : g ≤ G g := (Nat.le_add_right g 2).trans hGLe
  have c1 : G g ≤ G (G g) := hG.1 c0
  have c2 : G (G g) ≤ G (G (G g)) := hG.1 c1
  have hGMono : G (G (G g)) ≤ G (G (G (G g))) := hG.1 c2
  have hfin : G (G (G (G g))) ≤ G' g :=
    (iterate_mono_in_count hG (show 4 ≤ 99 by norm_num) g).trans (hLift.2 g)
  have hA : ∀ {s : ℕ} {x : P.K}, s ≤ G (G (G (G g))) → AlgOfSize2 s (P.x ∘ T) x → x ∈ z.A :=
    fun hs hx => hz _ (alg_of_size_mono2 (hs.trans hfin) hx)
  have hgen : ContainsAlgebraicElementsOfSize (G (G (G (G g)))) (P.x ∘ T) z := fun x hx => hz x (alg_of_size_mono2 hfin hx)
  have hM : P.M + 1 + 1 ≤ G (G (G g)) := by
    have := add_two_le_growth hG g
    have := hPartFirst.1
    omega
  have hm1 : m ≤ G (G (G g)) := by have := hPartSecond; omega
  have hxs : ∀ b, AlgOfSize2 g (P.x ∘ T) (P.x b) := hPartFirst.2.2.1
  have hInvAlg2 : ∀ b, AlgOfSize2 (G g) (P.x ∘ T) (P.x b)⁻¹ := fun b => (hSFirst E g _ _ (hxs b) (hxs b)).2.2.2.1
  have hDivAlg : ∀ b j, AlgOfSize2 (G (G g)) (P.x ∘ T) (P.x j / P.x b) := fun b j => by
    rw [div_eq_mul_inv]; exact (hSFirst E (G g) _ _ (alg_of_size_mono2 c0 (hxs j)) (hInvAlg2 b)).2.1
  have hfInvAlg : ∀ i, AlgOfSize2 (G (G g)) (P.x ∘ T) (f i)⁻¹ := fun i => (hSFirst E (G g) _ _ (hPInFirst i) (hPInFirst i)).2.2.2.1
  have hbs : ∀ b i, f i ≠ 0 → AlgOfSize2 (G (G g)) (P.x ∘ T) (P.x b ^ k / f i) := by
    intro b i hi
    refine (hSSecond E (G g) (Option (Fin (P.M + 1)))).1 (fun o => o.elim (f i) P.x) _ ?_ ?_
    · intro o; cases o with
      | none => exact hPInFirst i
      | some c => exact alg_of_size_mono2 c0 (hxs c)
    · refine ⟨X (some b) ^ k, X none ^ 1, bounded_X_pow _ (by omega), bounded_X_pow _ (by omega), ?_, ?_⟩
      · simpa using hi
      · simp only [map_pow, aeval_X, Option.elim, pow_one]; field_simp
  have hxA : ∀ b, P.x b ∈ z.A := fun b => hA (by omega) (hxs b)
  have hInvMem : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => hA (by omega) (hInvAlg2 b)
  have hfA : ∀ i, f i ∈ z.A := fun i => hA (by omega) (hPInFirst i)
  have hfInvMem : ∀ i, (f i)⁻¹ ∈ z.A := fun i => hA (by omega) (hfInvAlg i)
  have hl := (hPL F).1 w
  have hPlaceProp := (hPL F).2.1 w
  have hNormNonneg : ∀ x : F, 0 ≤ w.norm x := fun x => (hl x x).2.2.1
  have hNormPos2 : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hNormNonneg x) (fun h => hx ((hl x x).2.2.2.1.1 h.symm))
  obtain ⟨bMax, hBaseCoordMax⟩ := exists_eq_ciSup_of_finite (f := fun b => w.norm (z.val (P.x b)))
  have hle : ∀ b, w.norm (z.val (P.x b)) ≤ w.norm (z.val (P.x bMax)) := fun b => by
    rw [hBaseCoordMax]; exact le_ciSup (f := fun b => w.norm (z.val (P.x b))) (Finite.bddAbove_range _) b
  have hb01 : 1 ≤ w.norm (z.val (P.x bMax)) := by
    have := hle 0
    rwa [P.x_zero, val_one3, ← pow_zero (1 : F), norm_pow2 hPL, pow_zero] at this
  have hNormPos : 0 < w.norm (z.val (P.x bMax)) := zero_lt_one.trans_le hb01
  obtain ⟨idxNe, hi1⟩ : ∃ i, f i ≠ 0 := by
    by_contra h; push_neg at h; exact hfNeZero2 (funext h)
  haveI : Nonempty (Fin N) := ⟨idxNe⟩
  obtain ⟨i0, hi0Max⟩ := exists_eq_ciSup_of_finite (f := fun i => w.norm (z.val (f i)))
  have hNormLeMax : ∀ i, w.norm (z.val (f i)) ≤ w.norm (z.val (f i0)) := fun i => by
    rw [hi0Max]; exact le_ciSup (f := fun i => w.norm (z.val (f i))) (Finite.bddAbove_range _) i
  have hValNeZero : z.val (f idxNe) ≠ 0 := by
    have h := val_mul_of_mem z (hfA idxNe) (hfInvMem idxNe)
    rw [mul_inv_cancel₀ hi1, val_one3] at h
    exact left_ne_zero_of_mul_eq_one h.symm
  have hNormPosMax : 0 < w.norm (z.val (f i0)) := (hNormPos2 _ hValNeZero).trans_le (hNormLeMax idxNe)
  have hValNeZero2 : z.val (f i0) ≠ 0 := fun h => by rw [h, (hl 0 0).2.2.2.1.2 rfl] at hNormPosMax; exact lt_irrefl _ hNormPosMax
  have hfNeZero : f i0 ≠ 0 := fun h => hValNeZero2 (by rw [h, val_zero3])
  obtain ⟨ratio, hRatioEq⟩ : ∃ ratio, ratio = P.x bMax ^ k / f i0 := ⟨_, rfl⟩
  have hRatioNeZero : ratio ≠ 0 := by rw [hRatioEq]; exact div_ne_zero (pow_ne_zero _ (P.x_ne bMax)) hfNeZero
  have hRatioAlg : AlgOfSize2 (G (G g)) (P.x ∘ T) ratio := hRatioEq ▸ hbs bMax i0 hfNeZero
  have hValRatio : z.val ratio = z.val (P.x bMax) ^ k * (z.val (f i0))⁻¹ := by
    rw [hRatioEq, div_eq_mul_inv, val_mul_of_mem z (z.A.pow_mem (hxA bMax) k) (hfInvMem i0), val_pow3 z (hxA bMax),
      val_inv2 z (hfA i0) (hfInvMem i0) hfNeZero]
  have hNormRatio : w.norm (z.val ratio) = w.norm (z.val (P.x bMax)) ^ k * (w.norm (z.val (f i0)))⁻¹ := by
    rw [hValRatio, (hl _ _).1, norm_pow2 hPL, (hl _ 1).2.1]
  have hNormRatioPos : 0 < w.norm (z.val ratio) := by rw [hNormRatio]; positivity
  have hLogDiff : log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) =
      -log (w.norm (z.val ratio)) := by
    rw [← hBaseCoordMax, ← hi0Max, hNormRatio, log_mul (pow_ne_zero _ hNormPos.ne') (inv_ne_zero hNormPosMax.ne'), log_pow, log_inv]
    ring
  obtain ⟨t, htd⟩ : ∃ t : Fin (P.M + 1) → P.K, t = fun j => P.x j / P.x bMax := ⟨_, rfl⟩
  have htEq : ∀ j, t j = P.x j / P.x bMax := fun j => by rw [htd]
  have htA : ∀ j, t j ∈ z.A := fun j => htEq j ▸ hA (by omega) (hDivAlg bMax j)
  have hvt : ∀ j, z.val (t j) = z.val (P.x j) * (z.val (P.x bMax))⁻¹ := fun j => by
    rw [htEq, div_eq_mul_inv, val_mul_of_mem z (hxA j) (hInvMem bMax), val_inv2 z (hxA bMax) (hInvMem bMax) (P.x_ne bMax)]
  have hnt : ∀ j, w.norm (z.val (t j)) ≤ 1 := fun j => by
    rw [hvt, (hl _ _).1, (hl _ 1).2.1, ← div_eq_mul_inv, div_le_one hNormPos]
    exact hle j
  have hBound := fun O hO (hTMem22 : ∀ j, t j ∈ O) =>
    exists_family_valuation (hDiv i0) hfNeZero bMax O hO (fun j => htEq j ▸ hTMem22 j)
  have hB : log (w.bound (factorialPNat (G (G (G (G g)))))) ≤ log (w.bound (factorialPNat (G' g))) :=
    log_le_log (zero_lt_one.trans_le (hPlaceProp _ 1).1) (bound_mono hPL w hfin)
  have hSumNonneg : 0 ≤ ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) :=
    add_nonneg (Finset.sum_nonneg fun i _ => posLog_nonneg)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => posLog_nonneg))
  have hQuotNonneg : 0 ≤ (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) /
      ((g : ℝ) + 1) := div_nonneg hSumNonneg (by positivity)
  by_cases hExistsV : ∃ v, w = .inr v ∧ ¬ importedCharts.IsBadFinitePlace P (z.val ∘ P.x) v
  ·
    obtain ⟨v, hwv, hnm⟩ := hExistsV
    have hWeightZero : chartPlaceLogWeight P (z.val ∘ P.x) w = 0 := by
      unfold chartPlaceLogWeight
      rw [if_neg]
      rintro ⟨v', hv', hm⟩
      rw [hwv] at hv'
      obtain rfl := Sum.inr_injective hv'
      exact hnm hm
    simp only [importedCharts.IsBadFinitePlace, not_forall, not_exists, not_lt] at hnm
    obtain ⟨j, hj⟩ := hnm
    obtain ⟨h, hhEq⟩ : ∃ h, h = aeval t (P.g j) := ⟨_, rfl⟩
    have hhMem := aeval_mem_and_val_eq5 z t htA (P.g j)
    rw [← hhEq] at hhMem
    have hValH : z.val h = (z.val (P.x bMax))⁻¹ ^ P.deg j * aeval (fun b => z.val (P.x b)) (P.g j) := by
      rw [hhMem.2, ← aeval_smul_homogeneous2 (P.homogeneous j)]
      have hValT : (fun l => z.val (t l)) = fun i => (z.val (P.x bMax))⁻¹ * z.val (P.x i) :=
        funext fun l => by rw [hvt, mul_comm]
      rw [hValT]
    have hOneLeNormH : 1 ≤ w.norm (z.val h) := by
      rw [hValH, (hl _ _).1, norm_pow2 hPL, (hl _ 1).2.1, inv_pow, ← div_eq_inv_mul,
        one_le_div (pow_pos hNormPos _), hwv]
      simp only [IndexSet.norm]
      exact hj bMax
    have hhNeZero : h ≠ 0 := fun h0 => by
      rw [h0, val_zero3, (hl 0 0).2.2.2.1.2 rfl] at hOneLeNormH; exact absurd hOneLeNormH (by norm_num)
    have hInvAlg : AlgOfSize2 (G (G (G g))) (P.x ∘ T) h⁻¹ := by
      refine (hSSecond E (G (G g)) (Fin (P.M + 1))).1 t h⁻¹ (fun l => htEq l ▸ hDivAlg bMax l) ⟨X 0 ^ 0, P.g j,
        bounded_X_pow _ (Nat.zero_le _), polynomial_bound_mono (c0.trans c1) (hPartFirst.2.2.2 j), hhEq ▸ hhNeZero, ?_⟩
      rw [← hhEq, mul_inv_cancel₀ hhNeZero]; simp
    have hInvMem2 : h⁻¹ ∈ z.A := hA (by omega) hInvAlg
    have hNormInvLe : w.norm (z.val h⁻¹) ≤ 1 := by
      rw [val_inv2 z hhMem.1 hInvMem2 hhNeZero, (hl _ 1).2.1]; exact inv_le_one_of_one_le₀ hOneLeNormH
    obtain ⟨t', hHeadEq, ht's⟩ : ∃ t' : Fin (P.M + 1 + 1) → P.K, t' 0 = h⁻¹ ∧ ∀ j, t' j.succ = t j :=
      ⟨Fin.cons h⁻¹ t, rfl, fun j => rfl⟩
    have hChain : isUnitStepSetup (G (G (G g))) P T m t' ratio := by
      refine ⟨pair_bounded_mono (c0.trans (c1.trans c2)) hPartFirst, hT, hM, hm1, Fin.forall_fin_succ.2 ⟨?_, fun l => ?_⟩,
        alg_of_size_mono2 c2 hRatioAlg, hRatioNeZero, ?_⟩
      · rw [hHeadEq]; exact hInvAlg
      · rw [ht's, htEq]; exact alg_of_size_mono2 c2 (hDivAlg bMax l)
      · intro O hO hC
        have htMem : ∀ l, t l ∈ O := fun l => ht's l ▸ hC.2 l.succ
        obtain ⟨u, -, h1, hu⟩ := hBound O hO htMem
        refine ⟨u, hu ⟨j, ?_⟩, hRatioEq ▸ h1⟩
        have hm : aeval (fun i => P.x i / P.x bMax) (P.g j) = h := by rw [hhEq, htd]
        rw [hm]
        exact valuation_eq_one_of_unit O (hhEq ▸ aeval_mem2 O t htMem (P.g j)) (hHeadEq ▸ hC.2 0) hhNeZero
    obtain ⟨u, hu, hineq⟩ := hWeight (G (G (G g))) P T m (P.M + 1 + 1) t' ratio hChain F z w hgen
      (Fin.forall_fin_succ.2 ⟨by rw [hHeadEq]; exact hNormInvLe, fun l => by rw [ht's]; exact hnt l⟩)
    refine ⟨u, ⟨fun l => alg_of_size_mono2 hfin (hu.1 l), hu.2⟩, ?_⟩
    rw [hLogDiff, hWeightZero, add_zero]
    have hinv : log⁺ (w.norm (z.val ratio))⁻¹ ≤ ∑ i, log⁺ (w.norm (z.val (f i))) := by
      refine (posLog_le_posLog (by linarith [inv_nonneg.2 (hNormNonneg (z.val ratio))]) ?_).trans
        (Finset.single_le_sum (f := fun i => log⁺ (w.norm (z.val (f i)))) (fun i _ => posLog_nonneg)
          (Finset.mem_univ i0))
      rw [hNormRatio, mul_inv, inv_inv]
      exact mul_le_of_le_one_left (hNormNonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hb01))
    have hgg : (g : ℝ) + 1 ≤ (G (G (G g)) : ℕ) + 1 := by
      have : g ≤ G (G (G g)) := c0.trans (c1.trans c2)
      exact_mod_cast Nat.add_le_add_right this 1
    have hdl : (log⁺ (w.norm (z.val ratio))⁻¹ + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) /
        ((G (G (G g)) : ℕ) + 1 : ℝ) ≤
        (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / ((g : ℝ) + 1) :=
      (div_le_div_of_nonneg_right (by linarith [hinv]) (by positivity)).trans
        (div_le_div_of_nonneg_left hSumNonneg (by positivity) hgg)
    linarith
  ·
    obtain ⟨u, i, hu, hIndexJ, hineq⟩ := hPairing (G (G (G g))) P T (P.M + 1) 1 m t (fun _ => ratio)
      (pair_bounded_mono (c0.trans (c1.trans c2)) hPartFirst) hT (by omega) (by omega) hm1
      (fun l => by rw [htEq]; exact alg_of_size_mono2 c2 (hDivAlg bMax l)) (fun _ => alg_of_size_mono2 c2 hRatioAlg) ⟨0, hRatioNeZero⟩
      (fun O hO hC => by obtain ⟨u, -, h1, -⟩ := hBound O hO hC.2; exact ⟨u, 0, hRatioEq ▸ h1⟩) F z w hgen
      (fun l => (hnt l).trans (hPlaceProp _ 1).1)
    beta_reduce at hineq
    refine ⟨u, ⟨fun l => alg_of_size_mono2 hfin (hu l), hIndexJ⟩, ?_⟩
    rw [hLogDiff]
    have hLocal := local_term_le hPL P (z.val ∘ P.x) (z.val ∘ u) w hExistsV
    have hB1 : 0 < w.bound (factorialPNat (G (G (G (G g))))) := zero_lt_one.trans_le (hPlaceProp _ 1).1
    have hNormPowPos : 0 < w.norm (z.val (P.logJacobian2 u)) ^ m := by
      refine lt_of_le_of_ne (pow_nonneg (hNormNonneg _) _) fun h0 => ?_
      rw [← h0, mul_zero, mul_zero] at hineq
      exact absurd hineq (by norm_num)
    have hLogIneq := log_le_log one_pos hineq
    rw [log_one, log_mul hB1.ne' (mul_pos hNormRatioPos hNormPowPos).ne', log_mul hNormRatioPos.ne' hNormPowPos.ne', log_pow] at hLogIneq
    have hMulNonneg : 0 ≤ (m : ℝ) * (chartPlaceLogWeight P (z.val ∘ P.x) w - nonUnitLogNorm w (z.val ∘ u)) :=
      mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.2 hLocal)
    have he : (m : ℝ) * (log (w.norm (z.val (P.logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u) +
        chartPlaceLogWeight P (z.val ∘ P.x) w) = m * log (w.norm (z.val (P.logJacobian2 u))) +
        m * (chartPlaceLogWeight P (z.val ∘ P.x) w - nonUnitLogNorm w (z.val ∘ u)) := by ring
    rw [he]
    linarith

end ArithmeticCore.ProofSteps
