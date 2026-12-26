/- Reading edition
Records monotonicity and positivity of the endpoint cut weight, monotonicity of a
logarithmic growth predicate in its bound, and assembles these with analytic inputs into a
growth conclusion.
-/

module
public import P.Vojta.V.VolumeExcessRankDescent

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open Fintype (card)

private theorem four_sq_le_two_pow_two_pow (n : ℕ) : 4 * n ^ 2 ≤ 2 ^ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h : 2 ^ 2 ^ (n + 1) = (2 ^ 2 ^ n) ^ 2 := by rw [pow_succ, pow_mul]
      have h1 : n + 1 ≤ 2 * n ^ 2 := by nlinarith
      rw [h]
      calc 4 * (n + 1) ^ 2 ≤ 4 * (2 * n ^ 2) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
        _ ≤ (4 * n ^ 2) ^ 2 := by nlinarith
        _ ≤ (2 ^ 2 ^ n) ^ 2 := Nat.pow_le_pow_left ih 2

private theorem endpointCutWeight_mono2 {a b k l : ℕ} (hab : a ≤ b) (hkLe12 : k ≤ l) : endpointCutWeight a k ≤ endpointCutWeight b l :=
  calc (1000 * (a + 1)) ^ k ≤ (1000 * (b + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
    _ ≤ (1000 * (b + 1)) ^ l := Nat.pow_le_pow_right (by omega) hkLe12

private theorem endpointCutWeight_pos (a k : ℕ) : 0 < endpointCutWeight a k := by
  unfold endpointCutWeight
  exact pow_pos (by omega) k

private theorem le_endpointCutWeight2 {a k : ℕ} (hk : 0 < k) : a ≤ endpointCutWeight a k :=
  calc a ≤ 1000 * (a + 1) := by omega
    _ ≤ (1000 * (a + 1)) ^ k := Nat.le_self_pow hk.ne' _

private theorem sq_mul_add_le_sub {s t c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : c ≤ t) :
    (s + 2) ^ 2 * t + 2 * t ≤ (s + 4) ^ 2 * t - c := by
  nlinarith [mul_nonneg hs ht]

private theorem logGrowthBound_mono {𝒢 : Germ ℚ} {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ}
    {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} {G G' : ℝ} (h : G' ≤ G)
    (hG : 𝒢.HasVolumeExcess f v u G) : 𝒢.HasVolumeExcess f v u G' := by
  unfold Germ.HasVolumeExcess DeterminantDecayBound at *
  obtain ⟨o, ho, hle, hb⟩ := hG
  exact ⟨o, ho, h.trans hle, hb⟩

theorem growth_bound_assembly : GermRowTransformAssembly := by
  intro hAnalytic hMain hWeight hUpBounds hRecursion hInduction5 𝒢 s a k X L J ι _ f hs hk hka hReduction rescaledSupportFiber hIndependence
  obtain ⟨hM, -⟩ := hUpBounds
  have hsa : 𝒢.s ≤ a := hReduction.1
  have haLeL : a ≤ L := hReduction.2.1
  have hL : 0 < L := hReduction.2.2.1
  have hX : 2 ≤ X := hReduction.2.2.2.1
  have haLeUp : a ≤ up s a := (hM s s a a le_rfl le_rfl).1
  have hUpLeUpUp : up s a ≤ up s (up s a) := (hM s s (up s a) (up s a) le_rfl le_rfl).1
  have hUpUpLeBound : up s (up s a) ≤ elimSizeBound s (up s (up s a)) := (hM s s _ _ le_rfl le_rfl).2.2.1
  have hBoundLeFourthPow : elimSizeBound s (up s (up s a)) ≤ elimSizeBound s (up s (up s a)) ^ 4 :=
    Nat.le_self_pow (by norm_num) _
  have hMatrixPos : 0 < convolveMatrix s (up s (up s a)) := (hM s s _ _ le_rfl le_rfl).2.2.2.2.1
  have hMatrixMono : convolveMatrix s (up s a) ≤ convolveMatrix s (up s (up s a)) := (hM s s _ _ le_rfl hUpLeUpUp).2.2.2.2.2
  have hUpMono : up 𝒢.s a ≤ up s a := (hM 𝒢.s s a a hs le_rfl).2.1
  have hCutWeightLe : endpointCutWeight (up s a) 10 ≤ endpointCutWeight (elimSizeBound s (up s (up s a)) ^ 4) 13 :=
    endpointCutWeight_mono2 (hUpLeUpUp.trans (hUpUpLeBound.trans hBoundLeFourthPow)) (by norm_num)
  have hMatrixSucc : convolveMatrix (s + 1) a =
      (endpointCutWeight (elimSizeBound s (up s (up s a)) ^ 4) 13 * convolveMatrix s (up s (up s a))) ^ (2 * s + 6) := by
    rw [convolveMatrix]
  have hcpos : 0 < endpointCutWeight (elimSizeBound s (up s (up s a)) ^ 4) 13 := endpointCutWeight_pos _ _
  have hCutWeightLeProduct : endpointCutWeight (up s a) 10 ≤ endpointCutWeight (elimSizeBound s (up s (up s a)) ^ 4) 13 * convolveMatrix s (up s (up s a)) :=
    calc endpointCutWeight (up s a) 10 ≤ endpointCutWeight (elimSizeBound s (up s (up s a)) ^ 4) 13 := hCutWeightLe
      _ ≤ endpointCutWeight (elimSizeBound s (up s (up s a)) ^ 4) 13 * convolveMatrix s (up s (up s a)) := Nat.le_mul_of_pos_right _ hMatrixPos
  have hMatrixLeProduct : convolveMatrix s (up s a) ≤ endpointCutWeight (elimSizeBound s (up s (up s a)) ^ 4) 13 * convolveMatrix s (up s (up s a)) :=
    calc convolveMatrix s (up s a) ≤ convolveMatrix s (up s (up s a)) := hMatrixMono
      _ ≤ endpointCutWeight (elimSizeBound s (up s (up s a)) ^ 4) 13 * convolveMatrix s (up s (up s a)) := Nat.le_mul_of_pos_left _ hcpos
  have hA1 : 0 < endpointCutWeight (elimSizeBound s (up s (up s a)) ^ 4) 13 * convolveMatrix s (up s (up s a)) := Nat.mul_pos hcpos hMatrixPos
  generalize hA : endpointCutWeight (elimSizeBound s (up s (up s a)) ^ 4) 13 * convolveMatrix s (up s (up s a)) = A at hMatrixSucc hCutWeightLeProduct hMatrixLeProduct hA1
  have hUpLe : up s a ≤ A := (le_endpointCutWeight2 (by norm_num)).trans hCutWeightLeProduct
  have hL₁ : L ≤ A ^ 3 * L := Nat.le_mul_of_pos_left _ (pow_pos hA1 3)
  have hUpLeScaledL : up s a ≤ A ^ 3 * L :=
    hUpLe.trans ((Nat.le_self_pow (by norm_num) A).trans (Nat.le_mul_of_pos_right _ hL))
  have hAdmissible17 : 𝒢.StronglyAdmissible a X L (convolveMatrix (s + 1) a * L) J := hReduction
  have hWeightSpecialization := (hWeight ℚ 𝒢 a X L).2.2.2.2.2.2 _ J hAdmissible17
  have hScaledAdmissible2 : 𝒢.StronglyAdmissible (up s a) X (A ^ 3 * L) (A ^ (2 * 𝒢.s + 3) * (A ^ 3 * L)) J := by
    refine (hWeightSpecialization.2 (up s a) (A ^ 3 * L) _ (hsa.trans haLeUp) hUpLeScaledL (Nat.mul_pos (pow_pos hA1 3) hL)).1 ?_
    rw [hMatrixSucc, ← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega))
  have hSpanDeriv : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ Submodule.span 𝒢.K (Set.range 𝒢.D) := by
    intro d
    rw [(hWeight ℚ 𝒢 a X L).2.2.1 d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hWeightAt := (hWeight ℚ 𝒢 a X (A ^ 3 * L)).2.1 hX
  have hEmptyDeriv : 𝒢.RankDescentHypotheses a X (A ^ 3 * L) J f 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) := by
    refine ⟨⟨⟨rescaledSupportFiber.1.1, fun l => ⟨(hWeight ℚ 𝒢 a X L).1 X _ (f l) (by omega) le_rfl hL₁ (rescaledSupportFiber.1.2 l).1,
      (rescaledSupportFiber.1.2 l).2⟩⟩, rescaledSupportFiber.2⟩, hIndependence, ⟨⟨?_, ?_⟩, by simp⟩, fun v _ h _ => hSpanDeriv _⟩
    · have he : (Sum.elim 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K)) =
          𝒢.D ∘ Equiv.sumEmpty (Fin 𝒢.s) Empty := by
        funext x; rcases x with x | x
        · rfl
        · exact x.elim
      rw [he]
      exact hWeightAt.1.1.comp _ (Equiv.injective _)
    · rintro (x | x) i
      · exact hWeightAt.1.2 x i
      · exact x.elim
  have hQ : 𝒢.HasVolumeExcess f 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 0 := by
    have hrows : 𝒢.derivationEvalMatrix (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) f = emptyRowMatrix ι := Matrix.ext fun e _ => e.elim
    unfold Germ.HasVolumeExcess
    rw [hrows]
    exact (hAnalytic.2 ι (Fin 𝒢.s) (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix 𝒢.D f) 0).1.mpr le_rfl
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hW := hWeightSpecialization.1
  have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hJNonneg : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX1)) hW
  have hSizeBound : 4 * a ^ 2 ≤ 2 ^ size (convolveMatrix (s + 1) a * L) := by
    have hMatrixSuccPos : 0 < convolveMatrix (s + 1) a := (hM (s + 1) (s + 1) a a le_rfl le_rfl).2.2.2.2.1
    have haLe : a ≤ convolveMatrix (s + 1) a * L := haLeL.trans (Nat.le_mul_of_pos_left _ hMatrixSuccPos)
    have h2 : a ≤ 2 ^ (convolveMatrix (s + 1) a * L) := haLe.trans (Nat.lt_two_pow_self).le
    unfold size
    exact (four_sq_le_two_pow_two_pow a).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h2))
  have hLog12 : Real.log 12 ≤ 4 * Real.log 2 := by
    calc Real.log 12 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
      _ = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hLogTwoLeLogX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hScaledLog : (𝒢.s : ℝ) * Real.log 12 ≤ J / k := by
    rw [le_div_iff₀ hkPos]
    calc (𝒢.s : ℝ) * Real.log 12 * k = ((𝒢.s * k : ℕ) : ℝ) * Real.log 12 := by push_cast; ring
      _ ≤ ((a * a : ℕ) : ℝ) * (4 * Real.log 2) :=
          mul_le_mul (by exact_mod_cast Nat.mul_le_mul hsa hka) hLog12 (Real.log_nonneg (by norm_num))
            (Nat.cast_nonneg _)
      _ = ((4 * a ^ 2 : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
      _ ≤ ((2 ^ size (convolveMatrix (s + 1) a * L) : ℕ) : ℝ) * Real.log X :=
          mul_le_mul (by exact_mod_cast hSizeBound) hLogTwoLeLogX (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
      _ ≤ J := hW
  set Λ : ℝ := (s + 4) ^ 2 * J / k - 𝒢.s * Real.log 12 with hLambdaDef
  have hJkNonneg : 0 ≤ J / k := div_nonneg hJNonneg hkPos.le
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hΛ : ((s : ℝ) + 2) ^ 2 * J / k + 2 * J / k ≤ Λ := by
    rw [hLambdaDef, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    exact sq_mul_add_le_sub hs0 hJkNonneg hScaledLog
  have hLambdaNonneg : 0 ≤ Λ := by
    have h1 : 0 ≤ ((s : ℝ) + 2) ^ 2 * J / k := by rw [mul_div_assoc]; exact mul_nonneg (sq_nonneg _) hJkNonneg
    have h2 : 0 ≤ 2 * J / k := by rw [mul_div_assoc]; exact mul_nonneg (by norm_num) hJkNonneg
    linarith only [h1, h2, hΛ]
  have hLambdaBound8 : -J ≤ Λ := by linarith only [hLambdaNonneg, hJNonneg]
  rcases hMain ι (Fin 𝒢.s) (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix 𝒢.D f) (Real.exp (-Λ)) (fun l => (rescaledSupportFiber.1.2 l).2) hIndependence
    (Real.exp_pos _) with hCase12 | hSB
  · exfalso
    obtain ⟨𝒢', X', L', n, r', b, f', v', u', hr', hProp, hRel, hStepConclusion2⟩ :=
      hRecursion 𝒢 a (up s a) k A X (A ^ 3 * L) 𝒢.s J 0 Λ ι Empty f 𝒢.D _ hk hka hUpMono hCutWeightLeProduct hScaledAdmissible2 hEmptyDeriv le_rfl hQ
        hLambdaBound8 hCase12
    have hr1 : (1 : ℝ) ≤ 𝒢.s := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r') hr')
    have hs' : 𝒢'.s ≤ up s a := hProp.1
    have hUpLeLPrime : up s a ≤ L' := hProp.2.1
    have hL' : 0 < L' := hProp.2.2.1
    have hShifted : 𝒢'.StronglyAdmissible (up s a) X' L' (convolveMatrix s (up s a) * L') J :=
      (((hWeight ℚ 𝒢' (up s a) X' L').2.2.2.2.2.2 _ J hProp).2 (up s a) L' _ hs' hUpLeLPrime hL').1
        (Nat.mul_le_mul_right _ hMatrixLeProduct)
    refine hInduction5 s 𝒢' (up s a) k X' L' r' J (Fin n) (Fin b) f' v' u' (hr'.trans_le hs) hk (hka.trans haLeUp) hShifted
      hRel (logGrowthBound_mono ?_ hStepConclusion2)
    rw [min_eq_left (le_mul_of_one_le_left hLambdaNonneg hr1)]
    linarith only [hΛ]
  · convert hSB using 1
    rw [Fintype.card_fin, Real.exp_neg, div_inv_eq_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 12),
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hLambdaDef]
    ring

end ArithmeticCore.V.AtlasAssembly
