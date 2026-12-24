/- Reading edition
Combines component approximation and permutation encoding hypotheses to bound the distance
between the sum over Galois automorphisms and the gathered point.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.W.WeightedBoxSumsOfApproximants
public import P.ZeroEstimates.C.ConeSumReindexingAndCentering
public import P.ZeroEstimates.L.LocalToGlobalApproximationDistance

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.GatheredComponentEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L}

theorem is_decreasing_profile_mono8 {n n' : ℕ} {b : ℕ → ℝ → ℝ≥0} (h : IsDecreasingProfile n b) (hn : n ≤ n') : IsDecreasingProfile n' b :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk => h.2.2.2 k (le_trans hn hk)⟩

theorem card_galois_le_card_index : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card ≤ Fintype.card w.D := by
  rw [Finset.card_univ, w.card_index_eq_finrank2, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]

theorem card_index_div_lo_le_tau {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ} {m : ℕ} {a : GaloisWeightFamily L} (hc : 1 ≤ c)
    (ha : ShiftChainCondition w sc c B m a) : (Fintype.card w.D : ℝ) / sc.lo ≤ sc.τ := by
  obtain ⟨-, -, g, ⟨⟨⟨-, hWidthAux⟩, hW⟩, hWidthBounds⟩, -, -⟩ := ha
  obtain ⟨-, -, hTPowLeBeta, hBetaTPowLeLo, -⟩ := hW
  have hT := sc.hundred_le_T
  have hWidthPowLeT : w.supportedSet ^ 10 ≤ sc.T := hWidthBounds.2.2
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hc1 : (1 : ℝ) ≤ w.supportedSet := hOneLeCardD.trans hdc
  have hcc : w.supportedSet ≤ w.supportedSet ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTLeTPow : sc.T ≤ sc.T ^ c := le_self_pow₀ hOneLeT5 (by omega)
  have hβ : sc.T ≤ g.β := hTLeTPow.trans hTPowLeBeta
  have hBetaPos : 0 < g.β := by linarith
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) hOneLeT5
  have hBetaTLePow : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ hOneLeBetaT (by omega)
  have hlo : g.β * sc.T ≤ sc.lo := hBetaTLePow.trans hBetaTPowLeLo
  have hLoPos : 0 < sc.lo := by nlinarith
  rw [div_le_iff₀ hLoPos]
  have hinv : g.β⁻¹ * g.β = 1 := inv_mul_cancel₀ hBetaPos.ne'
  have hScaleBound := sc.tauPos
  have h1 : (Fintype.card w.D : ℝ) ≤ sc.T := by linarith
  have h2 : sc.T = g.β⁻¹ * (g.β * sc.T) := by rw [← mul_assoc, hinv, one_mul]
  have h3 : g.β⁻¹ * (g.β * sc.T) ≤ sc.τ * sc.lo :=
    mul_le_mul hWidthAux hlo (by positivity) hScaleBound.le
  linarith


theorem one_le_lo {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ} {m : ℕ} {a : GaloisWeightFamily L} (ha : ShiftChainCondition w sc c B m a) : 1 ≤ sc.lo := by
  obtain ⟨-, -, g, ⟨⟨-, hW⟩, -⟩, -, -⟩ := ha
  obtain ⟨-, -, hTPowLeBeta, hBetaTPowLeLo, -⟩ := hW
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hOneLeT5).trans hTPowLeBeta
  exact (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ hOneLeT5)).trans hBetaTPowLeLo

theorem dist_box_sum_components_gather_at_le {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ} (R : RealizationSystem w sc c B) {m q n : ℕ} [NeZero q]
    {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q) (hn : n ≤ m)
    {firstScale3 secondScale3 e₁ componentError τ₁ ε₁ : ℝ} {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) (component4 : (L ≃ₐ[ℚ] L) → w.W.M.F)
    (hFirstMomentZero8 : ∀ τ, (component4 τ).mean2 = 0) (happ : ∀ τ, w.PathApproximation (component4 τ) firstScale3 secondScale3 e₁)
    (hnm : ∀ τ, w.EncodesPermutation sc.ω n (a τ) τ X (component4 τ) componentError τ₁ ε₁)
    (hst : ∀ τ, IsDecreasingProfile n (a τ)) (hR1 : 1 ≤ firstScale3) (hB0 : 0 ≤ secondScale3) (he₁ : 0 < e₁) (hFirstErrorLeOne : e₁ ≤ 1)
    (heN : 0 ≤ componentError) (hε0 : 0 ≤ ε₁) (hε : (Fintype.card w.D : ℝ) * ε₁ ≤ 1 / 20)
    (hτ : (Fintype.card w.D : ℝ) / sc.lo ≤ τ₁) {S₀ HeightAtMost2 S : ℝ}
    (hBaseSDef : S₀ = (Fintype.card w.D : ℝ) * (firstScale3 + 2))
    (hAggregateBoundDef : HeightAtMost2 = (Fintype.card w.D : ℝ) * secondScale3 +
      w.supportedSet * (Fintype.card w.D : ℝ) * S₀ * Real.log (2 * S₀ / e₁))
    (hS : S = 2 * S₀ + sc.G + 2 * sc.e)
    (hCubicErrorLeLambda : (Fintype.card w.D : ℝ) * (8 * S₀ * (Fintype.card w.D : ℝ) ^ 3 * HeightAtMost2) / sc.e ^ 3 ≤ sc.ω.Λ)
    (hTotalErrorBound3 : (Fintype.card w.D : ℝ) * (HeightAtMost2 + sc.G + w.supportedSet * S * (2 * S / sc.e)) /
      (sc.e ^ 2 / (8 * S) * sc.ω.Λ) ≤ 1 / 2) :
    dist (coneSum Finset.univ fun τ => component4 τ) (R.evalOrZero a q X) ≤
      70 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * componentError + 13 * sc.e := by
  classical
  have hAdmissibleBound := card_index_div_lo_le_tau hc ha
  have hAdmissibleAux := one_le_lo ha
  obtain ⟨g, hGSpec, -, -⟩ := ha.2.2
  have hω : w.Support2 sc.ω := hGSpec.2.2.1.supported4
  have hcard := card_galois_le_card_index (w := w)
  have hN : 1 ≤ Fintype.card w.D := w.one_le_card_index
  have hT := sc.hundred_le_T
  have hScaleProperty := sc.threshold_le_half
  have he := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / 100 := sc.power_bound.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  rw [hAggregateBoundDef] at hCubicErrorLeLambda
  obtain ⟨hOmegaBound2, hZero⟩ := w.weighted_box_sum_path_approx Finset.univ hcard hN (fun τ => component4 τ) (fun _ => 1) sc.ω hω
    (fun τ _ => hFirstMomentZero8 τ) (fun τ _ => happ τ) (fun _ _ => le_rfl) hR1 hB0 he₁ hFirstErrorLeOne he
    hBaseSDef hCubicErrorLeLambda
  simp only [one_smul] at hOmegaBound2 hZero
  rw [← hAggregateBoundDef] at hOmegaBound2
  have hAllAutEstimate := PrimeWeights2.forMostGoodPrimes_finset_conj (ω := sc.ω) (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun _ => ε₁)
    (fun τ P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ n), w.nearResidues P n τ₁ E (fun o => lift2 (w.galoisConjugateBasis τ) (X o)) →
      dist (w.reduce2 P (component4 τ)) (w.toBase5.cone2 P n (a τ) E) ≤ componentError)
    fun τ _ => hnm τ
  simp only [Finset.sum_const, nsmul_eq_mul] at hAllAutEstimate
  have hUnitEstimate := R.hApproximation8 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1)
    (by simp only [Fintype.card_unit, Nat.cast_one]; linarith) (fun _ => ha) (fun _ => hq) (fun _ => hX)
    (fun _ => le_rfl)
  obtain ⟨-, -, hGoodPrimesAux⟩ := hUnitEstimate
  have hGoodPrimesCombined := PrimeWeights2.ForMostGoodPrimes.conj2 (ω := sc.ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := sc.ω) hAllAutEstimate hZero) hGoodPrimesAux
  have hDepthEqM : (InfiniteDepthScaling.depth sc m).n = m := InfiniteDepthScaling.depth_n_of_bounds ha.1 ha.2.1
  have hnn' : n ≤ (InfiniteDepthScaling.depth sc m).n := by rw [hDepthEqM]; exact hn
  have hAutCardLeCardD : ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).card : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hcard
  have key : sc.ω.ForMostGoodPrimes ((Fintype.card w.D : ℝ) * ε₁ + sc.e + 1 / 10) fun P =>
      dist (w.reduce2 P (coneSum Finset.univ fun τ => component4 τ)) (w.reduce2 P (R.evalOrZero a q X)) ≤
        20 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * componentError + 2 * sc.e := by
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hGoodPrimesCombined ?_ ?_
    · have := mul_le_mul_of_nonneg_right hAutCardLeCardD hε0
      linarith
    rintro P hPMem ⟨⟨hN', hM'⟩, hT'⟩
    have hSp : P ∈ w.SubFamily := hω hPMem
    haveI : NeZero ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hPLeY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.bounded2 P hPMem).2
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have hPPowLeYPow : ((P : ℕ) : ℝ) ^ (InfiniteDepthScaling.depth sc m).n ≤ sc.Y ^ m := by
      rw [hDepthEqM]; exact pow_le_pow_left₀ hP0.le hPLeY m
    have hYPowNonneg : 0 ≤ sc.Y ^ m := le_trans (pow_nonneg hP0.le _) hPPowLeYPow
    have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hYPowLoLeQ : sc.Y ^ m * sc.lo ≤ q := hq.1
    have hPrimePowLeQ : (P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n ≤ q := by
      have : ((P : ℕ) : ℝ) ^ (InfiniteDepthScaling.depth sc m).n ≤ q := by nlinarith
      exact_mod_cast this
    have hUnitXNondeg : Uniform2 fun o (_ : Unit) => X o :=
      AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hX (Equiv.funUnique Unit _).symm
    obtain ⟨E, hENondeg, hESpec⟩ := w.exists_conjugates_near_residues (ν := Unit) hSp (InfiniteDepthScaling.depth sc m).n (q := fun _ => q) q hPrimePowLeQ
      (fun _ => le_rfl) (fun _ => X) hUnitXNondeg
    have hEFamilyNondeg : Uniform2 fun o (i : Unit × (L ≃ₐ[ℚ] L)) => E i o := by convert hENondeg
    have hCardPrimePowDivBound : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n : ℕ) : ℝ) / q ≤
        (Fintype.card w.D : ℝ) / sc.lo := by
      rw [div_le_div_iff₀ hQPos (by linarith)]
      push_cast
      have h1 : ((P : ℕ) : ℝ) ^ (InfiniteDepthScaling.depth sc m).n * sc.lo ≤ q := by nlinarith
      have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      nlinarith
    have hy := hT' E ⟨hENondeg, fun α τ' => (hESpec α τ').trans (hCardPrimePowDivBound.trans hAdmissibleBound)⟩
    simp only [one_smul, Finset.univ_unique, finsetBoxSum_singleton] at hy
    have hAllACountCondition : ∀ α : Unit × (L ≃ₐ[ℚ] L), IsDecreasingProfile (InfiniteDepthScaling.depth sc m).n (a α.2) :=
      fun α => is_decreasing_profile_mono8 (hst α.2) hnn'
    have hci : (coneSum Finset.univ fun τ => w.toBase5.cone2 P (InfiniteDepthScaling.depth sc m).n (a τ) (E ((), τ))) =
        coneSum Finset.univ fun α : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P (InfiniteDepthScaling.depth sc m).n (a α.2) (E α) :=
      w.boxSum_cone_reindex_eq_univ P _ (fun α : Unit × (L ≃ₐ[ℚ] L) => a α.2) hAllACountCondition E hEFamilyNondeg
        (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun τ => ((), τ)) (fun i _ j _ h => congrArg Prod.snd h)
        (fun α h => absurd rfl (h α.2 (Finset.mem_univ _)))
    have hComponentDistBound : ∀ τ : L ≃ₐ[ℚ] L,
        dist (w.reduce2 P (component4 τ)) (w.toBase5.cone2 P (InfiniteDepthScaling.depth sc m).n (a τ) (E ((), τ))) ≤ componentError := by
      intro τ
      have hETauNondeg : Uniform2 (E ((), τ)) := ZeroEstimates.nondegenerate_coord12 hEFamilyNondeg ((), τ)
      have hReducedETauNondeg : Uniform2 (AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) n ∘ E ((), τ)) :=
        hETauNondeg.comp (balanced_reduce (p := (P : ℕ)) hnn')
      have hGatherEqImp : ∀ o, E ((), τ) o = w.evalOrZero P (InfiniteDepthScaling.depth sc m).n (τ • w.galoisIntegerLift 1 X o) →
          (AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) n ∘ E ((), τ)) o = w.evalOrZero P n (lift2 (w.galoisConjugateBasis τ) (X o)) := by
        intro o h
        have e : τ • w.galoisIntegerLift 1 X o = lift2 (w.galoisConjugateBasis τ) (X o) := (w.galoisIntegerLift_eq_smul τ X o).symm
        simp only [Function.comp_apply, h, e, AuxiliaryTheory.PrimeCoordinates.reduce2]
        rw [ZMod.natCast_val, ← w.castHom_gatherAt hSp hnn', ZMod.castHom_apply]
      have hpr : prob (fun o => (AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) n ∘ E ((), τ)) o ≠ w.evalOrZero P n (lift2 (w.galoisConjugateBasis τ) (X o))) ≤
          prob (fun o => E ((), τ) o ≠ w.evalOrZero P (InfiniteDepthScaling.depth sc m).n (τ • w.galoisIntegerLift 1 X o)) :=
        MeasureTheory.measureReal_mono (fun o h h' => h (hGatherEqImp o h')) (MeasureTheory.measure_ne_top _ _)
      have hcone : w.toBase5.cone2 P (InfiniteDepthScaling.depth sc m).n (a τ) (E ((), τ)) =
          w.toBase5.cone2 P n (a τ) (AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) n ∘ E ((), τ)) := by
        unfold ZeroEstimates.Setup2.cone2
        by_cases h7 : 7 ≤ (P : ℕ)
        · simp only [dif_pos h7]
          rw [(ZeroEstimates.Cone.layered_digit_sum_truncate (w.toBase5.sys P h7) (hst τ) hnn' hETauNondeg).2]
        · simp only [dif_neg h7]
      rw [hcone]
      exact hN' τ (Finset.mem_univ _) _ ⟨hReducedETauNondeg, hpr.trans ((hESpec () τ).trans (hCardPrimePowDivBound.trans hτ))⟩
    have hsum : dist (coneSum Finset.univ fun τ => w.reduce2 P (component4 τ))
        (coneSum Finset.univ fun τ => w.toBase5.cone2 P (InfiniteDepthScaling.depth sc m).n (a τ) (E ((), τ))) ≤
          (Fintype.card w.D : ℝ) * componentError := by
      refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ?_
      calc (∑ τ : L ≃ₐ[ℚ] L, dist (w.reduce2 P (component4 τ))
            (w.toBase5.cone2 P (InfiniteDepthScaling.depth sc m).n (a τ) (E ((), τ))))
          ≤ ∑ automorphism2 : L ≃ₐ[ℚ] L, componentError := Finset.sum_le_sum fun τ _ => hComponentDistBound τ
        _ ≤ (Fintype.card w.D : ℝ) * componentError := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hAutCardLeCardD heN
    have hy' : dist (coneSum Finset.univ fun τ => w.toBase5.cone2 P (InfiniteDepthScaling.depth sc m).n (a τ) (E ((), τ)))
        (w.reduce2 P (R.evalOrZero a q X)) ≤ sc.e := by
      rw [hci]
      exact (dist_comm _ _).trans_le hy
    have h4 := dist_triangle4 (w.reduce2 P (coneSum Finset.univ fun τ => component4 τ))
      (coneSum Finset.univ fun τ => w.reduce2 P (component4 τ))
      (coneSum Finset.univ fun τ => w.toBase5.cone2 P (InfiniteDepthScaling.depth sc m).n (a τ) (E ((), τ)))
      (w.reduce2 P (R.evalOrZero a q X))
    refine h4.trans ?_
    have h5 := add_le_add (add_le_add hM' hsum) hy'
    refine h5.trans (le_of_eq ?_)
    ring
  have hy := R.approx X ha hq hX
  have hS0 : 0 ≤ S₀ := by rw [hBaseSDef]; positivity
  have hGNonneg : 0 ≤ sc.G := by linarith
  have hSPos : 0 < S := by rw [hS]; positivity
  have hK : 0 < sc.e ^ 2 / (8 * S) := by positivity
  have hd' := w.dist_le_of_reductions_close (S := S) (K := sc.e ^ 2 / (8 * S)) (η := 20 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * componentError + 2 * sc.e) (ε := (Fintype.card w.D : ℝ) * ε₁ + sc.e + 1 / 10) hOmegaBound2 hy he (by rw [hS]; linarith) (by rw [hS]; linarith) hK sc.ω hω key
    (by linarith)
  have hsq : Real.sqrt (8 * S * (sc.e ^ 2 / (8 * S))) = sc.e := by
    rw [show 8 * S * (sc.e ^ 2 / (8 * S)) = sc.e ^ 2 by field_simp]
    exact Real.sqrt_sq he.le
  rw [hsq] at hd'
  have hEDivTSqLeE : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  have hde : 0 ≤ (Fintype.card w.D : ℝ) * e₁ := by positivity
  linarith

end ZetaTheory.RealizationSystem.GatheredComponentEstimates
