/- Reading edition
Bounds the effect of signed shifts on gathered points and finite box sums when the
profiles of the shifting coordinates dominate the shifted profiles.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.C.CombinedPointDistanceAndGramTransfer
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.Zeta.P.PairedGatheredPointApproximation
public import P.Zeta.P.PairResidueShear
public import P.Zeta.P.PairedShearInvariance

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

theorem dist_shift_box_add_of_profile_le {m q q' q'' : ℕ} [NeZero q] [NeZero q'] [NeZero q''] {a a' : GaloisWeightFamily L}
    (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (ha' : ShiftChainCondition w sc c B m a') (hle : ∀ τ k μ, a τ k μ ≤ a' τ k μ)
    (hq : IsAdmissibleExtension w sc m q) (hq' : IsAdmissibleExtension w sc m q') (hq'' : IsAdmissibleExtension w sc m q'') {X : SampleDomain → ResidueVector w.D q}
    {Y : SampleDomain → ResidueVector w.D q'} {X' : SampleDomain → ResidueVector w.D q''} (hXY : Uniform2 (pair2 X Y)) (hX' : Uniform2 X') (s : 𝓞 L)
    (hs : s = 1 ∨ s = -1) (h : prob (fun o => w.galoisIntegerLift 1 X' o ≠ w.galoisIntegerLift 1 X o + s * w.galoisIntegerLift 1 Y o) ≤ sc.τ / 8) :
    dist (R.evalOrZero a q'' X' ⊞₂ R.evalOrZero a' q' Y) (R.evalOrZero a q X ⊞₂ R.evalOrZero a' q' Y) ≤ sc.e * sc.T ^ 2 := by
  classical
  obtain ⟨hm1, hmn, g, hApply, hProp, hon⟩ := ha
  have ha₀ : ShiftChainCondition w sc c B m a := ⟨hm1, hmn, g, hApply, hProp, hon⟩
  obtain ⟨-, -, g', -, -, hOnAlt⟩ := id ha'
  obtain ⟨hX, hY, -⟩ := nondegenerate_pair_iff.1 hXY
  have hDepthN : (InfiniteDepthScaling.depth sc m).n = m := InfiniteDepthScaling.depth_n_of_bounds hm1 hmn
  have hx := PairedPointGathering.is_good_combined_point_gather_pair R ha₀ ha' hq'' hq' hX' hY
  have hx' := PairedPointGathering.is_good_combined_point_gather_pair R ha₀ ha' hq hq' hX hY
  obtain ⟨⟨⟨-, hInvBetaLeTau⟩, -, -, hTPowLeBeta, hBetaLeLo, -⟩, -, hThin, hcLarge⟩ := hApply
  have hSupported : w.Support2 sc.ω := ZeroEstimates.Field.Quantitative2.Setup2.HasVanishingLift.supported4 w hThin
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hCardLeDim : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hOneLeDim : 1 ≤ w.supportedSet := hOneLeCardD.trans hCardLeDim
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hDimLeT : w.supportedSet ≤ sc.T := (le_self_pow₀ hOneLeDim (by norm_num : (10 : ℕ) ≠ 0)).trans hcLarge
  have h32 : 32 * w.supportedSet ≤ sc.T := by
    rcases le_or_gt w.supportedSet 2 with h2 | h2
    · linarith
    · have hPowNine : (2 : ℝ) ^ 9 ≤ w.supportedSet ^ 9 := pow_le_pow_left₀ (by norm_num) h2.le 9
      have hPowTen : w.supportedSet ^ 10 = w.supportedSet * w.supportedSet ^ 9 := by ring
      nlinarith
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : sc.T ≤ g.β := (le_self_pow₀ hOneLeT hc0).trans hTPowLeBeta
  have hBetaPos : 0 < g.β := by linarith
  have hOneLeBetaT : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ hOneLeBetaT hc0).trans hBetaLeLo
  have hOneLeLo : 1 ≤ sc.lo := hOneLeBetaT.trans hlo
  have hτ : 0 < sc.τ := sc.tauPos
  have hOneLeTauMulBeta : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right hInvBetaLeTau hBetaPos.le
    rwa [inv_mul_cancel₀ hBetaPos.ne'] at this
  have hCardLe : (Fintype.card w.D : ℝ) ≤ sc.τ / 32 * sc.lo := by
    have e1 : sc.τ * (g.β * sc.T) ≤ sc.τ * sc.lo := mul_le_mul_of_nonneg_left hlo hτ.le
    have e2 : sc.τ * g.β * (32 * w.supportedSet) ≤ sc.τ * g.β * sc.T :=
      mul_le_mul_of_nonneg_left h32 (by positivity)
    have hDimLeScaled : w.supportedSet ≤ sc.τ * g.β * w.supportedSet := le_mul_of_one_le_left (by linarith) hOneLeTauMulBeta
    linarith
  have hUnitLoc : Loc (fun _ : SampleDomain => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hEntropyLe : H (fun _ : SampleDomain => ()) ≤ (InfiniteDepthScaling.depth sc m).T ^ 2 := by
    have : H (fun _ : SampleDomain => ()) = 0 := by simp [H, prob]
    rw [this]
    positivity
  have key := dist_combined_le_of_cone_dist (sd := InfiniteDepthScaling.depth sc m) hDimLeT hSupported hx hx' hUnitLoc hUnitLoc hEntropyLe hEntropyLe
    (s := 0) (s' := 0) zero_le_one zero_le_one (η := 0) ?_
  · simp only [MetricCone.zero_smul2, MetricCone.box_zero] at key
    calc _ ≤ 0 + (InfiniteDepthScaling.depth sc m).e * (InfiniteDepthScaling.depth sc m).T ^ 2 := key
      _ = sc.e * sc.T ^ 2 := by rw [zero_add]; rfl
  intro P hP
  have hSp : P ∈ w.SubFamily := hSupported hP
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hYNonneg : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans hPLeY
  have hPowLe : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hPLeY m
  have hYPowNonneg : 0 ≤ sc.Y ^ m := pow_nonneg hYNonneg m
  have hQ : sc.Y ^ m * sc.lo ≤ min (q : ℝ) (q' : ℝ) := le_min hq.1 hq'.1
  have hMinPos : (0 : ℝ) < ((min q q' : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_min (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.pos_of_ne_zero (NeZero.ne q')))
  have hPQ : (P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n ≤ min q q' := by
    rw [hDepthN]
    have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ ((min q q' : ℕ) : ℝ) := by
      push_cast
      calc ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := hPowLe
        _ ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right hYPowNonneg hOneLeLo
        _ ≤ _ := hQ
    exact_mod_cast this
  have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n : ℕ) : ℝ) / ((min q q' : ℕ) : ℝ) ≤
      sc.τ / 32 := by
    rw [div_le_iff₀ hMinPos, hDepthN]
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
          mul_le_mul_of_nonneg_left hPowLe (by positivity)
      _ ≤ sc.τ / 32 * sc.lo * sc.Y ^ m := mul_le_mul_of_nonneg_right hCardLe hYPowNonneg
      _ = sc.τ / 32 * (sc.Y ^ m * sc.lo) := by ring
      _ ≤ sc.τ / 32 * min (q : ℝ) (q' : ℝ) := mul_le_mul_of_nonneg_left hQ (by positivity)
  obtain ⟨E', hEPrime⟩ := PairResidueShear.exists_pair_residues w hSp (InfiniteDepthScaling.depth sc m).n (min q q') hPQ
    (min_le_left _ _) (min_le_right _ _) hXY
  have hE := PairResidueShear.nearResidues_shear w hSp hEPrime s hs h
  have hA : ∀ i : Fin 2 × (L ≃ₐ[ℚ] L), IsDecreasingProfile (InfiniteDepthScaling.depth sc m).n (![a, a'] i.1 i.2) := by
    rintro ⟨i, τ⟩
    rw [hDepthN]
    fin_cases i
    · simpa using (hon τ).1
    · simpa using (hOnAlt τ).1
  have hle' : ∀ τ k μ, ![a, a'] (0 : Fin 2) τ k μ ≤ ![a, a'] (1 : Fin 2) τ k μ := by
    intro τ k μ
    simpa using hle τ k μ
  refine ⟨ConeShear.shearResidues (w.evalOrZero P (InfiniteDepthScaling.depth sc m).n s) E', E',
    ⟨hE.1, fun α τ => (hE.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩,
    ⟨hEPrime.1, fun α τ => (hEPrime.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩, ?_⟩
  have hcone := ConeShear.cone_box_sum_shear_eq w hSp hA hle' hEPrime (w.evalOrZero P (InfiniteDepthScaling.depth sc m).n s)
  simp only [hcone, dist_self, le_refl]

theorem dist_box_sums_signed_shift_le {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' q'' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)] {a a' : ν → GaloisWeightFamily L}
    (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, ShiftChainCondition w sc c B m (a i)) (ha' : ∀ i, ShiftChainCondition w sc c B m (a' i))
    (hle : ∀ i τ k μ, a i τ k μ ≤ a' i τ k μ) (hq : ∀ i, IsAdmissibleExtension w sc m (q i)) (hq' : ∀ i, IsAdmissibleExtension w sc m (q' i))
    (hq'' : ∀ i, IsAdmissibleExtension w sc m (q'' i)) {X : ∀ i, SampleDomain → ResidueVector w.D (q i)} {Y : ∀ i, SampleDomain → ResidueVector w.D (q' i)}
    {X' : ∀ i, SampleDomain → ResidueVector w.D (q'' i)} (hXY : Uniform2 (pair2 (fun o i => X i o) (fun o i => Y i o)))
    (hXPrimeYNondeg : Uniform2 (pair2 (fun o i => X' i o) (fun o i => Y i o))) (s : ν → 𝓞 L) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : ∀ i, prob (fun o => w.galoisIntegerLift 1 (X' i) o ≠ w.galoisIntegerLift 1 (X i) o + s i * w.galoisIntegerLift 1 (Y i) o) ≤ sc.τ / 8) :
    dist ((coneSum Finset.univ fun i => R.evalOrZero (a i) (q'' i) (X' i)) ⊞₂ coneSum Finset.univ fun i => R.evalOrZero (a' i) (q' i) (Y i))
      ((coneSum Finset.univ fun i => R.evalOrZero (a i) (q i) (X i)) ⊞₂ coneSum Finset.univ fun i => R.evalOrZero (a' i) (q' i) (Y i)) ≤
      sc.e * sc.T ^ 2 := by
  exact PairedShearInvariance.dist_box_sums_signed_shift_le R hν hc ha ha' hle hq hq' hq'' hXY hXPrimeYNondeg s hs h

end ZetaTheory.RealizationSystem
