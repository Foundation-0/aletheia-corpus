/- Reading edition
Drops independent components from weighted approximation statements with slightly worse
bounds, and extracts a rational point nearly fixed by stabilizer projection that
approximates all local reductions.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
public import P.AuxiliaryBounds.N.NeZeroForSumElim
import P.AuxiliaryBounds.C.ConeStabilizerDistanceBound
import P.AuxiliaryBounds.N.NumberFieldRationalApproximation
import P.AuxiliaryBounds.L.LiftedRationalApproximation
import P.AuxiliaryBounds.G.GaloisDigitSplittingQuantitative
import P.AuxiliaryBounds.C.ConeProjectionAndNondegeneracy
import P.AuxiliaryBounds.R.RationalPointApproximationQuality
import P.AuxiliaryBounds.D.DigitSplittingIndependentLift
import P.AuxiliaryBounds.R.RationalPointsNearProjections
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
import P.Auxiliary.C.CatZeroProjectionProperties

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem Setup2.HasWeightedApprox.drop {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → 𝓞 L}
    {V' : σ' → SampleDomain → 𝓞 L} (ht : w.ShiftChainCondition ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V'))
    (ha : w.ShiftChainCondition ω S n a V)
    (hind : ∀ P ∈ ω.S, ∃ (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (E' : σ' → SampleDomain → ZMod ((P : ℕ) ^ n)),
      w.Bounds5 P n (tau2 S) (Sum.elim E E') (Sum.elim V V') ∧
        Indep (fun o α => E' α o) (pair2 (fun o α => V α o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : w.HasWeightedApprox ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') B e) :
    w.HasWeightedApprox ω S n a V (B + S ^ 30) (e + 1 / S) := by
  classical
  obtain ⟨hS0, hRegComp, hDeltaPos12, hSizeLe19, hRLarge, hThird9, hFourth8, hSigmaLe8⟩ := growthScale_consequences2 hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hc : w.supportedSet ≤ S := le_trans (le_self_pow₀ (by linarith [w.reduction8.hundred]) (by norm_num)) hreg.2.2
  have hCLeGSq : w.supportedSet ≤ G ^ 2 := by
    have : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  obtain ⟨y, f, hy, hErrorNonneg19, hfe, hfy⟩ := h
  have hLoc6 : Loc (fun o α => V α o) := Loc.stack ha.1
  have hCeilLower5 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have hNPos7 : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hPowLeOne5 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, -, hApproxU⟩ := w.exists_rat_near_projection_core ω hreg.2.1 (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) hDeltaPos12 hCLeGSq hSizeLe19
    (by linarith) (R := S ^ 3) (B := B) hRLarge (by linarith) hLoc6 hy hNPos7 (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) hSigmaLe8
  choose! E E' hHom3 using hind
  have hu' : w.IsRat u (S ^ 3 + S⁻¹ ^ 9 / 2) (B + S ^ 30) :=
    hu.mono le_rfl (by have := ZeroEstimates.Field.Quantitative2.log_growth_poly_le w hS hc hRegComp hreg.1.2.2.1 hN2; linarith)
  have hTauNonneg : 0 ≤ tau2 S := by unfold tau2; positivity
  have hCubeAddErrorLeSeventh : S ^ 3 + S⁻¹ ^ 9 / 2 ≤ S ^ 7 := by
    have h1 : S ^ 3 * 2 ≤ S ^ 7 := by
      have : S ^ 7 = S ^ 3 * S ^ 4 := by ring
      rw [this]
      have : (2 : ℝ) ≤ S ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show (2:ℝ) ≤ S by linarith) 4]
      nlinarith [pow_pos hS0 3]
    have h2 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ (by linarith)
    linarith
  refine w.rational_approx_of_local_closeness hreg ha hu' hCubeAddErrorLeSeventh E (fun P hP => ?_) hErrorNonneg19 (by linarith) hfe ?_
  · obtain ⟨hH, -⟩ := hHom3 P hP
    exact ⟨(nondeg_sum_elim_split hH.1).1, fun α => (hH.2 (Sum.inl α)).trans (by linarith)⟩
  · have hε : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2 ≤ S⁻¹ ^ 9 := by ring_nf; exact le_rfl
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hApproxU hε fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
    obtain ⟨hH, hi⟩ := hHom3 P hP
    obtain ⟨hst, hEntryBound18, hnl, -⟩ := ha.2.2 P hP
    have hst' : ∀ α, IsDecreasingProfile n (a' P α) := fun α => (ht.2.2 P hP).1 (Sum.inr α)
    have hResidueCondition : w.Bounds5 P n (tau2 S) (E P) V := ⟨(nondeg_sum_elim_split hH.1).1, fun α => hH.2 (Sum.inl α)⟩
    have hGammaLe10 : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
      (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hEntryBound18 α i μ)
    have hτ1 : tau2 S ≤ 1 / 4 := by
      have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have : tau2 S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      linarith
    have hConeEq2 : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (m : τ → ℕ → ℝ → ℝ≥0) (F : τ → SampleDomain → ZMod ((P : ℕ) ^ n)),
        w.toBase5.coneSum2 P n m F = (w.core P).shiftIncrement (Cone.coneSum2 (w.sys P h7) n m fun o α => F α o) :=
      fun m F => w.toBase5.cone_eq_core_cone h7 n m F
    set coordVectors : SampleDomain → σ → 𝓞 L := fun o α => V α o with hMemV4
    set xa := Cone.coneSum2 (w.sys P h7) n (a P) fun o α => E P α o with hxa
    set xj := Cone.coneSum2 (w.sys P h7) n (Sum.elim (a P) (a' P)) fun o α => Sum.elim (E P) (E' P) α o with hxj
    have h2 : stabilizerProj coordVectors xj = stabilizerProj coordVectors xa := proj_cone_sum_elim_eq (w.sys P h7) hst hst' hH.1 hi
    have h3 : dist xa (stabilizerProj coordVectors xa) ≤
        4 * (S.toNNReal : ℝ) * Fintype.card σ * hKBound6 (2 * tau2 S) (n * Real.log ((P : ℕ) : ℝ)) :=
      ZeroEstimates.Field.Quantitative2.dist_cone_proj_le (w.sys P h7) w hst hGammaLe10 ha.1 hTauNonneg hτ1 hResidueCondition
    have h1 := hQ xj
    have h4 := hfy P hP (Sum.elim (E P) (E' P)) hH
    beta_reduce at h4
    rw [hConeEq2] at h4
    have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * hKBound6 (2 * tau2 S) (n * Real.log ((P : ℕ) : ℝ)) ≤
        S⁻¹ ^ 4 := by
      rw [Real.coe_toNNReal _ (by linarith)]
      have hSqrtNonneg10 : 0 ≤ hKBound6 (2 * tau2 S) (n * Real.log ((P : ℕ) : ℝ)) := Real.sqrt_nonneg _
      have hnNonneg : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
      calc 4 * S * Fintype.card σ * hKBound6 (2 * tau2 S) (n * Real.log ((P : ℕ) : ℝ))
          ≤ 4 * S * S * hKBound6 (2 * tau2 S) (n * Real.log ((P : ℕ) : ℝ)) := by gcongr; exact ha.2.1
        _ ≤ S⁻¹ ^ 4 := scaled_entropy_error_le_inv_pow hS (by positivity) (by linarith) hnNonneg hnl
    have hE := small_errors_le_inv_sq hS hCeilLower5 hk
    rw [hConeEq2]
    calc dist (w.reduce2 P u) ((w.core P).shiftIncrement xa)
        ≤ dist (w.reduce2 P u) ((w.core P).shiftIncrement (stabilizerProj coordVectors xa)) +
            dist ((w.core P).shiftIncrement (stabilizerProj coordVectors xa)) ((w.core P).shiftIncrement xa) := dist_triangle _ _ _
      _ = dist (w.reduce2 P u) ((w.core P).shiftIncrement (stabilizerProj coordVectors xj)) + dist xa (stabilizerProj coordVectors xa) := by
          rw [h2, (w.core P).isometry_shift_increment.dist_eq, dist_comm xa]
      _ ≤ f P + S⁻¹ ^ 2 := by linarith

theorem Setup2.HasWeightedApprox.exists_rat_point_of_approx {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → 𝓞 L} (ha : w.ShiftChainCondition ω S n a V) {B e : ℝ}
    (hB : B ≤ 4 * G) (he : e ≤ 3) (h : w.HasWeightedApprox ω S n a V B e) :
    ∃ (y : w.W.M.F) (f : Nat.Primes → ℝ), w.IsRat y (S ^ 3 + 1) (B + S ^ 30) ∧
      dist y (stabilizerProj (fun o α => V α o) y) ≤ 1 / S ∧ (∀ P, 0 ≤ f P) ∧ ∑ P ∈ ω.S, ω.w P * f P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), w.Bounds5 P n (tau2 S) E V →
        dist (w.reduce2 P y) (w.toBase5.coneSum2 P n (a P) E) ≤ f P := by
  classical
  obtain ⟨hS0, hRegComp, hDeltaPos12, hSizeLe19, hRLarge, hThird9, hFourth8, hSigmaLe8⟩ := growthScale_consequences2 hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hc : w.supportedSet ≤ S := le_trans (le_self_pow₀ (by linarith [w.reduction8.hundred]) (by norm_num)) hreg.2.2
  have hCLeGSq : w.supportedSet ≤ G ^ 2 := by
    have : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  obtain ⟨y, f, hy, hErrorNonneg19, hfe, hfy⟩ := h
  have hLoc6 : Loc (fun o α => V α o) := Loc.stack ha.1
  have hCeilLower5 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have hNPos7 : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hPowLeOne5 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, hdu, hApproxU⟩ := w.exists_rat_near_projection_core ω hreg.2.1 (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) hDeltaPos12 hCLeGSq hSizeLe19
    (by linarith) (R := S ^ 3) (B := B) hRLarge (by linarith) hLoc6 hy hNPos7 (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) hSigmaLe8
  set coordVectors : SampleDomain → σ → 𝓞 L := fun o α => V α o with hMemV4
  set Q : Nat.Primes → Prop := fun P => ∀ x : (w.core P).W'.M.F,
    dist (w.reduce2 P u) ((w.core P).shiftIncrement (stabilizerProj coordVectors x)) ≤
      dist (w.reduce2 P y) ((w.core P).shiftIncrement x) + (S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (⌈S ^ 20⌉₊ * (S⁻¹ ^ 9 / 2)))
    with hQDef
  have hC : 0 ≤ S ^ 3 + 1 + S ^ 2 := by positivity
  refine ⟨u, fun P => f P + S⁻¹ ^ 2 + (if Q P then 0 else S ^ 3 + 1 + S ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · exact hu.mono (by linarith)
      (by have := ZeroEstimates.Field.Quantitative2.log_growth_poly_le w hS hc hRegComp hreg.1.2.2.1 hN2; linarith)
  · have hK := stabilizer_fixed_closed_subcone (X := w.W.M.F) coordVectors
    calc dist u (stabilizerProj coordVectors u) ≤ dist u (stabilizerProj coordVectors y) :=
          CompleteCATZeroSpace.dist_proj_le (hK.1.closed_convex_nonempty hK.2) u (subcone_projection_estimates hK.1 hK.2 y).1
      _ ≤ 1 / S := le_trans hdu (small_errors_le_inv hS hCeilLower5)
  · intro P
    have := hErrorNonneg19 P
    beta_reduce
    split_ifs <;> positivity
  · beta_reduce
    have hm := weighted_sum_exceptional_le ω (f := f) (c := S⁻¹ ^ 2) hC hApproxU
    have hErrorLeInvS : (S ^ 3 + 1 + S ^ 2) * (S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2) + S⁻¹ ^ 2 ≤ 1 / S := by
      have e : (S ^ 3 + 1 + S ^ 2) * (S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2) + S⁻¹ ^ 2 =
          S⁻¹ ^ 6 + S⁻¹ ^ 9 + S⁻¹ ^ 7 + S⁻¹ ^ 2 := by field_simp; ring
      rw [e]
      have hInvSPos : 0 < S⁻¹ := inv_pos.2 hS0
      have hInvSLe : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have p2 : S⁻¹ ^ 2 ≤ S⁻¹ * (1 / 100) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hInvSLe hInvSPos.le
      have hInvSSixthLeSq : S⁻¹ ^ 6 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one hInvSPos.le (by linarith) (by norm_num)
      have hInvSSeventhLeSq : S⁻¹ ^ 7 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one hInvSPos.le (by linarith) (by norm_num)
      have hInvSNinthLeSq : S⁻¹ ^ 9 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one hInvSPos.le (by linarith) (by norm_num)
      rw [one_div]; linarith
    linarith
  · intro P hP E hE
    beta_reduce
    have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
    have hSp : P ∈ w.SubFamily := hreg.2.1 hP
    obtain ⟨hst, hEntryBound18, hnl, -⟩ := ha.2.2 P hP
    have h4 := hfy P hP E hE
    have hConeEq2 : w.toBase5.coneSum2 P n (a P) E = (w.core P).shiftIncrement (Cone.coneSum2 (w.sys P h7) n (a P) fun o α => E α o) :=
      w.toBase5.cone_eq_core_cone h7 n (a P) E
    by_cases hq : Q P
    · rw [if_pos hq, add_zero]
      have hGammaLe10 : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
        (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hEntryBound18 α i μ)
      have hTauNonneg : 0 ≤ tau2 S := by unfold tau2; positivity
      have hτ1 : tau2 S ≤ 1 / 4 := by
        have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
        have : tau2 S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
        linarith
      set xa := Cone.coneSum2 (w.sys P h7) n (a P) fun o α => E α o with hxa
      have h3 : dist xa (stabilizerProj coordVectors xa) ≤
          4 * (S.toNNReal : ℝ) * Fintype.card σ * hKBound6 (2 * tau2 S) (n * Real.log ((P : ℕ) : ℝ)) :=
        ZeroEstimates.Field.Quantitative2.dist_cone_proj_le (w.sys P h7) w hst hGammaLe10 ha.1 hTauNonneg hτ1 hE
      have h1 := hq xa
      rw [hConeEq2] at h4
      have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * hKBound6 (2 * tau2 S) (n * Real.log ((P : ℕ) : ℝ)) ≤
          S⁻¹ ^ 4 := by
        rw [Real.coe_toNNReal _ (by linarith)]
        have hSqrtNonneg10 : 0 ≤ hKBound6 (2 * tau2 S) (n * Real.log ((P : ℕ) : ℝ)) := Real.sqrt_nonneg _
        have hnNonneg : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
        calc 4 * S * Fintype.card σ * hKBound6 (2 * tau2 S) (n * Real.log ((P : ℕ) : ℝ))
            ≤ 4 * S * S * hKBound6 (2 * tau2 S) (n * Real.log ((P : ℕ) : ℝ)) := by gcongr; exact ha.2.1
          _ ≤ S⁻¹ ^ 4 := scaled_entropy_error_le_inv_pow hS (by positivity) (by linarith) hnNonneg hnl
      have hFromS := small_errors_le_inv_sq hS hCeilLower5 hk
      rw [hConeEq2]
      calc dist (w.reduce2 P u) ((w.core P).shiftIncrement xa)
          ≤ dist (w.reduce2 P u) ((w.core P).shiftIncrement (stabilizerProj coordVectors xa)) +
              dist ((w.core P).shiftIncrement (stabilizerProj coordVectors xa)) ((w.core P).shiftIncrement xa) := dist_triangle _ _ _
        _ = dist (w.reduce2 P u) ((w.core P).shiftIncrement (stabilizerProj coordVectors xa)) + dist xa (stabilizerProj coordVectors xa) := by
            rw [(w.core P).isometry_shift_increment.dist_eq, dist_comm xa]
        _ ≤ f P + S⁻¹ ^ 2 := by linarith
    · rw [if_neg hq]
      have hu1 : norm2 (w.reduce2 P u) ≤ S ^ 3 + 1 := by
        unfold Setup2.reduce2
        rw [dif_pos hSp, (w.toLocalExpansionData.degree_reduce _ u).2]
        exact le_trans (hu.range.norm_le_of_boundedBy w.W.mass).1 (by linarith)
      have hm := w.model_norm_le_sq ha hP hE.1
      have hd : dist (w.reduce2 P u) (w.toBase5.coneSum2 P n (a P) E) ≤ norm2 (w.reduce2 P u) + norm2 (w.toBase5.coneSum2 P n (a P) E) := by
        have key : ∀ x z : (w.A.res P).M.F, dist x z ≤ norm2 x + norm2 z := fun x z => by
          unfold norm2
          exact le_trans (dist_triangle _ 0 _) (by rw [dist_comm (0 : (w.A.res P).M.F) z])
        exact key _ _
      have := hErrorNonneg19 P
      have : 0 ≤ S⁻¹ ^ 2 := by positivity
      linarith

theorem Setup2.Has2.drop {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hs : HasUniformProfileBounds ω S n fun P => Sum.elim (a P) (a' P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.SizeParams ω S n (Sum.elim q q')) {B e : ℝ} (hB : B ≤ 4 * G)
    (he : e ≤ 3) (h : w.Has2 ω S n (fun P => Sum.elim (a P) (a' P)) β (Sum.elim q q') B e) :
    w.Has2 ω S n a β q (B + S ^ 30) (e + 1 / S) := by
  classical
  intro X hX
  have hS : 100 ≤ S := hreg.1.1
  obtain ⟨hst, hcard, hnl⟩ := hs
  have hCardLeS : (Fintype.card σ : ℝ) ≤ S := by
    refine le_trans ?_ hcard
    rw [Fintype.card_sum]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _)]
  have hLeftProp : HasUniformProfileBounds ω S n a :=
    ⟨fun P hP => ⟨fun α => (hst P hP).1 (Sum.inl α), fun α m μ => (hst P hP).2 (Sum.inl α) m μ⟩, hCardLeS, hnl⟩
  have hLeftSizeParams : w.SizeParams ω S n q := fun α => hq (Sum.inl α)
  obtain ⟨Y, hY, hYX⟩ := exists_nondegenerate_indep ((α : σ') → ResidueVector w.D (q' α)) hX.1
  set jointFamily : (γ : σ ⊕ σ') → SampleDomain → ResidueVector w.D (Sum.elim q q' γ) := fun γ =>
    Sum.rec (motive := fun γ => SampleDomain → ResidueVector w.D (Sum.elim q q' γ)) (fun α => X α) (fun α o => Y o α) γ with hXFamilyNondeg
  have hU : Uniform2 fun o γ => jointFamily γ o := by
    have := Locality.nondegenerate_comp_equiv (nondegenerate_pair_iff.2 ⟨hX, hY, hYX.symm⟩)
      (Equiv.sumPiEquivProdPi fun γ => ResidueVector w.D (Sum.elim q q' γ)).symm
    convert this using 1
    funext o γ
    cases γ <;> rfl
  have hCoordApp := h jointFamily hU
  set V : σ → SampleDomain → 𝓞 L := fun α o => lift2 (w.galoisConjugateBasis β) (X α o) with hV
  set V' : σ' → SampleDomain → 𝓞 L := fun α o => lift2 (w.galoisConjugateBasis β) (Y o α) with hV'
  have hLiftEqElim : (fun γ o => lift2 (w.galoisConjugateBasis β) (jointFamily γ o)) = Sum.elim V V' := by
    funext γ
    cases γ <;> rfl
  have hMapEqElim : (fun γ => w.galoisIntegerLift β (jointFamily γ)) = Sum.elim V V' := hLiftEqElim
  rw [hLiftEqElim] at hCoordApp
  have htJ : w.ShiftChainCondition ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') := by
    have := ZeroEstimates.Field.Quantitative2.shift_chain_of_integer_lifts w (β := β) (by linarith) hreg.2.1 ⟨hst, hcard, hnl⟩ hq hU
    rwa [hMapEqElim] at this
  have htA : w.ShiftChainCondition ω S n a V := ZeroEstimates.Field.Quantitative2.shift_chain_of_integer_lifts w (β := β) (by linarith) hreg.2.1 hLeftProp hLeftSizeParams hX
  refine Setup2.HasWeightedApprox.drop hreg htJ htA ?_ hB he hCoordApp
  intro P hP
  have hSp : P ∈ w.SubFamily := hreg.2.1 hP
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hQLower : ∀ γ, 4 * ((((P : ℕ) ^ n : ℕ)) : ℝ) * S ^ 20 ≤ Sum.elim q q' γ := fun γ => by
    push_cast; exact (hq γ).2 P hP
  have hm : ∀ γ, (P : ℕ) ^ n ≤ Sum.elim q q' γ := fun γ => by
    have h1 := hQLower γ
    have hOneLeSTwentieth : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have h0 : (0 : ℝ) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) := Nat.cast_nonneg _
    exact_mod_cast (show ((((P : ℕ) ^ n : ℕ)) : ℝ) ≤ Sum.elim q q' γ by nlinarith)
  obtain ⟨Θ, hThetaDiv, hThetaBound, hNLeTheta, E, Q, dec, -, hDecomp, hELeQ, hIndep, hMainEstimate⟩ :=
    ZeroEstimates.Field.Quantitative2.exists_independent_residue_decoder w (β := β) hX hY.1 hYX.symm hSp (n := n) fun α => hm (Sum.inl α)
  letI := hThetaDiv
  letI := hThetaBound
  letI := hNLeTheta
  have hENondeg : Uniform2 fun o α => E α o := nondeg_of_pair_nondeg hELeQ
  have hYIndepXE : Indep (fun o α => Y o α) (pair2 (fun o α => X α o) (fun o α => E α o)) :=
    hIndep.symm.mono (fun o o' h => h) fun o o' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  obtain ⟨thetaAux, thetaPrime, hThetaAuxSpec, hThetaAuxBound, E', Q', decPrime, -, hResidueMap, hEPrimeSpec, hFamilyIndep, hPrimeEstimate⟩ :=
    ZeroEstimates.Field.Quantitative2.exists_independent_residue_decoder w (β := β) (X := fun α o => Y o α) hY (hX.1.pair2 hENondeg.1) hYIndepXE hSp (n := n)
      fun α => hm (Sum.inr α)
  letI := thetaPrime
  letI := hThetaAuxSpec
  letI := hThetaAuxBound
  have hEPrimeNondeg : Uniform2 fun o α => E' α o := nondeg_of_pair_nondeg hEPrimeSpec
  have hDeterminedBy : determinedBy (fun o α => E' α o)
      (fun o => ((fun α => Y o α), (fun α => E' α o), (fun α => Q' α o))) := fun o o' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2.1
  have hEIndepEPrime : Indep (fun o α => E α o) (fun o α => E' α o) :=
    (hFamilyIndep.mono hDeterminedBy fun o o' h => congrArg Prod.snd h).symm
  refine ⟨E, E', ⟨nondeg_sum_elim_of_indep hENondeg hEPrimeNondeg hEIndepEPrime, ?_⟩, ?_⟩
  · rintro (α | α)
    · refine le_trans (FiniteProbability.prob_mono (B := fun o => X α o ≠ dec α (E α o, Q α o)) fun o ho heq => ho ?_)
        ((hMainEstimate α).trans (div_le_tau_of_mul_pow_le hS (hQLower (Sum.inl α))))
      show E α o = w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (X α o))
      rw [heq, hDecomp]
    · refine le_trans (FiniteProbability.prob_mono (B := fun o => Y o α ≠ decPrime α (E' α o, Q' α o)) fun o ho heq => ho ?_)
        ((hPrimeEstimate α).trans (div_le_tau_of_mul_pow_le hS (hQLower (Sum.inr α))))
      show E' α o = w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (Y o α))
      rw [heq, hResidueMap]
  · refine hFamilyIndep.mono hDeterminedBy fun o o' h => ?_
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨?_, h.2⟩
    funext α
    show lift2 (w.galoisConjugateBasis β) (X α o) = lift2 (w.galoisConjugateBasis β) (X α o')
    rw [congrFun h.1 α]

end ZeroEstimates.Field.Quantitative2
