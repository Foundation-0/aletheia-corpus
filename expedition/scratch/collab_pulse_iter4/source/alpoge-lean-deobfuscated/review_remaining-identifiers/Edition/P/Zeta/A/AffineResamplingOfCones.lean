/- Reading edition
Proves cones are invariant up to the partition element under unit scaling plus Z-dependent
shifts, and combines this with residue constructions to bound distances between good
combined points.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.C.CombinedPointDistanceAndGramTransfer
public import P.ZeroEstimates.C.ConeConvolutionAffineInvariance
public import P.ZeroEstimates.I.IndependentConjugateResidueCoupling
public import P.ZeroEstimates.P.PrimePowerReductionAndNonvanishing
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence
public import P.ZeroEstimates.C.CorePushforwardCompatibility

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.PrimeBounds2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section ScaleEstimates
open AuxiliaryTheory.CoordinateModels
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n : ℕ}

theorem cone_unit_affine_invariance {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, IsDecreasingProfile n (a α)) {ϱ : ℝ≥0} (h1 : ∀ α, ∀ μ ∈ admissibleWindow p, a α 0 μ ≤ ϱ) (u : σ → (ZMod (p ^ n))ˣ)
    {Δ : Type} {Z : SampleDomain → Δ} (κ : σ → Δ → ZMod (p ^ n)) {E : SampleDomain → σ → ZMod (p ^ n)} (hE : Uniform2 E)
    (hi : Indep E Z) :
    Cone.coneSum2 S n a (fun ω α => (u α : ZMod (p ^ n)) * E ω α + κ α (Z ω)) ⊞₂ ϱ • partitionValue W Z =
      Cone.coneSum2 S n a E ⊞₂ ϱ • partitionValue W Z := by
  classical
  obtain ⟨hEquivCondition, hi'⟩ := hi.shearMatrix hE fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
  have key := shift_eq_of_le_partition (Cone.cone_sum_equivariant_polar S ha).eqv (Cone.cone_sum_le_scaled_partition S ha h1) hEquivCondition hi' fun d α => κ α d
  have hCoordNondegenerate : ∀ α, Uniform2 fun ω => E ω α := fun α =>
    hE.comp (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
  have hUnitActionEq : Cone.coneSum2 S n a (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (E ω)) =
      Cone.coneSum2 S n a E :=
    finsetBoxSum_congr fun α _ => Cone.layered_digit_sum_mul_unit S (ha α) (u α) (hCoordNondegenerate α)
  rw [hUnitActionEq] at key
  exact key

end ScaleEstimates

theorem exists_indep_residues_family (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (n : ℕ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {q : ν → ℕ} [∀ α, NeZero (q α)] (hPowLe23 : ∀ α, (P : ℕ) ^ n ≤ q α)
    {X : ∀ α, SampleDomain → ResidueVector w.D (q α)} (hX : Uniform2 fun o α => X α o) {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ}
    (hDataZ : Loc Z) (hXZ : Indep (fun o α => X α o) Z) {ε₀ : ℝ}
    (hε₀ : ∀ α, (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q α ≤ ε₀) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.conjugatesNearResidues P n ε₀ E (fun α => w.galoisIntegerLift 1 (X α)) ∧ Indep (fun t i => E i t) Z := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n with hm
  obtain ⟨F, hFSpec, hNondegFQ, hIndependence, hpr⟩ := exists_digit_split_family (σ := ν) (m := m) (fun _ => w.galoisConjugateBasis 1)
    (q := q) (X := X) hX hDataZ hXZ hPowLe23
  let e2 : ((α : ν) → ResidueVector w.D m × (w.D → Fin (q α / m))) ≃
      (ν → ResidueVector w.D m) × ((α : ν) → (w.D → Fin (q α / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hLocality := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hNondegFQ e2
  have hF : Uniform2 fun o (u : ν) => F u o :=
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair (E' := fun o (u : ν) => hFSpec u o) hLocality
  let reductionMap : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.reduction_exists P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (evalBasisCoords (w.galoisConjugateBasis 1) reductionMap) := w.conjugate_reduction_bijective hP n
  refine ⟨fun i o => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert nondegenerate_frame_of_bijective (w.galoisConjugateBasis 1) reductionMap hb hF
  · have hrd : ∀ a, w.evalOrZero P n a = w.reduction_exists P hP n a := fun a => by rw [Setup2.evalOrZero, dif_pos hP]; rfl
    have hg : ∀ a : 𝓞 L, w.evalOrZero P n (τ' • a) = reductionMap τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, lift2 (w.galoisConjugateBasis 1) (X α o) =
        lift2 (w.galoisConjugateBasis 1) (F α o) + (m : ℤ) • ∑ j, ((hFSpec α o j : ℕ) : ℤ) • w.galoisConjugateBasis 1 j →
        evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F α o) τ' = w.evalOrZero P n (τ' • w.galoisIntegerLift 1 (X α) o) := by
      intro o ho
      rw [hg, Setup2.galoisIntegerLift, ho, map_add, map_zsmul, residue_integerLift_eq_sum]
      simp only [evalBasisCoords, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc prob (fun o => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F α o) τ' ≠ w.evalOrZero P n (τ' • w.galoisIntegerLift 1 (X α) o))
        ≤ prob (fun o => lift2 (w.galoisConjugateBasis 1) (X α o) ≠
            lift2 (w.galoisConjugateBasis 1) (F α o) + (m : ℤ) • ∑ j, ((hFSpec α o j : ℕ) : ℤ) • w.galoisConjugateBasis 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / q α := hpr α
      _ ≤ ε₀ := hε₀ α
  · refine Indep.mono hIndependence (fun ω ω' h => ?_) (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self Z)
    have hF' : (fun α => F α ω) = fun α => F α ω' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

theorem cone_sum_affine_resample (w : Setup2 L) {P : Nat.Primes} (hSp : P ∈ w.SubFamily) (h7 : 7 ≤ (P : ℕ)) (n : ℕ)
    [NeZero ((P : ℕ) ^ n)] {ν : Type} [Fintype ν] [DecidableEq ν] {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ∀ i, IsDecreasingProfile n (A i)) {ϱ : ℝ≥0} (h1 : ∀ i μ, A i 0 μ ≤ ϱ) {V V' : ν → SampleDomain → 𝓞 L} {Δ : Type}
    [Fintype Δ] {Z : SampleDomain → Δ} (hDataZ : Loc Z) (ε : ν → 𝓞 L) (hfix : ∀ α (σ : L ≃ₐ[ℚ] L), σ • ε α = ε α)
    (u : ν → (ZMod ((P : ℕ) ^ n))ˣ) (hu : ∀ α, (u α : ZMod ((P : ℕ) ^ n)) = w.evalOrZero P n (ε α))
    (integerShift : ν → Δ → 𝓞 L) {τ₀ τ₁ : ℝ} (E₀ : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hEquidist : w.conjugatesNearResidues P n τ₀ E₀ V) (hIndepPairZ : Indep (fun t i => E₀ i t) Z)
    (hV : ∀ α, prob (fun o => V' α o ≠ ε α * V α o + integerShift α (Z o)) ≤ τ₁) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n), w.conjugatesNearResidues P n (τ₀ + τ₁) E V' ∧
      (coneSum Finset.univ fun i => w.toBase5.cone2 P n (A i) (E i)) ⊞₂ ϱ • partitionValue (w.A.res P) Z =
        (coneSum Finset.univ fun i => w.toBase5.cone2 P n (A i) (E₀ i)) ⊞₂ ϱ • partitionValue (w.A.res P) Z := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨eZeroVal, hEZeroSpec⟩ := hEquidist
  set κ' : ν × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n) := fun i c => w.evalOrZero P n (i.2 • integerShift i.1 c) with hκ'
  set U : ν × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ := fun i => u i.1 with hU
  set E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n) :=
    fun i o => (U i : ZMod ((P : ℕ) ^ n)) * E₀ i o + κ' i (Z o) with hE
  have hs₁ := Indep.shearMatrix eZeroVal hIndepPairZ fun _ => Equiv.piCongrRight fun i => Units.mulLeft (U i)
  have hs₂ := Indep.shearMatrix hs₁.1 hs₁.2 fun c => Equiv.addRight fun i => κ' i c
  have hNondeg : Uniform2 (fun o i => E i o) := hs₂.1
  refine ⟨E, ⟨hNondeg, fun α σ => ?_⟩, ?_⟩
  · have hb := AuxiliaryTheory.PrimeCoordinates.TowerApproximation.event_measure_le_add_of_imp_or (hEZeroSpec α σ) (hV α) (A := fun o =>
      E (α, σ) o ≠ w.evalOrZero P n (σ • V' α o)) (fun o h₁ h₂ => by
        simp only [not_not, ne_eq] at h₁ h₂ ⊢
        rw [h₂, smul_add, smul_mul', hfix, map_add, w.primePowerReduction_mul hSp, ← hu, ← h₁]
        try rfl)
    linarith
  · have key := cone_unit_affine_invariance (w.sys P h7) hs (fun i μ _ => h1 i μ) U κ' eZeroVal hIndepPairZ
    have hPushEq := congrArg (w.core P).shiftIncrement key
    erw [(w.core P).pushforward_add, (w.core P).pushforward_add, (w.core P).pushforward_smul,
      (w.core P).pushforward_partitionElement hDataZ] at hPushEq
    simp only [Cone.coneSum2, ZeroEstimates.shift_finsetBoxSum] at hPushEq
    simp only [ZeroEstimates.Setup2.cone2, dif_pos h7]
    exact hPushEq

theorem residue_error_le_seven_eighths (w : Setup2 L) {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ} (hc : 1 ≤ c) {m q : ℕ} {a : GaloisWeightFamily L}
    (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    (Fintype.card w.D : ℝ) * ((P : ℕ) ^ m : ℕ) / q ≤ 7 / 8 * sc.τ ∧ (P : ℕ) ^ m ≤ q := by
  obtain ⟨-, -, g, ⟨⟨⟨-, hInvBetaLeTau⟩, hW⟩, -, -, hWBound⟩, -, -⟩ := ha
  obtain ⟨-, -, betaLo, hBetaLeLo, -⟩ := hW
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hT := sc.hundred_le_T
  have hτ := sc.tauPos
  have hc1 : 1 ≤ w.supportedSet := hOneLeCardD.trans hdc
  have hPowLe : w.supportedSet ^ 2 ≤ w.supportedSet ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
  have hTwoMulLe : 2 * w.supportedSet ≤ sc.T + 1 := by nlinarith [sq_nonneg (w.supportedSet - 1)]
  have hTLePow : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hβ : sc.T ≤ g.β := hTLePow.trans betaLo
  have hBetaPos : 0 < g.β := by linarith
  have hBetaTGeOne : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ hBetaTGeOne (by omega)).trans hBetaLeLo
  have hBetaTauGeOne : 1 ≤ g.β * sc.τ := by
    have := mul_le_mul_of_nonneg_left hInvBetaLeTau hBetaPos.le
    rwa [mul_inv_cancel₀ hBetaPos.ne'] at this
  obtain ⟨-, hPLeY⟩ := sc.bounded2 P hP
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
  have hPowLeY : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 hPLeY m
  have hYPowNonneg : 0 ≤ sc.Y ^ m := (pow_nonneg hP0 m).trans hPowLeY
  have hYPowLoLe : sc.Y ^ m * sc.lo ≤ q := hq.1
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast P.2.one_lt.le)
  have hYPowLe : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right hYPowNonneg (by linarith)
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    push_cast
    have s1 : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (7 / 8 * sc.T) * sc.Y ^ m :=
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
            mul_le_mul_of_nonneg_left hPowLeY (by linarith)
        _ ≤ (7 / 8 * sc.T) * sc.Y ^ m := mul_le_mul_of_nonneg_right (by linarith) hYPowNonneg
    have s2 : (7 / 8 * sc.T) * sc.Y ^ m ≤ (7 / 8 * sc.T) * sc.Y ^ m * (g.β * sc.τ) :=
      le_mul_of_one_le_right (mul_nonneg (by linarith) hYPowNonneg) hBetaTauGeOne
    have hMulLe : 7 / 8 * sc.τ * (sc.Y ^ m * (g.β * sc.T)) ≤ 7 / 8 * sc.τ * (sc.Y ^ m * sc.lo) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo hYPowNonneg) (by linarith)
    have hMulLeQ : 7 / 8 * sc.τ * (sc.Y ^ m * sc.lo) ≤ 7 / 8 * sc.τ * q :=
      mul_le_mul_of_nonneg_left hYPowLoLe (by linarith)
    have e1 : (7 / 8 * sc.T) * sc.Y ^ m * (g.β * sc.τ) = 7 / 8 * sc.τ * (sc.Y ^ m * (g.β * sc.T)) := by ring
    linarith
  · have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ q := by push_cast; linarith
    exact_mod_cast this

theorem dist_good_points_le (w : Setup2 L) {sd : InfiniteDepthScaling} (hc : w.supportedSet ≤ sd.T) (hBounds2 : w.Support2 sd.ω) {ν : Type} [Fintype ν]
    [DecidableEq ν] {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hs : ∀ i, IsDecreasingProfile sd.n (A i)) {ϱ : ℝ≥0}
    (hGammaLe10 : ϱ ≤ 1) (h1 : ∀ i μ, A i 0 μ ≤ ϱ) {V V' : ν → SampleDomain → 𝓞 L} {x x' : w.W.M.F}
    (hx' : w.IsGoodCombinedPoint sd A V' x') (hx : w.IsGoodCombinedPoint sd A V x) {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ}
    (hDataZ : Loc Z) (hH : H Z ≤ sd.T ^ 2) (ε : ν → 𝓞 L)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sd.lo ∧ ε i = k) (integerShift : ν → Δ → 𝓞 L)
    (hV : ∀ i, prob (fun o => V' i o ≠ ε i * V i o + integerShift i (Z o)) ≤ sd.τ / 8)
    (hE : ∀ P ∈ sd.ω.S, ∃ E₀ : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sd.n),
      w.conjugatesNearResidues P sd.n (7 / 8 * sd.τ) E₀ V ∧ Indep (fun t i => E₀ i t) Z) :
    dist (x' ⊞₂ ϱ • partitionValue w.W Z) (x ⊞₂ ϱ • partitionValue w.W Z) ≤ sd.e * sd.T ^ 2 := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hτ := sd.tauPos
  have key := dist_combined_le_of_cone_dist hc hBounds2 hx' hx hDataZ hDataZ hH hH hGammaLe10 hGammaLe10 (η := 0) fun P hP => by
    have hSp : P ∈ w.SubFamily := hBounds2 hP
    have h7 : 7 ≤ (P : ℕ) := sd.ω.primeGe P hP
    have hLoLeP : sd.lo ≤ (P : ℝ) := (sd.bounded2 P hP).1
    obtain ⟨E₀, hEquidist, hEZeroIndepZ⟩ := hE P hP
    have hunit : ∀ i, ∃ u : (ZMod ((P : ℕ) ^ sd.n))ˣ, (u : ZMod ((P : ℕ) ^ sd.n)) = w.evalOrZero P sd.n (ε i) ∧
        ∀ σ : L ≃ₐ[ℚ] L, σ • ε i = ε i := by
      intro i
      rcases hε i with h | h | ⟨k, hkPos6, hkLt3, h⟩ <;> rw [h]
      · exact ⟨1, (w.primePowerReduction_one hSp _).symm, fun σ => by
          first | simp | exact map_one (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ)⟩
      · refine ⟨-1, ?_, fun σ => by simp⟩
        rw [map_neg, w.primePowerReduction_one hSp]
        simp
      · have hKLtP : k < (P : ℕ) := by exact_mod_cast hkLt3.trans_le hLoLeP
        have hcop : Nat.Coprime k ((P     : ℕ) ^ sd.n) :=
          Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
            ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt hkPos6 hKLtP)))
        refine ⟨ZMod.unitOfCoprime k hcop, by rw [ZMod.coe_unitOfCoprime, w.gatherAt_natCast hSp], fun σ => ?_⟩
        first
          | (rw [← nsmul_one, smul_comm,  smul_one])
          | exact map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) k
    choose u hu hfix using hunit
    obtain ⟨E, hESpec, hcone⟩ := cone_sum_affine_resample w hSp h7 sd.n hs h1 hDataZ ε hfix u hu integerShift E₀ hEquidist hEZeroIndepZ hV
    refine ⟨E, E₀, ⟨hESpec.1, fun α σ => (hESpec.2 α σ).trans (by linarith)⟩,
      ⟨hEquidist.1, fun α σ => (hEquidist.2 α σ).trans (by linarith)⟩, ?_⟩
    rw [w.reduceAt_partitionElement hSp hDataZ]
    exact ((congrArg (fun y => dist y _) hcone).trans (dist_self _)).le
  linarith

end ZetaTheory.RealizationSystem.PrimeBounds2
