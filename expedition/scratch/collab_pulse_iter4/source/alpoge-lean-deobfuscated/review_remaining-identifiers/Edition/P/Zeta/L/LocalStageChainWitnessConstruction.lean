/- Reading edition
Combines exact integer lifting of split coordinates with approximate agreement under two
renamings to construct witnesses for bounded local stage chains.
-/

module
public import P.Zeta.G.GluedChainSetupStructure
public import P.Zeta.S.StageChainRectangleRepresentation
public import P.Zeta.A.AdmissibleTwoCopyConstruction
public import P.Zeta.B.BandUnionDisjointnessAndProfiles
public import P.Zeta.S.SharedResiduesForTwoRenamings

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.LocalStageChainConstruction
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem event_measure_mono4 {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := by
  unfold prob
  exact measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem repr_integer_lift_apply {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (x : ResidueVector D q)
    (j : D) : b.repr (lift2 b x) j = ((x j).val : ℤ) := by
  rw [ZeroEstimates.Field.lift2, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem integerLift_coordReduce_of_bounds2 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} [NeZero q]
    {t : 𝓞 L} (h : ∀ j, 0 ≤ b.repr t j ∧ b.repr t j < q) : lift2 b (coordReduce b q t) = t := by
  apply b.repr.injective
  ext j
  rw [repr_integer_lift_apply b]
  simp only [coordReduce]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h j).1 (h j).2]

theorem integerLift_coordReduce_split {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {Q M' : ℕ} [NeZero Q]
    [NeZero M'] [NeZero (Q * M')] (x : ResidueVector D Q) (y : ResidueVector D M') :
    lift2 b (coordReduce b (Q * M') (lift2 b x + (Q : 𝓞 L) * lift2 b y)) = lift2 b x + (Q : 𝓞 L) * lift2 b y := by
  apply integerLift_coordReduce_of_bounds2 b
  intro j
  have hQ : (Q : 𝓞 L) * lift2 b y = (Q : ℤ) • lift2 b y := by rw [zsmul_eq_mul]; push_cast; rfl
  rw [hQ, map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, repr_integer_lift_apply b, repr_integer_lift_apply b, smul_eq_mul]
  have hx : (x j).val < Q := ZMod.val_lt _
  have hy : (y j).val < M' := ZMod.val_lt _
  have hx' : ((x j).val : ℤ) < Q := by exact_mod_cast hx
  have hy' : ((y j).val : ℤ) + 1 ≤ M' := by exact_mod_cast hy
  refine ⟨by positivity, ?_⟩
  push_cast
  nlinarith [(Nat.cast_nonneg Q : (0 : ℤ) ≤ Q)]

theorem exists_renamings_lift_agreement (E : ZeroDensityData2 L) (r : ℕ) (G : ChainGluingData (E.w.galoisConjugateBasis 1) E.w.supportedSet) (hq : (G.q₀ : ℕ) = E.P)
    (hn : G.n = r) (hN : G.N = 2) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hM : G.M 0 = E.top) (hr : 1 ≤ r)
    (hrLeCeilZPowFive : r ≤ ⌈E.Z ^ 5⌉₊) (hu : 2 * (G.n : ℝ) * Fintype.card E.w.D / G.u ≤ E.sc.τ / 4) :
    ∃ (g : Fin 2 → RenamingGroup) (Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r)) (H : Fin 2 → SampleDomain → ResidueVector E.w.D (E.complementModulus r)),
      (∀ j : Fin 2, ∀ k < G.n,
        rename2 (g j) (G.X k) = E.w.shiftByIntegralVector 1 (G.X k) fun o => G.piSuffixProd k * E.w.galoisIntegerLift 1 (G.modulus5 j.1) o) ∧
      Uniform2 (fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
      ∀ j : Fin 2, prob (fun ω => E.w.galoisIntegerLift 1 (rename2 (g j) fun ω => coordReduce (E.w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 ω)) ω ≠
        E.w.galoisIntegerLift 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 (H j) ω) ≤ E.sc.τ / 4 := by
  have key : ∀ (Q : ℕ) [NeZero Q], (G.q₀ : ℕ) ^ G.n = Q → G.M 0 = Q * E.complementModulus r →
      ∃ (g : Fin 2 → RenamingGroup) (Ê : SampleDomain → ResidueVector E.w.D Q) (H : Fin 2 → SampleDomain → ResidueVector E.w.D (E.complementModulus r)),
        (∀ j : Fin 2, ∀ k < G.n,
          rename2 (g j) (G.X k) = E.w.shiftByIntegralVector 1 (G.X k) fun o => G.piSuffixProd k * E.w.galoisIntegerLift 1 (G.modulus5 j.1) o) ∧
        Uniform2 (fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
        ∀ j : Fin 2, prob (fun ω => E.w.galoisIntegerLift 1 (rename2 (g j) fun ω => coordReduce (E.w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 ω)) ω ≠
          E.w.galoisIntegerLift 1 Ê ω + ((Q : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 (H j) ω) ≤ E.sc.τ / 4 := by
    intro Q _ hQ hQAux
    subst hQ
    obtain ⟨g, Ê, H, hFiberEstimate4, hunif, hConstructionAux⟩ :=
      SharedResidueRenamings.exists_two_renamings_shared_residue G hπ hN (by omega) (E.complementModulus r) hQAux
    refine ⟨fun j => g j.1, Ê, H, fun j k hk => (hFiberEstimate4 j.1 (by rw [hN]; exact j.2)).1 k hk, hunif, fun j => ?_⟩
    refine le_trans (event_measure_mono4 fun ω hA => ?_) ((hConstructionAux j).trans hu)
    intro hB
    apply hA
    haveI : NeZero ((G.q₀ : ℕ) ^ G.n * E.complementModulus r) := ⟨by rw [← hQAux]; exact NeZero.ne _⟩
    show lift2 (E.w.galoisConjugateBasis 1) (rename2 (g j.1) (fun ω => coordReduce (E.w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 ω)) ω) = _
    rw [hB, hQAux]
    have h := integerLift_coordReduce_split (E.w.galoisConjugateBasis 1) (Ê ω) (H j ω)
    push_cast at h ⊢
    exact h
  have hM' : G.M 0 = E.P ^ r * E.complementModulus r := by
    rw [hM]
    unfold ZeroDensityData2.top ZeroDensityData2.complementModulus
    rw [← pow_add]
    congr 1
    omega
  exact key (E.P ^ r) (by rw [hq, hn]) hM'

theorem exists_witness_of_stage_chain : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c' →
    ∀ (m r : ℕ) (F : ℕ → ZeroDensityData2.DepthProfile L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r →
      (r : ℝ) ≤ E.Z ^ 3 → E.IsBoundedIncrementSequence m r F → Nonempty (GluedChainBounds.GluedChainSetup E m r F c) := by
  intro c
  obtain ⟨c', hc'⟩ := exists_admissible_two_copy_data (L := L) c
  refine ⟨c', fun E hE m r F hm1 hMoment hmn hr1 hRankLe hF => ?_⟩
  obtain ⟨shiftedStep, hShiftedStep⟩ := exists_chain_with_stage_weights E hF
  obtain ⟨G, hq, hn, hN, hπ, hM, hMemAll, hadm⟩ := hc' E hE m r shiftedStep hm1 hMoment hmn hr1 hRankLe
  obtain ⟨C, hC⟩ := hShiftedStep G.n (((G.q₀ : ℕ) : ℝ) * (1 - 1 / E.sc.T)) hn (by rw [hq])
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hrLeCeilZPowFive : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h1 : (r : ℝ) ≤ E.Z ^ 5 := hRankLe.trans (pow_le_pow_right₀ hOneLeZ (by norm_num))
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hu : 2 * (G.n : ℝ) * Fintype.card E.w.D / G.u ≤ E.sc.τ / 4 := by
    have hMemAux := hMemAll.hShareLe
    have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
    have hd : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    rw [div_le_iff₀ hu0] at hMemAux ⊢
    change 8 * ((G.n : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * G.u at hMemAux
    nlinarith
  obtain ⟨g, Ê, H, hFiberEstimate4, hunif, hConstructionAux2⟩ := exists_renamings_lift_agreement E r G hq hn hN hπ hM hr1 hrLeCeilZPowFive hu
  have hShiftChainAll : ∀ i ≤ G.n, ShiftChainCondition E.w E.sc E.depth6 E.B m (C.weight3 i) := by
    intro i hi
    rw [hC i hi]
    have hFi : E.IsBoundedIncrementSequence m i F :=
      ⟨hF.1, fun i' hi' => hF.2.1 i' (by omega), fun i' hi' => hF.2.2 i' (by omega)⟩
    exact ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, BandProfile.boundedProfile_on_of_admissible E ⟨F, hFi, rfl⟩⟩
  exact ⟨⟨shiftedStep, G, C, hq, hn, hN, hπ, hM, hC, hMemAll, hShiftChainAll, hadm, g, hFiberEstimate4, Ê, H, hunif, hConstructionAux2⟩⟩

end ZetaTheory.LocalStageChainConstruction

namespace ZetaTheory.GluedChainBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_witness_of_stage_chain : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c' →
    ∀ (m r : ℕ) (F : ℕ → ZeroDensityData2.DepthProfile L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r →
      (r : ℝ) ≤ E.Z ^ 3 → E.IsBoundedIncrementSequence m r F → Nonempty (GluedChainSetup E m r F c) :=
  ZetaTheory.LocalStageChainConstruction.exists_witness_of_stage_chain

end ZetaTheory.GluedChainBounds

end
