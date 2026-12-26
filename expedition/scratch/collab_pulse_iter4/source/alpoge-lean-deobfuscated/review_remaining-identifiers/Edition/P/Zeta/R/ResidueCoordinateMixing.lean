/- Reading edition
Splits residues into reduction mod P and a quotient digit, shows these coordinates stay
mutually independent and equivariantly mixed, reindexes product box sums, and assembles a
multi-modulus bound from a band-approximant hypothesis.
-/

module

public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.ZeroEstimates.I.InfiniteDepthRectangleRepresentationBound
public import P.ZeroEstimates.R.RoundedAverageExistence
public import P.ZeroEstimates.S.ShearMatrixConstantBound
public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones
public import P.ZeroEstimates.P.PlaceNuDistanceEqualsCenteredDistance
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas
public import P.ZeroEstimates.B.BalancedMapsAndIndependence
public import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence
public import P.ZeroEstimates.S.SupportedVectorsBasicClosure
public import P.ZeroEstimates.I.IndependentRowMixturesAndDistanceBounds
public import P.Auxiliary.V.ValuationPairingPrimeSums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.MultiModulusAssembly.ResidueCoordinates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def piProdEquiv3 {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

def residueQuotientCoord {σ : Type} {q v : σ → ℕ} (Ω : σ → ℕ) (P : ℕ) (α : σ)
    (p : (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) : ZMod P × ℕ × Fin (v α) :=
  (((p.1 α).val : ZMod P), (p.1 α).val / Ω α, p.2 α)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q v : σ → ℕ} [∀ α, NeZero (q α)]

theorem residue_coords_mutuallyIndep (Ω : σ → ℕ) (P : ℕ) {E : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))}
    (hE : Uniform2 E) : mutuallyIndep fun α ω => residueQuotientCoord Ω P α (E ω) := by
  have h1 : Uniform2 fun ω α => ((E ω).1 α, (E ω).2 α) := Locality.nondegenerate_comp_equiv hE (piProdEquiv3 _ _)
  have h2 : mutuallyIndep fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((nondegenerate_family_iff (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact mutuallyIndep_comp h2 fun α (p : ZMod (q α) × Fin (v α)) => (((p.1).val : ZMod P), p.1.val / Ω α, p.2)

theorem mixRows_equivariant (A : ArithmeticModel) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0) :
    EquivariantPolarFamily (fun E : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, Fin (v α)) =>
      ZeroEstimates.mixRows A.toEquivariantModel (fun α ω => residueQuotientCoord Ω P α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => residueQuotientCoord Ω P α (E ω) := fun α => hE.1.comp (residueQuotientCoord Ω P α)
    unfold ZeroEstimates.mixRows
    rw [smul_finset_box_sum]
    congr 1
    funext α
    rw [smul_comm g (s α), smul_partitionElement g (hL α)]
    rfl
  · exact polar_of_mean_zero_of_dimensionProduct A.prod (firstMoment_mixRows (fun α => hE.1.comp (residueQuotientCoord Ω P α)) s)

theorem mixRows_in_adapted_range (A : ArithmeticModel) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0)
    {E : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))} (hE : Uniform2 E) :
    InAdaptedPathRange A (ZeroEstimates.mixRows A.toEquivariantModel (fun α ω => residueQuotientCoord Ω P α (E ω)) s) :=
  MixedRowRealization.mixRows_mem_adapted_path_range _ (residue_coords_mutuallyIndep Ω P hE) s

theorem boxSum_product_reindex (w : Setup2) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : σ × ι → Type}
    {Z : ∀ k, SampleDomain → Γ k} (hDataZ : mutuallyIndep Z) (u : σ × ι → w.A.M.F)
    (hu : ∀ k, (u k).mean2 = 0 ∧ Invariant2 (Z k) (u k)) :
    coneSum Finset.univ u = coneSum Finset.univ fun i => coneSum Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hDataZ (x := u) fun k => ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod (hu k).1, (hu k).2⟩
  exact boxSum_prod hK u hmem


theorem band_approximant_multi_modulus_bound (hH : BandApproximantExists) : ∃ c : ℕ, ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
    ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → RectangleRepresentation g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).ImportedBelow (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (S α).toBoundedStep) (R D ε' ζ : ℝ), 1 ≤ R →
      (∀ X : ∀ α, SampleDomain → ZMod (q α), Uniform2 (fun ω α => X α ω) →
        ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (w.combinedApproximant J X) ≤ ε') →
      (∀ X : ∀ α, SampleDomain → ZMod (q α), Uniform2 (fun ω α => X α ω) → norm2 (w.combinedApproximant J X) ≤ ζ) →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (radius7 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ radius7 P) →
      (∀ P, 0 ≤ radius7 P) → (∀ P, radius7 P ≤ g.β * sc.T) →
    ∀ (N : ℕ), 1 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1), Uniform2 (fun ω k => X k ω) →
    ∀ ν : ArithmeticModel.LocalPointData w.A, ν.supp = Ps →
      (∀ P ∈ Ps, ν.n P = (w.A.pl P).nu2 (coneSum Finset.univ fun k : σ × Fin N =>
        (s k.1 P).toNNReal • partitionValue w.A.toEquivariantModel
          (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)))) →
    ∃ y : w.A.M.F, IsRat w.d y (2 * (N * (R + 2)))
        (N * D + N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ)) ∧
      dist y (w.combinedApproximant (fun k : σ × Fin N => J k.1) X) ≤ √N * ε' + 4 * N * δ ∧
      w.d.adjustedD ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (∑ α, ((S α).cappedRectangleSumAboveCutoff (hi α) (s α P) P - g.β / (2 * sc.T)) -
            ε' * (10 * radius7 P * √(Fintype.card σ * z))) -
          (√N * (ζ + ε') + 16 * N ^ 2 * δ) * (10 * radius7 P * √(Fintype.card σ * z))) +
        N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) := by
  obtain ⟨c₀, hCZeroSpec⟩ := exists_harmonic_decomposition_norm_bounds hH (shearMatrix hH)
  refine ⟨c₀, ?_⟩
  intro w hI sc g hScaleCondition σ _ _ hSigmaCondition S hSCondition hi hVSub q _ z hq hqz hzBound J R D ε' ζ hR1 hFamilyEstimate hζ Ω hOneLeOmega hTPowLeOmega hOmegaBound
    Ps hPrimes2 s radius7 hs hWeightBound23 hDegreeBound23 hSMLeBetaT N hN1 δ hδ hδ1 X hU ν hνs hNuEq7
  have hLogOneLe : ∀ α, Real.log (((fun _ : σ => (1 : ℕ)) α : ℕ) : ℝ) ≤ z := by
    intro α
    have hOneLeQ : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    simp only [Nat.cast_one, Real.log_one]
    exact le_trans (Real.log_nonneg hOneLeQ) (hqz α)
  let familyValue : (SampleDomain → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.combinedApproximant J fun α ω => E ω α
  let tt : Nat.Primes → (SampleDomain → (∀ α, ZMod (q α)) × (∀ _ : σ, Fin 1)) → w.A.M.F := fun P E =>
    ZeroEstimates.mixRows w.A.toEquivariantModel (fun α ω => residueQuotientCoord (v := fun _ => 1) Ω (P : ℕ) α (E ω))
      fun α => (s α P).toNNReal
  let γ : Nat.Primes → ℝ := fun P => ∑ α, ((S α).cappedRectangleSumAboveCutoff (hi α) (s α P) P - g.β / (2 * sc.T))
  let ϱ : Nat.Primes → ℝ := fun P => 10 * radius7 P * Real.sqrt (Fintype.card σ * z)
  have hPerPrime : ∀ P : Nat.Primes, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (SampleDomain → Θ) → w.A.M.F),
      Eqv r ∧ (∀ G, Uniform2 G → (r G).mean2 = 0) ∧ (P ∈ Ps → ∀ (E : SampleDomain → ∀ α, ZMod (q α))
        (E' : SampleDomain → ∀ _ : σ, Fin 1) (G : SampleDomain → Θ), Uniform2 (pair2 (pair2 E E') G) →
        γ P ≤ (w.A.pl P).b (familyValue E) ((w.A.pl P).nu2 (tt P (pair2 E E') ⊞₂ r G)) ∧
        norm2 (tt P (pair2 E E') ⊞₂ r G) ≤ ϱ P ∧ norm2 (r G) ≤ ϱ P) := by
    intro P
    by_cases hP : P ∈ Ps
    · obtain ⟨Θ, one_le_I_two, alpha_add_three_le_two_pow_I_two, r, hr, hr0, hm⟩ := hCZeroSpec w sc g hScaleCondition σ hSigmaCondition S hSCondition hi hVSub q z hq hqz hzBound J Ω hOneLeOmega
        hTPowLeOmega hOmegaBound P (hPrimes2 P hP) (fun α => s α P) (radius7 P) (fun α => hs α P) (fun α => hWeightBound23 α P) (hDegreeBound23 P)
        (hSMLeBetaT P) (fun _ => 1) hLogOneLe
      exact ⟨Θ, one_le_I_two, alpha_add_three_le_two_pow_I_two, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · have hP2 : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℝ) ≤ sc.T := by
        show ((2 : ℕ) : ℝ) ≤ sc.T
        norm_num
        linarith [sc.hundred_le_T]
      obtain ⟨Θ, one_le_I_two, alpha_add_three_le_two_pow_I_two, r, hr, hr0, -⟩ := hCZeroSpec w sc g hScaleCondition σ hSigmaCondition S hSCondition hi hVSub q z hq hqz hzBound J Ω hOneLeOmega
        hTPowLeOmega hOmegaBound ⟨2, Nat.prime_two⟩ hP2 (fun α => s α P) (radius7 P) (fun α => hs α P) (fun α => hWeightBound23 α P)
        (hDegreeBound23 P) (hSMLeBetaT P) (fun _ => 1) hLogOneLe
      exact ⟨Θ, one_le_I_two, alpha_add_three_le_two_pow_I_two, r, hr, hr0, fun h => absurd h hP⟩
  choose Θ hInt3 iN r hr hr0 hm using hPerPrime
  let _ : ∀ P, Fintype (Θ P) := hInt3
  have _ : ∀ P, Nonempty (Θ P) := iN
  let coordSlice : Fin N → SampleDomain → ∀ α, ZMod (q α) := fun i ω α => X (α, i) ω
  let trivialLabels : Fin N → SampleDomain → ∀ _ : σ, Fin 1 := fun _ _ _ => 0
  let coordEquiv : (∀ k : σ × Fin N, ZMod (q k.1)) ≃ (Fin N → (∀ α, ZMod (q α)) × (∀ _ : σ, Fin 1)) :=
    { toFun := fun f i => (fun α => f (α, i), fun _ => 0)
      invFun := fun F k => (F k.2).1 k.1
      left_inv := fun _ => rfl
      right_inv := fun F => funext fun i => Prod.ext rfl (funext fun _ => Subsingleton.elim _ _) }
  have hUs : Uniform2 fun ω i => (coordSlice i ω, trivialLabels i ω) := Locality.nondegenerate_comp_equiv hU coordEquiv
  have hNondegSplit := (nondegenerate_family_iff (E := fun k ω => X k ω)).mp hU
  have hEachNondeg : ∀ k, Uniform2 (X k) := hNondegSplit.1
  have hNuEq : ∀ P ∈ Ps, ν.n P = (w.A.pl P).nu2 (coneSum Finset.univ fun i => tt P (pair2 (coordSlice i) (trivialLabels i))) := by
    intro P hP
    have hreg := boxSum_product_reindex w hNondegSplit.2 (fun k : σ × Fin N => (s k.1 P).toNNReal •
      partitionValue w.A.toEquivariantModel (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) fun k =>
        ⟨((partition_element_representable_of_loc (A := w.A) ((hNondegSplit.1 k).1.comp
          fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1))).smul _).first_moment_eq_zero2,
        (stabilizer_fixed_closed_subcone _).1.smul _ _ ((partitionElement_fixedByStabilizer ((hNondegSplit.1 k).1.comp
          fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1))).mono fun ω ω' e =>
            congrArg (fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1)) e)⟩
    have hBoxSumEq : ∀ i, (coneSum Finset.univ fun α => (s α P).toNNReal • partitionValue w.A.toEquivariantModel
        (fun ω => (((X (α, i) ω).val : ZMod (P : ℕ)), (X (α, i) ω).val / Ω α))) =
        tt P (pair2 (coordSlice i) (trivialLabels i)) := by
      intro i
      show _ = coneSum Finset.univ fun α => (s α P).toNNReal • partitionValue w.A.toEquivariantModel
        (fun ω => residueQuotientCoord (v := fun _ => 1) Ω (P : ℕ) α (coordSlice i ω, trivialLabels i ω))
      congr 1
      funext α
      congr 1
      apply partitionElement_eq_of_refines
      all_goals intro ω ω' e
      all_goals first
        | (have e1 : ((X (α, i) ω).val : ZMod (P : ℕ)) = ((X (α, i) ω').val : ZMod (P : ℕ)) :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ × Fin 1 => t.1) e
           have e2 : (X (α, i) ω).val / Ω α = (X (α, i) ω').val / Ω α :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ × Fin 1 => t.2.1) e
           exact Prod.ext e1 e2)
        | (have e1 : ((X (α, i) ω).val : ZMod (P : ℕ)) = ((X (α, i) ω').val : ZMod (P : ℕ)) :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ => t.1) e
           have e2 : (X (α, i) ω).val / Ω α = (X (α, i) ω').val / Ω α :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ => t.2) e
           exact Prod.ext e1 (Prod.ext e2 (Subsingleton.elim _ _)))
    rw [hNuEq7 P hP, hreg]
    congr 1
    exact congrArg (coneSum Finset.univ) (funext hBoxSumEq)
  have hEvalEq : w.combinedApproximant (fun k : σ × Fin N => J k.1) X = coneSum Finset.univ fun i => familyValue (coordSlice i) :=
    boxSum_product_reindex w hNondegSplit.2 _ fun k => ⟨(J k.1).mean (X k) (hEachNondeg k), (J k.1).fix (X k) (hEachNondeg k)⟩
  have hFamilyMapEqv : Eqv familyValue := by
    intro g' E hE
    show g' • coneSum Finset.univ _ = coneSum Finset.univ _
    rw [smul_finset_box_sum]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((nondegenerate_family_iff (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have hFamilyMapMomentZero : ∀ E, Uniform2 E → (familyValue E).mean2 = 0 := fun E hE =>
    w.firstMoment_boxSum_eq_zero Finset.univ _ fun α _ => (J α).mean _ ((nondegenerate_family_iff (E := fun α ω => E ω α)).mp hE |>.1 α)
  obtain ⟨y, hy1, hy2, hyBound⟩ := exists_rounded_average w hI Θ Ps familyValue hFamilyMapEqv hFamilyMapMomentZero (R := R) (D := D) (ε' := ε') (ζ := ζ) (δ := δ)
    hR1 hδ hδ1 (fun E hE => hFamilyEstimate (fun α ω => E ω α) hE) (fun E hE => hζ (fun α ω => E ω α) hE) tt
    (fun P => mixRows_equivariant w.A Ω P _) (fun P E hE => mixRows_in_adapted_range w.A Ω P _ hE) r hr hr0 γ ϱ
    (fun P hP E E' G hG => (hm P hP E E' G hG).1) (fun P hP E E' G hG => (hm P hP E E' G hG).2) hN1 coordSlice trivialLabels
    hUs ν hνs hNuEq
  refine ⟨y, hy1, ?_, hyBound⟩
  rw [hEvalEq]
  exact hy2

end ZetaTheory.MultiModulusAssembly.ResidueCoordinates
