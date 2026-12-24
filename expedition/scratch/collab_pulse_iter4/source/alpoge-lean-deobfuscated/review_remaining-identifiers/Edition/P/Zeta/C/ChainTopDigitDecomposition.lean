/- Reading edition
Splits each top coordinate into a common low digit and a shifted high digit, then
establishes joint nondegeneracy for two high digits and the remaining inputs.
-/

module

public import P.ZeroEstimates.D.DisjointSwapRenamingConstruction
public import P.ZeroEstimates.M.MixedRadixZModEquivalences
public import P.Zeta.C.ChainDigitArithmeticAndSurjectivity

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZetaTheory.ChainDigitDecomposition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

def copySumFactorEquiv (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    ResidueVector D ((G.q₀ : ℕ) ^ G.n) × ResidueVector D M' ≃ ResidueVector D (G.M 0) :=
  TowerDigitHelpers.copySumMixedRadixEquiv _ _ _ hM.symm

def commonLowDigit (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    SampleDomain → ResidueVector D ((G.q₀ : ℕ) ^ G.n) :=
  fun ω => ((copySumFactorEquiv G M' hM).symm (DisjointSwapHelpers.top G 0 ω)).1

def topHighDigit (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) :
    SampleDomain → ResidueVector D M' :=
  fun ω => ((copySumFactorEquiv G M' hM).symm (DisjointSwapHelpers.top G j ω)).2

namespace TopDigits

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

theorem top_eq_digit_pair (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : SampleDomain) :
    DisjointSwapHelpers.top G j ω = copySumFactorEquiv G M' hM (digitSumResidue G (fun k => G.X k ω),
      digitSumQuotientResidue G M' (fun k => G.X k ω) + geometricSumCombination G M' (G.modulus5 j ω) (G.baseCondition3 j ω)) := by
  funext d
  rw [top_apply_eq_digit_sum G hπ, copySumFactorEquiv, TowerDigitHelpers.copySumMixedRadixEquiv_apply]
  simp only [digitSumResidue, digitSumQuotientResidue, geometricSumCombination, Pi.add_apply, ← Nat.cast_add, ZMod.val_natCast]
  obtain ⟨w, hwEq⟩ : ∃ w, w = digitSum G (fun k => G.X k ω) d / (G.q₀ : ℕ) ^ G.n +
      (geometricSum G * (G.modulus5 j ω d).val + (G.q₀ : ℕ) ^ exponentBound G * (G.baseCondition3 j ω d).val) := ⟨_, rfl⟩
  rw [← hwEq]
  have hL := Nat.mod_add_div (digitSum G (fun k => G.X k ω) d) ((G.q₀ : ℕ) ^ G.n)
  have hw := Nat.mod_add_div w M'
  have key : digitSum G (fun k => G.X k ω) d + (G.q₀ : ℕ) ^ G.n * geometricSum G * (G.modulus5 j ω d).val + G.S * (G.baseCondition3 j ω d).val =
      digitSum G (fun k => G.X k ω) d % (G.q₀ : ℕ) ^ G.n + (G.q₀ : ℕ) ^ G.n * (w % M') + G.M 0 * (w / M') := by
    rw [hM, s_eq_pow_mul_pow_exponent_bound]
    zify at hL hw hwEq ⊢
    linear_combination -hL - ((G.q₀ : ℕ) : ℤ) ^ G.n * hw - ((G.q₀ : ℕ) : ℤ) ^ G.n * hwEq
  rw [key, Nat.cast_add _ (G.M 0 * (w / M')), Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

theorem commonLowDigit_eq_lowSum (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (ω : SampleDomain) : commonLowDigit G M' hM ω = digitSumResidue G (fun k => G.X k ω) := by
  unfold commonLowDigit
  rw [top_eq_digit_pair G hπ M' hM 0 ω, Equiv.symm_apply_apply]

theorem topHighDigit_eq_offset_add_tag (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : SampleDomain) :
    topHighDigit G M' hM j ω = digitSumQuotientResidue G M' (fun k => G.X k ω) + geometricSumCombination G M' (G.modulus5 j ω) (G.baseCondition3 j ω) := by
  unfold topHighDigit
  rw [top_eq_digit_pair G hπ M' hM j ω, Equiv.symm_apply_apply]

end TopDigits

theorem nondegenerate_replace_high_digits (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hN : G.N = 2) (hn : 0 < G.n)
    (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    Uniform2 (fun ω => (commonLowDigit G M' hM ω, topHighDigit G M' hM 0 ω, topHighDigit G M' hM 1 ω,
      fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) := by
  classical
  have hM' := TopDigits.remaining_modulus_eq G hM
  have h1 := (nondegenerate_pair_iff (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun i : Fin G.N => (G.modulus5 i ω, G.baseCondition3 i ω)))).mp G.exists_uniform_multiplier_of_lifts
  have h2 := (nondegenerate_pair_iff (E := G.Z)
    (E' := fun ω => (G.R ω, fun i : Fin G.N => (G.modulus5 i ω, G.baseCondition3 i ω)))).mp h1.2.1
  have h3 := (nondegenerate_pair_iff (E := G.R) (E' := fun ω (i : Fin G.N) => (G.modulus5 i ω, G.baseCondition3 i ω))).mp h2.2.1
  have hNPos : 0 < G.N := by omega
  have hN1 : 1 < G.N := by omega
  let pairProjection : (Fin G.N → ResidueVector D G.topModulus × ResidueVector D G.B₀) → (ResidueVector D G.topModulus × ResidueVector D G.B₀) × (ResidueVector D G.topModulus × ResidueVector D G.B₀) :=
    fun f => (f ⟨0, hNPos⟩, f ⟨1, hN1⟩)
  have hbij : Function.Bijective pairProjection := by
    constructor
    · intro f g hfg
      funext i
      obtain ⟨v, hvBound⟩ := i
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hv' with rfl | rfl
      · exact congrArg Prod.fst hfg
      · exact congrArg Prod.snd hfg
    · intro q
      refine ⟨fun i => if i.1 = 0 then q.1 else q.2, ?_⟩
      simp [pairProjection]
  have hcp : Uniform2 (pair2 (fun ω => (G.modulus5 0 ω, G.baseCondition3 0 ω)) (fun ω => (G.modulus5 1 ω, G.baseCondition3 1 ω))) :=
    Locality.nondegenerate_comp_equiv h3.2.1 (Equiv.ofBijective pairProjection hbij)
  obtain ⟨hc0, hc1, hPairCondition⟩ := nondegenerate_pair_iff.mp hcp
  have hV0 := TopDigits.nondegenerate_high_digit_tag G hn hM'.symm (R := G.modulus5 0) (Z := G.baseCondition3 0) hc0
  have hV1 := TopDigits.nondegenerate_high_digit_tag G hn hM'.symm (R := G.modulus5 1) (Z := G.baseCondition3 1) hc1
  have hQueryIndep : Indep (fun ω => TopDigits.geometricSumCombination G M' (G.modulus5 0 ω) (G.baseCondition3 0 ω))
      (fun ω => TopDigits.geometricSumCombination G M' (G.modulus5 1 ω) (G.baseCondition3 1 ω)) :=
    hPairCondition.mono (fun ω ω' e => by obtain ⟨hFstEq, hSndEq3⟩ := Prod.mk.inj e; simp only [hFstEq, hSndEq3])
      (fun ω ω' e => by obtain ⟨hFstEq, hSndEq3⟩ := Prod.mk.inj e; simp only [hFstEq, hSndEq3])
  have hPairNondegenerate := nondegenerate_pair_iff.mpr ⟨hV0, hV1, hQueryIndep⟩
  have hXIndepQueryPair : Indep (fun ω (k : Fin G.n) => G.X k ω) (pair2 (fun ω => TopDigits.geometricSumCombination G M' (G.modulus5 0 ω) (G.baseCondition3 0 ω))
      (fun ω => TopDigits.geometricSumCombination G M' (G.modulus5 1 ω) (G.baseCondition3 1 ω))) :=
    h1.2.2.mono (Locality.factors_through_self _) (fun ω ω' e => by
      have hSndSndEq := congrArg (fun p => p.2.2) e
      have hFstEq := congrFun hSndSndEq ⟨0, hNPos⟩
      have hSndEq3 := congrFun hSndSndEq ⟨1, hN1⟩
      obtain ⟨hFactorFstEq, hFactorSndEq⟩ := Prod.mk.inj hFstEq
      obtain ⟨hIdentityFstEq, hIdentitySndEq⟩ := Prod.mk.inj hSndEq3
      simp only at hFactorFstEq hFactorSndEq hIdentityFstEq hIdentitySndEq
      simp only [pair2, hFactorFstEq, hFactorSndEq, hIdentityFstEq, hIdentitySndEq])
  let cF : (∀ k : Fin G.n, ResidueVector D (G.stepModulus k)) → ResidueVector D M' :=
    fun x d => ((TopDigits.weightedDigitSum G x d / (G.q₀ : ℕ) ^ G.n : ℕ) : ZMod M')
  have hShiftedPairIndep := Indep.shearMatrix hPairNondegenerate hXIndepQueryPair.symm fun x => Equiv.addRight (cF x, cF x)
  have hXMapNondegenerate : Uniform2 (fun ω => TopDigits.digitSumAndTailHom G (fun k : Fin G.n => G.X k ω)) :=
    h1.1.comp (uniform_fibers_surjective_add_hom _ (TopDigits.low_digit_tail_hom_surjective G hn))
  have hind := hShiftedPairIndep.2.symm.mono (Y := fun ω => TopDigits.digitSumAndTailHom G (fun k : Fin G.n => G.X k ω))
    (fun ω ω' e => congrArg (TopDigits.digitSumAndTailHom G) e) (Locality.factors_through_self _)
  have hP := nondegenerate_pair_iff.mpr ⟨hXMapNondegenerate, hShiftedPairIndep.1, hind⟩
  let copyData : (ResidueVector D ((G.q₀ : ℕ) ^ G.n) × (∀ k : {k : Fin G.n // 1 ≤ k.1}, ResidueVector D (G.stepModulus k.1))) ×
      (ResidueVector D M' × ResidueVector D M') ≃ ResidueVector D ((G.q₀ : ℕ) ^ G.n) × ResidueVector D M' × ResidueVector D M' ×
        (∀ k : {k : Fin G.n // 1 ≤ k.1}, ResidueVector D (G.stepModulus k.1)) :=
    { toFun := fun q => (q.1.1, q.2.1, q.2.2, q.1.2)
      invFun := fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hU := Locality.nondegenerate_comp_equiv hP copyData
  have heq : (fun ω => (commonLowDigit G M' hM ω, topHighDigit G M' hM 0 ω, topHighDigit G M' hM 1 ω,
      fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) = fun ω => copyData (pair2
        (fun ω => TopDigits.digitSumAndTailHom G (fun k : Fin G.n => G.X k ω))
        (fun ω => (Equiv.addRight (cF fun k : Fin G.n => G.X k ω, cF fun k : Fin G.n => G.X k ω))
          ((pair2 (fun ω => TopDigits.geometricSumCombination G M' (G.modulus5 0 ω) (G.baseCondition3 0 ω))
            (fun ω => TopDigits.geometricSumCombination G M' (G.modulus5 1 ω) (G.baseCondition3 1 ω))) ω)) ω) := by
    funext ω
    have hc : TopDigits.digitSumQuotientResidue G M' (fun k => G.X k ω) = cF fun k : Fin G.n => G.X k ω := by
      funext d
      simp only [TopDigits.digitSumQuotientResidue, cF, TopDigits.weightedDigitSum_eq_fin_sum]
    have he : TopDigits.digitSumResidue G (fun k => G.X k ω) = (TopDigits.digitSumAndTailHom G fun k : Fin G.n => G.X k ω).1 := by
      funext d
      simp only [TopDigits.digitSumResidue, TopDigits.weightedDigitSum_eq_fin_sum]
      rfl
    rw [TopDigits.commonLowDigit_eq_lowSum G hπ M' hM, TopDigits.topHighDigit_eq_offset_add_tag G hπ M' hM, TopDigits.topHighDigit_eq_offset_add_tag G hπ M' hM, hc, he]
    simp only [copyData, Equiv.coe_fn_mk, pair2, Equiv.coe_addRight, Prod.mk_add_mk, add_comm]
    rfl
  rw [heq]
  exact hU

end ZetaTheory.ChainDigitDecomposition
