/- Reading edition
Defines an index embedding skipping a chosen position, proves it injective, and derives
error inequalities and existence of near-residue reductions for split and cut value
families.
-/

module
public import P.AuxiliaryBounds.R.RingCoordinateSplittingModuli
public import P.AuxiliaryBounds.C.ChainSplittingCoordinateBounds
public import P.AuxiliaryBounds.C.ChainGluingCoordinateReductions
public import P.AuxiliaryBounds.G.GaloisReductionFrames
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.ChainGluingData.EmbeddingCoords
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

namespace SkipReductions

theorem nondegenerate_comp_injective {σ ι D : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype D]
    [DecidableEq D] {m : ℕ} [NeZero m] {E : SampleDomain → ι → ResidueVector D m} (hE : Uniform2 E) {f : σ → ι}
    (hf : Function.Injective f) : Uniform2 (fun o γ => E o (f γ)) := by
  classical
  let φ : (ι → ResidueVector D m) →+ (σ → ResidueVector D m) :=
    { toFun := fun x γ => x (f γ), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y =>
    ⟨Function.extend f y 0, funext fun γ => hf.extend_apply y 0 γ⟩
  have h := hE.comp (uniform_fibers_surjective_add_hom φ hφ)
  exact h

theorem error_sum_le_quarter {d N m B Q u τ : ℝ} (hd : 0 ≤ d) (hN : 0 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (hQLeB2 : Q ≤ B) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * (2 * N * m / B + N / u) ≤ τ / 4 := by
  have a1 : d * (2 * N * m / B) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ hQLeB2
  have a2 : d * (N / u) = (8 * N * d / u) / 8 := by ring
  have h0 : 0 ≤ 8 * N * d / u := by positivity
  rw [mul_add]
  linarith

theorem error_sum_three_le_quarter {d N m B Q u τ : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (hQLeB2 : Q ≤ B) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * (2 * N * m / B + 2 * m / Q + N / u) ≤ τ / 4 := by
  have a1 : d * (2 * N * m / B) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ hQLeB2
  have a3 : d * (2 * m / Q) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * m / Q) = 2 * d * m / Q by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    apply div_le_div_of_nonneg_right _ hQ.le
    have : 0 ≤ d * m := mul_nonneg hd hm
    nlinarith
  have a2 : d * (N / u) = (8 * N * d / u) / 8 := by ring
  have h0 : 0 ≤ 8 * N * d / u := by have : (0 : ℝ) ≤ N := by linarith
                                    positivity
  rw [mul_add, mul_add]
  linarith

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

theorem topModulus_le_bound : (G.topModulus : ℝ) ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ G.law.one_le
  have h2 : (1 : ℝ) ≤ G.lowerScale := G.hOneLeLowerScale
  have hq : (0 : ℝ) ≤ G.topModulus := Nat.cast_nonneg _
  calc (G.topModulus : ℝ) = 1 * 1 * G.topModulus := by ring
    _ ≤ c ^ 4 * G.lowerScale * G.topModulus := by gcongr
    _ ≤ G.B₀ := G.hScaleProductLeBZero

def skipIndexEmbed {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : Fin (G.n + 1) :=
  ⟨stepIndex G k γ, by
    rcases γ with a | j
    · have := a.2
      simp only [stepIndex, Sum.elim_inl]
      omega
    · have := j.2
      simp only [stepIndex, Sum.elim_inr]
      omega⟩

theorem skipIndexEmbed_injective {k : ℕ} (hk : k < G.n) : Function.Injective (skipIndexEmbed G hk) := by
  intro γ γ' h
  have h' : stepIndex G k γ = stepIndex G k γ' := congrArg Fin.val h
  rcases γ with a | j <;> rcases γ' with a' | j'
  · simp only [stepIndex, Sum.elim_inl] at h'
    exact congrArg Sum.inl (Fin.ext h')
  · have := a.2
    simp only [stepIndex, Sum.elim_inl, Sum.elim_inr] at h'
    omega
  · have := a'.2
    simp only [stepIndex, Sum.elim_inl, Sum.elim_inr] at h'
    omega
  · simp only [stepIndex, Sum.elim_inr] at h'
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem skipIndexEmbed_ne_skipped {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : ((skipIndexEmbed G hk γ : Fin (G.n + 1)) : ℕ) ≠ k := by
  rcases γ with a | j
  · have := a.2
    simp only [skipIndexEmbed, stepIndex, Sum.elim_inl]
    omega
  · simp only [skipIndexEmbed, stepIndex, Sum.elim_inr]
    omega

end SkipReductions

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet}
  {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {p₀ : Place2 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ}

theorem exists_split_reductions (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      w.conjugatesNearResidues P sc.n (sc.τ / 4) E (fun γ => w.galoisIntegerLift 1 (encodedDigit G k γ)) := by
  classical
  have hP' : P ∈ w.SubFamily := hF.compat13.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E₀, hDistLeE2, hpr⟩ := G.exists_large_coord_reduction hk.le ((P : ℕ) ^ sc.n)
  have hU := SkipReductions.nondegenerate_comp_injective hDistLeE2 (SkipReductions.skipIndexEmbed_injective G hk)
  have hCover18 := nondegenerate_galois_frame (w.hPrimeCondition4 P hP') (w.reduction_exists P hP' sc.n) (w.galoisConjugateBasis 1) hU
  refine ⟨fun p o => evalBasisCoords (w.galoisConjugateBasis 1) (galoisReduction (w.reduction_exists P hP' sc.n)) (E₀ o (SkipReductions.skipIndexEmbed G hk p.1)) p.2,
    ?_, ?_⟩
  · convert hCover18
  · intro α τ'
    refine le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono fun o ho => ⟨SkipReductions.skipIndexEmbed G hk α, SkipReductions.skipIndexEmbed_ne_skipped G hk α, fun heq => ho ?_⟩)
      (le_trans hpr ?_)
    · have hQLeB2 := SkipReductions.topModulus_le_bound G
      have h1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.topModulus : ℝ) ≤
          sc.τ / 8 := by
        rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
        exact hF.local_witness P hP
      have h2 := hF.ratio_le_tau
      have hQ : (0 : ℝ) < G.topModulus := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      exact SkipReductions.error_sum_le_quarter (by positivity) (by positivity) (by positivity) hQ hu hQLeB2 h1 h2
    · have hiv : w.galoisIntegerLift 1 (encodedDigit G k α) o = G.digitPrefix k (stepIndex G k α) o := congrFun (integerLift_encodedDigit_eq G hk α) o
      show evalBasisCoords (w.galoisConjugateBasis 1) (galoisReduction (w.reduction_exists P hP' sc.n)) (E₀ o (SkipReductions.skipIndexEmbed G hk α)) τ' =
        w.primePowerReduction P sc.n (τ' • w.galoisIntegerLift 1 (encodedDigit G k α) o)
      rw [heq, frame_map_coord_reduce, galois_reduction_apply, hiv]
      simp only [Setup2.primePowerReduction, dif_pos hP']
      rfl

theorem exists_cut_reductions (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ}
    (hk : k < G.n) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      w.conjugatesNearResidues P sc.n (sc.τ / 4) E (fun γ => w.galoisIntegerLift 1 (encodedSmall G c₀ k γ)) := by
  classical
  have hP' : P ∈ w.SubFamily := hF.compat13.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E₀, hDistLeE2, hpr⟩ := G.exists_small_coord_reduction hc hk.le ((P : ℕ) ^ sc.n)
  have hU := SkipReductions.nondegenerate_comp_injective hDistLeE2 (SkipReductions.skipIndexEmbed_injective G hk)
  have hCover18 := nondegenerate_galois_frame (w.hPrimeCondition4 P hP') (w.reduction_exists P hP' sc.n) (w.galoisConjugateBasis 1) hU
  refine ⟨fun p o => evalBasisCoords (w.galoisConjugateBasis 1) (galoisReduction (w.reduction_exists P hP' sc.n)) (E₀ o (SkipReductions.skipIndexEmbed G hk p.1)) p.2,
    ?_, ?_⟩
  · convert hCover18
  · intro α τ'
    refine le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono fun o ho => ⟨SkipReductions.skipIndexEmbed G hk α, SkipReductions.skipIndexEmbed_ne_skipped G hk α, fun heq => ho ?_⟩)
      (le_trans hpr ?_)
    · have hQLeB2 := SkipReductions.topModulus_le_bound G
      have h1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.topModulus : ℝ) ≤
          sc.τ / 8 := by
        rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
        exact hF.local_witness P hP
      have h2 := hF.ratio_le_tau
      have hQ : (0 : ℝ) < G.topModulus := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hN : (1 : ℝ) ≤ (G.n : ℝ) + 1 := by linarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)]
      exact SkipReductions.error_sum_three_le_quarter (by positivity) hN (by positivity) hQ hu hQLeB2 h1 h2
    · have hiv : w.galoisIntegerLift 1 (encodedSmall G c₀ k α) o = G.smallWithTop c₀ k (stepIndex G k α) o :=
        congrFun (integerLift_encodedSmall_eq G hc hk α) o
      show evalBasisCoords (w.galoisConjugateBasis 1) (galoisReduction (w.reduction_exists P hP' sc.n)) (E₀ o (SkipReductions.skipIndexEmbed G hk α)) τ' =
        w.primePowerReduction P sc.n (τ' • w.galoisIntegerLift 1 (encodedSmall G c₀ k α) o)
      rw [heq, frame_map_coord_reduce, galois_reduction_apply, hiv]
      simp only [Setup2.primePowerReduction, dif_pos hP']
      rfl

end ZeroEstimates.Field.ChainGluingData.EmbeddingCoords
