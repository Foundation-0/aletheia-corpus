/- Reading edition
Collects nondegeneracy transfer lemmas, a surjective shift-and-insert additive map on
coordinate families, elementary error-arithmetic inequalities, and existence of
near-residue reductions for chain gluing data.
-/

module
public import P.AuxiliaryBounds.F.FieldCopySumsOverGaloisTwists
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.C.ChainGluingCoordinateReductions
public import P.ZeroEstimates.D.DigitTowerNondegeneracyAndRecurrences
public import P.AuxiliaryBounds.G.GaloisReductionFrames
public import P.AuxiliaryBounds.I.IndependentResidueExtension
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.ChainGluingData.Peeling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.ChainGluingData

namespace ParameterBounds3

theorem nondegenerate_comp_injective {ι κ A : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [AddCommGroup A] [Fintype A] {E : SampleDomain → ι → A} (hE : Uniform2 E) {f : κ → ι}
    (hf : Function.Injective f) : Uniform2 (fun o γ => E o (f γ)) := by
  classical
  let φ : (ι → A) →+ (κ → A) :=
    { toFun := fun x γ => x (f γ), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y =>
    ⟨Function.extend f y 0, funext fun γ => hf.extend_apply y 0 γ⟩
  exact hE.comp (uniform_fibers_surjective_add_hom φ hφ)

theorem nondegenerate_congr_fintype {Γ : Type} {i₁ i₂ : Fintype Γ} {E : SampleDomain → Γ} (h : @Uniform2 Γ i₁ E) : @Uniform2 Γ i₂ E := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  exact h

theorem nondegenerate_const_family {κ A : Type} [Fintype κ] [DecidableEq κ] (k₀ : κ) (hk : ∀ k, k = k₀)
    [AddCommGroup A] [Fintype A] {X : SampleDomain → A} (hX : Uniform2 X) : Uniform2 (fun o (_ : κ) => X o) := by
  let φ : A →+ (κ → A) := { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y => ⟨y k₀, funext fun k => by
    show y k₀ = y k
    rw [← hk k]⟩
  exact hX.comp (uniform_fibers_surjective_add_hom φ hφ)

def shiftInsertMap (n : ℕ) (hnNonneg : 0 < n) (T A : Type) [CommRing A] (s : A) :
    ((Fin n × T) ⊕ T → A) →+ (Fin n × T → A) where
  toFun x p := if (p.1 : ℕ) = 0 then x (Sum.inr p.2) + s * x (Sum.inl (⟨0, hnNonneg⟩, p.2))
    else x (Sum.inl (⟨(p.1 : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.1.2⟩, p.2))
  map_zero' := by
    funext p
    simp
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> ring

theorem shiftInsertMap_apply_zero {n : ℕ} (hnNonneg : 0 < n) {T A : Type} [CommRing A] (s : A) (x : (Fin n × T) ⊕ T → A)
    (τ : T) : shiftInsertMap n hnNonneg T A s x (⟨0, hnNonneg⟩, τ) = x (Sum.inr τ) + s * x (Sum.inl (⟨0, hnNonneg⟩, τ)) := by
  simp [shiftInsertMap]

theorem shiftInsertMap_apply_pos {n : ℕ} (hnNonneg : 0 < n) {T A : Type} [CommRing A] (s : A) (x : (Fin n × T) ⊕ T → A)
    (k : Fin n) (τ : T) (hk : (k : ℕ) ≠ 0) :
    shiftInsertMap n hnNonneg T A s x (k, τ) = x (Sum.inl (⟨(k : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩, τ)) := by
  simp [shiftInsertMap, hk]

theorem shiftInsertMap_surjective (n : ℕ) (hnNonneg : 0 < n) (T A : Type) [CommRing A] (s : A) :
    Function.Surjective (shiftInsertMap n hnNonneg T A s) := by
  intro y
  refine ⟨Sum.elim (fun q => if h : (q.1 : ℕ) + 1 < n then y (⟨(q.1 : ℕ) + 1, h⟩, q.2) else 0)
    (fun τ => y (⟨0, hnNonneg⟩, τ) - s * (if h : 0 + 1 < n then y (⟨0 + 1, h⟩, τ) else 0)), funext fun p => ?_⟩
  obtain ⟨k, τ⟩ := p
  by_cases h0 : (k : ℕ) = 0
  · have hk : k = ⟨0, hnNonneg⟩ := Fin.ext h0
    subst hk
    rw [shiftInsertMap_apply_zero]
    simp
  · rw [shiftInsertMap_apply_pos hnNonneg s _ k τ h0]
    have h1 : (k : ℕ) - 1 + 1 < n := by omega
    simp only [Sum.elim_inl, Fin.val_mk, dif_pos h1]
    exact congrArg y (Prod.ext (Fin.ext (by simp only [Fin.val_mk]; omega)) rfl)

theorem error_sum_le_quarter2 {d N m B Q u N₀ τ : ℝ} (hd : 0 ≤ d) (hN : 3 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (hQLeB : Q ≤ B) (hBN : B ≤ N₀) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * m / N₀ + (d * (2 * N * m / B + N / u) + d / u) ≤ τ / 4 := by
  have hNNonneg : 0 ≤ N := by linarith
  have hDMulMDivQNonneg : 0 ≤ d * m / Q := by positivity
  have hDivNonneg : 0 ≤ d / u := by positivity
  have hDistConeLe : 4 * N * (d * m / Q) ≤ τ / 8 := by
    rw [show 4 * N * (d * m / Q) = 4 * N * d * m / Q by ring]
    exact h1
  have h2' : 8 * N * (d / u) ≤ τ := by
    rw [show 8 * N * (d / u) = 8 * N * d / u by ring]
    exact h2
  have e1 : d * m / N₀ ≤ d * m / Q :=
    div_le_div_of_nonneg_left (by positivity) hQ (hQLeB.trans hBN)
  have e2 : d * (2 * N * m / B) ≤ 2 * N * (d * m / Q) := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show 2 * N * (d * m / Q) = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ hQLeB
  have hMulComm : d * (N / u) = N * (d / u) := by ring
  have k1_2 := mul_nonneg (sub_nonneg.2 hN) hDMulMDivQNonneg
  have hMulNonneg := mul_nonneg (sub_nonneg.2 hN) hDivNonneg
  rw [mul_add, hMulComm]
  nlinarith

theorem div_le_quarter_of_le {d N m Q M τ : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hQLeM : Q ≤ M)
    (h1 : 4 * N * d * m / Q ≤ τ / 8) : d * m / M ≤ τ / 4 := by
  have hDMulMDivQNonneg : 0 ≤ d * m / Q := by positivity
  have hDistConeLe : 4 * N * (d * m / Q) ≤ τ / 8 := by
    rw [show 4 * N * (d * m / Q) = 4 * N * d * m / Q by ring]
    exact h1
  have e1 : d * m / M ≤ d * m / Q := div_le_div_of_nonneg_left (by positivity) hQ hQLeM
  have k1_2 := mul_nonneg (sub_nonneg.2 hN) hDMulMDivQNonneg
  nlinarith

theorem le_of_error_bound {d N x Q τ : ℝ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hx : 0 ≤ x) (hQ : 0 < Q) (hτ : τ ≤ 1)
    (h1 : 4 * N * d * x / Q ≤ τ / 8) : x ≤ Q := by
  have hDistConeLe : 4 * N * d * (x / Q) ≤ τ / 8 := by
    rw [show 4 * N * d * (x / Q) = 4 * N * d * x / Q by ring]
    exact h1
  have hDMulMDivQNonneg : 0 ≤ x / Q := by positivity
  have hOneLeNd : 1 ≤ N * d := by nlinarith
  have hle : x / Q ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hOneLeNd) hDMulMDivQNonneg]
  rwa [div_le_one hQ] at hle

theorem hTauLeOne2 (sc : InfiniteDepthScaling) : sc.τ ≤ 1 := by
  have hT : 0 < sc.T := by linarith [sc.hundred_le_T]
  have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.tPowInvPos.le hT.le
  have h1 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one hT]
    have h2 : 1 / sc.T ≤ 1 := by
      rw [div_le_one hT]
      linarith [sc.hundred_le_T]
    linarith [sc.power_bound, sc.hundred_le_T]
  exact sc.tLe.trans (pow_le_one₀ h0 h1)

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

theorem coeffBound_le_baseBound : (G.topModulus : ℝ) ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ G.law.one_le
  have h2 : (1 : ℝ) ≤ G.lowerScale := G.hOneLeLowerScale
  have hq : (0 : ℝ) ≤ G.topModulus := Nat.cast_nonneg _
  calc (G.topModulus : ℝ) = 1 * 1 * G.topModulus := by ring
    _ ≤ c ^ 4 * G.lowerScale * G.topModulus := by gcongr
    _ ≤ G.B₀ := G.hScaleProductLeBZero

theorem baseBound_le_pow_mul (a : ℕ) : G.B₀ ≤ (G.q₀ : ℕ) ^ a * G.B₀ :=
  Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)

theorem first_var_indep_local (hnNonneg : 0 < G.n) :
    Uniform2 (G.X 0) ∧ Indep (G.X 0) (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, hnNonneg⟩} => G.X j ω), G.Z ω)) ∧
      Loc (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, hnNonneg⟩} => G.X j ω), G.Z ω)) := by
  classical
  have hW := Locality.nondegenerate_comp_equiv G.exists_uniform_multiplier_of_lifts ((Equiv.prodCongr (Equiv.piSplitAt (⟨0, hnNonneg⟩ : Fin G.n)
    (fun k : Fin G.n => ResidueVector D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k : ℕ) - 1)) * G.B₀)))
    (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  obtain ⟨hX, -, hI⟩ := (nondegenerate_pair_iff (E := G.X 0) (E' := fun ω =>
    ((fun j : {j : Fin G.n // j ≠ ⟨0, hnNonneg⟩} => G.X j ω),
      (G.Z ω, G.R ω, fun j : Fin G.N => (G.modulus5 j ω, G.baseCondition3 j ω))))).1 hW
  have hf : determinedBy (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, hnNonneg⟩} => G.X j ω), G.Z ω)) (fun ω =>
      ((fun j : {j : Fin G.n // j ≠ ⟨0, hnNonneg⟩} => G.X j ω),
        (G.Z ω, G.R ω, fun j : Fin G.N => (G.modulus5 j ω, G.baseCondition3 j ω)))) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => x.2.1) h
    exact Prod.ext h1 h2
  exact ⟨hX, hI.mono (fun _ _ h => h) hf, Loc.of_determined hI.2.1 hf⟩

end ParameterBounds3

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_near_residue_reductions (w : ZeroEstimates.Field.Quantitative2.Setup2 L) {sc : InfiniteDepthScaling} (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) {c : ℕ} {g : ExtendedGridPoint}
    {p₀ : Place2 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnNonneg : 0 < G.n) :
    ∀ P ∈ sc.ω.S, ∃ E : Fin G.n × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      w.conjugatesNearResidues P sc.n (sc.τ / 4) E (fun α : Fin G.n => G.largeRecursionAtLevel α) := by
  classical
  intro P hP
  have hP' : P ∈ w.SubFamily := hF.compat13.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hQ : (0 : ℝ) < G.topModulus := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQLeB := ParameterBounds3.coeffBound_le_baseBound G
  have hCardOne : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
    haveI := (w.galoisConjugateBasis 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hh : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.topModulus : ℝ) ≤
      sc.τ / 8 := by
    rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
    exact hF.local_witness P hP
  have hN1 : (1 : ℝ) ≤ (G.n : ℝ) + 1 := by linarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)]
  have hPPowLeBound : (P : ℕ) ^ sc.n ≤ G.topModulus := by
    have h := ParameterBounds3.le_of_error_bound hCardOne hN1 (Nat.cast_nonneg _) hQ (ParameterBounds3.hTauLeOne2 sc) hh
    exact_mod_cast h
  have hBoundLeBZero : G.topModulus ≤ G.B₀ := by exact_mod_cast hQLeB
  have hrd : ∀ x : 𝓞 L, w.primePowerReduction P sc.n x = w.reduction_exists P hP' sc.n x := fun x => by
    simp only [Setup2.primePowerReduction, dif_pos hP']
    rfl
  rcases Nat.lt_or_ge G.n 2 with hn1 | hn2
  ·
    have hPPowLeMZero : (P : ℕ) ^ sc.n ≤ G.M 0 := hPPowLeBound.trans (hBoundLeBZero.trans (ParameterBounds3.baseBound_le_pow_mul G _))
    have hDivNonneg := G.reduce_level_nondegenerate (Nat.zero_le G.n)
    have hUc : Uniform2 fun o (_ : Fin G.n) => coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o) :=
      ParameterBounds3.nondegenerate_const_family ⟨0, hnNonneg⟩ (fun k => Fin.ext (by have := k.2; simp only [Fin.val_mk]; omega)) hDivNonneg
    obtain ⟨E, hESpec, hEApprox⟩ := w.exists_conjugates_near_residues hP' sc.n (q := fun _ : Fin G.n => G.M 0) (G.M 0) hPPowLeMZero
      (fun _ => le_rfl) (fun _ o => coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o)) hUc
    refine ⟨E, hESpec, fun α τ' => ?_⟩
    have hα : (α : ℕ) = 0 := by have := α.2; omega
    have hLiftEq : ∀ o, lift2 (w.galoisConjugateBasis 1) (coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o)) = G.largeRecursionAtLevel α o := fun o => by
      rw [hα]
      exact congrFun (G.integerLift_reduce_level (Nat.zero_le G.n)) o
    have hM : (G.topModulus : ℝ) ≤ (G.M 0 : ℕ) := by exact_mod_cast hBoundLeBZero.trans (ParameterBounds3.baseBound_le_pow_mul G _)
    calc prob (fun o => E (α, τ') o ≠ w.primePowerReduction P sc.n (τ' • G.largeRecursionAtLevel α o))
        = prob (fun o => E (α, τ') o ≠ w.primePowerReduction P sc.n (τ' • lift2 (w.galoisConjugateBasis 1) (coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o)))) :=
          congrArg prob (funext fun o => by rw [hLiftEq o])
      _ ≤ _ := hEApprox α τ'
      _ ≤ sc.τ / 4 := ParameterBounds3.div_le_quarter_of_le (by positivity) hN1 (by positivity) hQ hM hh
  ·
    obtain ⟨ρ, hρ⟩ : ∃ ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ sc.n), ρ = w.reduction_exists P hP' sc.n := ⟨_, rfl⟩
    have hGatherEqRho : ∀ x : 𝓞 L, w.primePowerReduction P sc.n x = ρ x := fun x => by rw [hρ]; exact hrd x
    obtain ⟨E₀, hEZeroSpec, hpr⟩ := G.exists_large_coord_reduction (Nat.zero_le G.n) ((P : ℕ) ^ sc.n)
    have hU := ParameterBounds3.nondegenerate_comp_injective hEZeroSpec (Fin.succ_injective G.n)
    have hRhoBasis := nondegenerate_galois_frame (w.hPrimeCondition4 P hP') ρ (w.galoisConjugateBasis 1) hU
    obtain ⟨hX, hXZ, hFibreInterp⟩ := ParameterBounds3.first_var_indep_local G hnNonneg
    have hPPowLeScaledB : (P : ℕ) ^ sc.n ≤ (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ :=
      hPPowLeBound.trans (hBoundLeBZero.trans (ParameterBounds3.baseBound_le_pow_mul G _))
    have ht : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L), determinedBy (fun ω => galoisReduction ρ β.2 (G.largeRecursionAtLevel ((β.1 : ℕ) + 1) ω))
        (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, hnNonneg⟩} => G.X j ω), G.Z ω)) := by
      intro β ω ω' h
      have hX1 := congrArg Prod.fst h
      have hSndEq := congrArg Prod.snd h
      have hb := G.digit_determinedBy_tail (k := (β.1 : ℕ) + 1) (by have := β.1.2; omega)
      have hb' := hb ω ω' (Prod.ext (funext fun j => congrFun hX1 ⟨j.1, fun he => by
        have h1 := j.2
        have h2 := congrArg Fin.val he
        simp only [Fin.val_mk] at h2
        omega⟩) hSndEq)
      exact congrArg (galoisReduction ρ β.2) hb'
    obtain ⟨E', hShiftNondeg, hLeftApprox, hRightApprox⟩ := exists_nondegenerate_residue_extension hFibreInterp hPPowLeScaledB (w.galoisConjugateBasis 1) (galoisReduction ρ)
      (galois_frame_bijective (w.hPrimeCondition4 P hP') ρ (w.galoisConjugateBasis 1)) hX hXZ ht
      (E := fun β o => evalBasisCoords (w.galoisConjugateBasis 1) (galoisReduction ρ) (E₀ o β.1.succ) β.2) (by convert hRhoBasis)
    have hLeftErrorBound : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L),
        prob (fun o => E' (Sum.inl β) o ≠ galoisReduction ρ β.2 (G.largeRecursionAtLevel ((β.1 : ℕ) + 1) o)) ≤
          (Fintype.card w.D : ℝ) * (2 * ((G.n : ℝ) + 1) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / G.B₀ +
            ((G.n : ℝ) + 1) / G.u) := by
      intro β
      refine le_trans (hLeftApprox β) (le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono fun o ho =>
        ⟨β.1.succ, by simp, fun heq => ho ?_⟩) hpr)
      show evalBasisCoords (w.galoisConjugateBasis 1) (galoisReduction ρ) (E₀ o β.1.succ) β.2 = galoisReduction ρ β.2 (G.largeRecursionAtLevel ((β.1 : ℕ) + 1) o)
      rw [heq, frame_map_coord_reduce]
      simp [ChainGluingData.digitPrefix]
    have hThreeLeNSucc : (3 : ℝ) ≤ (G.n : ℝ) + 1 := by
      have : (2 : ℝ) ≤ G.n := by exact_mod_cast hn2
      linarith
    have hBN : (G.B₀ : ℝ) ≤ (((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ : ℕ) : ℝ) := by
      exact_mod_cast ParameterBounds3.baseBound_le_pow_mul G _
    have htop := ParameterBounds3.error_sum_le_quarter2 (by positivity) hThreeLeNSucc (by positivity) hQ hu hQLeB hBN hh hF.ratio_le_tau
    refine ⟨fun p o => ParameterBounds3.shiftInsertMap G.n hnNonneg (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
      (fun i => E' i o) p, ?_, fun α τ' => ?_⟩
    · refine ParameterBounds3.nondegenerate_congr_fintype (hShiftNondeg.comp (uniform_fibers_surjective_add_hom _
        (ParameterBounds3.shiftInsertMap_surjective G.n hnNonneg (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n)))))
    · have hDMulMDivQNonneg : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) /
          (((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ : ℕ) : ℝ) := by positivity
      have hDivNonneg : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u := by positivity
      by_cases h0 : (α : ℕ) = 0
      · have hα : α = ⟨0, hnNonneg⟩ := Fin.ext h0
        subst hα
        refine le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono (B := fun o =>
          E' (Sum.inr τ') o ≠ galoisReduction ρ τ' (lift2 (w.galoisConjugateBasis 1) (G.X 0 o)) ∨
            (E' (Sum.inl (⟨0, hnNonneg⟩, τ')) o ≠ galoisReduction ρ τ' (G.largeRecursionAtLevel (0 + 1) o) ∨
              G.largeRecursionAtLevel 0 o ≠ lift2 (w.galoisConjugateBasis 1) (G.X 0 o) + (G.s : 𝓞 L) * G.largeRecursionAtLevel (0 + 1) o)) fun o ho => ?_)
          ((AuxiliaryTheory.PrimeCoordinates.TowerApproximation.prob_or_le_add
            (le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono fun o h => ⟨τ', h⟩) hRightApprox)
            (AuxiliaryTheory.PrimeCoordinates.TowerApproximation.prob_or_le_add (hLeftErrorBound (⟨0, hnNonneg⟩, τ')) (G.digit_recurrence_prob_le hnNonneg))).trans htop)
        by_contra hno
        push_neg at hno
        obtain ⟨h1, h2, h3⟩ := hno
        apply ho
        show ParameterBounds3.shiftInsertMap G.n hnNonneg (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
          (fun i => E' i o) (⟨0, hnNonneg⟩, τ') = w.primePowerReduction P sc.n (τ' • G.largeRecursionAtLevel 0 o)
        rw [ParameterBounds3.shiftInsertMap_apply_zero, h1, h2, hGatherEqRho, h3, ← galois_reduction_apply]
        simp only [map_add, map_mul, map_natCast]
      · have hPredLtN : (α : ℕ) - 1 < G.n := lt_of_le_of_lt (Nat.sub_le _ _) α.2
        refine le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono (B := fun o =>
          E' (Sum.inl (⟨(α : ℕ) - 1, hPredLtN⟩, τ')) o ≠
            galoisReduction ρ τ' (G.largeRecursionAtLevel (((⟨(α : ℕ) - 1, hPredLtN⟩ : Fin G.n) : ℕ) + 1) o)) fun o ho hShiftEq => ho ?_)
          ((hLeftErrorBound (⟨(α : ℕ) - 1, hPredLtN⟩, τ')).trans (by linarith))
        show ParameterBounds3.shiftInsertMap G.n hnNonneg (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
          (fun i => E' i o) (α, τ') = w.primePowerReduction P sc.n (τ' • G.largeRecursionAtLevel α o)
        rw [ParameterBounds3.shiftInsertMap_apply_pos hnNonneg _ _ α τ' h0, hShiftEq, hGatherEqRho, galois_reduction_apply]
        have hs : (α : ℕ) - 1 + 1 = α := by omega
        simp only [Fin.val_mk, hs]

end ZeroEstimates.Field.ChainGluingData.Peeling
