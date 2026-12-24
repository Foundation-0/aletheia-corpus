/- Reading edition
Defines profiles supported at selected Galois automorphisms and sums their approximants,
then constructs residue families approximating conjugates of integer lifts with an
explicit error bound.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.ZeroEstimates.M.ModularBasisEvaluationMap
public import P.AuxiliaryBounds.G.GaloisReductionFrames
public import P.AuxiliaryBounds.N.NondegenerateReductionAndConeDistance

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def singleConjugateProfile {ν : Type} (β : L ≃ₐ[ℚ] L) (a : ν → ℕ → ℝ → ℝ≥0) : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => if i.2 = β then a i.1 else 0

open Classical in
def twoConjugateRectangles {g : ExtendedGridPoint} (σ : L ≃ₐ[ℚ] L) (A B : RectangleRepresentation g) : (L ≃ₐ[ℚ] L) → RectangleRepresentation g := fun τ' =>
  { φ := fun _ => 1
    f := fun i => (if τ' = 1 then A.f i else 0) + (if τ' = σ then B.f i else 0)
    mono_le := fun _ => le_rfl
    φ_one := fun _ _ => rfl }

namespace HeightCount

theorem prob_exists_finset_le_sum {ι : Type} [Fintype ι] (A : ι → SampleDomain → Prop) :
    prob (fun o => ∃ i, A i o) ≤ ∑ i, prob (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold prob
  rw [e]
  exact measureReal_biUnion_finset_le _ _

end HeightCount

namespace Setup2
variable (w : Setup2 L)

abbrev VanishingWeightsFamily (sc : InfiniteDepthScaling) (q : ℕ) [NeZero q] (a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Type :=
  ∀ τ' : L ≃ₐ[ℚ] L, w.VanishingWeights sc τ' q (a τ')

def sumVanishingWeights {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.VanishingWeightsFamily sc q a)
    (X : SampleDomain → ResidueVector w.D q) : w.W.M.F :=
  coneSum Finset.univ fun τ' => (J τ').Y X

def combinedConjugateBoxSum {σ : Type} [Fintype σ] {sc : InfiniteDepthScaling} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeightsFamily sc (q α) (a α)) (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) :
    w.W.M.F :=
  coneSum Finset.univ fun α => w.sumVanishingWeights (J α) (X α)

theorem galoisIntegerLift_eq_smul (τ : L ≃ₐ[ℚ] L) {q : ℕ} (X : SampleDomain → ResidueVector w.D q) (o : SampleDomain) :
    w.galoisIntegerLift τ X o = τ • w.galoisIntegerLift 1 X o := by
  simp only [galoisIntegerLift]
  rw [integer_lift_galois_basis w.toExt τ, integer_lift_galois_basis w.toExt 1, one_smul]

theorem conjugate_reduction_bijective {P : Nat.Primes} (hP : P ∈ w.SubFamily) (n : ℕ) :
    Function.Bijective (evalBasisCoords (w.galoisConjugateBasis 1)
      (fun τ' : L ≃ₐ[ℚ] L => (w.reduction_exists P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))) :=
  galois_frame_bijective (w.hPrimeCondition4 P hP) (w.reduction_exists P hP n) (w.galoisConjugateBasis 1)

theorem exists_conjugates_near_residues {ν : Type} [Fintype ν] [DecidableEq ν] {P : Nat.Primes} (hP : P ∈ w.SubFamily) (n : ℕ)
    {q : ν → ℕ} [∀ α, NeZero (q α)] (Q : ℕ) (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : ∀ α, Q ≤ q α)
    (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (hX : Uniform2 fun o α => X α o) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.conjugatesNearResidues P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E (fun α => w.galoisIntegerLift 1 (X α)) := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n
  let coordModulus : ν × w.D → ℕ := fun k => q k.1
  haveI : ∀ k, NeZero (coordModulus k) := fun k => inferInstanceAs (NeZero (q k.1))
  let coordX : (k : ν × w.D) → SampleDomain → ZMod (coordModulus k) := fun k o => X k.1 o k.2
  let e : ((α : ν) → ResidueVector w.D (q α)) ≃ ((k : ν × w.D) → ZMod (coordModulus k)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y α j => y (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hCoordNondeg : Uniform2 fun o k => coordX k o := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hX e
  obtain ⟨hCoeffIdentity, hENondeg, hPair⟩ := ZeroEstimates.exists_reduction_close (σ := ν × w.D) (q := coordModulus) (X := coordX) hCoordNondeg (m := m)
    (fun k => hPQ.trans (hQ k.1))
  let e' : ((k : ν × w.D) → ZMod m) ≃ (ν → ResidueVector w.D m) :=
    { toFun := fun y α j => y (α, j)
      invFun := fun x k => x k.1 k.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Y : SampleDomain → ν → ResidueVector w.D m := fun o => e' fun k => hCoeffIdentity k o
  have hY : Uniform2 Y := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hENondeg e'
  let reductionMap : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.reduction_exists P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (evalBasisCoords (w.galoisConjugateBasis 1) reductionMap) := w.conjugate_reduction_bijective hP n
  refine ⟨fun i o => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (Y o i.1) i.2, ?_, fun α τ' => ?_⟩
  · convert nondegenerate_frame_of_bijective (w.galoisConjugateBasis 1) reductionMap hb hY
  · have hrd : ∀ a, w.primePowerReduction P n a = w.reduction_exists P hP n a := fun a => by rw [Setup2.primePowerReduction, dif_pos hP]; rfl
    have hsub : ∀ o, evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (Y o α) τ' ≠ w.primePowerReduction P n (τ' • w.galoisIntegerLift 1 (X α) o) →
        ∃ j : w.D, hCoeffIdentity (α, j) o ≠ project2 m (AuxiliaryTheory.PrimeCoordinates.lift2 (coordX (α, j))) o := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have hYCoordEq : Y o α = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        exact hc j
      rw [hYCoordEq, hrd]
      simp only [evalBasisCoords, reductionMap, galoisIntegerLift, ZeroEstimates.Field.lift2, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc prob (fun o => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (Y o α) τ' ≠ w.primePowerReduction P n (τ' • w.galoisIntegerLift 1 (X α) o))
        ≤ prob (fun o => ∃ j : w.D, hCoeffIdentity (α, j) o ≠ project2 m (AuxiliaryTheory.PrimeCoordinates.lift2 (coordX (α, j))) o) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, prob (fun o => hCoeffIdentity (α, j) o ≠ project2 m (AuxiliaryTheory.PrimeCoordinates.lift2 (coordX (α, j))) o) :=
          HeightCount.prob_exists_finset_le_sum _
      _ ≤ ∑ _j : w.D, ((m : ℕ) : ℝ) / Q := by
          refine Finset.sum_le_sum fun j _ => (hPair (α, j)).trans ?_
          have hQPos : (0 : ℝ) < Q := by
            have : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
            exact_mod_cast this.trans_le hPQ
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hQPos (by exact_mod_cast hQ α)
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end Setup2

end ZeroEstimates.Field.Quantitative2
