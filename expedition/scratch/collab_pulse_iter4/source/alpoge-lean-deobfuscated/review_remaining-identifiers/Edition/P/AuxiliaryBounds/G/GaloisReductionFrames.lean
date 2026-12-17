/- Reading edition
Shows that frame maps recover ring reductions from basis coordinates, establishes
bijectivity for suitable Galois reduction families, and transfers nondegeneracy to their
indexed evaluations.
-/

module
public import P.ZeroEstimates.M.ModularBasisEvaluationMap
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds
public import P.ZeroEstimates.R.ResidueHomomorphismsAndFrobenius

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory PrimeCoordinates

section ImportedGeneralCase

variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Type} [Fintype T] {m : ℕ}

theorem frame_map_coord_reduce (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (V : O) (τ : T) :
    evalBasisCoords b ρ (coordReduce b m V) τ = ρ τ V := by
  unfold evalBasisCoords coordReduce
  conv_rhs => rw [← b.sum_repr V]
  simp [map_sum, map_zsmul, zsmul_eq_mul]

theorem nondegenerate_frame_of_bijective [NeZero m] [DecidableEq D] [DecidableEq T] {σ : Type} [Fintype σ] [DecidableEq σ]
    (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (hb : Function.Bijective (evalBasisCoords b ρ))
    {E : SampleDomain → σ → ResidueVector D m} (hE : Uniform2 E) :
    Uniform2 fun o (p : σ × T) => evalBasisCoords b ρ (E o p.1) p.2 := by
  let e : (σ → ResidueVector D m) ≃ (σ × T → ZMod m) :=
    (Equiv.piCongrRight fun _ => Equiv.ofBijective _ hb).trans (Equiv.curry σ T (ZMod m)).symm
  exact Locality.nondegenerate_comp_equiv hE e

end ImportedGeneralCase

section Galois

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def galoisReduction {m : ℕ} (ρ : 𝓞 L →+* ZMod m) (τ : L ≃ₐ[ℚ] L) : 𝓞 L →+* ZMod m :=
  ρ.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)

theorem galois_reduction_apply {m : ℕ} (ρ : 𝓞 L →+* ZMod m) (τ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    galoisReduction ρ τ x = ρ (τ • x) := by
  rfl

theorem galois_frame_bijective {D : Type} [Fintype D] {P : Nat.Primes} (hP : Good L P) {n : ℕ}
    (ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ n)) (b : Module.Basis D ℤ (𝓞 L)) :
    Function.Bijective (evalBasisCoords b (galoisReduction ρ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod ((P : ℕ) ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  haveI hPf : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card D := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  let e : (L ≃ₐ[ℚ] L) ≃ D := Fintype.equivOfCardEq hcard
  let ψ : ZMod ((P : ℕ) ^ n) →+* AlgebraicClosure (ZMod (P : ℕ)) :=
    (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))).comp
      (ZMod.castHom (dvd_pow_self _ hn.ne') _)
  let ι : (L ≃ₐ[ℚ] L) → (𝓞 L →+* AlgebraicClosure (ZMod (P : ℕ))) := fun τ => ψ.comp (galoisReduction ρ τ)
  have hι : ∀ τ x, ι τ x = ψ (ρ (τ • x)) := fun _ _ => rfl
  have hfix : ∀ τ x, ι τ x ^ (P : ℕ) = ι τ x := by
    intro τ x
    simp only [ι, ψ, RingHom.comp_apply]
    rw [← map_pow, ZMod.pow_card]
  have hinj : Function.Injective ι := by
    intro τ τ' hTauEq
    obtain ⟨witness, -, huniq⟩ := existsUnique_frobenius_galois (L := L) (P : ℕ) hP (ι 1)
    have h1 : (1 : L ≃ₐ[ℚ] L) = witness := huniq 1 fun x => by rw [one_smul, hfix]
    have key : ∀ x : 𝓞 L, ι 1 ((τ * τ'⁻¹) • x) = ι 1 x ^ (P : ℕ) := by
      intro x
      rw [hfix, hι, hι, one_smul, one_smul, mul_smul]
      have := congrArg (fun f : 𝓞 L →+* AlgebraicClosure (ZMod (P : ℕ)) => f (τ'⁻¹ • x)) hTauEq
      simp only [hι] at this
      rw [this, smul_inv_smul]
    have h2 := huniq _ key
    rw [← h1] at h2
    exact mul_inv_eq_one.mp h2
  have hli := (linearIndependent_hom_on_basis (L := L) (P : ℕ) hP b).comp ι hinj
  let A : Matrix (L ≃ₐ[ℚ] L) (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ n)) := fun τ k => galoisReduction ρ τ (b (e k))
  have hAK : IsUnit (ψ.mapMatrix A) := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    have := hli.map' (LinearEquiv.funCongrLeft (AlgebraicClosure (ZMod (P : ℕ)))
      (AlgebraicClosure (ZMod (P : ℕ))) e).toLinearMap (LinearEquiv.ker _)
    convert this using 1
    funext τ k
    rfl
  have hMappedDetNeZero : (ψ.mapMatrix A).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hAK).ne_zero
  rw [← RingHom.map_det] at hMappedDetNeZero
  have hDetUnit : IsUnit A.det := by
    rw [← ZMod.natCast_zmod_val A.det, ZMod.isUnit_natCast_iff_not_dvd_pow P.2 hn]
    intro hdvd
    apply hMappedDetNeZero
    have h0 : ((A.det.val : ℕ) : ZMod (P : ℕ)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [ZMod.natCast_val] at h0
    simp only [ψ, RingHom.comp_apply, ZMod.castHom_apply, h0, map_zero]
  have hMulVecSurjective : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hDetUnit)
  have hsurj : Function.Surjective (evalBasisCoords b (galoisReduction ρ)) := by
    intro y
    obtain ⟨z, hz⟩ := hMulVecSurjective y
    refine ⟨z ∘ e.symm, ?_⟩
    rw [← hz]
    funext τ
    simp only [evalBasisCoords, Matrix.mulVec, dotProduct, A, Function.comp_apply]
    rw [← Equiv.sum_comp e]
    simp [mul_comm]
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, ?_⟩
  simp [Fintype.card_fun, hcard]

theorem nondegenerate_galois_frame {D : Type} [Fintype D] [DecidableEq D] [DecidableEq (L ≃ₐ[ℚ] L)] {P : Nat.Primes}
    (hP : Good L P) {n : ℕ} (ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ n)) (b : Module.Basis D ℤ (𝓞 L))
    {σ : Type} [Fintype σ] [DecidableEq σ] {E : SampleDomain → σ → ResidueVector D ((P : ℕ) ^ n)} (hE : Uniform2 E) :
    Uniform2 fun o (p : σ × (L ≃ₐ[ℚ] L)) => evalBasisCoords b (galoisReduction ρ) (E o p.1) p.2 := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  exact nondegenerate_frame_of_bijective b (galoisReduction ρ) (galois_frame_bijective hP ρ b) hE

theorem integer_lift_galois_basis (h : Ext L) (τ : L ≃ₐ[ℚ] L) {q : ℕ} (x : ResidueVector h.D q) :
    lift2 (h.galoisConjugateBasis τ) x = τ • lift2 h.ω x := by
  unfold lift2 Ext.galoisConjugateBasis
  have hs : ∀ y : 𝓞 L, τ • y = (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) τ) y := fun _ => rfl
  rw [hs, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_zsmul, Module.Basis.map_apply]
  rfl

end Galois

end ZeroEstimates.Field
