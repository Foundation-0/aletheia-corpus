/- Reading edition
Constructs branch certificates from arithmetic hypotheses and parametrizes modular
coordinate vectors so that equality of the first coordinate characterizes congruence of
their lifts modulo an ideal.
-/

module
public import P.AuxiliaryBounds.V.VanishingLiftWitnessScales
public import P.AuxiliaryBounds.N.NumberFieldBranchingData
public import P.AuxiliaryBounds.S.ShiftedDigitResidueDecomposition
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

theorem nonempty_integer_ring_embedding (L : Type) [Field L] [NumberField L] : Nonempty (𝓞 L ↪ ℤ) := by
  haveI : Countable (𝓞 L) := (NumberField.RingOfIntegers.basis L).equivFun.injective.countable
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (𝓞 L)
  exact ⟨⟨fun x => (f x : ℤ), fun a b h => hf (Nat.cast_injective h)⟩⟩

def integerRingEncoding (L : Type) [Field L] [NumberField L] : 𝓞 L ↪ ℤ := Classical.choice (nonempty_integer_ring_embedding L)

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

def rootScale (Y : ℕ) : ℝ := (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)

def cosetFiberSize (Y N' : ℕ) : ℕ := (Y * N') ^ Fintype.card w.D / Y

def branchIndexSet (Y N' : ℕ) : Finset CoordSlot := ZeroEstimates.sourceDigitIndices Y (w.cosetFiberSize Y N')

structure BranchCertificate (ω : PrimeWeights2) (Y : ℕ) (ζ : ℝ) where
  m₀ : ℕ
  H : 𝓞 L
  𝔞 : Ideal (𝓞 L)
  u : Nat.Primes → 𝓞 L
  hMZeroPos2 : 0 < m₀
  hMZeroLe2 : (m₀ : ℝ) ≤ w.supportedSet
  absNorm_eq : Ideal.absNorm 𝔞 = Y
  dvd : ∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x
  emb : ∀ φ : L →+* ℂ, w.rootScale Y ≤ w.supportedSet * ‖φ (H : L)‖ ∧ ‖φ (H : L)‖ ≤ w.supportedSet * w.rootScale Y
  unit : ∀ P ∈ ω.S, w.primePowerReduction P 1 H ≠ 0
  hHouseBound6 : ∀ P ∈ ω.S, NumberField.house (u P : L) ≤ ζ * w.rootScale Y
  primePowerReduction_one : ∀ P ∈ ω.S, w.primePowerReduction P 1 (H + (m₀ : 𝓞 L) * u P) = 0
  hResidueNeZero2 : ∀ P ∈ ω.S, w.primePowerReduction P 2 (H + (m₀ : 𝓞 L) * u P) ≠ 0

theorem HasVanishingLift.nonempty_branch_certificate {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ} (h : w.HasVanishingLift ω Y ζ) :
    Nonempty (w.BranchCertificate ω Y ζ) := by
  classical
  obtain ⟨-, -, m₀, H, 𝔞, h0, hm, hN, hdvd, hSpec, hP⟩ := h
  refine ⟨⟨m₀, H, 𝔞, fun P => if hP' : P ∈ ω.S then (hP P hP').2.choose else 0, h0, hm, hN, hdvd, hSpec,
    fun P hP' => (hP P hP').1, ?_, ?_, ?_⟩⟩
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.1
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.2.1
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.2.2

def HasVanishingLift.exists_geometric_base_change {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ} (h : w.HasVanishingLift ω Y ζ) : w.BranchCertificate ω Y ζ :=
  Classical.choice (HasVanishingLift.nonempty_branch_certificate w h)

namespace BranchCertificate
variable {w} {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ} (T : w.BranchCertificate ω Y ζ)

theorem exists_equiv_sub_mem_ideal_iff (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ∃ ψ : ZMod Y × ZMod (w.cosetFiberSize Y N') ≃ ResidueVector w.D (Y * N'), ∀ a a' x x',
      lift2 (w.galoisConjugateBasis β) (ψ (a, x)) - lift2 (w.galoisConjugateBasis β) (ψ (a', x')) ∈ T.𝔞 ↔ a = a' := by
  classical
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  set b := w.galoisConjugateBasis β
  let f : ResidueVector w.D (Y * N') → 𝓞 L ⧸ T.𝔞 := fun x => Ideal.Quotient.mk T.𝔞 (lift2 b x)
  have hqa : Ideal.span {(((Y * N' : ℕ)) : 𝓞 L)} ≤ T.𝔞 := by
    rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
    have h := Ideal.absNorm_mem T.𝔞
    rw [T.absNorm_eq] at h
    exact T.𝔞.mul_mem_right _ h
  have hMapInj : ∀ s t : 𝓞 L, coordReduce b (Y * N') s = coordReduce b (Y * N') t →
      Ideal.Quotient.mk T.𝔞 s = Ideal.Quotient.mk T.𝔞 t := by
    intro s t h
    rw [Ideal.Quotient.eq]
    apply hqa
    rw [← coordReduce_eq_zero_iff b, ← coordReduceHom_apply, map_sub, coordReduceHom_apply, coordReduceHom_apply, h, sub_self]
  have hAdd : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
    rw [← map_add]
    apply hMapInj
    rw [coordReduce_add, coordReduce_integerLift, coordReduce_integerLift, coordReduce_integerLift]
  have hsurj : ∀ c, ∃ x, f x = c := by
    intro c
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨coordReduce b (Y * N') t, hMapInj _ _ (coordReduce_integerLift b _)⟩
  let s : 𝓞 L ⧸ T.𝔞 → ResidueVector w.D (Y * N') := fun c => (hsurj c).choose
  have hs : ∀ c, f (s c) = c := fun c => (hsurj c).choose_spec
  have hsub : ∀ x y, f (x - y) = f x - f y := by
    intro x y
    rw [eq_sub_iff_add_eq, ← hAdd, sub_add_cancel]
  have h0 : f 0 = 0 := by
    have h := hsub 0 0
    rwa [sub_self, sub_self] at h
  let K := {x : ResidueVector w.D (Y * N') // f x = 0}
  have hG : ∀ (c : 𝓞 L ⧸ T.𝔞) (k : K), f (s c + k.1) = c := by
    intro c k
    rw [hAdd, hs, k.2, add_zero]
  let G : (𝓞 L ⧸ T.𝔞) × K ≃ ResidueVector w.D (Y * N') :=
    { toFun := fun p => s p.1 + p.2.1
      invFun := fun x => (f x, ⟨x - s (f x), by rw [hsub, hs, sub_self]⟩)
      left_inv := by
        rintro ⟨c, k⟩
        refine Prod.ext (hG c k) (Subtype.ext ?_)
        show s c + k.1 - s (f (s c + k.1)) = k.1
        rw [hG c k, add_sub_cancel_left]
      right_inv := by
        intro x
        show s (f x) + (x - s (f x)) = x
        rw [add_sub_cancel] }
  have hCardQuot : Nat.card (𝓞 L ⧸ T.𝔞) = Y := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, T.absNorm_eq]
  haveI : Finite (𝓞 L ⧸ T.𝔞) := Nat.finite_of_card_ne_zero (by rw [hCardQuot]; exact NeZero.ne Y)
  haveI : Finite K := Subtype.finite
  haveI : Nonempty K := ⟨⟨0, h0⟩⟩
  have hCardBox : Nat.card (ResidueVector w.D (Y * N')) = (Y * N') ^ Fintype.card w.D := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  have hK : Nat.card K = w.cosetFiberSize Y N' := by
    have h := Nat.card_congr G
    rw [Nat.card_prod, hCardQuot, hCardBox] at h
    unfold cosetFiberSize
    rw [← h, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne Y))]
  haveI : NeZero (w.cosetFiberSize Y N') := ⟨by rw [← hK]; exact Nat.card_pos.ne'⟩
  haveI := Fintype.ofFinite (𝓞 L ⧸ T.𝔞)
  haveI := Fintype.ofFinite K
  let quotEquiv : 𝓞 L ⧸ T.𝔞 ≃ ZMod Y :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_eq_nat_card, hCardQuot, Nat.card_zmod])
  let kEquivZMod : K ≃ ZMod (w.cosetFiberSize Y N') :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_eq_nat_card, hK, Nat.card_zmod])
  refine ⟨(quotEquiv.prodCongr kEquivZMod).symm.trans G, ?_⟩
  intro a a' x x'
  rw [← Ideal.Quotient.eq]
  change f (s (quotEquiv.symm a) + (kEquivZMod.symm x).1) = f (s (quotEquiv.symm a') + (kEquivZMod.symm x').1) ↔ a = a'
  rw [hG, hG, Equiv.apply_eq_iff_eq]

def energy (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ZMod Y × ZMod (w.cosetFiberSize Y N') ≃ ResidueVector w.D (Y * N') :=
  (T.exists_equiv_sub_mem_ideal_iff β N').choose

def firstBranchVector (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : SampleDomain → ResidueVector w.D (Y * N') :=
  fun o => T.energy β N' (coord2 Y 0 o, coord2 (w.cosetFiberSize Y N') 1 o)

def secondBranchVector (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : SampleDomain → ResidueVector w.D (Y * N') :=
  fun o => T.energy β N' (coord2 Y 0 o, coord2 (w.cosetFiberSize Y N') 2 o)

def U (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : SampleDomain → 𝓞 L := w.galoisIntegerLift β (T.firstBranchVector β N')

def U' (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : SampleDomain → 𝓞 L := w.galoisIntegerLift β (T.secondBranchVector β N')

open Classical in
def scaledDifferenceQuotient (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : SampleDomain → 𝓞 L := fun o =>
  if h : T.H ∣ (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) then h.choose else 0

def branchSpace (l : Bool × 𝓞 L) : 𝓞 L := if l.1 then T.H + (T.m₀ : 𝓞 L) * l.2 else (T.m₀ : 𝓞 L) * l.2

def affineBranchValue (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : SampleDomain → 𝓞 L := fun o =>
  (if l.1 then T.U' β N' o else T.U β N' o) + l.2 * T.scaledDifferenceQuotient β N' o

def integerBranchValue (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : SampleDomain → ℤ := fun o =>
  integerRingEncoding L (T.affineBranchValue β N' l o)

def V (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : Fin 2 → SampleDomain → 𝓞 L :=
  ![T.U β N', fun o => T.U' β N' o - T.U β N' o]

end BranchCertificate

end Setup2

end ZeroEstimates.Field.Quantitative2
