/- Reading edition
Shows that adding Galois-conjugated reductions of a nondegenerate family A to independent
nondegenerate residues yields a nondegenerate joint family, assuming Pⁿ divides q or the
index type is trivial.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.M.ModularResidueCoupling
public import P.ZeroEstimates.G.GaloisFrameBijectivityModPrimePower

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.CommonLiftTranslation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nondegenerate_residue_add_shift (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] {κ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)]
    (hDvdOrSmall : (P : ℕ) ^ n ∣ q ∨ Fintype.card κ ≤ 1) (A : κ → SampleDomain → ResidueVector w.D q) (hA : Uniform2 fun o k => A k o)
    (E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 fun o i => E i o)
    (hIndepEA2 : Indep (fun o i => E i o) fun o k => A k o) :
    Uniform2 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E ((), i.2) o + w.evalOrZero P n (i.2 • lift2 (w.galoisConjugateBasis 1) (A i.1 o))) := by
  have hrd : ∀ (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L), w.evalOrZero P n (τ • a) =
      ((w.reduction_exists P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) a := by
    intro τ a
    rw [Setup2.evalOrZero, dif_pos hP]
    rfl
  rcases hDvdOrSmall with hDvdOrSmall | hcard
  ·
    let reductionHom : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) := fun τ =>
      (w.reduction_exists P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)
    have hb : Function.Bijective (evalBasisCoords (w.galoisConjugateBasis 1) reductionHom) := w.conjugate_reduction_bijective hP n
    let c : ZMod q →+* ZMod ((P : ℕ) ^ n) := ZMod.castHom hDvdOrSmall _
    let φ : (κ → ResidueVector w.D q) →+ (κ → ResidueVector w.D ((P : ℕ) ^ n)) :=
      { toFun := fun a k j => c (a k j)
        map_zero' := by
          funext k j
          simp
        map_add' := fun a b => by
          funext k j
          simp }
    have hφ : Function.Surjective φ := by
      intro y
      refine ⟨fun k j => (((y k j).val : ℕ) : ZMod q), funext fun k => funext fun j => ?_⟩
      show c _ = _
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hY : Uniform2 fun o => φ (fun k => A k o) := Uniform2.comp hA (uniform_fibers_surjective_add_hom φ hφ)
    have hR : Uniform2 fun o (i : κ × (L ≃ₐ[ℚ] L)) => w.evalOrZero P n (i.2 • lift2 (w.galoisConjugateBasis 1) (A i.1 o)) := by
      have h := nondegenerate_frame_of_bijective (w.galoisConjugateBasis 1) reductionHom hb hY
      convert h using 1
      funext o i
      rw [hrd, residue_integerLift_eq_sum]
      simp only [evalBasisCoords]
      refine Finset.sum_congr rfl fun j _ => ?_
      show _ = c (A i.1 o j) * _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    have hRA : determinedBy (fun o (i : κ × (L ≃ₐ[ℚ] L)) => w.evalOrZero P n (i.2 • lift2 (w.galoisConjugateBasis 1) (A i.1 o)))
        (fun o k => A k o) := by
      intro o o' h
      funext i
      have h1 := congrFun h i.1
      simp only at h1
      simp only [h1]
    have hRE := (Indep.mono hIndepEA2 (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self _) hRA).symm
    have key := (Indep.shearMatrix hR hRE fun e =>
      Equiv.addLeft (fun i : κ × (L ≃ₐ[ℚ] L) => e ((), i.2))).1
    convert key using 1
    funext o i
    simp only [Equiv.coe_addLeft, Pi.add_apply]
  · rcases isEmpty_or_nonempty κ with hκ | hNonzero
    ·
      refine ⟨⟨∅, by intro o o' _; exact funext fun i => isEmptyElim i.1⟩, fun c => ?_⟩
      have hc : Fintype.card (κ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨c, fun f => funext fun i => isEmptyElim i.1⟩
      have hConstEq : ∀ o, (fun i : κ × (L ≃ₐ[ℚ] L) =>
          E ((), i.2) o + w.evalOrZero P n (i.2 • lift2 (w.galoisConjugateBasis 1) (A i.1 o))) = c :=
        fun o => funext fun i => isEmptyElim i.1
      simp only [prob, hConstEq, Set.setOf_true, probReal_univ, hc]
      norm_num
    ·
      obtain ⟨uniqueInst⟩ := hNonzero
      have hsub : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp hcard
      let g : (κ → ResidueVector w.D q) → Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n) :=
        fun a i => w.evalOrZero P n (i.2 • lift2 (w.galoisConjugateBasis 1) (a uniqueInst))
      have key := (Indep.shearMatrix hE hIndepEA2 fun a => Equiv.addRight (g a)).1
      let e1 : Unit ≃ κ :=
        { toFun := fun _ => uniqueInst
          invFun := fun _ => ()
          left_inv := fun _ => rfl
          right_inv := fun k => Subsingleton.elim _ _ }
      let Φ : (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃ (κ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
        Equiv.arrowCongr (Equiv.prodCongr e1 (Equiv.refl _)) (Equiv.refl _)
      have hLocality := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv key Φ
      convert hLocality using 1
      funext o i
      obtain ⟨k, τ⟩ := i
      obtain rfl := Subsingleton.elim k uniqueInst
      rfl

end ZetaTheory.RealizationSystem.CommonLiftTranslation
