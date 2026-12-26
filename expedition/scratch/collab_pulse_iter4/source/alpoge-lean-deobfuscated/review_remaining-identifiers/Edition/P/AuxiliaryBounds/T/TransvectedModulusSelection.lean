/- Reading edition
Computes residues mod s of transvected family coordinates via the cast of X minus W, then
shows the transvected family is nondegenerate and nearly matches a split lift with
controlled mismatch probability.
-/

module
public import P.AuxiliaryBounds.M.ModulusSwitchingAndTransvection
public import P.AuxiliaryBounds.D.DigitSpliceNondegeneracy
public import P.AuxiliaryBounds.S.SelectedFamilyNondegeneracy
public import P.AuxiliaryBounds.R.RestrictedNondegeneracy
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem transvected_val_mod_eq_cast (w : Setup2 L) {κ ν : Type} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (pos : κ → ν) {ω : ℕ} [NeZero ω] (W : κ → SampleDomain → ResidueVector w.D ω) {s : ℕ}
    (α : κ) (hs : s ∣ AlgNumbers (pos α)) (hSDvd : s ∣ ω) (o : SampleDomain) (j : w.D) :
    (transvectedFamily w X pos W α o j).val % s =
      (ZMod.castHom hSDvd (ZMod s) ((((X (pos α) o j).val : ℕ) : ZMod ω) - W α o j)).val := by
  have e1 : transvectedFamily w X pos W α o j = X (pos α) o j - ((((W α o j).val : ℕ)) : ZMod (AlgNumbers (pos α))) := by
    simp [transvectedFamily, shiftByElement, coordReduce, repr_integerLift, sub_eq_add_neg]
  have key : ∀ {Q : ℕ} [NeZero Q] (h : s ∣ Q) (y : ZMod Q), y.val % s = (ZMod.castHom h (ZMod s) y).val := by
    intro Q _ h y
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [e1, key hs]
  congr 1
  simp only [map_sub, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val]

theorem transvected_family_nondegenerate_and_close (w : Setup2 L) {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (pos hConstants2 : κ → ν)
    (hpos : Function.Injective pos) (hft : Function.Injective hConstants2) (hdisj : ∀ α β, pos α ≠ hConstants2 β) (s : ℕ)
    (hs : ∀ α, s ∣ AlgNumbers (pos α) ∧ s ∣ AlgNumbers (hConstants2 α)) [∀ α, NeZero (AlgNumbers (pos α) / s)] (ω : ℕ) [NeZero ω]
    (W : κ → SampleDomain → ResidueVector w.D ω) (hJointNondeg4 : Uniform2 (fun o => ((fun γ => X γ o), (fun α => W α o)))) (hSDvd : s ∣ ω) :
    ∃ (X₀ : ∀ α, SampleDomain → ResidueVector w.D (AlgNumbers (hConstants2 α))) (Z : ∀ α, SampleDomain → ResidueVector w.D (AlgNumbers (pos α) / s)),
      Uniform2 (fun o => ((fun γ => X γ o), fun α => X₀ α o)) ∧
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S →
        Uniform2 (fun o => ((fun α => selectFamily w S X₀ (transvectedFamily w X pos W) α o), Z α₀ o))) ∧
      (∀ S : Finset κ, Uniform2 (fun o α => selectFamily w S X₀ (transvectedFamily w X pos W) α o)) ∧
      ∀ α, prob (fun o => w.galoisIntegerLift 1 (transvectedFamily w X pos W α) o ≠ w.galoisIntegerLift 1 (X₀ α) o + (s : 𝓞 L) * w.galoisIntegerLift 1 (Z α) o) ≤
        Fintype.card w.D * (AlgNumbers (hConstants2 α) : ℝ) / AlgNumbers (pos α) := by
  classical
  have hQuotientNeZero : ∀ α, NeZero (AlgNumbers (hConstants2 α) / s) := fun α => ⟨by
    have h1 := (hs α).2
    have hq : 0 < AlgNumbers (hConstants2 α) := Nat.pos_of_ne_zero (NeZero.ne _)
    have hs' : 0 < s := Nat.pos_of_ne_zero (by
      rintro rfl
      exact (NeZero.ne (AlgNumbers (hConstants2 α))) (zero_dvd_iff.mp h1))
    exact (Nat.div_pos (Nat.le_of_dvd hq h1) hs').ne'⟩
  have hXWComponents := (nondegenerate_pair_iff (E := fun o γ => X γ o) (E' := fun o α => W α o)).mp hJointNondeg4
  obtain ⟨hXNondeg, hWNondeg, hXWIndep⟩ := hXWComponents
  obtain ⟨auxFamily, hAuxFamilyNondeg, hAuxFamilyIndep⟩ := exists_nondegenerate_indep (∀ α, ResidueVector w.D (AlgNumbers (hConstants2 α) / s))
    (Z := pair2 (fun o γ => X γ o) (fun o α => W α o)) hJointNondeg4.1
  have hAuxIndepX : Indep auxFamily (fun o γ => X γ o) := hAuxFamilyIndep.mono (factors_through_self _) (fst_factors_through_pair _ _)
  have hAuxIndepW : Indep auxFamily (fun o α => W α o) := hAuxFamilyIndep.mono (factors_through_self _) (snd_factors_through_pair _ _)
  have hXPosNondeg : Uniform2 (fun o α => X (pos α) o) := Restrict2.nondegenerate_comp_injective AlgNumbers pos hpos X hXNondeg
  have hXPosDeterminedByX : determinedBy (fun o α => X (pos α) o) (fun o γ => X γ o) := fun o o' h =>
    funext fun α => congrFun h (pos α)
  have hXPosAuxPairNondeg : Uniform2 (pair2 (fun o α => X (pos α) o) auxFamily) :=
    nondegenerate_pair_iff.mpr ⟨hXPosNondeg, hAuxFamilyNondeg, (hAuxIndepX.mono (factors_through_self _) hXPosDeterminedByX).symm⟩
  have hAuxXPairIndepW : Indep (pair2 auxFamily (fun o γ => X γ o)) (fun o α => W α o) := (Indep.box_assoc2 hAuxFamilyIndep hXWIndep).1
  have hXPosAuxPairIndepW : Indep (pair2 (fun o α => X (pos α) o) auxFamily) (fun o α => W α o) :=
    hAuxXPairIndepW.mono (fun o o' h => by
      simp only [pair2, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun α => congrFun h.2 (pos α), h.1⟩) (factors_through_self _)
  have hTR : Uniform2 (pair2 (fun o α => transvectedFamily w X pos W α o) auxFamily) := by
    have := (Indep.shearMatrix hXPosAuxPairNondeg hXPosAuxPairIndepW (fun v => Equiv.prodCongr
      (Equiv.addRight (fun α => coordReduce (w.galoisConjugateBasis 1) (AlgNumbers (pos α)) (-(lift2 (w.galoisConjugateBasis 1) (v α))))) (Equiv.refl _))).1
    exact this
  obtain ⟨hTFamilyNondeg, -, hTRIndep⟩ := nondegenerate_pair_iff.mp hTR
  have hXZ : Uniform2 (pair2 (fun o α => (splitLowDigits s (transvectedFamily w X pos W α o) (auxFamily o α) : ResidueVector w.D (AlgNumbers (hConstants2 α))))
      (fun o α => (splitHighDigits s (transvectedFamily w X pos W α o) (auxFamily o α) : ResidueVector w.D (AlgNumbers (pos α) / s)))) :=
    Restrict2.nondegenerate_splice_pair s (fun α => AlgNumbers (pos α)) (fun α => AlgNumbers (hConstants2 α)) hs
      (T := transvectedFamily w X pos W) (R := fun α o => auxFamily o α) hTR
  have hFinitePairNondeg : ∀ S : Finset κ, Uniform2 (pair2 (fun o (a : {α // α ∈ S}) => transvectedFamily w X pos W a o)
      (pair2 (fun o (a : {α // α ∉ S}) => (splitLowDigits s (transvectedFamily w X pos W a o) (auxFamily o a) : ResidueVector w.D (AlgNumbers (hConstants2 a))))
        (fun o (a : {α // α ∉ S}) =>
          (splitHighDigits s (transvectedFamily w X pos W a o) (auxFamily o a) : ResidueVector w.D (AlgNumbers (pos a) / s))))) := by
    intro S
    have hP : Uniform2 (pair2 (fun o (a : {α // α ∈ S}) => transvectedFamily w X pos W a o)
        (pair2 (fun o (a : {α // α ∉ S}) => transvectedFamily w X pos W a o) (fun o (a : {α // α ∉ S}) => auxFamily o a))) := by
      let p : ((∀ α, ResidueVector w.D (AlgNumbers (pos α))) × (∀ α, ResidueVector w.D (AlgNumbers (hConstants2 α) / s))) →+
          ((∀ a : {α // α ∈ S}, ResidueVector w.D (AlgNumbers (pos a))) × ((∀ a : {α // α ∉ S}, ResidueVector w.D (AlgNumbers (pos a))) ×
            (∀ a : {α // α ∉ S}, ResidueVector w.D (AlgNumbers (hConstants2 a) / s)))) :=
        { toFun := fun y => (fun a => y.1 a, (fun a => y.1 a, fun a => y.2 a)), map_zero' := rfl,
          map_add' := fun _ _ => rfl }
      have hp : Function.Surjective p := by
        intro z
        refine ⟨(fun α => if h : α ∈ S then z.1 ⟨α, h⟩ else z.2.1 ⟨α, h⟩,
          fun α => if h : α ∈ S then 0 else z.2.2 ⟨α, h⟩), ?_⟩
        refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
        · simp [p, a.2]
        · simp [p, a.2]
        · simp [p, a.2]
      have := hTR.comp (uniform_fibers_surjective_add_hom p hp)
      exact this
    exact Restrict2.nondegenerate_splice_pair_with_aux s (fun a : {α // α ∉ S} => AlgNumbers (pos a)) (fun a => AlgNumbers (hConstants2 a))
      (fun a => hs a) (T := fun a o => transvectedFamily w X pos W a o) (R := fun a o => auxFamily o a) _ hP
  refine ⟨fun α o => splitLowDigits s (transvectedFamily w X pos W α o) (auxFamily o α),
    fun α o => splitHighDigits s (transvectedFamily w X pos W α o) (auxFamily o α), ?_, ?_, ?_, ?_⟩
  ·
    have hWRNondeg : Uniform2 (pair2 (fun o α => W α o) auxFamily) := nondegenerate_pair_iff.mpr ⟨hWNondeg, hAuxFamilyNondeg, hAuxIndepW.symm⟩
    have hWRIndepX : Indep (pair2 (fun o α => W α o) auxFamily) (fun o γ => X γ o) := by
      have h1 : Indep auxFamily (pair2 (fun o α => W α o) (fun o γ => X γ o)) :=
        hAuxFamilyIndep.mono (factors_through_self _) (fun o o' h => by
          simp only [pair2, Prod.mk.injEq] at h ⊢
          exact ⟨h.2, h.1⟩)
      exact (Indep.box_assoc2 h1 hXWIndep.symm).1.mono (fun o o' h => by
        simp only [pair2, Prod.mk.injEq] at h ⊢
        exact ⟨h.2, h.1⟩) (factors_through_self _)
    have hProdCongrIndep := (Indep.shearMatrix hWRNondeg hWRIndepX (fun x => Equiv.prodCongr
      (Equiv.subLeft (fun α j => ((((x (pos α) j).val : ℕ)) : ZMod ω))) (Equiv.refl _))).2
    have hind : Indep (fun o γ => X γ o)
        (fun o α => (splitLowDigits s (transvectedFamily w X pos W α o) (auxFamily o α) : ResidueVector w.D (AlgNumbers (hConstants2 α)))) := by
      refine (hProdCongrIndep.mono ?_ (factors_through_self _)).symm
      intro o o' h
      simp only [pair2, Equiv.prodCongr_apply, Prod.map, Equiv.subLeft_apply, Equiv.refl_apply,
        Prod.mk.injEq] at h
      funext α j
      have h1 : ((((X (pos α) o j).val : ℕ)) : ZMod ω) - W α o j =
          ((((X (pos α) o' j).val : ℕ)) : ZMod ω) - W α o' j := congrFun (congrFun h.1 α) j
      simp only [splitLowDigits]
      rw [transvected_val_mod_eq_cast w X pos W α (hs α).1 hSDvd o j, transvected_val_mod_eq_cast w X pos W α (hs α).1 hSDvd o' j, h1, h.2]
    exact nondegenerate_pair_iff.mpr ⟨hXNondeg, nondegenerate_fst_of_pair hXZ, hind⟩
  · intro S α₀ hα₀
    have hV := hFinitePairNondeg S
    let q : ((∀ a : {α // α ∈ S}, ResidueVector w.D (AlgNumbers (pos a))) × ((∀ a : {α // α ∉ S}, ResidueVector w.D (AlgNumbers (hConstants2 a))) ×
        (∀ a : {α // α ∉ S}, ResidueVector w.D (AlgNumbers (pos a) / s)))) →+
        (((∀ a : {α // α ∈ S}, ResidueVector w.D (AlgNumbers (pos a))) × (∀ a : {α // α ∉ S}, ResidueVector w.D (AlgNumbers (hConstants2 a)))) ×
          ResidueVector w.D (AlgNumbers (pos α₀) / s)) :=
      { toFun := fun y => ((y.1, y.2.1), y.2.2 ⟨α₀, hα₀⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hq : Function.Surjective q := fun z =>
      ⟨(z.1.1, (z.1.2, Pi.single (⟨α₀, hα₀⟩ : {α // α ∉ S}) z.2)), by simp [q]⟩
    have h2 := hV.comp (uniform_fibers_surjective_add_hom q hq)
    exact Restrict2.nondegenerate_selectFamily_pair w S (fun α o => splitLowDigits s (transvectedFamily w X pos W α o) (auxFamily o α))
      (transvectedFamily w X pos W) (fun o => splitHighDigits s (transvectedFamily w X pos W α₀ o) (auxFamily o α₀)) h2
  · intro S
    have hV := hFinitePairNondeg S
    let q : ((∀ a : {α // α ∈ S}, ResidueVector w.D (AlgNumbers (pos a))) × ((∀ a : {α // α ∉ S}, ResidueVector w.D (AlgNumbers (hConstants2 a))) ×
        (∀ a : {α // α ∉ S}, ResidueVector w.D (AlgNumbers (pos a) / s)))) →+
        ((∀ a : {α // α ∈ S}, ResidueVector w.D (AlgNumbers (pos a))) × (∀ a : {α // α ∉ S}, ResidueVector w.D (AlgNumbers (hConstants2 a)))) :=
      { toFun := fun y => (y.1, y.2.1), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hq : Function.Surjective q := fun z => ⟨(z.1, (z.2, 0)), rfl⟩
    have h2 := hV.comp (uniform_fibers_surjective_add_hom q hq)
    exact Restrict2.nondegenerate_selectFamily w S (fun α o => splitLowDigits s (transvectedFamily w X pos W α o) (auxFamily o α))
      (transvectedFamily w X pos W) h2
  · intro α
    have hTNondeg : Uniform2 (transvectedFamily w X pos W α) := (nondegenerate_family_iff.mp hTFamilyNondeg).1 α
    have hRadiusNondeg : Uniform2 (fun o => auxFamily o α) := (nondegenerate_family_iff (E := fun α o => auxFamily o α)).mp hAuxFamilyNondeg |>.1 α
    have hTIndepRadius : Indep (transvectedFamily w X pos W α) (fun o => auxFamily o α) :=
      hTRIndep.mono (fun o o' h => congrFun h α) (fun o o' h => congrFun h α)
    exact prob_splitDigits_lift_ne_le (w.galoisConjugateBasis 1) (hs α).1 (hs α).2 hTNondeg hRadiusNondeg hTIndepRadius

end ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection2
