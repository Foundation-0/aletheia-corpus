module

public import AbcConjecture.Foundations.HadamardValuedLattices.Subquotients
public import AbcConjecture.Foundations.HadamardValuedLattices.Subquotients.InducedLengths
public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGradings

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.TateTwistSubquotients
universe u
open PP PP.Sub FiniteLengthSystem
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section Subq
variable {b a : M.Sub Unit} {h : b ≤ a}

def above (T : (M.subquotientSystem b a h).Sub ι) : M.Sub ι := (up ι).symm (Len.lift T)

theorem up_above (T : (M.subquotientSystem b a h).Sub ι) : up ι (above T) = Len.lift T := (up ι).apply_symm_apply _
theorem above_le {S T : (M.subquotientSystem b a h).Sub ι} : above S ≤ above T ↔ S ≤ T := (up ι).symm.le_iff_le.trans Len.lift_le
theorem above_injective : Function.Injective (above : (M.subquotientSystem b a h).Sub ι → M.Sub ι) :=
  fun _ _ e => le_antisymm (above_le.1 e.le) (above_le.1 e.ge)
theorem above_subquotientRestrict (S : M.Sub ι) : above (subquotientRestrict h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (up ι).symm_apply_eq.2 (sqLift_sqRes_up h S)
theorem above_inf (S T : (M.subquotientSystem b a h).Sub ι) : above (S ⊓ T) = above S ⊓ above T :=
  (congrArg (up ι).symm (Len.lift_inf S T)).trans ((up ι).symm.map_inf _ _)
theorem above_sup (S T : (M.subquotientSystem b a h).Sub ι) : above (S ⊔ T) = above S ⊔ above T :=
  (congrArg (up ι).symm (Len.lift_sup S T)).trans ((up ι).symm.map_sup _ _)
theorem above_map (t : Matrix κ ι R) (S : (M.subquotientSystem b a h).Sub ι) :
    above (S.map t : (M.subquotientSystem b a h).Sub κ) = (above S).map t ⊔ b.pow κ :=
  (up κ).symm_apply_eq.2 <| (Len.lift_map t S).trans <| by rw [OrderIso.map_sup, up_map, up_pow, up_above]
theorem mem_above {T : (M.subquotientSystem b a h).Sub ι} {x} : x ∈ (above T).1 ↔ (fun p => x p.1) ∈ (Len.lift T).1 :=
  mem_rename_symm
theorem pow_le_above (T : (M.subquotientSystem b a h).Sub ι) : b.pow ι ≤ above T :=
  (up ι).le_iff_le.1 (by rw [up_pow, up_above]; exact rows_le_sqLift T)
theorem above_le_pow (T : (M.subquotientSystem b a h).Sub ι) : above T ≤ a.pow ι :=
  (up ι).le_iff_le.1 (by rw [up_pow, up_above]; exact sqLift_le_rows T)
theorem above_subquotientRestrict_of_le {S : M.Sub ι} (h₁ : b.pow ι ≤ S) (h₂ : S ≤ a.pow ι) : above (subquotientRestrict h ι S) = S := by
  rw [above_subquotientRestrict, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem subquotientRestrict_above (T : (M.subquotientSystem b a h).Sub ι) : subquotientRestrict h ι (above T) = T :=
  above_injective (above_subquotientRestrict_of_le (pow_le_above T) (above_le_pow T))

theorem above_subquotientRestrict_icc (c : Set.Icc b a) : above (subquotientRestrict h Unit c.1) = c.1 :=
  above_subquotientRestrict_of_le ((pow_unit b).le.trans c.2.1) (c.2.2.trans (pow_unit a).ge)

theorem subquotientRestrict_icc_le {c d : Set.Icc b a} : subquotientRestrict h Unit c.1 ≤ subquotientRestrict h Unit d.1 ↔ c ≤ d := by
  rw [← above_le, above_subquotientRestrict_icc, above_subquotientRestrict_icc, Subtype.coe_le_coe]

def iccIso (h : b ≤ a) : Set.Icc b a ≃o (M.subquotientSystem b a h).Sub Unit where
  toFun c := subquotientRestrict h Unit c.1
  invFun T := ⟨above T, (pow_unit b).ge.trans (pow_le_above T), (above_le_pow T).trans (pow_unit a).le⟩
  left_inv c := Subtype.ext (above_subquotientRestrict_icc c)
  right_inv := subquotientRestrict_above
  map_rel_iff' := subquotientRestrict_icc_le

theorem val_iccIso [Fact (b ≤ a)] (c : Set.Icc b a) : val (iccIso h c) = val c := by
  refine (length_subquotientRestrict h c.1).trans ?_
  rw [pow_unit, pow_unit, inf_eq_left.2 c.2.2, inf_eq_right.2 c.2.1]
  rfl

theorem iccIso_resMap [Fact (b ≤ a)] (S : M.Sub Unit) : iccIso h (Fil.resMap b a S) = subquotientRestrict h Unit S := by
  refine above_injective ((above_subquotientRestrict (S ⊓ a ⊔ b)).trans ?_)
  rw [above_subquotientRestrict, pow_unit, pow_unit, inf_eq_left.2 (sup_le inf_le_right h), sup_assoc, sup_idem]

theorem subquotientFiltration_eq [Fact (b ≤ a)] (x : M.F) : subquotientFiltration h x =
    Fil.mapVal ⟨iccIso h, (iccIso h).monotone⟩ val_iccIso (iccIso h).map_top (Fil.res b a x) :=
  Fil.ext (funext fun c => (iccIso_resMap (x.step c)).symm)
end Subq

end AbcFoundations.TateTwistSubquotients
