module

public import AbcConjecture.Foundations.HadamardValuedLattices.Subquotients
public import AbcConjecture.Foundations.HadamardValuedLattices.Subquotients.KroneckerProduct

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AbcFoundations.Tiling.IntrinsicWords
open PP PP.Sub TateTwistSubquotients
variable {M : Len.{0} ℚ} {A B : M.toPP.Sub Unit} {h : B ≤ A} {hfin : M.rel A B ≠ ∞}
  {ι κ : Type} [Fintype ι] [Fintype κ]

def above (T : (M.sq A B h hfin).Sub ι) : M.toPP.Sub ι := (up ι).symm (Len.lift T)

def read (h : B ≤ A) (hfin : M.rel A B ≠ ∞) (ι : Type) [Fintype ι] : M.toPP.Sub ι →o (M.sq A B h hfin).Sub ι where
  toFun S := Len.res h hfin (up ι S)
  monotone' _ _ l := Len.res_mono ((up ι).monotone l)

theorem up_above (T : (M.sq A B h hfin).Sub ι) : up ι (above T) = Len.lift T := (up ι).apply_symm_apply _
theorem above_injective : Function.Injective (above : (M.sq A B h hfin).Sub ι → M.toPP.Sub ι) :=
  (up ι).symm.injective.comp Len.lift_injective
theorem above_inf (S T : (M.sq A B h hfin).Sub ι) : above (S ⊓ T) = above S ⊓ above T :=
  (congrArg (up ι).symm (Len.lift_inf S T)).trans ((up ι).symm.map_inf _ _)
theorem above_sup (S T : (M.sq A B h hfin).Sub ι) : above (S ⊔ T) = above S ⊔ above T :=
  (congrArg (up ι).symm (Len.lift_sup S T)).trans ((up ι).symm.map_sup _ _)
theorem above_top : above (⊤ : (M.sq A B h hfin).Sub ι) = A.pow ι :=
  (up ι).symm_apply_eq.2 (Len.lift_top.trans (up_pow A).symm)
theorem above_bot : above (⊥ : (M.sq A B h hfin).Sub ι) = B.pow ι :=
  (up ι).symm_apply_eq.2 (Len.lift_bot.trans (up_pow B).symm)
theorem above_map (t : Matrix κ ι ℚ) (S : (M.sq A B h hfin).Sub ι) :
    above (S.map t : (M.sq A B h hfin).Sub κ) = (above S).map t ⊔ B.pow κ :=
  (up κ).symm_apply_eq.2 <| (Len.lift_map t S).trans <| by rw [OrderIso.map_sup, up_map, up_pow, up_above]
theorem above_comap (t : Matrix κ ι ℚ) (S : (M.sq A B h hfin).Sub κ) :
    above (S.comap t : (M.sq A B h hfin).Sub ι) = (above S).comap t ⊓ A.pow ι :=
  (up ι).symm_apply_eq.2 <| (Len.lift_comap t S).trans <| by rw [OrderIso.map_inf, up_comap, up_pow, up_above]
theorem pow_le_above (T : (M.sq A B h hfin).Sub ι) : B.pow ι ≤ above T :=
  above_bot.ge.trans ((up ι).symm.monotone (Len.lift_le.2 bot_le))
theorem above_le_pow (T : (M.sq A B h hfin).Sub ι) : above T ≤ A.pow ι :=
  ((up ι).symm.monotone (Len.lift_le.2 le_top)).trans above_top.le
theorem rel_above (S T : (M.sq A B h hfin).Sub ι) : (M.sq A B h hfin).rel S T = M.rel (above S) (above T) := by
  rw [Len.rel_sq, ← up_above, ← up_above, rel_up]

theorem above_read {S : M.toPP.Sub ι} (h₁ : B.pow ι ≤ S) (h₂ : S ≤ A.pow ι) : above (read h hfin ι S) = S :=
  (up ι).symm_apply_eq.2 <| (Len.lift_res _).trans <| by
    rw [← up_pow, ← up_pow, ← OrderIso.map_inf, ← OrderIso.map_sup, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem read_above (T : (M.sq A B h hfin).Sub ι) : read h hfin ι (above T) = T :=
  above_injective (above_read (pow_le_above T) (above_le_pow T))
theorem read_eq {S : M.toPP.Sub ι} {T : (M.sq A B h hfin).Sub ι} (e : above T = S) : read h hfin ι S = T :=
  e ▸ read_above T

end AbcFoundations.Tiling.IntrinsicWords
