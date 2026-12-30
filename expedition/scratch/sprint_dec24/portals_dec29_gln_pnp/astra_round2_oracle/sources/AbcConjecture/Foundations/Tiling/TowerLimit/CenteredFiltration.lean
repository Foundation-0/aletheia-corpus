module

public import AbcConjecture.Foundations.Models.FiltrationModel
import AbcConjecture.Foundations.Preliminaries.Filtrations.JointLaws

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace AbcFoundations.Tiling.TowerLimitPassage
universe u

variable {N : Type} [Alphabet N] [DecidableEq N] {I : Finset N} {x : LeveledPartitionParty N}

private theorem ent_nonneg (I : Finset N) (Y : Var N) : 0 ≤ ent I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

private theorem entropyInner_self_nonneg (I : Finset N) (x : LeveledPartitionParty N) : 0 ≤ LeveledPartitionParty.entropyInner I x x :=
  intervalIntegral.integral_nonneg (ent_nonneg _ _) fun _ _ => mul_self_nonneg _

omit [DecidableEq N] in
private theorem oneChain_self (h : x.IsOn I) : LeveledPartitionParty.OneChain I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun e => sup_le_sup_right (h.mono e) _) fun e => sup_le_sup_right (h.mono e) _⟩

theorem mean_eq_zero {K : Type} [Field K] {M : FiniteLengthSystem.{u} K} {Q : LeveledPartitionParty N → Prop} {F : LeveledPartitionParty N → M.F}
    (h : ChainNormal Q F) (hx : Q x) (hI : x.IsOn I) : (F x).mean = 0 := by
  set p := √(LeveledPartitionParty.entropyInner I x x)
  have sq : p ^ 2 = LeveledPartitionParty.entropyInner I x x := Real.sq_sqrt (entropyInner_self_nonneg I x)
  have law : (F x).law = (gaussianReal 0 1).map fun z => p * z := Fil.law_unique _ fun a => by
    have corner := h I x x hx hx (oneChain_self hI) p p 0 sq (by rw [← sq, pow_two]) (by simp [sq]) a a
    have quad : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} = {z | a ≤ p * z} ×ˢ Set.univ := by
      ext
      simp
    rw [inf_idem, normalCorner, quad, measureReal_prod_prod, probReal_univ, mul_one] at corner
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, FiniteLengthSystem.val_eq_length, corner]
    rfl
  rw [Fil.mean, law, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal, mul_zero]

end AbcFoundations.Tiling.TowerLimitPassage
