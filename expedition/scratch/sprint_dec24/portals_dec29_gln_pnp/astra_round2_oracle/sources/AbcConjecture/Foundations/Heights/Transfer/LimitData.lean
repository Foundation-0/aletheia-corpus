module

public import AbcConjecture.Foundations.Heights.Transfer.Superadditivity
public import AbcConjecture.Foundations.Heights.Transfer.FlatCones

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone
namespace Setup
variable {R : Regime} (S : Setup R)
@[reducible] def data : LimData R where
  X := S.X
  g_box g x y := Subtype.ext (S.ultralimitSMul_box g x.1 y.1)
  g_smul g t x := Subtype.ext (S.ultralimitSMul_smul g t x.1)
  inner_smul_invariant g x y := S.inner_ultralimitSMul g x.1 y.1
  D := S.D
  D_nonneg := S.D_nonneg
  D_smul := S.D_smul
  D_g := S.D_g
  D_lowerSemicontinuous := S.D_lowerSemicontinuous
  bdd := S.bdd
  clip := S.clip
  clip_mem_bdd_two_mul a x := S.ultralimitClip_mem_bounded_of_tame a x.1 x.2
  clip_D_le := S.clip_D_le
  clip_nrm_le := S.clip_nrm_le
  clip_tendsto := S.tendsto_clip_atTop
  bdd_smul _ t _ h := Bdd.smul h t
  κ := S.κ
  κ_pos := S.κ_pos
  K := S.K
  K_flat := S.K_flat
  K_sub := S.K_sub
  K_g := S.K_g
  K_almostEq := S.K_almostEq
  K_shear := S.K_shear
  D_K := S.D_K
  B 𝔭 := (S.place 𝔭).B
  ν 𝔭 := (S.place 𝔭).ν
  auxiliaryFunction₃ 𝔭 := (S.place 𝔭).auxiliaryFunction₃
  ν_g _ g x h := (S.laws h).ν_g g x
  ν_lip _ x y h := (S.laws h).ν_lip x y
  ν_nrm _ x h := (S.laws h).ν_nrm x
  b_concave _ x h := (S.laws h).b_concave x
  b_base _ x h := (S.laws h).b_base x
  b_smul _ t x p h := (S.laws h).b_smul t x p
  b_g _ g x p h := (S.laws h).b_g g x p
  b_lip _ x y p q h := (S.laws h).b_lip x y p q
  inner_le_busemann _ x z h := (S.laws h).inner_le_busemann x z
  dist_ν_sq _ x p h := (S.laws h).dist_ν_sq x p
  col := S.col_places
  block_le := S.block_le
end Setup

end AbcFoundations.Heights
