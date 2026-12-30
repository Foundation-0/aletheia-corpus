import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

variable {g : ℕ} {p q : Type} [DecidableEq q]

private lemma polM_blockDiagonal (Hp : p → p → MvPolynomial (NN g × NN g) ℝ) (J : Mat g ℝ) :
    polM (fun a b : p × q => if a.2 = b.2 then Hp a.1 b.1 else 0) J =
      blockDiagonal fun _ : q => polM Hp J := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [polM, blockDiagonal_apply]
  · simp [polM, blockDiagonal_apply, h]

private lemma matrixDeriv_blockDiagonal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Matrix p p ℝ) (x w : E) :
    entrywiseDirectionalDeriv ℝ (fun y => blockDiagonal fun _ : q => F y) x w = blockDiagonal fun _ : q => entrywiseDirectionalDeriv ℝ F x w := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [entrywiseDirectionalDeriv, blockDiagonal_apply]
  · simp [entrywiseDirectionalDeriv, blockDiagonal_apply, h]

private lemma blockDiagonal_const_eq_kronecker (M : Matrix p p ℝ) :
    (blockDiagonal fun _ : q => M) = kroneckerMap (fun x y => x * y) M (1 : Matrix q q ℝ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [blockDiagonal_apply, kroneckerMap_apply]
  · simp [blockDiagonal_apply, kroneckerMap_apply, one_apply, h]

theorem blockDiagonalHodgeRep_holds : BlockDiagonalHodgeRep := by
  intro g p q _ _ _ _ R
  refine ⟨{ ρ := { toFun := fun γ => blockDiagonal fun _ : q => R.ρ γ
                   map_one' := by simp only [map_one]; exact blockDiagonal_one
                   map_mul' := fun a b => by simp only [map_mul]; exact blockDiagonal_mul _ _ }
            dρ := { toFun := fun a => blockDiagonal fun _ : q => R.dρ a
                    map_add' := fun a b => by simp only [map_add]; exact blockDiagonal_add _ _
                    map_smul' := fun c a => by
                      simp only [map_smul, RingHom.id_apply]; exact blockDiagonal_smul c (fun _ : q => R.dρ a) }
            Hp := fun a b => if a.2 = b.2 then R.Hp a.1 b.1 else 0
            pos := ?_, inv := ?_, der := ?_ }, fun γ => rfl, fun a => rfl⟩
  · intro v hv
    rw [polM_blockDiagonal, blockDiagonal_const_eq_kronecker]
    exact (R.pos v hv).kronecker PosDef.one
  · intro γ v hv
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [polM_blockDiagonal, polM_blockDiagonal, blockDiagonal_map _ _ (Int.cast_zero),
      blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, R.inv γ v hv]
  · intro v hv w
    simp only [polM_blockDiagonal, LinearMap.coe_mk, AddHom.coe_mk]
    rw [matrixDeriv_blockDiagonal, ← blockDiagonal_mul, R.der v hv w]

end SiegelZilberPink.AxSchanuelOnArc
