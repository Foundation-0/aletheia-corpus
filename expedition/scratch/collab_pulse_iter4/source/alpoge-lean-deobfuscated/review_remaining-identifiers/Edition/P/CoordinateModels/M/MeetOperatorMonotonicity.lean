/- Reading edition
Defines the swap-add automorphism of Γ×Γ, proves nonnegative scaling keeps nondegeneracy,
computes projections of combined meet terms, and shows the meet operation preserves the
level order.
-/

module

public import P.CoordinateModels.P.ProductLevelFunctionOrder
import P.PrimeCoordinates.I.IndependenceAndDeterminacy

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.LevelFunctionOrder
open MetricCone PrimeCoordinates EquivariantIndependence
variable {K : Type} [Field K] {W : EquivariantModel K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def changeCoordinates3 (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem symmetric_smul {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) (c : ℝ≥0) : EquivariantPolarFamily fun E => c • x E :=
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.outputNode E hE).smul c⟩

variable [W.IsDense] {x y : (SampleDomain → Γ) → W.M.F}
theorem projection_add_eq_meet_add_meet (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (c : ℝ≥0) (hx' : EquivariantPolarFamily (meet2 W c x))
    (hy' : EquivariantPolarFamily (meet2 W c y)) {E E' V V' : SampleDomain → Γ} (h : Uniform2 (pair2 (pair2 E E') (pair2 V V'))) :
    stabilizerProj (pair2 E V) ((x E' ⊞₂ c • partitionValue W fun ω => E ω + E' ω) ⊞₂
      (y V' ⊞₂ c • partitionValue W fun ω => V ω + V' ω)) = meet2 W c x E ⊞₂ meet2 W c y V := by
  have part : ∀ {A A' : SampleDomain → Γ} {z : (SampleDomain → Γ) → W.M.F}, EquivariantPolarFamily z → Uniform2 (pair2 A A') →
      (fun u => InFixedPolar u ∧ Invariant2 (pair2 A A') u) (z A' ⊞₂ c • partitionValue W fun ω => A ω + A' ω) :=
    fun {A A' z} hz u =>
      have t : Uniform2 (pair2 A' fun ω => A ω + A' ω) := u.comp (uniform_fibers_equiv (changeCoordinates3 Γ).toEquiv)
      ⟨inFixedPolar_box_of_nondegenerate hz (symmetric_smul partition_equivariant_polar c) t, ((eqv_product hz.eqv (symmetric_smul partition_equivariant_polar c).eqv).perm_apply_eq_of_fixes_torsion t).mono
        (determined_comp (fun p : Γ × Γ => (p.2, p.1 + p.2)) _)⟩
  have bound := dist_pair_proj_sq_le_of_indep h.linear_independent_of_cover (fst_factors_through_pair E E') (fst_factors_through_pair V V') (part hx h.toPaired).2
    (part hy h.snd).2 (part hx h.toPaired).1 (projected_shift_eq_of_pair hx.eqv c h.toPaired ▸ hx'.outputNode E h.toPaired.toPaired)
  rw [← projected_shift_eq_of_pair hx.eqv c h.toPaired, ← projected_shift_eq_of_pair hy.eqv c h.snd,
    (fixed_polar_iff_fixed_proj_eq_zero _).1 (hy'.outputNode V h.snd.toPaired)] at bound
  simpa using bound

theorem projectedComplement_mono (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (c : ℝ≥0) (hx' : EquivariantPolarFamily (meet2 W c x))
    (hy' : EquivariantPolarFamily (meet2 W c y)) (h : Le x y) : Le (meet2 W c x) (meet2 W c y) := fun E V hEV => by
  have F := symmetric_smul partition_equivariant_polar (W := W) (Γ := Γ) c
  obtain ⟨B, hB, ind⟩ := exists_nondegenerate_indep (Γ × Γ) hEV.1
  have all : Uniform2 (pair2 (pair2 E fun ω => (B ω).1) (pair2 V fun ω => (B ω).2)) :=
    nondegenerate_pair_of_reindex (nondegenerate_pair_iff.2 ⟨hEV, hB, ind.symm⟩ : Uniform2 (pair2 (pair2 E V) B))
  have hPairSumNondeg : Uniform2 (pair2 (pair2 (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2)
    (pair2 V fun ω => (B ω).2)) := all.pair_add_function_of_snd id
  have step := le_comp_addEquiv (changeCoordinates3 Γ) (product_mono hx F hy.eqv F.eqv h (partition_element_le_self.smul c)) _ _ all
  simp only [productLevelFunction, Function.comp_def, changeCoordinates3, AddEquiv.coe_mk, Equiv.coe_fn_mk] at step
  rw [← projection_add_eq_meet_add_meet hx hy c hx' hy' all, ← projection_add_eq_meet_add_meet hx hy c hx' hy' hPairSumNondeg, stabilizerProj_add_left]
  exact congrArg (stabilizerProj (pair2 E V)) step

end AuxiliaryTheory.CoordinateModels.LevelFunctionOrder
