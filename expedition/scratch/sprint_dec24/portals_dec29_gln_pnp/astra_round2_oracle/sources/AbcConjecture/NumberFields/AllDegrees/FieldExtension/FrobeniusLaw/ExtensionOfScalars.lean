import AbcConjecture.NumberFields.AllDegrees.FieldExtension.FrobeniusLaw.RestrictionOfScalars
import AbcConjecture.Foundations.HadamardValuedLattices.BaseChange
import AbcConjecture.Foundations.HadamardValuedLattices.ScalarExtension.ExtendedSystem

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations

theorem leftMulMatrix_basis_map {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def baseChangeHom {M : FiniteLengthSystem.{0} K} {N : FiniteLengthSystem.{0} K'} (B : FiniteLengthSystem.BaseChange M N) (ι : Type) [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem baseChange_rel_app {M : FiniteLengthSystem.{0} K} {N : FiniteLengthSystem.{0} K'} (B : FiniteLengthSystem.BaseChange M N) {ι : Type} [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [FiniteLengthSystem.rel_eq_ofReal, ValLat.rel, FiniteLengthSystem.val_eq_length, ← InfHomClass.map_inf, B.length_app]

variable [Algebra.IsAlgebraic K K']

theorem carrier_baseChange (A : LeveledPartitionPartyModel K) {N : FiniteLengthSystem.{0} K'} (B : FiniteLengthSystem.BaseChange A.M N)
    {b : FiniteLengthSystem.Act (GG Name) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.Carrier N (baseChangeHom B Unit) b where
  lg := B.length_app Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.length_app Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (LeveledPartitionParty.addList (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem baseChange_length_map_frobenius [Fintype K] {M : FiniteLengthSystem.{0} K} {N : FiniteLengthSystem.{0} K'} (B : FiniteLengthSystem.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    FiniteLengthSystem.lg (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) = FiniteLengthSystem.lg (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := ScalarExt.exists_field t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (ScalarExt.card_pos b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [leftMulMatrix_basis_map]

theorem exists_frobeniusReduction [Fintype K] {A : LeveledPartitionPartyModel ℚ} {T : Closed} {b : Bars A.M T} (r : Reduction A b K) :
    ∃ r' : Reduction A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : A.M.Sub ι),
      FiniteLengthSystem.lg (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        FiniteLengthSystem.lg (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exists_baseChange' (K' := K')
  obtain ⟨a, ha⟩ := B.exists_act ⟨r.res.act, r.res.act_length⟩
  refine ⟨{ res := (carrier_baseChange r.res B fun g => ha g Unit).model
            red := (baseChangeHom B _).comp r.red
            reduction_length := fun S => (B.length_app _ _).trans (r.reduction_length S)
            red_F := fun x c hx => congrArg (B.app Unit) (r.red_F x c hx)
            red_act := fun g ι _ S => (congrArg (B.app ι) (r.red_act g ι S)).trans (ha g ι _).symm
            red_oplus := fun S S' => (congrArg (B.app _) (r.red_oplus S S')).trans (B.app_oplus _ _)
            red_map := fun t S => ?_ }, fun t S => baseChange_length_map_frobenius B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.red_map t S
  have e := B.app_map (intCastMatrix₂ K t) (r.red S)
  rw [castMatrix_map_algebraMap] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((baseChange_rel_app B _ _).trans_le rel)⟩

end AbcNumberFields.DegreeFree
