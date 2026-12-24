/- Reading edition
Establishes identities for matrix-generated submodules and block expressions and gives a
lattice membership criterion using volume bounds for joins with shifted units.
-/

module
public import P.Analytic.S.SingleModuleReexportI
public import P.Auxiliary.P.PowersOfSubspacesRelativeDimension

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem mapVector_const_eq_map_smul_one (q : R) (U : M.Sub Unit) : U.mapVector (fun _ : Unit => q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  show U.map _ = _
  congr 1
  ext
  simp
theorem mapVector_one (U : M.Sub Unit) : U.mapVector (fun _ : Unit => 1) = U := by rw [mapVector_const_eq_map_smul_one, one_smul, map_one2]
theorem span_bool_eq_sup (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    columnImageSpan v U = (U false).mapVector (fun j => v j false) ⊔ (U true).mapVector fun j => v j true := by
  simp only [columnImageSpan, Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, sup_comm]
theorem span_one_unit (U : M.Sub Unit) : columnImageSpan (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [columnImageSpan] using mapVector_one U
theorem columnSpan_fromCols (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    columnImageSpan (fromCols v v') (Sum.elim U U') = columnImageSpan v U ⊔ columnImageSpan v' U' := by
  rw [columnImageSpan, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem span_one_eq_pow [DecidableEq ρ] (U : M.Sub Unit) : columnImageSpan (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_vectorImage.1 hx
    refine mem_step_iff_fixed.2 fun j => ?_
    rcases eq_or_ne j i with rfl | h
    · simpa using hw
    · convert U.1.zero_mem using 1
      funext
      simp [h]
  · have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Finset.sum_apply, Matrix.one_apply]
    exact e ▸ Submodule.sum_mem _ fun i _ =>
      Finset.le_sup (f := fun i => mapVector (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i)
        (mem_vectorImage.2 ⟨x i, mem_step_iff_fixed.1 hx i, rfl⟩)
end SubmoduleModel.Sub

theorem BlockExpr.exists_eval_of_generator_substitution {R : Type} [CommRing R] {A B : Type} {M : SubmoduleModel.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : BlockExpr R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : BlockExpr R A ι) :
    ∃ e' : BlockExpr R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | blockSum _ _ ih₁ ih₂ =>
    exact ⟨.blockSum ih₁.choose ih₂.choose, by simp only [BlockExpr.eval, ih₁.choose_spec, ih₂.choose_spec]⟩
  | map t ht _ ih => exact ⟨.map t ht ih.choose, by simp only [BlockExpr.eval, ih.choose_spec]⟩
  | infComap t _ _ ih₁ ih₂ =>
    exact ⟨.infComap t ih₁.choose ih₂.choose,
      by simp only [BlockExpr.eval, ih₁.choose_spec, ih₂.choose_spec]⟩

theorem BlockExpr.exists_bounded_sup {R : Type} [CommRing R] {A : Type} {M : SubmoduleModel.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : BlockExpr R A Unit, e.eval U = U a ⊔ U b := by
  have hFromColsOneProp : IsRightInvertible (Matrix.fromCols (1 : Matrix Unit Unit R) (1 : Matrix Unit Unit R)) :=
    ⟨Matrix.fromRows (1 : Matrix Unit Unit R) (0 : Matrix Unit Unit R),
      fun _ _ => by simp [Matrix.fromCols_mul_fromRows]⟩
  refine ⟨.map _ hFromColsOneProp
     (BlockExpr.blockSum (ι := Unit) (κ := Unit) (.gen a) (.gen b)), ?_⟩
  simp only [BlockExpr.eval, SubmoduleModel.Sub.map_blockSum_fromCols, SubmoduleModel.Sub.map_one2]

namespace Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem rel_ne_top_of_mem_lattice (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  MeasuredLattice.rel_ne_top (N := T.toMeasuredLattice) ⟨S, hS⟩ ⟨S', hS'⟩
theorem rel_toReal (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toMeasuredLattice.volume3 (S ⊔ S') - T.toMeasuredLattice.volume3 S' := by
  rw [MeasuredLattice.volume_sub_volume (N := T.toMeasuredLattice) ⟨S ⊔ S', (T.L ι).sup_mem hS hS'⟩ ⟨S', hS'⟩,
    T.toMeasuredSystem.rel_sup_left, T.rel_eq_zero_of_le le_sup_right, ENNReal.toReal_zero, sub_zero]
theorem eq_of_le_of_volume_ge (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toMeasuredLattice.volume3 S' ≤ T.toMeasuredLattice.volume3 S) : S = S' := by
  by_contra ne
  exact not_le.2 (T.toMeasuredLattice.strictMono_volume ι (lt_of_le_of_ne (a := (⟨S, hS⟩ : T.L ι)) (b := ⟨S', hS'⟩) le
    (ne <| congrArg Subtype.val ·))) h
theorem joinShiftedUnit_mem_lattice (φ : ℝ) (hS : S ∈ T.C ι) : T.joinShiftedUnit φ S ∈ T.L ι := T.supShiftedOriginMem φ S hS
theorem joinShiftedUnit_mem_closed (φ : ℝ) (hS : S ∈ T.C ι) : T.joinShiftedUnit φ S ∈ T.C ι := T.closure3 ι (joinShiftedUnit_mem_lattice φ hS)
theorem height_le_append_identity (φ : ℝ) (S : T.Sub ι) : S ≤ T.joinShiftedUnit φ S := le_sup_left
theorem joinShiftedUnit_antitone {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.joinShiftedUnit φ' S ≤ T.joinShiftedUnit φ S :=
  sup_le_sup_left (shift_antitone h base_pow_mem_closed) S
theorem mem_lattice_of_join_volume_lower (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toMeasuredLattice.volume3 (T.joinShiftedUnit φ S)) : S ∈ T.L ι := by
  have ho : T.o.pow ι ∈ T.L ι := T.base_mem_closed ι
  rw [mem_lattice_iff_rel_ne_top hS, T.rel_span_sup_level_pow _ base_pow_mem_closed _ hS]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := T.toMeasuredLattice.volume3 (T.o.pow ι ⊔ T.joinShiftedUnit 0 S) - c))
    (iSup_le fun n => ?_)
  rw [sup_assoc, T.toMeasuredSystem.rel_sup_left]
  change T.rel _ (T.joinShiftedUnit n S) ≤ _
  rw [← ENNReal.ofReal_toReal (rel_ne_top_of_mem_lattice ho (joinShiftedUnit_mem_lattice n hS)), rel_toReal ho (joinShiftedUnit_mem_lattice n hS)]
  refine ENNReal.ofReal_le_ofReal (sub_le_sub ?_ (h n))
  exact (T.toMeasuredLattice.strictMono_volume ι).monotone (a := ⟨_, (T.L ι).sup_mem ho (joinShiftedUnit_mem_lattice n hS)⟩)
    (b := ⟨_, (T.L ι).sup_mem ho (joinShiftedUnit_mem_lattice 0 hS)⟩) (sup_le_sup_left (joinShiftedUnit_antitone (Nat.cast_nonneg n) S) _)
end Closed2

end AuxiliaryTheory
