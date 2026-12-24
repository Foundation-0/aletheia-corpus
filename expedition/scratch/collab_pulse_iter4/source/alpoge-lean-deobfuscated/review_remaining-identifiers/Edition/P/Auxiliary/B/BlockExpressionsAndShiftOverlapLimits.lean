/- Reading edition
Combines evaluation of block expressions, uniqueness of closed greatest lower bounds, and
controlled approximation to show convergence of shift overlap integrals and an explicit
formula for overlaps with shifted powers.
-/

module
public import P.Auxiliary.B.BlockExpressionsAndClosedLattices
public import P.Auxiliary.B.BlockExpressionPowers

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace BlockExpr
variable {R : Type} [CommRing R] {A : Type}

theorem exists_matrix_span_sup_expression {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (e : κ → BlockExpr R A Unit)
    (B : BlockExpr R A ρ) : ∃ E : BlockExpr R A ρ, ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit),
      E.eval U = SubmoduleModel.Sub.columnImageSpan v (fun i => (e i).eval U) ⊔ B.eval U := by
  classical
  suffices h : ∀ s : Finset κ, ∃ E : BlockExpr R A ρ, ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit),
      E.eval U = (s.sup fun i => SubmoduleModel.Sub.mapVector (fun j => v j i) ((e i).eval U)) ⊔ B.eval U from h Finset.univ
  exact fun s => Finset.induction_on s ⟨B, fun M U => by simp⟩ fun i s _ ⟨E, hE⟩ =>
    ⟨.map (Matrix.fromCols (Matrix.of fun j (_ : Unit) => v j i) 1) (isRightInvertible_fromCols_one _)
        (.blockSum (e i) E),
      fun M U => by
        rw [BlockExpr.eval, BlockExpr.eval, SubmoduleModel.Sub.map_blockSum_fromCols, SubmoduleModel.Sub.map_one2, hE, Finset.sup_insert,
          ← sup_assoc]
        rfl⟩
end BlockExpr

namespace Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem isClosedGLB.unique2 {s : Set (T.Sub ι)} (h : T.isClosedGLB s S) (h' : T.isClosedGLB s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem rel_tensor_pow_ne_top (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.scale2 φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.rel_sup_left]
  exact rel_ne_top_of_mem_lattice (T.supShiftedOriginMem φ S hS) (shift_mem_lattice φ (T.base_mem_closed ι))

theorem tendsto_shiftOverlap_of_controlled {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.toMeasuredSystem.ControlledApprox l A fun _ => T.joinShiftedUnit φ S) : Tendsto (fun t => T.shiftOverlap (A t) φ) l (𝓝 (T.shiftOverlap S φ)) := by
  refine (ENNReal.tendsto_toReal (rel_tensor_pow_ne_top hS φ)).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using (tendsto_const_nhds (x := T.rel S (T.scale2 φ (T.o.pow ι)))).add h)
    (fun t => T.rel_mono_left (le t) _) fun t => (T.rel_triangle _ (T.joinShiftedUnit φ S) _).trans ?_)
  rw [joinShiftedUnit, T.rel_sup_left, add_comm]

theorem controlledApprox_matrix_span {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.toMeasuredSystem.ControlledApprox l (A i) fun _ => T.joinShiftedUnit φ (B i)) :
    T.toMeasuredSystem.ControlledApprox l (fun t => SubmoduleModel.Sub.columnImageSpan v fun i => A i t) fun _ => T.joinShiftedUnit φ (SubmoduleModel.Sub.columnImageSpan v B) := by
  refine MeasuredSystem.ControlledApprox.finset_sup_left (s := Finset.univ)
    (F := fun i t => SubmoduleModel.Sub.mapVector (fun j => v j i) (A i t)) fun i _ => ?_
  refine (MeasuredSystem.ControlledApprox.of_eventually_le_tendsto_zero (A := fun t => SubmoduleModel.Sub.mapVector (fun j => v j i) (A i t))
    (B := fun _ => SubmoduleModel.Sub.mapVector (fun j => v j i) (T.joinShiftedUnit φ (B i))) (h i) (.of_forall fun t =>
      (T.rel_map_map _ _ _).le.trans (T.rel_anti_right _ le_sup_left))).mono
    (.of_forall fun _ => le_rfl) (.of_forall fun _ => ?_)
  show SubmoduleModel.Sub.mapVector (fun j => v j i) (B i ⊔ T.scale2 φ (T.o.pow Unit)) ≤ SubmoduleModel.Sub.columnImageSpan v B ⊔ T.scale2 φ (T.o.pow ι)
  rw [pow_unit, shift_pow φ (by simpa only [pow_unit] using (base_pow_mem_closed : T.o.pow Unit ∈ T.C Unit))]
  refine (SubmoduleModel.Sub.map_sup2 _ _ _).le.trans (sup_le_sup
    (Finset.le_sup (f := fun i => SubmoduleModel.Sub.mapVector (fun j => v j i) (B i)) (Finset.mem_univ i)) ?_)
  refine SubmoduleModel.Sub.le_iff_pointwise.2 fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := SubmoduleModel.Sub.mem_vectorImage.1 hx
  exact SubmoduleModel.Sub.mem_step_iff_fixed.2 fun k => (T.scale2 φ T.o).1.smul_mem (v k i) hw

theorem shiftOverlap_inf_pow_eq_rel_sub (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.shiftOverlap (T.o.pow ι ⊓ S) φ = (T.rel S (T.scale2 φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  set O := T.o.pow ι
  have hP : T.scale2 φ O ≤ O := T.pow_le_pow_of_le φ hφ _ base_pow_mem_closed
  have hc : S ⊓ O ⊓ (S ⊓ T.scale2 φ O) = S ⊓ O ⊓ T.scale2 φ O := by simp only [inf_assoc, inf_left_comm, inf_left_idem]
  have split : T.rel S (T.scale2 φ O) = T.rel S O + T.rel (O ⊓ S) (T.scale2 φ O) := by
    rw [← T.rel_refl S (T.scale2 φ O), T.rel_add (inf_le_inf_left S hP) inf_le_left, T.rel_refl,
      inf_comm O S, T.rel_eq_of_inf_eq hc]
  rw [shiftOverlap, split, ENNReal.toReal_add (rel_lowOne_ne_top hS) (rel_tensor_pow_ne_top ((T.C ι).inf_mem base_pow_mem_closed hS) φ)]
  ring
end Closed2

end AuxiliaryTheory
