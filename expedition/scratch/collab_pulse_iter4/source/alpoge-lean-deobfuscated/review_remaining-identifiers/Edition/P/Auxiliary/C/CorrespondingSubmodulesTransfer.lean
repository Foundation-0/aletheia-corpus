/- Reading edition
Defines correspondence of submodules under an equivariant basis change between measured
lattices, and shows it preserves relations, volume, order, joins, block sums, maps,
shifts, evaluations and general position.
-/

module
public import P.Auxiliary.S.ShiftedBaseLatticeProperties

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.MeasuredLattice.EquivariantBasisChanges
open SubmoduleModel SubmoduleModel.Sub SubmoduleTheory
universe u
variable {R : Type} [CommRing R] {N N' : MeasuredLattice.{u} R} (e : N.EquivariantBasisChanges N') {ι κ : Type} [Fintype ι] [Fintype κ]

def Corresponds2 (A : N.toSubmoduleModel.Sub ι) (A' : N'.toSubmoduleModel.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem corresponding_shifted_base (φ : ℝ) : e.Corresponds2 (N.shiftedBase φ ι) (N'.shiftedBase φ ι) :=
  ⟨shiftedBase_mem φ, congrArg Subtype.val ((e.shift (-φ) ι _).trans (congrArg _ (e.o ι)))⟩

theorem corresponding_base_pow : e.Corresponds2 (N.o.pow ι) (N'.o.pow ι) := ⟨N.base_mem_closed ι, congrArg Subtype.val (e.o ι)⟩

namespace Corresponds2
variable {e} {A B : N.toSubmoduleModel.Sub ι} {A' B' : N'.toSubmoduleModel.Sub ι} {C : N.toSubmoduleModel.Sub κ} {C' : N'.toSubmoduleModel.Sub κ}

theorem mem_hom_iff_intertwines (h : e.Corresponds2 A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι _).2
theorem unique2 (h : e.Corresponds2 A A') (h' : e.Corresponds2 A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.Corresponds2 A A') (hB : e.Corresponds2 B B') : N'.rel A' B' = N.rel A B := by
  obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ := And.intro hA hB
  exact e.rel ι _ _
theorem volume3 (hA : e.Corresponds2 A A') : N'.volume3 A' = N.volume3 A := by
  simp only [MeasuredLattice.volume3, hA.rel (corresponding_base_pow e), (corresponding_base_pow e).rel hA]
theorem mono (hA : e.Corresponds2 A A') (hB : e.Corresponds2 B B') (h : A ≤ B) : A' ≤ B' := by
  obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩ := And.intro hA hB
  exact (e.e ι).monotone (show (⟨A, ha⟩ : N.L ι) ≤ ⟨B, hb⟩ from h)
theorem sup2 (hA : e.Corresponds2 A A') (hB : e.Corresponds2 B B') : e.Corresponds2 (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩ := And.intro hA hB
  exact ⟨(N.L ι).sup_mem ha hb, congrArg Subtype.val ((e.e ι).map_sup ⟨A, ha⟩ ⟨B, hb⟩)⟩
theorem inf_comap (t : Matrix κ ι R) (hA : e.Corresponds2 A A') (hC : e.Corresponds2 C C') :
    e.Corresponds2 (A ⊓ C.comap2 t) (A' ⊓ C'.comap2 t) := by
  obtain ⟨⟨ha, rfl⟩, ⟨hc, rfl⟩⟩ := And.intro hA hC
  exact ⟨_, e.inf_comap t ⟨A, ha⟩ ⟨C, hc⟩⟩
theorem blockSum (hA : e.Corresponds2 A A') (hC : e.Corresponds2 C C') : e.Corresponds2 (A.blockSum C) (A'.blockSum C') := by
  obtain ⟨⟨ha, rfl⟩, ⟨hc, rfl⟩⟩ := And.intro hA hC
  exact ⟨_, e.blockSum ⟨A, ha⟩ ⟨C, hc⟩⟩
theorem map {t : Matrix κ ι R} (ht : IsRightInvertible t) (hA : e.Corresponds2 A A') : e.Corresponds2 (A.map t) (A'.map t) := by
  classical
  obtain ⟨⟨ha, rfl⟩, ⟨s, hs⟩⟩ := And.intro hA (isRightInvertible_iff_exists_mul_eq_one.1 ht)
  exact ⟨_, e.map t ⟨A, ha⟩ ((N.map_mem' t s hs).1 A ha) ht⟩

theorem map_sup2 (t : Matrix κ ι R) (hA : e.Corresponds2 A A') (hC : e.Corresponds2 C C') :
    e.Corresponds2 (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  have key : ∀ {M : SubmoduleModel.{u} R} (X : M.Sub ι) (Y : M.Sub κ),
      (X.blockSum Y).map (Matrix.fromCols t 1) = X.map t ⊔ Y := fun X Y => by
    rw [blockSum_eq_sup_map, SubmoduleModel.Sub.map_sup2, SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_map2, Matrix.fromCols_mul_fromRows,
      Matrix.fromCols_mul_fromRows]
    simp
  simpa only [key] using map (isRightInvertible_fromCols_one t) (blockSum hA hC)

theorem columnSpan_sup (v : Matrix ι κ R) {U : κ → N.toSubmoduleModel.Sub Unit} {U' : κ → N'.toSubmoduleModel.Sub Unit}
    (hU : ∀ i, e.Corresponds2 (U i) (U' i)) (hA : e.Corresponds2 A A') : e.Corresponds2 (columnImageSpan v U ⊔ A) (columnImageSpan v U' ⊔ A') := by
  classical
  have step : ∀ s : Finset κ, ∀ {B : N.toSubmoduleModel.Sub ι} {B' : N'.toSubmoduleModel.Sub ι}, e.Corresponds2 B B' →
      e.Corresponds2 (s.sup (fun i => mapVector (fun j => v j i) (U i)) ⊔ B)
        (s.sup (fun i => mapVector (fun j => v j i) (U' i)) ⊔ B') := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro B B' h; simpa using h
    | insert i s _ ih =>
      intro B B' h
      simp only [Finset.sup_insert, sup_assoc]
      exact map_sup2 _ (hU i) (ih h)
  exact step Finset.univ hA

theorem shift (s : ℝ) (hA : e.Corresponds2 A A') :
    e.Corresponds2 (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.mem_hom_iff_intertwines⟩).1 := by
  obtain ⟨ha, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι ⟨A, ha⟩)⟩

theorem eval {T : Type} {U : T → N.toSubmoduleModel.Sub Unit} {U' : T → N'.toSubmoduleModel.Sub Unit}
    (hU : ∀ a, e.Corresponds2 (U a) (U' a)) (x : BlockExpr R T ι) : e.Corresponds2 (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | blockSum x x' ih ih' => exact ih.blockSum ih'
  | map t ht x ih => exact ih.map ht
  | infComap t x x' ih ih' => exact ih.inf_comap t ih'
end Corresponds2

theorem gen {T : Type} {U : T → N.toSubmoduleModel.Sub Unit} {U' : T → N'.toSubmoduleModel.Sub Unit}
    (hU : ∀ a, e.Corresponds2 (U a) (U' a)) (h : N.GeneralPosition2 U) : N'.GeneralPosition2 U' := by
  refine ⟨fun a => (hU a).mem_hom_iff_intertwines, fun ι _ S hS ε hε => ?_⟩
  let A := (e.e ι).symm ⟨S, hS⟩
  have hA : e.Corresponds2 A.1 S := ⟨A.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S, hS⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι A.1 A.2 ε hε
  exact ⟨x, by rwa [hA.rel (Corresponds2.eval hU x), (Corresponds2.eval hU x).rel hA]⟩

end AuxiliaryTheory.MeasuredLattice.EquivariantBasisChanges
