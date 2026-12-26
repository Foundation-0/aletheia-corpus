/- Reading edition
Constructs an error subspace from grading tails and intermediate intersections, bounds its
dimension, and shows when weighted sums agree with graded endomorphisms modulo this
subspace.
-/

module
public import P.PrimeCoordinates.I.IntegerGradingFiltrations
public import P.PrimeCoordinates.B.BinomialCoefficientSpaceDimensions
public import P.Auxiliary.E.EndomorphismImagesOfSubobjects

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationSteps
open FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (G : IntegerGrading M)

private theorem apply_mem_mapEnd {f : M.toSubmoduleModel.endomorphismAlgebra} {A : M.Sub Unit} {w : M.W} (hw : w ∈ toSubmodule2 A) :
    f.1 w ∈ toSubmodule2 (A.mapEnd f) :=
  SubmoduleModel.Sub.mem_mapEnd.2 ⟨fun _ => w, hw, rfl⟩

theorem map_mem_of_upperTail {f : M.toSubmoduleModel.endomorphismAlgebra} {i : ℤ} {S : M.Sub Unit}
    (h : ∀ l ≥ i, endoRange (f * G.π l) ≤ S) {w : M.W} (hw : w ∈ toSubmodule2 (G.upperTail i)) : f.1 w ∈ toSubmodule2 S :=
  toSubmodule_mono ((G.endoMap_upperTail f i).trans_le (iSup₂_le h)) (apply_mem_mapEnd hw)

theorem map_mem_of_lowerTail {f : M.toSubmoduleModel.endomorphismAlgebra} {i : ℤ} {S : M.Sub Unit}
    (h : ∀ l < i, endoRange (f * G.π l) ≤ S) {w : M.W} (hw : w ∈ toSubmodule2 (G.lowerTail i)) : f.1 w ∈ toSubmodule2 S :=
  toSubmodule_mono ((G.endoMap_lowerTail f i).trans_le (iSup₂_le h)) (apply_mem_mapEnd hw)

theorem endoRange_zero_le (S : M.Sub Unit) : endoRange (0 : M.toSubmoduleModel.endomorphismAlgebra) ≤ S :=
  (endoRange_eq_bot_iff.2 rfl).trans_le bot_le

theorem projection_range_le_upperTail {i l : ℤ} (h : i ≤ l) : endoRange (G.π l) ≤ G.upperTail i := G.range_proj_le_upperTail h
theorem projection_range_le_lowerTail {i l : ℤ} (h : l < i) : endoRange (G.π l) ≤ G.lowerTail i := G.range_proj_le_lowerTail h

theorem projection_mem_upperTail (i : ℤ) (w : M.W) : (G.π i).1 w ∈ toSubmodule2 (G.upperTail i) :=
  toSubmodule_mono (G.range_proj_le_upperTail le_rfl) (apply_mem_mapEnd trivial)

theorem projection_mem_of_upperTail_succ {i : ℤ} {w : M.W} (hw : w ∈ toSubmodule2 (G.upperTail (i + 1))) (S : M.Sub Unit) :
    (G.π i).1 w ∈ toSubmodule2 S :=
  map_mem_of_upperTail G (fun l hl => by rw [G.trace_zero_on_real_span i l (by omega)]; exact endoRange_zero_le S) hw

theorem projection_mem_of_between_lowerTails {i : ℤ} {S : M.Sub Unit} (h₁ : G.lowerTail i ≤ S) (h₂ : S ≤ G.lowerTail (i + 1))
    {w : M.W} (hw : w ∈ toSubmodule2 S) : (G.π i).1 w ∈ toSubmodule2 S := by
  have hProjMem : (1 - G.π i).1 w ∈ toSubmodule2 S := by
    refine toSubmodule_mono h₁ (map_mem_of_lowerTail G (i := i + 1) (fun l hl => ?_) (toSubmodule_mono h₂ hw))
    rw [sub_mul, one_mul]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [G.trace_zero_on_real_span i l hl.ne', sub_zero]
      exact G.range_proj_le_lowerTail hl
    · rw [G.idem, sub_self]
      exact endoRange_zero_le _
  exact sub_sub_cancel w ((G.π i).1 w) ▸ sub_mem hw hProjMem

theorem sum_projection_mul_projection (s : Finset ℤ) (l : ℤ) :
    (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  simp [Finset.sum_mul, G.proj_mul_proj]

theorem projection_remainder_mem_tails (T : ℤ) (w : M.W) :
    (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ toSubmodule2 (G.upperTail T ⊔ G.lowerTail (-T)) := by
  refine toSubmodule_mono (A := endoRange _) ?_ (apply_mem_mapEnd trivial)
  rw [G.endoRange_eq_iSup_mul_proj]
  refine iSup_le fun l => ?_
  rw [sub_mul, one_mul, sum_projection_mul_projection G]
  split_ifs with hl
  · rw [sub_self]
    exact endoRange_zero_le _
  · rw [sub_zero]
    rcases lt_or_ge l (-T) with h | h
    · exact (G.range_proj_le_lowerTail h).trans le_sup_right
    · exact (G.range_proj_le_upperTail (by simp_all)).trans le_sup_left

def errorSubspace (Lower : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.upperTail T ⊔ G.lowerTail (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.upperTail i ⊓ Lower i

variable {Lower : ℤ → M.Sub Unit} {T : ℤ}

theorem mem_errorSubspace_of_projections {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ toSubmodule2 (Lower i)) :
    w ∈ toSubmodule2 (errorSubspace G Lower T) := by
  have split : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w
      + ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w = w := by simp
  rw [← split]
  refine add_mem (toSubmodule_mono le_sup_left (projection_remainder_mem_tails G T w))
    (toSubmodule_mono le_sup_right (Submodule.sum_mem _ fun i hi => ?_))
  exact toSubmodule_mono (Finset.le_sup (f := fun i => G.upperTail i ⊓ Lower i) hi) ⟨projection_mem_upperTail G i w, h i hi⟩

theorem weighted_subst_error_mem (h₁ : ∀ i, G.lowerTail i ≤ Lower i) (h₂ : ∀ i, Lower i ≤ G.lowerTail (i + 1))
    {J : Type} [Fintype J] {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ toSubmodule2 (G.upperTail (i + 1)) ∨ f j ∈ toSubmodule2 (Lower i) ∨ b j = c i) :
    (G.subst_computed_inputs c).1 (∑ j, f j) - ∑ j, b j • f j ∈ toSubmodule2 (errorSubspace G Lower T) := by
  refine mem_errorSubspace_of_projections G fun i hi => ?_
  have hπ : (G.π i).1 ((G.subst_computed_inputs c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    congrArg (fun g : M.toSubmoduleModel.endomorphismAlgebra => g.1 (∑ j, f j)) (G.proj_mul_diagonal c i)
  rw [map_sub, hπ, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (projection_mem_of_upperTail_succ G hj _)
  · exact Submodule.smul_mem _ _ (projection_mem_of_between_lowerTails G (h₁ i) (h₂ i) hj)
  · simp [hj]

theorem dim_finset_sup_le_sum {J : Type} (s : Finset J) (A : J → M.Sub Unit) :
    size2 (s.sup A) ≤ ∑ j ∈ s, size2 (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dim_bot]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (dim_sup_le_add _ _).trans (by gcongr)

theorem dim_errorSubspace_le :
    size2 (errorSubspace G Lower T) ≤
      size2 (G.upperTail T) + size2 (G.lowerTail (-T)) + ∑ i ∈ Finset.Ico (-T) T, size2 (G.upperTail i ⊓ Lower i) :=
  (dim_sup_le_add _ _).trans (add_le_add (dim_sup_le_add _ _) (dim_finset_sup_le_sum _ _))

end AuxiliaryTheory.PrimeCoordinates.FiltrationSteps
