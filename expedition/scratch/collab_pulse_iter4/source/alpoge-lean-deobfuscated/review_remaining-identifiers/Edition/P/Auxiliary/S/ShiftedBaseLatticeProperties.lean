/- Reading edition
Collects lemmas on coordinate powers, block sums, right-invertible matrices and
valued-lattice relations, then defines base lattices shifted by real parameters and proves
they decrease monotonically and respect matrix maps.
-/

module
public import P.Auxiliary.S.ShiftDataAndRealizationsPart2
public import P.Auxiliary.A.AsymptoticRelationalDefect
public import P.Auxiliary.P.PowersOfSubspacesRelativeDimension

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.SubmoduleTheory
open SubmoduleModel SubmoduleModel.Sub
universe u
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

section PP
variable {M : SubmoduleModel.{u} R}

theorem pow_eq_sup_coordinate_maps (U : M.Sub Unit) :
    U.pow ι = Finset.univ.sup fun j : ι => U.map (coordinateMatrix R fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm ?_ (Finset.sup_le fun j _ => by
    simpa only [pow_unit] using map_pow_le (coordinateMatrix R fun _ : Unit => j).transpose U)
  have h : U.pow ι ≤ Finset.univ.inf fun j : ι => U.comap2 (coordinateMatrix R fun _ : Unit => j) :=
    fun x hx => mem_finset_inf.2 fun j _ => mem_comap_coordinateMatrix.2 (mem_step_iff_fixed.1 hx j)
  exact h.trans (inf_comap_le_of_sum_eq_one _ _ (sum_coordinate_projection_eq_one R ι) fun j =>
    Finset.le_sup (f := fun j : ι => U.map (coordinateMatrix R fun _ : Unit => j).transpose) (Finset.mem_univ j))

theorem blockSum_eq_sup_map [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.blockSum B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← map_blockSum_fromCols, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, Sub.map_one2]

theorem columnSpan_fromCols (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    columnImageSpan (Matrix.fromCols v v') U = columnImageSpan v (fun i => U (.inl i)) ⊔ columnImageSpan v' fun i => U (.inr i) := by
  delta Sub.columnImageSpan
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem columnSpan_sup (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (columnImageSpan v fun i => U i ⊔ V i) = columnImageSpan v U ⊔ columnImageSpan v V := by
  delta Sub.columnImageSpan
  simp only [mapVector, Sub.map_sup2]
  exact Finset.sup_sup (f := fun i => (U i).map (Matrix.of fun j (_ : Unit) => v j i))
    (g := fun i => (V i).map (Matrix.of fun j (_ : Unit) => v j i))

theorem mapVector_le_pow (v : ι → R) (U : M.Sub Unit) : U.mapVector v ≤ U.pow ι := by
  have h := map_pow_le (Matrix.of fun i (_ : Unit) => v i) U
  rwa [pow_unit] at h

omit [Fintype ι] in
theorem isRightInvertible_iff_exists_mul_eq_one [DecidableEq ι] {v : Matrix ι κ R} : IsRightInvertible v ↔ ∃ s : Matrix κ ι R, v * s = 1 :=
  exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => by rw [h, Matrix.one_apply]; congr,
    fun h j j' => by rw [h, Matrix.one_apply]; congr⟩

theorem isRightInvertible_fromCols_one [DecidableEq ι] (t : Matrix ι κ R) : IsRightInvertible (Matrix.fromCols t (1 : Matrix ι ι R)) :=
  isRightInvertible_iff_exists_mul_eq_one.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
end PP

variable {N : MeasuredLattice.{u} R}

theorem rel_ne_top (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := MeasuredLattice.rel_ne_top A B

private theorem valued_rel_nonneg (A B : N.L ι) : 0 ≤ ValuedLattice.rel A B :=
  sub_nonneg.2 (ValuedLattice.strict.monotone inf_le_left)

theorem rel_toReal (A B : N.L ι) : (N.rel A.1 B.1).toReal = ValuedLattice.rel A B := by
  rw [MeasuredLattice.rel_eq_ofReal, ENNReal.toReal_ofReal (valued_rel_nonneg A B)]

theorem ofReal_dist_eq_add_rel (A B : N.L ι) : ENNReal.ofReal (ValuedLattice.dist2 A B) = N.rel A.1 B.1 + N.rel B.1 A.1 := by
  rw [MeasuredLattice.rel_eq_ofReal, MeasuredLattice.rel_eq_ofReal, ← ENNReal.ofReal_add (valued_rel_nonneg A B) (valued_rel_nonneg B A)]
  congr 1
  have := ValuedLattice.val_sup_add_val_inf2 A B
  simp only [ValuedLattice.dist2, ValuedLattice.rel, inf_comm B A]
  linarith

theorem exists_limit_of_cauchy (a : ℕ → N.L ι)
    (h : ∀ ε > (0 : ℝ≥0∞), ∃ k, ∀ m ≥ k, ∀ n ≥ k, N.rel (a m).1 (a n).1 + N.rel (a n).1 (a m).1 < ε) :
    ∃ b : N.L ι, Tendsto (fun n => N.rel (a n).1 b.1 + N.rel b.1 (a n).1) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := N.complete.exists_limit_of_cauchy (fun n => (a n).1) fun ε hε => (h ε hε).imp
    fun _ hk m hm n hn => (le_self_add).trans (hk m hm n hn).le
  exact ⟨⟨B, N.closed _ B (fun n => (a n).2) hB⟩, hB⟩

theorem exists_bounded_inf {a : ℕ → N.toSubmoduleModel.Sub ι} (ha : ∀ n, a n ∈ N.L ι) (anti : Antitone a) (c : N.L ι)
    (hc : ∀ n, c.1 ≤ a n) : ∃ b ∈ N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.rel (a n) b) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := N.complete.down a anti (ne_top_of_le_ne_top (MeasuredLattice.rel_ne_top ⟨a 0, ha 0⟩ c)
    (iSup_le fun n => N.rel_anti_right _ (hc n)))
  exact ⟨B, N.closed a B ha (by simpa only [h0, add_zero] using hB), fun n => N.strict (h0 n), hB⟩

theorem shift_zero2 (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, zero_add])

def shiftedBaseLattice (N : MeasuredLattice.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.base_mem_closed ι⟩

@[simp] theorem coe_shiftedBaseLattice (φ : ℝ) : (shiftedBaseLattice N φ ι).1 = N.shiftedBase φ ι := rfl

theorem shiftedBase_mem (φ : ℝ) : N.shiftedBase φ ι ∈ N.L ι := (shiftedBaseLattice N φ ι).2

theorem shiftedBase_zero : N.shiftedBase 0 ι = N.o.pow ι := by
  delta MeasuredLattice.shiftedBase
  rw [neg_zero, shift_zero2]

theorem shift_shiftedBaseLattice (s φ : ℝ) : N.shift s ι (shiftedBaseLattice N φ ι) = shiftedBaseLattice N (φ - s) ι := by
  rw [shiftedBaseLattice, shiftedBaseLattice, ← N.shift_add, show s + -φ = -(φ - s) by ring]

theorem shiftedBase_antitone : Antitone fun φ => N.shiftedBase φ ι := fun φ φ' h => by
  have e : N.shift (-φ) ι ⟨_, N.base_mem_closed ι⟩ = N.shift (-φ') ι (N.shift (φ' - φ) ι ⟨_, N.base_mem_closed ι⟩) := by
    rw [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring]
  show (N.shift (-φ') ι ⟨_, N.base_mem_closed ι⟩).1 ≤ (N.shift (-φ) ι ⟨_, N.base_mem_closed ι⟩).1
  rw [e]
  exact (N.shift (-φ') ι).monotone (N.shift_closed _ ι (sub_nonneg.2 h)).1

theorem map_shiftedBase_le (t : Matrix κ ι R) (φ : ℝ) : (N.shiftedBase φ ι).map t ≤ N.shiftedBase φ κ := by
  have h := N.shift_mul (-φ) t ⟨_, N.base_mem_closed ι⟩ ⟨_, N.base_mem_closed κ⟩
  simp only [sup_eq_right.2 (map_pow_le t N.o)] at h
  delta MeasuredLattice.shiftedBase
  rw [h]
  exact le_sup_left

theorem pow_shiftedBase_unit (φ : ℝ) : (N.shiftedBase φ Unit).pow ι = N.shiftedBase φ ι := by
  refine le_antisymm ?_ fun x hx => mem_step_iff_fixed.2 fun j => ?_
  · rw [pow_eq_sup_coordinate_maps]
    exact Finset.sup_le fun j _ => map_shiftedBase_le _ φ
  · have := map_shiftedBase_le (coordinateMatrix R fun _ : Unit => j) φ ⟨x, hx, rfl⟩
    rwa [coordinateMatrix_action] at this

theorem coe_shift_sup_shiftedBase (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ shiftedBaseLattice N φ ι)).1 = (N.shift s ι A).1 ⊔ N.shiftedBase (φ - s) ι := by
  rw [(N.shift s ι).map_sup, Sublattice.coe_sup, shift_shiftedBaseLattice, coe_shiftedBaseLattice]

end AuxiliaryTheory.SubmoduleTheory
