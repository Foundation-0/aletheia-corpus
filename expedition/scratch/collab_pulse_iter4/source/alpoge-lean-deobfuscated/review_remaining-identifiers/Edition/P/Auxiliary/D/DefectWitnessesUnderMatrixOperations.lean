/- Reading edition
Defines a defect witness bounding weighted prime defects against degree, and shows it is
preserved, with controlled cost increases, under stacking, padding, commutant and kernel
constructions, and pullback by integer matrices.
-/

module

public import P.Auxiliary.M.MatrixGraphSubobjectDegree
import P.Auxiliary.R.RelativeSizeCalculusDimension
import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace PrimeDefects2
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

section Sums
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem width_replicate (S T : M.Sub ι) :
    ValuedLattice.dist2 (SubmoduleModel.Sub.stack fun _ : J => S : M.Sub (ι × J)) (SubmoduleModel.Sub.stack fun _ : J => T) =
      Fintype.card J * ValuedLattice.dist2 S T := by
  simp only [ValuedLattice.dist2, ← pi_sup, ← pi_inf, FiniteRankModel.val_eq_dim, FiniteRankModel.dim_prod, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring
theorem width_top_sum (S T : M.Sub κ) :
    ValuedLattice.dist2 ((⊤ : M.Sub ι).blockSum S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).blockSum T) = ValuedLattice.dist2 S T := by
  simp only [ValuedLattice.dist2, ← prod_sup, prod_inf_prod, FiniteRankModel.val_eq_dim, FiniteRankModel.dim_sum, sup_idem, inf_idem]
  ring
end Sums

def transferCost (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 2 * sizeLogCost (m + n)

variable {A : ArithmeticModel} (d : DegreeTheory A) {I : Nat.Primes → Type}

structure DefectWitness (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) :
    Prop where
  word : A.Generated S
  nonneg : ∀ P, 0 ≤ ε P
  weight_test_cost_bound : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  controlled_approx_of_same_point : ∀ P i, ValuedLattice.dist2 (A.red P S) (X P i) ≤ 2 * ε P

theorem deg_split_lower_bound {S : A.M.Sub ι} (hS : A.Generated S) (t : Matrix κ ι ℤ) {N : ℝ} (hN : 1 ≤ N)
    (ht : entriesBoundedBy (intMatrixCast ℚ t) N) (s : Finset Nat.Primes) :
    d.deg S + ∑ P ∈ s, A.localDefect P t S * Real.log P - transferCost (Fintype.card ι) (Fintype.card κ) N ≤
      d.deg (mapIntMatrix t S) + d.deg (infKer t S) := by
  have hDisjointEmptyCase := d.adjustedDegree_add_defects_le_volume (LocalPointData.triv A) t hS s (Finset.disjoint_empty_right _)
  simp only [d.adjustedDegree_triv] at hDisjointEmptyCase
  have law := d.rationalVolume_le_of_entriesBoundedBy hS (zero_lt_one.trans_le hN) ht
  rw [d.rationalVolume_intMatrixCast hS] at law
  have rank : FiniteRankModel.size2 (mapIntMatrix t S) ≤ Fintype.card κ :=
    (FiniteRankModel.dim_mono le_top).trans_eq (by rw [FiniteRankModel.dim_top, A.mass, mul_one])
  simp only [transferCost, mul_comm (A.localDefect _ _ _)]
  linarith [mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)]
namespace DefectWitness
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : DefectWitness d S X ε β) (le : β ≤ β') : DefectWitness d S X ε β' := by
  exact ⟨h.word, h.nonneg, fun s => (h.weight_test_cost_bound s).trans le, h.controlled_approx_of_same_point⟩
theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : DefectWitness d S X ε β)
    (eq : ∀ P i, X' P i = X P i) :
    DefectWitness d S X' ε β := by
  exact ⟨h.word, h.nonneg, h.weight_test_cost_bound, fun P i => by rw [eq]; exact h.controlled_approx_of_same_point P i⟩
theorem neg_deg_le (h : DefectWitness d S X ε β) : -d.deg S ≤ β := by
  simpa using h.weight_test_cost_bound ∅
theorem val_sum_le_log_card (h : DefectWitness d S X ε β) (s : Finset Nat.Primes) : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.weight_test_cost_bound s, d.nonpos S h.word]
theorem replicate2 (h : DefectWitness d S X ε β) (J : Type) [Fintype J] :
    DefectWitness d (SubmoduleModel.Sub.stack fun _ : J => S : A.M.Sub (ι × J)) (fun P i => SubmoduleModel.Sub.stack fun _ : J => X P i)
      (fun P => Fintype.card J * ε P) (Fintype.card J * β) := by
  have c0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  refine ⟨generated_stack fun _ => h.word, fun P => mul_nonneg c0 (h.nonneg P), fun s => ?_,
    fun P i => ?_⟩
  · simp only [d.deg_stack fun _ => h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_assoc, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left (h.weight_test_cost_bound s) c0]
  · rw [red_stack, width_replicate]
    nlinarith [mul_le_mul_of_nonneg_left (h.controlled_approx_of_same_point P i) c0]
theorem pow2 (h : DefectWitness d S X ε β) (κ : Type) [Fintype κ] :
    DefectWitness d (blockSum2 (⊤ : A.M.Sub κ) S) (fun P i => (⊤ : (A.res P).M.Sub κ).blockSum (X P i)) ε β := by
  refine ⟨generated_direct_sum generated_top h.word, h.nonneg, fun s => ?_, fun P i => ?_⟩
  · rw [d.blockSum _ _ generated_top h.word, d.deg_top, zero_add]
    exact h.weight_test_cost_bound s
  · simp only [blockSum2, A.red_add, red_top, width_top_sum]
    exact h.controlled_approx_of_same_point P i
variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem commutant_bound_of_pow_sub (h : DefectWitness d S X ε β) (hN : 1 ≤ N) (ht : entriesBoundedBy (intMatrixCast ℚ t) N) :
    DefectWitness d (mapIntMatrix t S) (fun P i => (X P i).map (intMatrixCast _ t)) (fun P => ε P + A.localDefect P t S)
      (β + transferCost (Fintype.card ι) (Fintype.card κ) N) := by
  refine ⟨generated_map _ h.word, fun P => add_nonneg (h.nonneg P) ENNReal.toReal_nonneg,
    fun s => ?_, fun P i => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.weight_test_cost_bound s, deg_split_lower_bound d h.word t hN ht s, d.nonpos _ (generated_inf_ker t h.word)]
  · refine (le_add_of_nonneg_right (ValuedLattice.valDist_nonneg _ _)).trans ((red_image_kernel_dist_le P t S (X P i)
      (extendedLocalDefect_ne_top P (d.summable t S h.word))).trans ?_)
    linarith [h.controlled_approx_of_same_point P i]
theorem nsmul_eq_zero_of_mem_kernel (h : DefectWitness d S X ε β) (hN : 1 ≤ N) (ht : entriesBoundedBy (intMatrixCast ℚ t) N) :
    DefectWitness d (infKer t S) (fun P i => X P i ⊓ comap2 (intMatrixCast _ t) ⊥) (fun P => ε P + A.localDefect P t S)
      (β + transferCost (Fintype.card ι) (Fintype.card κ) N) := by
  refine ⟨generated_inf_ker t h.word, fun P => add_nonneg (h.nonneg P) ENNReal.toReal_nonneg,
    fun s => ?_, fun P i => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.weight_test_cost_bound s, deg_split_lower_bound d h.word t hN ht s, d.nonpos _ (generated_map (intMatrixCast ℚ t) h.word)]
  · refine (le_add_of_nonneg_left (ValuedLattice.valDist_nonneg _ _)).trans ((red_image_kernel_dist_le P t S (X P i)
      (extendedLocalDefect_ne_top P (d.summable t S h.word))).trans ?_)
    linarith [h.controlled_approx_of_same_point P i]
private theorem intMatrixCast_fromCols_one_zero (R : Type) [CommRing R] [DecidableEq κ] :
    intMatrixCast R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := by
  ext k (j | j) <;> simp [Matrix.one_apply]
theorem comap2 (t : Matrix ι κ ℤ) (h : DefectWitness d S X ε β) (hN : 1 ≤ N) (ht : entriesBoundedBy (intMatrixCast ℚ t) N) :
    ∃ ε', DefectWitness d (S.comap2 (intMatrixCast ℚ t) : A.M.Sub κ) (fun P i => (X P i).comap2 (intMatrixCast _ t)) ε'
      (β + transferCost (Fintype.card κ + Fintype.card ι) (Fintype.card ι) N +
        transferCost (Fintype.card κ + Fintype.card ι) (Fintype.card κ) 1) := by
  classical
  have h2 := ((h.pow2 κ).nsmul_eq_zero_of_mem_kernel (SupportReduction.binomialRowFactor t) hN (by
    rintro k (i | j)
    · simpa [SupportReduction.binomialRowFactor] using ht k i
    · simp [SupportReduction.binomialRowFactor, Matrix.one_apply]
      split_ifs <;> simp [hN, zero_le_one.trans hN])).commutant_bound_of_pow_sub (fromCols (1 : Matrix κ κ ℤ) 0) le_rfl (by
    rintro k (j | j) <;> simp [Matrix.one_apply]
    split_ifs <;> simp)
  rw [SupportReduction.ker_graph_matrix_eq_graph, ArithmeticModel.mapIntMatrix, intMatrixCast_fromCols_one_zero, SupportReduction.map_fst_graph,
    Fintype.card_sum] at h2
  refine ⟨_, h2.congr fun P i => ?_⟩
  rw [SupportReduction.cast_graph_matrix, intMatrixCast_fromCols_one_zero]
  exact (SupportReduction.map_fst_graph _ _).symm
end DefectWitness
end PrimeDefects2
end AuxiliaryTheory
