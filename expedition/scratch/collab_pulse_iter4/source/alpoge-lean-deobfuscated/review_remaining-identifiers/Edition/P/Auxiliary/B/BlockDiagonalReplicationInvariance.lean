/- Reading edition
Studies block-diagonal replication of integer matrices and replicated subobjects, proving
compatibility with actions, commutants, injectivity, log-row supports, global map defects,
generation and cone lower bounds.
-/

module

public import P.Auxiliary.P.PermutationEquivalenceAndDimensionAdditivity
public import P.Auxiliary.C.ConeBoundsViaEliminationChains

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace ArithmeticModel
namespace ConeFamilies
variable {A : ArithmeticModel} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

abbrev blockDiagRepeat (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ :=
  Matrix.blockDiagonal fun _ => t

omit [Fintype κ] in
theorem arithmeticAction_blockDiagRepeat (n : ℕ) (t : Matrix κ ι ℤ) (x : ι × Fin n → A.M.W) (k : κ) (j : Fin n) :
    act2 A.M.W (intMatrixCast ℚ (blockDiagRepeat n t)) x (k, j) = act2 A.M.W (intMatrixCast ℚ t) (fun i => x (i, j)) k := by
  simp [AuxiliaryTheory.arithmeticAction_apply, blockDiagRepeat, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]

theorem map_blockDiagRepeat_replicate (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    mapIntMatrix (blockDiagRepeat n t) (replicate2 n S) = replicate2 n (mapIntMatrix t S) := by
  refine SubmoduleModel.Sub.ext fun y => ?_
  simp only [SubmoduleModel.Sub.mem_map2, SubmoduleModel.Sub.mem_pi2]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, funext fun k => (arithmeticAction_blockDiagRepeat ..).symm⟩
  · intro h
    choose x hx hy using h
    exact ⟨fun p => x p.2 p.1, hx, funext fun p => (arithmeticAction_blockDiagRepeat ..).trans (congrFun (hy p.2) p.1)⟩

omit [Fintype κ] in
theorem injective_blockDiagRepeat_mulVec (n : ℕ) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (blockDiagRepeat n t).mulVec := by
  intro v w h
  funext ⟨i, j⟩
  exact congrFun (ht (funext fun k => by
    simpa [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
      using congrFun h (k, j))) i

omit [Fintype ι] [Fintype κ] in
theorem log_abs_blockDiagRepeat_le (n : ℕ) {t : Matrix κ ι ℤ} {r : ℝ}
    (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q) (h : blockDiagRepeat n t p q ≠ 0) :
    Real.log |(blockDiagRepeat n t p q : ℝ)| ≤ r := by
  simp only [blockDiagRepeat, Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem rowSupportLog_blockDiagRepeat (n : ℕ) (t : Matrix κ ι ℤ) : logRowSupport (blockDiagRepeat n t) = n * logRowSupport t := by
  rw [logRowSupport, logRowSupport, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finset.card_filter, Fintype.sum_prod_type, blockDiagRepeat, Matrix.blockDiagonal_apply, ite_and]

theorem localDefect_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ')
    {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) (S : A.M.Sub ι) :
    A.globalMapDefect t' (perm_matrix e S) = A.globalMapDefect t S := by
  obtain rfl : t' = t.submatrix f.symm e.symm := by
    ext k i
    simpa using h (f.symm k) (e.symm i)
  simp [ArithmeticModel.globalMapDefect, ArithmeticModel.extendedLocalDefect_reindex]

theorem localDefect_fromBlocks (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    A.globalMapDefect (Matrix.fromBlocks t 0 0 t') (blockSum2 S S') = A.globalMapDefect t S + A.globalMapDefect t' S' := by
  simp [ArithmeticModel.globalMapDefect, ArithmeticModel.extendedLocalDefect_blockDiagonal, mul_add, ENNReal.tsum_add]

theorem localDefect_blockDiagRepeat (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalMapDefect (blockDiagRepeat n t) (replicate2 n S) = n * A.globalMapDefect t S := by
  induction n with
  | zero =>
    classical
    have h0 : (0 : Matrix (ι × Fin 0) (κ × Fin 0) ℤ) * blockDiagRepeat 0 t = 1 := Subsingleton.elim _ _
    simp [ArithmeticModel.globalMapDefect, ArithmeticModel.extendedLocalDefect_of_left_inverse _ h0]
  | succ n ih =>
    let E := fun μ : Type => (⟨Sum.elim (·, 0) fun p => (p.1, p.2.succ),
      fun p => p.2.cases (.inl p.1) fun j => .inr (p.1, j), by rintro (_ | _) <;> rfl,
      fun ⟨_, j⟩ => j.cases rfl fun _ => rfl⟩ : μ ⊕ μ × Fin n ≃ μ × Fin (n + 1))
    have hE : perm_matrix (E ι) (blockSum2 S (replicate2 n S)) = replicate2 (n + 1) S := SubmoduleModel.Sub.ext fun x => by
      simp only [ConeFamilies.mem_reindex, SubmoduleModel.Sub.mem_prod2, ConeFamilies.mem_pi2, Fin.forall_fin_succ]
      rfl
    rw [← hE, localDefect_reindex (E ι) (E κ) (t := Matrix.fromBlocks t 0 0 (blockDiagRepeat n t)) ?_, localDefect_fromBlocks, ih]
    · push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [E, blockDiagRepeat, Matrix.blockDiagonal_apply, (Fin.succ_ne_zero _).symm]

theorem generated_replicate (n : ℕ) {S : A.M.Sub ι} (h : A.Generated S) : A.Generated (replicate2 n S) :=
  ArithmeticModel.generated_stack fun _ => h

theorem EquivariantBasisChanges.has_bound {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : EquivariantBasisChanges S S') {α s : ℝ}
    (hs : A.HasConeLowerBound S α s) : A.HasConeLowerBound S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.perm_matrix e

theorem hasBound_replicate_of_map {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    (hS : A.Generated S) {r : ℝ} (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s : ℝ}
    (h : A.HasConeLowerBound (replicate2 n (mapIntMatrix g S)) (α - r) s) :
    A.HasConeLowerBound (replicate2 n S) α (s + n * A.tau2 g S - n * logRowSupport g) := by
  rw [← map_blockDiagRepeat_replicate] at h
  have := HasConeLowerBound.binomialRowFactor (α := α) (injective_blockDiagRepeat_mulVec n hg) (by simpa using log_abs_blockDiagRepeat_le n hr) h
  rwa [localDefect_blockDiagRepeat, rowSupportLog_blockDiagRepeat, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← ArithmeticModel.tau_eq_toReal_extendedTau (ArithmeticModel.matrix_cost_ne_top_of_generated g hS)] at this

def replicateSum (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  perm_matrix (Equiv.sumProdDistrib ι κ (Fin n)) (replicate2 n S)

theorem equivBasis_replicate_replicateSum (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : EquivariantBasisChanges (replicate2 n S) (replicateSum n S) :=
  ⟨_, rfl⟩

theorem generated_replicateSum (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.Generated S) : A.Generated (replicateSum n S) :=
  ArithmeticModel.generated_map _ (generated_replicate n h)

theorem mem_replicateSum_iff (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) (x : ι × Fin n → A.M.W)
    (z : κ × Fin n → A.M.W) : Sum.elim x z ∈ (replicateSum n S).1 ↔
      ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  simp only [replicateSum, ConeFamilies.mem_reindex, ConeFamilies.mem_pi2]
  congr! 2
  ext (_ | _) <;> rfl

theorem flat_replicateSum (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (replicateSum n S) = replicate2 n (flat S) :=
  SubmoduleModel.Sub.ext fun x => by
    simp only [ConeFamilies.mem_flat, mem_replicateSum_iff, ConeFamilies.mem_pi2]

theorem projection_replicateSum (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) :
    sharp_inequalities_and_all_degrees (replicateSum n S) = replicate2 n (sharp_inequalities_and_all_degrees S) :=
  SubmoduleModel.Sub.ext fun x => by
    rw [ConeFamilies.mem_map2]
    simp only [replicateSum, ConeFamilies.mem_reindex, ConeFamilies.mem_pi2]
    simp only [ConeFamilies.mem_map2, ConeFamilies.arithmeticAction_fstProjection]
    refine ⟨fun ⟨y, hy, hx⟩ j => ⟨_, hy j, hx ▸ rfl⟩, fun h => ?_⟩
    choose w hw hx using h
    exact ⟨Sum.elim (fun p => w p.2 (.inl p.1)) fun p => w p.2 (.inr p.1),
      fun j => by convert hw j using 1; ext (_ | _) <;> rfl, funext fun p => congrFun (hx p.2) p.1⟩

theorem tau_projection_replicateSum (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.Generated S) :
    A.tau2 (projLeft _ _) (replicateSum n S) = n * A.tau2 (projLeft ι κ) S := by
  rw [ArithmeticModel.tau_eq_toReal_extendedTau (ArithmeticModel.matrix_cost_ne_top_of_generated _ (generated_replicateSum n h)), replicateSum,
    localDefect_reindex (Equiv.sumProdDistrib _ _ _) (.refl _) (t := blockDiagRepeat n (projLeft ι κ)) ?_, localDefect_blockDiagRepeat]
  · simp [ArithmeticModel.tau_eq_toReal_extendedTau (ArithmeticModel.matrix_cost_ne_top_of_generated _ h)]
  rintro ⟨a, j⟩ ⟨b | b, j'⟩ <;> simp only [projLeft, blockDiagRepeat, Matrix.blockDiagonal_apply] <;>
    split_ifs <;> simp_all [Equiv.sumProdDistrib]

end ConeFamilies
end ArithmeticModel
end AuxiliaryTheory
