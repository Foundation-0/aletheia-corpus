/- Reading edition
Defines transfer certificates given by injective integer matrices with bounded entries and
a real value, shows invariance under scaling and additivity under block sums, and derives
closure properties of the induced relation.
-/

module
public import P.Auxiliary.E.EquivariantBasisChangeMonoid
public import P.Auxiliary.S.SubmoduleIterationGainBound

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GeneratedSubmoduleCone
open ArithmeticModel

variable {A : ArithmeticModel} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem row_log_cost_smul {q : ℤ} (hq : q ≠ 0) (g : Matrix κ ι ℤ) : logRowSupport (q • g) = logRowSupport g := by
  simp only [logRowSupport, Matrix.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hq, false_or]

theorem row_log_cost_reindex_rows (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : logRowSupport (g.submatrix f id) = logRowSupport g :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem row_log_cost_from_rows (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    logRowSupport (Matrix.fromRows g g') = logRowSupport g + logRowSupport g' := by
  simp only [logRowSupport, Fintype.sum_sum_type]
  rfl

private theorem card_filter_sum_inl {p : ι ⊕ ι' → Prop} {q : ι → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (hl : ∀ i, p (.inl i) ↔ q i) (hr : ∀ i, ¬ p (.inr i)) :
    (@Finset.filter _ p dp Finset.univ).card = (@Finset.filter _ q dq Finset.univ).card := by
  have e : @Finset.filter _ p dp Finset.univ = (@Finset.filter _ q dq Finset.univ).map Function.Embedding.inl := by
    ext j
    rcases j with i | i <;> simp [hl, hr]
  rw [e, Finset.card_map]

private theorem card_filter_sum_inr {p : ι' ⊕ ι → Prop} {q : ι → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (hl : ∀ i, ¬ p (.inl i)) (hr : ∀ i, p (.inr i) ↔ q i) :
    (@Finset.filter _ p dp Finset.univ).card = (@Finset.filter _ q dq Finset.univ).card := by
  have e : @Finset.filter _ p dp Finset.univ = (@Finset.filter _ q dq Finset.univ).map Function.Embedding.inr := by
    ext j
    rcases j with i | i <;> simp [hl, hr]
  rw [e, Finset.card_map]

theorem row_log_cost_block_diagonal (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    logRowSupport (Matrix.fromBlocks g 0 0 g') = logRowSupport g + logRowSupport g' := by
  simp only [logRowSupport, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · exact congrArg (fun n : ℕ => Real.log (1 + (n : ℝ)))
      (card_filter_sum_inl (fun i => by exact Iff.rfl) (fun i => by simp))
  · exact congrArg (fun n : ℕ => Real.log (1 + (n : ℝ)))
      (card_filter_sum_inr (fun i => by simp) (fun i => by exact Iff.rfl))

theorem row_log_cost_one [DecidableEq ι] : logRowSupport (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have e : ∀ k : ι, ({i | (1 : Matrix ι ι ℤ) k i ≠ 0} : Finset ι) = {k} := fun k => by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [logRowSupport, e, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

theorem injective_mulVec_one [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec := fun x y h => by
  simpa only [Matrix.one_mulVec] using h

omit [Fintype κ] [Fintype κ'] in
private theorem injective_submatrix_mulVec {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (f : κ' ≃ κ) :
    Function.Injective (g.submatrix f id).mulVec := fun x y h => hg <| funext fun k => by
  simpa [Matrix.mulVec, dotProduct] using congrFun h (f.symm k)

structure TransferCertificate (A : ArithmeticModel) : Type 1 where
  {ι : Type}
  {κ₁ : Type}
  {κ₂ : Type}
  [fin : Fintype ι]
  [integrableShift : Fintype κ₁]
  [integrablePt : Fintype κ₂]
  S : A.M.Sub ι
  word : A.Generated S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  R : ℕ
  one_le : 1 ≤ R
  bound : ∀ k i, (g k i).natAbs ≤ R
attribute [instance] TransferCertificate.fin TransferCertificate.integrableShift TransferCertificate.integrablePt

namespace TransferCertificate
variable (p p' : TransferCertificate A)

theorem generated_image : A.Generated (mapIntMatrix p.g p.S) := generated_map _ p.word
def toBasisChange : EquivariantBasisChanges A := weightLevelSet p.S p.word
def targetClass : EquivariantBasisChanges A :=
  weightLevelSet (sharp_inequalities_and_all_degrees (mapIntMatrix p.g p.S)) (generated_map _ p.generated_image) + weightLevelSet (flat (mapIntMatrix p.g p.S)) (generated_comap _ p.generated_image)
def val : ℝ := A.tau2 p.g p.S + A.tau2 (projLeft p.κ₁ p.κ₂) (mapIntMatrix p.g p.S) - FiniteRankModel.size2 p.S * Real.log p.R - logRowSupport p.g

def scale_transfer_props (q : ℕ) (hq : 1 ≤ q) : TransferCertificate A where
  S := p.S
  word := p.word
  g := (q : ℤ) • p.g
  inj x y h := p.inj <| smul_right_injective _ (show (q : ℤ) ≠ 0 by omega) <| by
    simpa only [Matrix.smul_mulVec] using h
  R := q * p.R
  one_le := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by have := p.one_le; omega))
  bound k i := by
    simpa only [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] using
      Nat.mul_le_mul_left q (p.bound k i)

private theorem targetClass_eq_of_eq {X : A.M.Sub (p.κ₁ ⊕ p.κ₂)} (e : mapIntMatrix p.g p.S = X) (h : A.Generated X) :
    p.targetClass = weightLevelSet (sharp_inequalities_and_all_degrees X) (generated_map _ h) + weightLevelSet (flat X) (generated_comap _ h) := by
  subst e; rfl

theorem targetClass_scale (q : ℕ) (hq : 1 ≤ q) : (p.scale_transfer_props q hq).targetClass = p.targetClass :=
  ((p.scale_transfer_props q hq).targetClass_eq_of_eq (int_image_smul_of_ne_zero (show (q : ℤ) ≠ 0 by omega) p.g p.S) p.generated_image).trans rfl

theorem val_scale (q : ℕ) (hq : 1 ≤ q) : (p.scale_transfer_props q hq).val = p.val := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hR : (p.R : ℝ) ≠ 0 := by exact_mod_cast (show p.R ≠ 0 by have := p.one_le; omega)
  show A.tau2 ((q : ℤ) • p.g) p.S + A.tau2 (projLeft p.κ₁ p.κ₂) (mapIntMatrix ((q : ℤ) • p.g) p.S) -
      FiniteRankModel.size2 p.S * Real.log ((q * p.R : ℕ) : ℝ) - logRowSupport ((q : ℤ) • p.g) = p.val
  rw [tau_smul hq p.inj p.word, int_image_smul_of_ne_zero (show (q : ℤ) ≠ 0 by omega), row_log_cost_smul (show (q : ℤ) ≠ 0 by omega),
    Nat.cast_mul, Real.log_mul hq' hR, val]
  ring

abbrev blockRowEquiv : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

theorem injective_reindexed_block_mulVec : Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.blockRowEquiv p').symm id).mulVec := by
  intro x y h
  have h₁ := injective_submatrix_mulVec (g := Matrix.fromBlocks p.g 0 0 p'.g) (fun x y h => ?_) (p.blockRowEquiv p').symm h
  · exact h₁
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
  simp only [Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h
  have l : x ∘ Sum.inl = y ∘ Sum.inl := p.inj (funext fun k => congrFun h (Sum.inl k))
  have r : x ∘ Sum.inr = y ∘ Sum.inr := p'.inj (funext fun k => congrFun h (Sum.inr k))
  funext j
  cases j with
  | inl i => exact congrFun l i
  | inr i => exact congrFun r i

def add (h : p'.R = p.R) : TransferCertificate A where
  S := blockSum2 p.S p'.S
  word := generated_direct_sum p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.blockRowEquiv p').symm id
  inj := p.injective_reindexed_block_mulVec p'
  R := p.R
  one_le := p.one_le
  bound k i := by
    simp only [Matrix.submatrix_apply, id]
    generalize (p.blockRowEquiv p').symm k = k'
    rcases k' with k' | k' <;> rcases i with i | i
    · exact p.bound k' i
    · simp
    · simp
    · exact h ▸ p'.bound k' i

theorem image_add_eq_reindexed_directSum (h : p'.R = p.R) :
    mapIntMatrix (p.add p' h).g (p.add p' h).S = perm_matrix (p.blockRowEquiv p') (blockSum2 (mapIntMatrix p.g p.S) (mapIntMatrix p'.g p'.S)) := by
  show mapIntMatrix ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.blockRowEquiv p').symm id) (blockSum2 p.S p'.S) = _
  rw [int_image_reindex_rows, map_blockDiagonal_directSum]

theorem targetClass_add (h : p'.R = p.R) : (p.add p' h).targetClass = p.targetClass + p'.targetClass := by
  have e₁ : sharp_inequalities_and_all_degrees (mapIntMatrix (p.add p' h).g (p.add p' h).S) = blockSum2 (sharp_inequalities_and_all_degrees (mapIntMatrix p.g p.S)) (sharp_inequalities_and_all_degrees (mapIntMatrix p'.g p'.S)) :=
    (congrArg sharp_inequalities_and_all_degrees (p.image_add_eq_reindexed_directSum p' h)).trans (fst_projection_shuffle_blockSum _ _)
  have e₂ : flat (mapIntMatrix (p.add p' h).g (p.add p' h).S) = blockSum2 (flat (mapIntMatrix p.g p.S)) (flat (mapIntMatrix p'.g p'.S)) :=
    (congrArg flat (p.image_add_eq_reindexed_directSum p' h)).trans (flat_shuffle_blockSum _ _)
  calc (p.add p' h).targetClass
      = weightLevelSet (blockSum2 (sharp_inequalities_and_all_degrees (mapIntMatrix p.g p.S)) (sharp_inequalities_and_all_degrees (mapIntMatrix p'.g p'.S)))
          (generated_direct_sum (generated_map _ p.generated_image) (generated_map _ p'.generated_image)) +
        weightLevelSet (blockSum2 (flat (mapIntMatrix p.g p.S)) (flat (mapIntMatrix p'.g p'.S)))
          (generated_direct_sum (generated_comap _ p.generated_image) (generated_comap _ p'.generated_image)) :=
        congrArg₂ (· + ·) (class_eq_of_eventually_eq e₁ _ _) (class_eq_of_eventually_eq e₂ _ _)
    _ = p.targetClass + p'.targetClass := by
        rw [class_directSum (generated_map _ p.generated_image) (generated_map _ p'.generated_image),
          class_directSum (generated_comap _ p.generated_image) (generated_comap _ p'.generated_image)]
        exact add_add_add_comm _ _ _ _

theorem fst_projection_block_diagonal : projLeft (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (projLeft p.κ₁ p.κ₂) 0 0 (projLeft p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm (p.blockRowEquiv p').symm := by
  ext i j
  rcases i with i | i <;> rcases j with (j | j) | (j | j) <;>
    simp [projLeft, Equiv.sumSumSumComm, Matrix.fromBlocks] <;> split_ifs <;> simp_all

theorem mem_and_val_add (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have t₁ : A.tau2 (p.add p' h).g (p.add p' h).S = A.tau2 p.g p.S + A.tau2 p'.g p'.S := by
    have e := tau_reindex (Equiv.refl _) (p.blockRowEquiv p') (Matrix.fromBlocks p.g 0 0 p'.g) (blockSum2 p.S p'.S)
    rw [perm_matrix_refl, tau_fromBlocks _ _ p.word p'.word] at e
    exact e
  have t₂ : A.tau2 (projLeft (p.add p' h).κ₁ (p.add p' h).κ₂) (mapIntMatrix (p.add p' h).g (p.add p' h).S) =
      A.tau2 (projLeft p.κ₁ p.κ₂) (mapIntMatrix p.g p.S) + A.tau2 (projLeft p'.κ₁ p'.κ₂) (mapIntMatrix p'.g p'.S) := by
    have e := tau_reindex (p.blockRowEquiv p') (Equiv.refl _)
      (Matrix.fromBlocks (projLeft p.κ₁ p.κ₂) 0 0 (projLeft p'.κ₁ p'.κ₂)) (blockSum2 (mapIntMatrix p.g p.S) (mapIntMatrix p'.g p'.S))
    rw [tau_fromBlocks _ _ p.generated_image p'.generated_image, ← fst_projection_block_diagonal, ← image_add_eq_reindexed_directSum p p' h] at e
    exact e
  have l : FiniteRankModel.size2 (p.add p' h).S = FiniteRankModel.size2 p.S + FiniteRankModel.size2 p'.S := FiniteRankModel.dim_sum p.S p'.S
  have m : logRowSupport (p.add p' h).g = logRowSupport p.g + logRowSupport p'.g :=
    (row_log_cost_reindex_rows _ (p.blockRowEquiv p').symm).trans (row_log_cost_block_diagonal _ _)
  have r : ((p.add p' h).R : ℝ) = p.R := rfl
  simp only [val, t₁, t₂, l, m, r, h]
  ring

end TransferCertificate

def PolynomialAction (a b : EquivariantBasisChanges A) (v : ℝ) : Prop := ∃ p : TransferCertificate A, p.toBasisChange = a ∧ p.targetClass = b ∧ v ≤ p.val

theorem PolynomialAction.mono {a b : EquivariantBasisChanges A} {v v' : ℝ} (h : PolynomialAction a b v) (hWitness : v' ≤ v) : PolynomialAction a b v' :=
  let ⟨p, h₁, h₂, h₃⟩ := h
  ⟨p, h₁, h₂, hWitness.trans h₃⟩

theorem PolynomialAction.add {a b a' b' : EquivariantBasisChanges A} {v v' : ℝ} (h : PolynomialAction a b v) (h' : PolynomialAction a' b' v') : PolynomialAction (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, hWitness⟩ := h
  obtain ⟨p', rfl, rfl, hv'⟩ := h'
  have hR : (p'.scale_transfer_props p.R p.one_le).R = (p.scale_transfer_props p'.R p'.one_le).R := Nat.mul_comm _ _
  refine ⟨(p.scale_transfer_props p'.R p'.one_le).add (p'.scale_transfer_props p.R p.one_le) hR, ?_, ?_, ?_⟩
  · exact class_directSum p.word p'.word _
  · rw [TransferCertificate.targetClass_add, TransferCertificate.targetClass_scale, TransferCertificate.targetClass_scale]
  · rw [TransferCertificate.mem_and_val_add, TransferCertificate.val_scale, TransferCertificate.val_scale]
    linarith

private theorem log_max_one_nat (n : ℕ) : Real.log ((max 1 n : ℕ) : ℝ) = Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [max_eq_right hn]

theorem PolynomialAction.commutant_bound_of_pow_sub {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (h : A.Generated S) :
    PolynomialAction (weightLevelSet S h) (weightLevelSet (ArithmeticModel.mapIntMatrix g S) (generated_map _ h)) (A.tau2 g S - FiniteRankModel.size2 S * Real.log (matrixHeight g) - logRowSupport g) := by
  let f : κ ⊕ Empty ≃ κ := Equiv.sumEmpty κ Empty
  let p : TransferCertificate A :=
    { S := S
      word := h
      g := g.submatrix f id
      inj := injective_submatrix_mulVec hg f
      R := max 1 (matrixHeight g)
      one_le := le_max_left _ _
      bound := fun k i => le_max_of_le_right
        (Finset.le_sup (f := fun q : κ × ι => (g q.1 q.2).natAbs) (Finset.mem_univ (f k, i))) }
  have hI : ArithmeticModel.mapIntMatrix p.g p.S = perm_matrix f.symm (ArithmeticModel.mapIntMatrix g S) := int_image_reindex_rows g f.symm S
  have e₁ : sharp_inequalities_and_all_degrees (ArithmeticModel.mapIntMatrix p.g p.S) = ArithmeticModel.mapIntMatrix g S := by
    rw [hI]
    refine sub_ext fun y => ?_
    rw [mem_fstProjection]
    constructor
    · rintro ⟨z, hz⟩
      exact (mem_reindex.1 hz : _)
    · intro hy
      exact ⟨isEmptyElim, mem_reindex.2 hy⟩
  refine ⟨p, rfl, ?_, ?_⟩
  · show weightLevelSet (sharp_inequalities_and_all_degrees (ArithmeticModel.mapIntMatrix p.g p.S)) _ + weightLevelSet (flat (ArithmeticModel.mapIntMatrix p.g p.S)) _ = _
    rw [empty_class_eq_zero (generated_comap _ p.generated_image), add_zero, class_eq_of_eventually_eq e₁ _ (generated_map _ h)]
  · have t : A.tau2 p.g p.S = A.tau2 g S := by
      have e := tau_reindex (Equiv.refl ι) f.symm g S
      rw [perm_matrix_refl] at e
      exact e
    have hn : 0 ≤ A.tau2 (projLeft κ Empty) (ArithmeticModel.mapIntMatrix p.g p.S) := tau_nonneg _ p.generated_image
    show _ ≤ A.tau2 p.g p.S + A.tau2 (projLeft κ Empty) (ArithmeticModel.mapIntMatrix p.g p.S) - FiniteRankModel.size2 S * Real.log ((max 1 (matrixHeight g) : ℕ) : ℝ) -
      logRowSupport (g.submatrix f id)
    rw [t, log_max_one_nat, row_log_cost_reindex_rows]
    linarith

theorem PolynomialAction.cut2 {S : A.M.Sub (ι ⊕ κ)} (h : A.Generated S) :
    PolynomialAction (weightLevelSet S h) (weightLevelSet (flat S) (generated_comap _ h) + weightLevelSet (sharp_inequalities_and_all_degrees S) (generated_map _ h))
      (A.tau2 (projLeft ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2) := by
  classical
  let p : TransferCertificate A :=
    { S := S
      word := h
      g := (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
      inj := injective_mulVec_one
      R := 1
      one_le := le_rfl
      bound := fun k i => by
        rw [Matrix.one_apply]
        split_ifs <;> simp }
  have e : ArithmeticModel.mapIntMatrix p.g p.S = S := int_image_one S
  refine ⟨p, rfl, ?_, ?_⟩
  · rw [p.targetClass_eq_of_eq e h]
    exact add_comm _ _
  · have t := tau_nonneg (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    show _ ≤ A.tau2 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) S + A.tau2 (projLeft ι κ) (ArithmeticModel.mapIntMatrix p.g p.S) -
      FiniteRankModel.size2 S * Real.log ((1 : ℕ) : ℝ) - logRowSupport (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
    rw [e, row_log_cost_one, Nat.cast_one, Real.log_one, mul_zero, sub_zero]
    linarith

theorem PolynomialAction.refl2 (c : EquivariantBasisChanges A) : ∃ w, PolynomialAction c c w := by
  classical
  induction c using EquivariantBasisChanges.indicator2 with
  | h ι S h =>
    have o := PolynomialAction.commutant_bound_of_pow_sub (injective_mulVec_one (ι := ι)) h
    rw [class_eq_of_eventually_eq (int_image_one S) _ h] at o
    exact ⟨_, o⟩

theorem PolynomialAction.topPath : PolynomialAction (0 : EquivariantBasisChanges A) 0 0 := by
  have o := PolynomialAction.commutant_bound_of_pow_sub (g := (0 : Matrix Empty Empty ℤ)) (fun x y _ => Subsingleton.elim x y) (generated_bot (A := A))
  rw [empty_class_eq_zero (generated_map _ generated_bot)] at o
  refine o.mono ?_
  have t := tau_nonneg (0 : Matrix Empty Empty ℤ) (generated_bot (A := A))
  simp only [matrixHeight, logRowSupport, Finset.univ_eq_empty, Finset.sup_empty, Finset.sum_empty, Nat.bot_eq_zero,
    Nat.cast_zero, Real.log_zero, mul_zero, sub_zero]
  exact t

theorem PolynomialAction.shift_nsmul {a b : EquivariantBasisChanges A} {v : ℝ} (h : PolynomialAction a b v) (n : ℕ) : PolynomialAction (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using (PolynomialAction.topPath : PolynomialAction (0 : EquivariantBasisChanges A) 0 0)
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (ih.add h).mono (by push_cast; linarith)

end AuxiliaryTheory.GeneratedSubmoduleCone
