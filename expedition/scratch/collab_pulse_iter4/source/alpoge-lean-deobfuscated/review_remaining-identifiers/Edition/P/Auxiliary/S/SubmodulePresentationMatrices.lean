/- Reading edition
Develops integer matrix presentations of generated subobjects, proving casting identities,
closure under maps and intersections, completeness for generated families, and a dimension
formula.
-/

module
public import P.Auxiliary.L.LatticeExpressionNormalForms
public import P.Analytic.P.PairedImportBundleE

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
namespace SubmodulePresentations
open SubmoduleModel SubmoduleModel.Sub Matrix
universe u

private theorem sum_elim_eq_zero_iff {α β W : Type*} [Zero W] {a : α → W} {b : β → W} :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by simp [funext_iff, Sum.forall]

section Calculus
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ μ ι' κ' : Type}

theorem castMatrix_int (t : Matrix κ ι ℤ) : intMatrixCast ℤ t = t := by ext; simp
theorem castMatrix_one [DecidableEq ι] : intMatrixCast R (1 : Matrix ι ι ℤ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
theorem castMatrix_zero : intMatrixCast R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem castMatrix_neg (t : Matrix κ ι ℤ) : intMatrixCast R (-t) = -intMatrixCast R t := Matrix.map_neg _ Int.cast_neg t
theorem castMatrix_selectionMatrix (f : κ → ι) : intMatrixCast R (selectionMatrix ℤ f) = selectionMatrix R f := selection_map (Int.castRingHom R) f
theorem castMatrix_mul [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast R (s * t) =
    intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem castMatrix_fromRows (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    intMatrixCast R (fromRows s t) = fromRows (intMatrixCast R s) (intMatrixCast R t) := by ext (i | i) j <;> rfl
theorem int_matrix_cast_from_cols2 (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    intMatrixCast R (fromCols s t) = fromCols (intMatrixCast R s) (intMatrixCast R t) := by ext i (j | j) <;> rfl
theorem castMatrix_blockDiagonalPair (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    intMatrixCast R (fromBlocks s 0 0 t) = fromBlocks (intMatrixCast R s) 0 0 (intMatrixCast R t) := by
  ext (i | i) (j | j) <;> simp
theorem exists_unit_smul_intMatrix [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • intMatrixCast ℚ t' := by
  let D := ∏ k, ∏ i, (t k i).den
  have hD : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 <| Finset.prod_ne_zero_iff.2 fun k _ =>
    Finset.prod_ne_zero_iff.2 fun i _ => (t k i).den_ne_zero
  have key : ∀ q : ℚ, q.den ∣ D → ((q.num * (D / q.den : ℕ) : ℤ) : ℚ) = q * D := by
    rintro q ⟨e, he⟩
    rw [he, Nat.mul_div_cancel_left _ q.den_pos]
    push_cast
    rw [← Rat.mul_den_eq_num]; ring
  refine ⟨(D : ℚ)⁻¹, Matrix.of fun k i => (t k i).num * (D / (t k i).den : ℕ),
      (inv_ne_zero hD).isUnit, ?_⟩
  ext k i
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  rw [key _ ((Finset.dvd_prod_of_mem (fun i => (t k i).den) (Finset.mem_univ i)).trans
    (Finset.dvd_prod_of_mem (fun k => ∏ i, (t k i).den) (Finset.mem_univ k)))]
  field_simp

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem comap_fromRows_bot (s : Matrix κ ι R) (t : Matrix μ ι R) :
    comap2 (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = comap2 s ⊥ ⊓ comap2 t ⊥ :=
  Sub.ext2 fun x => by simp only [Sub.mem_inf2, Sub.mem_comap2, Sub.mem_bot2, arithmeticAction_fromRows,
      sum_elim_eq_zero_iff]

theorem columnSpan_le_pow (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    columnImageSpan v U ≤ V.pow ι := Finset.sup_le fun i _ => by
  have := Sub.map_pow_le (Matrix.of fun j (_ : Unit) => v j i) (U i)
  rw [Sub.pow_unit] at this
  exact this.trans fun _ hx => Sub.mem_step_iff_fixed.2 fun j => h i (Sub.mem_step_iff_fixed.1 hx j)

theorem columnSpan_fromCols (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    columnImageSpan (fromCols v v') (Sum.elim U U') = columnImageSpan v U ⊔ columnImageSpan v' U' := by
  simp only [Sub.columnImageSpan]
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem columnSpan_fromBlocks (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    columnImageSpan (fromBlocks v 0 0 v') (Sum.elim U U') = (columnImageSpan v U).blockSum (columnImageSpan v' U') := by
  classical
  have hl : columnImageSpan (fromRows v (0 : Matrix ι' κ R)) U =
      (columnImageSpan v U).map (fromRows (1 : Matrix ι ι R) 0) := by
    rw [Sub.map_combine, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have hr : columnImageSpan (fromRows (0 : Matrix ι κ' R) v') U' =
      (columnImageSpan v' U').map (fromRows (0 : Matrix ι ι' R) 1) := by
    rw [Sub.map_combine, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [← fromCols_fromRows_eq_fromBlocks, columnSpan_fromCols, hl, hr, ← Sub.map_blockSum_fromCols,
    fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.map_one2]

theorem stack_eq_columnSpan_selection (U : κ → M.Sub Unit) : Sub.stack U = columnImageSpan (selectionMatrix R Prod.snd) U := by
  classical
  have e : (fun j (q : Unit × κ) => selectionMatrix R Prod.snd j q.2) =
      (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩; simp [selectionMatrix, one_apply, eq_comm]
  rw [Sub.combine_eq_stack_map, e, Sub.map_one2]

theorem map_block_kernel_eq_inf (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.blockSum X' ⊓ comap2 (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ comap2 k ⊥).map p ⊓ (X' ⊓ comap2 k' ⊥).map p' := Sub.ext2 fun y => by
  simp only [Sub.mem_map2, Sub.mem_inf2, Sub.mem_prod2, Sub.mem_comap2, Sub.mem_bot2, arithmeticAction_fromRows,
      arithmeticAction_fromBlocks,
    arithmeticAction_fromCols, arithmeticAction_zero_apply, arithmeticAction_neg_apply, add_zero, zero_add, sum_elim_eq_zero_iff, add_neg_eq_zero]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, hp⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, hp.symm⟩
  · rintro ⟨⟨a, ⟨ha, hk⟩, rfl⟩, a', ⟨ha', hk'⟩, hp⟩
    exact ⟨Sum.elim a a', ⟨⟨ha, ha'⟩, ⟨hk, hk'⟩, hp.symm⟩, rfl⟩
end Calculus

structure MatrixPresentation (A ι : Type) : Type 1 where
  (ρ κ μ : Type)
  [rhoFintype : Fintype ρ]
  [fintypeKappa : Fintype κ]
  [fintypeMu2 : Fintype μ]
  v : Matrix ρ κ ℤ
  a : κ → A
  k : Matrix μ ρ ℤ
  p : Matrix ι ρ ℤ
attribute [instance] MatrixPresentation.rhoFintype MatrixPresentation.fintypeKappa MatrixPresentation.fintypeMu2

namespace MatrixPresentation
variable {A ι κ : Type} [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {M : SubmoduleModel.{u} R}

def eval (d : MatrixPresentation A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  (columnImageSpan (intMatrixCast R d.v) (fun i => U (d.a i)) ⊓ comap2 (intMatrixCast R d.k) ⊥).map (intMatrixCast R d.p)

def gen (a : A) : MatrixPresentation A Unit := ⟨Unit, Unit, Unit, 1, fun _ => a, 0, 1⟩
def map (t : Matrix κ ι ℤ) (d : MatrixPresentation A ι) : MatrixPresentation A κ := ⟨d.ρ, d.κ, d.μ, d.v, d.a, d.k, t * d.p⟩
def inf2 (d d' : MatrixPresentation A ι) : MatrixPresentation A ι :=
  ⟨d.ρ ⊕ d'.ρ, d.κ ⊕ d'.κ, (d.μ ⊕ d'.μ) ⊕ ι, fromBlocks d.v 0 0 d'.v, Sum.elim d.a d'.a,
    fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)), fromCols d.p 0⟩

variable (U : A → M.Sub Unit)

theorem eval_gen (a : A) : (gen a).eval U = U a := by
  have h0 : comap2 (0 : Matrix Unit Unit R) (⊥ : M.Sub Unit) = ⊤ := top_unique fun x _ => by simp
  have h1 : (Matrix.of fun i (_ : Unit) => (1 : Matrix Unit Unit R) i default) = 1 := by ext; simp
  have e : (gen a).eval U = Sub.map (intMatrixCast R (1 : Matrix Unit Unit ℤ))
      (columnImageSpan (intMatrixCast R (1 : Matrix Unit Unit ℤ)) (fun _ : Unit => U a) ⊓ comap2 (intMatrixCast R (0 : Matrix Unit Unit ℤ)) ⊥) := rfl
  rw [e, castMatrix_one, castMatrix_zero, h0, inf_top_eq, Sub.map_one2]
  simp only [Sub.columnImageSpan, Finset.univ_unique, Finset.sup_singleton]
  show Sub.map _ (U a) = U a
  rw [h1, Sub.map_one2]

theorem eval_map2 (t : Matrix κ ι ℤ) (d : MatrixPresentation A ι) :
    (d.map t).eval U = (d.eval U).map (intMatrixCast R t) := by
  unfold eval
  rw [Sub.map_map2, ← castMatrix_mul]
  rfl

theorem eval_inf (d d' : MatrixPresentation A ι) : (d.inf2 d').eval U = d.eval U ⊓ d'.eval U := by
  have hU : (fun i => U (Sum.elim d.a d'.a i)) =
      Sum.elim (fun i => U (d.a i)) (fun i => U (d'.a i)) := by
    funext i; cases i <;> rfl
  show Sub.map (intMatrixCast R (fromCols d.p 0)) (columnImageSpan (intMatrixCast R (fromBlocks d.v 0 0 d'.v))
    (fun i => U (Sum.elim d.a d'.a i)) ⊓ comap2 (intMatrixCast R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)))) ⊥) = _
  rw [hU, int_matrix_cast_from_cols2, castMatrix_blockDiagonalPair, castMatrix_fromRows, castMatrix_blockDiagonalPair, int_matrix_cast_from_cols2,
      castMatrix_neg, castMatrix_zero,
    columnSpan_fromBlocks, map_block_kernel_eq_inf]
  rfl

theorem exists_presentation_of_generated {M : SubmoduleModel.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : Generated (Set.range U) ι S) : ∃ d : MatrixPresentation A ι, d.eval U = S := by
  obtain ⟨a₀, ha₀⟩ := top
  obtain ⟨w, rfl⟩ := (SubmoduleModel.generated_iff_exists_expr U S).1 h
  obtain ⟨n, m, a, k, p, hw⟩ := w.exists_gaussian_dim
  obtain ⟨c, k', hc, rfl⟩ := exists_unit_smul_intMatrix k
  obtain ⟨c', p', hc', rfl⟩ := exists_unit_smul_intMatrix p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, selectionMatrix ℤ Prod.snd, fun j => (a j).elim a₀ id, k', p'⟩, ?_⟩
  have e : (fun j => U ((a j).elim a₀ id)) = fun j => (a j).elim ⊤ U :=
      funext fun j => by cases a j <;> simp [ha₀]
  rw [hw M U, Sub.map_smul_of_isUnit hc', Sub.comap_smul_of_isUnit hc]
  show Sub.map _ (columnImageSpan (intMatrixCast ℚ (selectionMatrix ℤ Prod.snd)) (fun j => U ((a j).elim a₀ id)) ⊓ _) = _
  rw [castMatrix_selectionMatrix, ← stack_eq_columnSpan_selection, e]

theorem exists_dim_formula {M : FiniteRankModel.{u} R} (U : A → M.Sub Unit) (d : MatrixPresentation A ι) : FiniteRankModel.size2 (M := M) (d.eval U) =
    FiniteRankModel.size2 (M := M) (columnImageSpan (intMatrixCast R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      FiniteRankModel.size2 (M := M) (columnImageSpan (intMatrixCast R (d.k * d.v)) fun i => U (d.a i)) := by
  rw [eval, castMatrix_mul, castMatrix_mul, castMatrix_fromRows, ← Sub.map_combine, ← Sub.map_combine]
  have h1 := FiniteRankModel.dim_eq_map_add_ker (M := M) (intMatrixCast R d.p) ((columnImageSpan (intMatrixCast R d.v) fun i => U (d.a i)) ⊓ comap2 (intMatrixCast R d.k) ⊥)
  have h2 := FiniteRankModel.dim_eq_map_add_ker (M := M) (intMatrixCast R d.k) (columnImageSpan (intMatrixCast R d.v) fun i => U (d.a i))
  have h3 := FiniteRankModel.dim_eq_map_add_ker (M := M) (fromRows (intMatrixCast R d.k) (intMatrixCast R d.p)) (columnImageSpan (intMatrixCast R d.v) fun i => U (d.a i))
  rw [comap_fromRows_bot, ← inf_assoc] at h3
  linarith
end MatrixPresentation

end SubmodulePresentations
end AuxiliaryTheory
