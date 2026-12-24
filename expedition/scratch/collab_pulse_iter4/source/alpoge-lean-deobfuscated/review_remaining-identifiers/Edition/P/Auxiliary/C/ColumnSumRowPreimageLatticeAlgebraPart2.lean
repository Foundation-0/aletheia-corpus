/- Reading edition
Establishes membership, monotonicity and lattice identities for column sums and row
preimages of submodule systems, including block matrices, identity matrices and Kronecker
products with identity, plus left and right extensions.
-/

module

public import P.Auxiliary.O.OrderedMatrixRankRealizations
public import P.Auxiliary.B.BasicGeneratedSubspaceDimension
public import P.Analytic.P.PairedImportBundleE
import P.Auxiliary.S.SubmoduleLatticeRankLemmasPart2
import P.Auxiliary.T.TensorSubmoduleDimensionMultiplicativity

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Congruence2
open SubmoduleModel.Sub

section Comparison3
variable {M : SubmoduleModel.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem mapVector_le_sigma (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) (i : ι) :
    mapVector (fun m => q m i) (U i) ≤ span2 q U :=
  PathDensity.mapVector_le_sigma q U i

theorem column_sum_le {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B : M.Sub μ}
    (h : ∀ i, mapVector (fun m => q m i) (U i) ≤ B) : span2 q U ≤ B :=
  Finset.sup_le fun i _ => h i

theorem mem_vectorImage {v : μ → ℚ} {U : M.Sub Unit} {x} :
    x ∈ (mapVector v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y :=
  SubmoduleModel.Sub.mem_vectorImage

theorem mem_column_sum_iff {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (span2 q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = act2 M.W q y := by
  classical
  constructor
  · intro hx
    have hle : span2 q U ≤ (univ.inf fun i => (U i).comap2 (coordinateMatrix ℚ fun _ : Unit => i)).map q := by
      refine column_sum_le fun i => fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := mem_vectorImage.1 hx
      refine ⟨Pi.single i y, mem_finset_inf.2 fun j _ => mem_comap_coordinateMatrix.2 ?_, ?_⟩
      · by_cases h : j = i
        · subst h; simpa using hy
        · simp only [Pi.single_eq_of_ne h]; exact (U j).1.zero_mem
      · funext m; simp [arithmeticAction_apply, Pi.single_apply]
    obtain ⟨y, hy, rfl⟩ := hle hx
    exact ⟨y, fun i => mem_comap_coordinateMatrix.1 (mem_finset_inf.1 hy i (mem_univ i)), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have : act2 M.W q y = ∑ i, fun m => q m i • y i := by
      funext m; simp [arithmeticAction_apply, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => mapVector_le_sigma q U i (mem_vectorImage.2 ⟨y i, hy i, rfl⟩)

theorem mem_product_iff {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (matrixComapInf p K).1 ↔ ∀ k, (fun _ => act2 M.W p x k) ∈ (K k).1 := by
  simp only [PlanarValuation.matrixComapInf, mem_finset_inf, mem_univ, true_implies]
  rfl

theorem one_eq_pow [DecidableEq μ] (K : M.Sub Unit) :
    matrixComapInf (1 : Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  ext2 fun x => by simp only [Congruence2.mem_product_iff, arithmeticAction_one_apply, mem_step_iff_fixed]

theorem span_one [DecidableEq μ] (U : μ → M.Sub Unit) : span2 (1 : Matrix μ μ ℚ) U = matrixComapInf 1 U :=
  ext2 fun x => by simp [Congruence2.mem_column_sum_iff, Congruence2.mem_product_iff, arithmeticAction_one_apply]

theorem pow_top : pow μ (⊤ : M.Sub Unit) = ⊤ :=
  SubmoduleModel.Sub.pow_top

theorem pow_mono {U V : M.Sub Unit} (h : U ≤ V) : pow μ U ≤ pow μ V :=
  PathDensity.pow_mono h

theorem mapVector_le_pow (v : μ → ℚ) (U : M.Sub Unit) : mapVector v U ≤ pow μ U :=
  PathDensity.mapVector_le_pow v U

theorem mapVector_sup (v : μ → ℚ) (U V : M.Sub Unit) : mapVector v (U ⊔ V) = mapVector v U ⊔ mapVector v V :=
  PathDensity.mapVector_sup v U V

theorem sigma_le_pow (q : Matrix μ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    span2 q U ≤ pow μ A :=
  PathDensity.sigma_le_pow q h

theorem span_fromCols (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit)
    (U' : ι' → M.Sub Unit) :
    span2 (Matrix.fromCols q q') (Sum.elim U U') = span2 q U ⊔ span2 q' U' :=
  PathDensity.span_fromCols q q' U U'

theorem cutOut_fromRows (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit)
    (K' : κ' → M.Sub Unit) :
    matrixComapInf (Matrix.fromRows p p') (Sum.elim K K') = matrixComapInf p K ⊓ matrixComapInf p' K' :=
  ext2 fun x => by
    simp only [Congruence2.mem_product_iff, arithmeticAction_fromRows, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      SubmoduleModel.Sub.mem_inf2]

theorem cutOut_of_isEmpty [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : matrixComapInf p K = ⊤ := by
  rw [PlanarValuation.matrixComapInf, Finset.univ_eq_empty, Finset.inf_empty]

theorem column_sum_le_sup_pow_of_expansion (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit}
    {U' : ι' → M.Sub Unit} {K : M.Sub Unit}
    (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧
      ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    span2 q U ≤ span2 q' U' ⊔ pow μ K := by
  refine column_sum_le fun i x hx => ?_
  obtain ⟨c, hq, hc⟩ := h i
  obtain ⟨y, hy, rfl⟩ := mem_vectorImage.1 hx
  have e : (fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m
    simp only [hq m, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, smul_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases h0 : c j = 0
  · simp [h0]
  refine Submodule.smul_mem _ _ ?_
  refine ((SubmoduleModel.Sub.map_mono2 _ (hc j h0)).trans ?_) (mem_vectorImage.2 ⟨y, hy, rfl⟩)
  exact (SubmoduleModel.Sub.map_sup2 _ _ _).le.trans (sup_le_sup (mapVector_le_sigma q' U' j) (mapVector_le_pow _ K))

def left (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  univ.inf fun k : κ => S.comap2 (coordinateMatrix ℚ fun i => (i, k))
def right (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  univ.inf fun i : ι => T.comap2 (coordinateMatrix ℚ fun k => (i, k))

theorem mem_left_iff {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp [left, mem_finset_inf, coordinateMatrix_action]
theorem mem_right_iff {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp [right, mem_finset_inf, coordinateMatrix_action]

theorem product_eq_left_inf_right (S : M.Sub ι) (T : M.Sub κ) : S.vectorTimesRow T = left κ S ⊓ right ι T :=
  ext2 fun x => by simp only [SubFamily2.mem_tensor_iff, SubmoduleModel.Sub.mem_inf2, mem_left_iff, mem_right_iff]

omit [Fintype μ] in
theorem arithmetic_action_kronecker_one [DecidableEq κ] (t : Matrix μ ι ℚ) (x : ι × κ → M.W) (p : μ × κ) :
    act2 M.W (t ⊗ₖ (1 : Matrix κ κ ℚ)) x p = act2 M.W t (fun i => x (i, p.2)) p.1 := by
  simp [arithmeticAction_apply, Fintype.sum_prod_type, Matrix.one_apply]

omit [Fintype μ] in
theorem arithmetic_action_one_kronecker [DecidableEq ι] (t : Matrix μ κ ℚ) (x : ι × κ → M.W) (p : ι × μ) :
    act2 M.W ((1 : Matrix ι ι ℚ) ⊗ₖ t) x p = act2 M.W t (fun k => x (p.1, k)) p.2 := by
  simp [arithmeticAction_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem left_row_preimage [DecidableEq μ'] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    left μ' (matrixComapInf p K) = matrixComapInf (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun k => K k.1 :=
  ext2 fun x => by
    simp only [mem_left_iff, Congruence2.mem_product_iff, arithmetic_action_kronecker_one, Prod.forall]
    exact forall_comm

theorem right_row_preimage [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (matrixComapInf p K) = matrixComapInf ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  ext2 fun x => by simp only [mem_right_iff, Congruence2.mem_product_iff, arithmetic_action_one_kronecker, Prod.forall]

theorem left_column_sum [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (span2 q U) = span2 (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine ext2 fun x => ?_
  simp only [mem_left_iff, Congruence2.mem_column_sum_iff]
  constructor
  · intro h
    choose y hy hx using h
    exact ⟨fun p => y p.2 p.1, fun p => hy p.2 p.1,
      funext fun p => by rw [arithmetic_action_kronecker_one]; exact congrFun (hx p.2) p.1⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun m => arithmetic_action_kronecker_one q y (m, k)⟩

theorem right_column_sum [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (span2 q U) = span2 ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine ext2 fun x => ?_
  simp only [mem_right_iff, Congruence2.mem_column_sum_iff]
  constructor
  · intro h
    choose y hy hx using h
    exact ⟨fun p => y p.1 p.2, fun p => hy p.1 p.2,
      funext fun p => by rw [arithmetic_action_one_kronecker]; exact congrFun (hx p.1) p.2⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨fun k => y (i, k), fun k => hy (i, k), funext fun m => arithmetic_action_one_kronecker q y (i, m)⟩
end Comparison3

theorem basic_generated_sum_or_preimage {M : FiniteRankModel.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : BasicGenerated B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit),
      (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧ ((∃ q, S = span2 q U) ∨ ∃ p, S = matrixComapInf p U) := by
  cases h with
  | sum v U hU =>
    exact ⟨_, inferInstance, U, fun k => (hU k).imp_right Or.inl,
      Or.inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | ker v U hU =>
    refine ⟨_, inferInstance, Sum.elim U fun _ => ⊥, ?_, Or.inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      · exact (hU i).imp_right Or.inl
      · exact Or.inr (Or.inr rfl)
    rw [cutOut_fromRows, ← span_one, PlanarValuation.span2, Finset.sup_univ_eq_iSup]
    congr 1
    · exact iSup_congr fun i => congrArg (mapVector · (U i)) (funext fun m => by
        simp [Matrix.one_apply, Pi.single_apply])
    · exact ext2 fun x => by
        simp [Congruence2.mem_product_iff, mem_comap2, mem_bot2, funext_iff]

end AuxiliaryTheory.PlanarValuation.Congruence2
