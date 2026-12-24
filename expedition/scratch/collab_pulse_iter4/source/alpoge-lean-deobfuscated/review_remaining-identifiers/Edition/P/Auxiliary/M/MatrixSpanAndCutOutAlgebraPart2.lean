/- Reading edition
Establishes algebraic identities for spans of column images and cut-out preimage
intersections under matrix row, column and block concatenation, multiplication, empty
index types and comaps.
-/

module

public import P.Auxiliary.O.OrderedMatrixRankRealizations
public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open Finset Matrix
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.NormRealization
open SubmoduleModel SubmoduleModel.Sub
variable {M : SubmoduleModel.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem mem_product_iff {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (matrixComapInf p K).1 ↔ ∀ k, (fun _ => act2 M.W p x k) ∈ (K k).1 := by
  simp only [matrixComapInf, mem_finset_inf, mem_univ, forall_true_left]
  rfl

theorem cutOut_fromRows (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    matrixComapInf (fromRows p p') (Sum.elim K K') = matrixComapInf p K ⊓ matrixComapInf p' K' :=
  ext2 fun x => by simp only [mem_product_iff, Sub.mem_inf2, arithmeticAction_fromRows, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem cutOut_fromBlocks (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    matrixComapInf (fromBlocks p 0 0 p') (Sum.elim K K') = (matrixComapInf p K).blockSum (matrixComapInf p' K') :=
  ext2 fun x => by
    simp only [mem_product_iff, mem_prod2, arithmeticAction_fromBlocks, arithmeticAction_zero_apply, add_zero, zero_add, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]

theorem cutOut_of_isEmpty [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : matrixComapInf p K = ⊤ := by simp [matrixComapInf]

theorem inf_pow_comap_eq_cutOut (m : Matrix μ' μ ℚ) (K : κ → M.Sub Unit) :
    ((univ.inf K).pow μ').comap2 m = matrixComapInf (m.submatrix Prod.fst id) (K ∘ (Prod.snd : μ' × κ → κ)) :=
  ext2 fun x => by
    simp only [mem_product_iff, mem_comap2, Sub.mem_step_iff_fixed, mem_finset_inf, mem_univ, forall_true_left, Prod.forall]
    rfl

theorem ones_comap_eq_inf (K : κ → M.Sub Unit) : matrixComapInf (of fun _ (_ : Unit) => 1) K = univ.inf K :=
  inf_congr rfl fun k _ => by
    have : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (comap2 · (K k)) this).trans (comap_one _)

theorem ones_map_eq_sup (U : ι → M.Sub Unit) : span2 (of fun (_ : Unit) _ => 1) U = univ.sup U :=
  sup_congr rfl fun k _ => by
    have : (of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (Sub.map · (U k)) this).trans (Sub.map_one2 _)

theorem span_map_mul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (span2 q U).map p = span2 (p * q) U := by
  unfold span2
  rw [apply_sup_eq_sup_comp (Sub.map p) (Sub.map_sup2 p) (Sub.map_bot2 p)]
  exact sup_congr rfl fun i _ => Sub.map_map2 p _ (U i)

theorem span_fromCols (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    span2 (fromCols q q') (Sum.elim U U') = span2 q U ⊔ span2 q' U' := by
  unfold span2
  rw [← univ_disjSum_univ, sup_disjSum]
  rfl

theorem span_fromBlocks (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    span2 (fromBlocks q 0 0 q') (Sum.elim U U') = (span2 q U).blockSum (span2 q' U') := by
  classical
  have h := map_blockSum_fromCols (fromRows 1 0 : Matrix (μ ⊕ μ') μ ℚ) (fromRows 0 1 : Matrix (μ ⊕ μ') μ' ℚ)
    (span2 q U) (span2 q' U')
  rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.map_one2, span_map_mul, span_map_mul] at h
  rw [h, ← span_fromCols, fromRows_mul, fromRows_mul, fromCols_fromRows_eq_fromBlocks]
  simp

theorem sup_pow_inf_comap_eq_map {ν ν' : Type} [Fintype ν] [Fintype ν'] (t : Matrix κ ι ℚ) (X : M.Sub ν) (X' : M.Sub ν')
    (m : Matrix ι ν ℚ) (m' : Matrix κ ν' ℚ) (L : M.Sub Unit) :
    (X.map m ⊔ L.pow ι) ⊓ (X'.map m' ⊔ L.pow κ).comap2 t =
      (X.blockSum X' ⊓ (L.pow κ).comap2 (fromCols (t * m) (-m'))).map (fromCols m 0) ⊔ L.pow ι := by
  have hMapMem : ∀ {l}, l ∈ (L.pow ι).1 → act2 M.W t l ∈ (L.pow κ).1 := fun hl => map_pow_le t L ⟨_, hl, rfl⟩
  refine ext2 fun x => ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, rfl⟩ := mem_sup2.1 h
    obtain ⟨_, ⟨y', hy', rfl⟩, l', hl', e⟩ := mem_sup2.1 (mem_comap2.1 h')
    refine mem_sup2.2 ⟨_, ⟨Sum.elim y y', ⟨⟨hy, hy'⟩, mem_comap2.2 ?_⟩, rfl⟩, l, hl, by simp [arithmeticAction_fromCols]⟩
    have : act2 M.W (fromCols (t * m) (-m')) (Sum.elim y y') = l' - act2 M.W t l := by
      rw [map_add] at e
      simp only [arithmeticAction_fromCols, arithmeticAction_mul_apply, arithmeticAction_neg_apply, Sum.elim_inl, Sum.elim_inr]
      linear_combination (norm := abel) -e
    exact this ▸ (L.pow κ).1.sub_mem hl' (hMapMem hl)
  · obtain ⟨_, ⟨z, ⟨hz₀, hz⟩, rfl⟩, l, hl, rfl⟩ := mem_sup2.1 h
    obtain ⟨hy, hy'⟩ := mem_prod2.1 hz₀
    refine ⟨mem_sup2.2 ⟨_, ⟨_, hy, rfl⟩, l, hl, by simp [arithmeticAction_fromCols]⟩, mem_comap2.2 <|
      mem_sup2.2 ⟨_, ⟨_, hy', rfl⟩, _, (L.pow κ).1.add_mem (mem_comap2.1 hz) (hMapMem hl), ?_⟩⟩
    simp only [arithmeticAction_fromCols, arithmeticAction_mul_apply, arithmeticAction_neg_apply, arithmeticAction_zero_apply, map_add, add_zero]
    abel

end AuxiliaryTheory.PlanarValuation.NormRealization
