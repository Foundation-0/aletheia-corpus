module

public import AbcConjecture.Foundations.Tiling.TwoSidedRank
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open Finset Matrix
noncomputable section
namespace AbcFoundations.Tiling.IntrinsicWords
open PP PP.Sub
variable {M : PP.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem mem_rows {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (rows p K).1 ↔ ∀ k, (fun _ => act M.W p x k) ∈ (K k).1 := by
  simp only [rows, mem_finset_inf, mem_univ, forall_true_left]
  rfl

theorem rows_fromRows (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    rows (fromRows p p') (Sum.elim K K') = rows p K ⊓ rows p' K' :=
  ext_mem fun x => by simp only [mem_rows, Sub.mem_inf, act_fromRows, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem rows_fromBlocks (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    rows (fromBlocks p 0 0 p') (Sum.elim K K') = (rows p K).oplus (rows p' K') :=
  ext_mem fun x => by
    simp only [mem_rows, mem_oplus, act_fromBlocks, act_zero, add_zero, zero_add, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]

theorem rows_isEmpty [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : rows p K = ⊤ := by simp [rows]

theorem comap_pow_inf (m : Matrix μ' μ ℚ) (K : κ → M.Sub Unit) :
    ((univ.inf K).pow μ').comap m = rows (m.submatrix Prod.fst id) (K ∘ (Prod.snd : μ' × κ → κ)) :=
  ext_mem fun x => by
    simp only [mem_rows, mem_comap, Sub.mem_pow, mem_finset_inf, mem_univ, forall_true_left, Prod.forall]
    rfl

theorem rows_ones (K : κ → M.Sub Unit) : rows (of fun _ (_ : Unit) => 1) K = univ.inf K :=
  inf_congr rfl fun k _ => by
    have : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (comap · (K k)) this).trans (comap_one _)

theorem cols_ones (U : ι → M.Sub Unit) : cols (of fun (_ : Unit) _ => 1) U = univ.sup U :=
  sup_congr rfl fun k _ => by
    have : (of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (Sub.map · (U k)) this).trans (Sub.map_one _)

theorem map_cols (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (cols q U).map p = cols (p * q) U := by
  unfold cols
  rw [apply_sup_eq_sup_comp (Sub.map p) (Sub.map_sup p) (Sub.map_bot p)]
  exact sup_congr rfl fun i _ => Sub.map_map p _ (U i)

theorem cols_fromCols (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    cols (fromCols q q') (Sum.elim U U') = cols q U ⊔ cols q' U' := by
  unfold cols
  rw [← univ_disjSum_univ, sup_disjSum]
  rfl

theorem cols_fromBlocks (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    cols (fromBlocks q 0 0 q') (Sum.elim U U') = (cols q U).oplus (cols q' U') := by
  classical
  have h := map_fromCols (fromRows 1 0 : Matrix (μ ⊕ μ') μ ℚ) (fromRows 0 1 : Matrix (μ ⊕ μ') μ' ℚ)
    (cols q U) (cols q' U')
  rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.map_one, map_cols, map_cols] at h
  rw [h, ← cols_fromCols, fromRows_mul, fromRows_mul, fromCols_fromRows_eq_fromBlocks]
  simp

theorem inf_comap_eq {ν ν' : Type} [Fintype ν] [Fintype ν'] (t : Matrix κ ι ℚ) (X : M.Sub ν) (X' : M.Sub ν')
    (m : Matrix ι ν ℚ) (m' : Matrix κ ν' ℚ) (L : M.Sub Unit) :
    (X.map m ⊔ L.pow ι) ⊓ (X'.map m' ⊔ L.pow κ).comap t =
      (X.oplus X' ⊓ (L.pow κ).comap (fromCols (t * m) (-m'))).map (fromCols m 0) ⊔ L.pow ι := by
  have tL : ∀ {l}, l ∈ (L.pow ι).1 → act M.W t l ∈ (L.pow κ).1 := fun hl => map_pow_le t L ⟨_, hl, rfl⟩
  refine ext_mem fun x => ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, rfl⟩ := mem_sup.1 h
    obtain ⟨_, ⟨y', hy', rfl⟩, l', hl', e⟩ := mem_sup.1 (mem_comap.1 h')
    refine mem_sup.2 ⟨_, ⟨Sum.elim y y', ⟨⟨hy, hy'⟩, mem_comap.2 ?_⟩, rfl⟩, l, hl, by simp [act_fromCols]⟩
    have : act M.W (fromCols (t * m) (-m')) (Sum.elim y y') = l' - act M.W t l := by
      rw [map_add] at e
      simp only [act_fromCols, act_mul, act_neg, Sum.elim_inl, Sum.elim_inr]
      linear_combination (norm := abel) -e
    exact this ▸ (L.pow κ).1.sub_mem hl' (tL hl)
  · obtain ⟨_, ⟨z, ⟨hz₀, hz⟩, rfl⟩, l, hl, rfl⟩ := mem_sup.1 h
    obtain ⟨hy, hy'⟩ := mem_oplus.1 hz₀
    refine ⟨mem_sup.2 ⟨_, ⟨_, hy, rfl⟩, l, hl, by simp [act_fromCols]⟩, mem_comap.2 <|
      mem_sup.2 ⟨_, ⟨_, hy', rfl⟩, _, (L.pow κ).1.add_mem (mem_comap.1 hz) (tL hl), ?_⟩⟩
    simp only [act_fromCols, act_mul, act_neg, act_zero, map_add, add_zero]
    abel

end AbcFoundations.Tiling.IntrinsicWords
