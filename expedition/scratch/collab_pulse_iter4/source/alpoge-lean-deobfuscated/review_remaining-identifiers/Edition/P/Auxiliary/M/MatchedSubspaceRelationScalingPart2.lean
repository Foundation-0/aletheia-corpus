/- Reading edition
Defines matched pairs of generated subspaces in two norm realizations and shows they are
closed under lattice operations, with relative sizes in the second realization equal to a
constant multiple of the first.
-/

module

public import P.Auxiliary.M.MatrixSpanAndCutOutAlgebraPart2

@[expose] public section

open Finset Matrix
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.NormRealization
open SubmoduleModel SubmoduleModel.Sub
variable {C R : Type} [Preorder C] [Preorder R] {r r' : OrderedMatrixRank C R}
  {ι κ κ' μ ν ν' integerShift : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype ν] [Fintype ν'] [Fintype integerShift]

section one
variable (ρ : RankRealization r)

theorem rel_high_low_eq_ofReal (a : ι → C) (b : κ → R) : ρ.M.rel (ρ.high a) (ρ.low b) = r.N b a fun _ _ => 1 := by
  rw [RankRealization.high, RankRealization.low, ← ones_map_eq_sup, ← ones_comap_eq_inf, ρ.rel_eq]
  congr 2
  ext k i
  simp [mul_apply]

theorem rel_U_K_eq_one (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = r.N (fun _ : Unit => b) (fun _ : Unit => a) 1 := by
  have h := rel_high_low_eq_ofReal ρ (fun _ : Unit => a) fun _ : Unit => b
  have one : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
  simpa [RankRealization.high, RankRealization.low, one] using h

theorem rel_inf_eq_add {M : MeasuredSystem.{0} ℚ} (X P P' : M.toSubmoduleModel.Sub ι) :
    M.rel X (P ⊓ P') = M.rel X P + M.rel (X ⊓ P) P' := by
  rw [← M.rel_refl, ← inf_assoc, M.rel_add (inf_le_left : X ⊓ P ⊓ P' ≤ X ⊓ P) inf_le_left, M.rel_refl, M.rel_refl]

theorem norm_add_rel_eq_fromRows (a : ι → C) (b : κ → R) (b' : κ' → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (p' : Matrix κ' ν ℚ) :
    r.N b a (p * q) + ρ.M.rel (span2 q (ρ.U ∘ a) ⊓ matrixComapInf p (ρ.K ∘ b)) (matrixComapInf p' (ρ.K ∘ b')) =
      r.N (Sum.elim b b') a (fromRows p p' * q) := by
  rw [← ρ.rel_eq, ← ρ.rel_eq, Sum.comp_elim, cutOut_fromRows, rel_inf_eq_add]

theorem low_pow_comap_eq (b₀ : integerShift → R) (m : Matrix μ ν ℚ) :
    ((ρ.low b₀).pow μ).comap2 m = matrixComapInf (m.submatrix Prod.fst id) (ρ.K ∘ b₀ ∘ (Prod.snd : μ × integerShift → integerShift)) :=
  inf_pow_comap_eq_cutOut m _
end one

variable (ρ : RankRealization r) (ρ' : RankRealization r') (b₀ : integerShift → R)

inductive MatchedBasic : ρ.Sub ν → ρ'.Sub ν → Prop
  | mk {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → C) (b : κ → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) :
      MatchedBasic (span2 q (ρ.U ∘ a) ⊓ matrixComapInf p (ρ.K ∘ b)) (span2 q (ρ'.U ∘ a) ⊓ matrixComapInf p (ρ'.K ∘ b))

inductive MatchedGenerated : ρ.Sub μ → ρ'.Sub μ → Prop
  | mk {ν : Type} [Fintype ν] {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : MatchedBasic ρ ρ' X X') (m : Matrix μ ν ℚ) :
      MatchedGenerated (X.map m ⊔ (ρ.low b₀).pow μ) (X'.map m ⊔ (ρ'.low b₀).pow μ)

variable {ρ ρ' b₀}

theorem MatchedBasic.blockSum {X : ρ.Sub ν} {X' : ρ'.Sub ν} {Y : ρ.Sub ν'} {Y' : ρ'.Sub ν'} (h : MatchedBasic ρ ρ' X X')
    (h' : MatchedBasic ρ ρ' Y Y') : MatchedBasic ρ ρ' (X.blockSum Y) (X'.blockSum Y') := by
  obtain ⟨a, b, q, p⟩ := h
  obtain ⟨a', b', q', p'⟩ := h'
  simpa only [Sum.comp_elim, span_fromBlocks, cutOut_fromBlocks, prod_inf_prod] using
    MatchedBasic.mk (ρ := ρ) (ρ' := ρ') (Sum.elim a a') (Sum.elim b b') (fromBlocks q 0 0 q') (fromBlocks p 0 0 p')

theorem MatchedBasic.inf_cutOut {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : MatchedBasic ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    MatchedBasic ρ ρ' (X ⊓ matrixComapInf p' (ρ.K ∘ b')) (X' ⊓ matrixComapInf p' (ρ'.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  simpa only [Sum.comp_elim, cutOut_fromRows, inf_assoc] using
    MatchedBasic.mk (ρ := ρ) (ρ' := ρ') a (Sum.elim b b') q (fromRows p p')

namespace MatchedGenerated
variable {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}

theorem sup2 (hA : MatchedGenerated ρ ρ' b₀ A A') (hB : MatchedGenerated ρ ρ' b₀ B B') : MatchedGenerated ρ ρ' b₀ (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  simpa only [map_blockSum_fromCols, ← sup_sup_distrib_right] using MatchedGenerated.mk (b₀ := b₀) (h.blockSum h') (fromCols m m')

theorem map (t : Matrix κ ι ℚ) (hA : MatchedGenerated ρ ρ' b₀ A A') :
    MatchedGenerated ρ ρ' b₀ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ) := by
  obtain ⟨h, m⟩ := hA
  simpa only [Sub.map_sup2, Sub.map_map2, sup_assoc, sup_eq_right.2 (map_pow_le t _)] using
    MatchedGenerated.mk (b₀ := b₀) h (t * m)

theorem comap2 (t : Matrix κ ι ℚ) {B : ρ.Sub κ} {B' : ρ'.Sub κ} (hA : MatchedGenerated ρ ρ' b₀ A A')
    (hB : MatchedGenerated ρ ρ' b₀ B B') : MatchedGenerated ρ ρ' b₀ (A ⊓ B.comap2 t) (A' ⊓ B'.comap2 t) := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  rw [sup_pow_inf_comap_eq_map, sup_pow_inf_comap_eq_map, low_pow_comap_eq, low_pow_comap_eq]
  exact .mk ((h.blockSum h').inf_cutOut _ _) _

theorem inf2 (hA : MatchedGenerated ρ ρ' b₀ A A') (hB : MatchedGenerated ρ ρ' b₀ B B') : MatchedGenerated ρ ρ' b₀ (A ⊓ B) (A' ⊓ B') := by
  classical
  simpa only [comap_one] using hA.comap2 1 hB

theorem low_le (hA : MatchedGenerated ρ ρ' b₀ A A') : (ρ.low b₀).pow ι ≤ A ∧ (ρ'.low b₀).pow ι ≤ A' := by
  obtain ⟨h, m⟩ := hA
  exact ⟨le_sup_right, le_sup_right⟩
end MatchedGenerated

theorem MatchedBasic.rel_ne_top {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : MatchedBasic ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ.M.rel X (matrixComapInf p' (ρ.K ∘ b')) ≠ ∞ := by
  obtain ⟨a, b, q, p⟩ := h
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans (norm_add_rel_eq_fromRows ρ a b b' q p p').le)

theorem MatchedGenerated.rel_ne_top {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : MatchedGenerated ρ ρ' b₀ A A') :
    ρ.M.rel A ((ρ.low b₀).pow ι) ≠ ∞ := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, low_pow_comap_eq]
  exact h.rel_ne_top _ _

variable {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = c * r.N b a m)
include hN

theorem MatchedBasic.rel_eq_of_mem_graphClosure {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : MatchedBasic ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ'.M.rel X' (matrixComapInf p' (ρ'.K ∘ b')) = c * ρ.M.rel X (matrixComapInf p' (ρ.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  refine (ENNReal.add_right_inj (ENNReal.coe_ne_top (r := r'.N b a (p * q)))).1 ?_
  rw [norm_add_rel_eq_fromRows, hN, hN, ENNReal.coe_mul, ENNReal.coe_mul, ← mul_add, norm_add_rel_eq_fromRows]

theorem MatchedGenerated.rel_low_eq_mul {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : MatchedGenerated ρ ρ' b₀ A A') :
    ρ'.M.rel A' ((ρ'.low b₀).pow ι) = c * ρ.M.rel A ((ρ.low b₀).pow ι) := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, ρ'.M.rel_map, low_pow_comap_eq, low_pow_comap_eq]
  exact h.rel_eq_of_mem_graphClosure hN _ _

theorem MatchedGenerated.rel_eq_of_mem_graphClosure {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι} (hA : MatchedGenerated ρ ρ' b₀ A A') (hB : MatchedGenerated ρ ρ' b₀ B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have h := (hA.sup2 hB).rel_low_eq_mul hN
  rw [ρ.M.rel_add hB.low_le.1 le_sup_right, ρ'.M.rel_add hB.low_le.2 le_sup_right, hB.rel_low_eq_mul hN, mul_add,
    ρ.M.rel_sup_left, ρ'.M.rel_sup_left] at h
  exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top hB.rel_ne_top)).1 h

end AuxiliaryTheory.PlanarValuation.NormRealization
