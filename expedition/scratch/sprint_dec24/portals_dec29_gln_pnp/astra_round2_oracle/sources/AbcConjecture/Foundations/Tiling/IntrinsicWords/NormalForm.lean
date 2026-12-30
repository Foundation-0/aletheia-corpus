module

public import AbcConjecture.Foundations.Tiling.IntrinsicWords.ColumnSums

@[expose] public section

open Finset Matrix
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.IntrinsicWords
open PP PP.Sub
variable {C R : Type} [Preorder C] [Preorder R] {r r' : TwoSided C R}
  {ι κ κ' μ ν ν' κ₀ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype ν] [Fintype ν'] [Fintype κ₀]

section one
variable (ρ : LengthRealization r)

theorem rel_high_low (a : ι → C) (b : κ → R) : ρ.M.rel (ρ.high a) (ρ.low b) = r.N b a fun _ _ => 1 := by
  rw [LengthRealization.high, LengthRealization.low, ← cols_ones, ← rows_ones, ρ.rel_eq]
  congr 2
  ext k i
  simp [mul_apply]

theorem rel_one (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = r.N (fun _ : Unit => b) (fun _ : Unit => a) 1 := by
  have h := rel_high_low ρ (fun _ : Unit => a) fun _ : Unit => b
  have one : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
  simpa [LengthRealization.high, LengthRealization.low, one] using h

theorem rel_inf_right {M : PreLen.{0} ℚ} (X P P' : M.toPP.Sub ι) :
    M.rel X (P ⊓ P') = M.rel X P + M.rel (X ⊓ P) P' := by
  rw [← M.rel_inf, ← inf_assoc, M.rel_add (inf_le_left : X ⊓ P ⊓ P' ≤ X ⊓ P) inf_le_left, M.rel_inf, M.rel_inf]

theorem rel_basic (a : ι → C) (b : κ → R) (b' : κ' → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (p' : Matrix κ' ν ℚ) :
    r.N b a (p * q) + ρ.M.rel (cols q (ρ.U ∘ a) ⊓ rows p (ρ.K ∘ b)) (rows p' (ρ.K ∘ b')) =
      r.N (Sum.elim b b') a (fromRows p p' * q) := by
  rw [← ρ.rel_eq, ← ρ.rel_eq, Sum.comp_elim, rows_fromRows, rel_inf_right]

theorem comap_low (b₀ : κ₀ → R) (m : Matrix μ ν ℚ) :
    ((ρ.low b₀).pow μ).comap m = rows (m.submatrix Prod.fst id) (ρ.K ∘ b₀ ∘ (Prod.snd : μ × κ₀ → κ₀)) :=
  comap_pow_inf m _
end one

variable (ρ : LengthRealization r) (ρ' : LengthRealization r') (b₀ : κ₀ → R)

inductive Sol : ρ.Sub ν → ρ'.Sub ν → Prop
  | mk {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → C) (b : κ → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) :
      Sol (cols q (ρ.U ∘ a) ⊓ rows p (ρ.K ∘ b)) (cols q (ρ'.U ∘ a) ⊓ rows p (ρ'.K ∘ b))

inductive Normal : ρ.Sub μ → ρ'.Sub μ → Prop
  | mk {ν : Type} [Fintype ν] {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : Sol ρ ρ' X X') (m : Matrix μ ν ℚ) :
      Normal (X.map m ⊔ (ρ.low b₀).pow μ) (X'.map m ⊔ (ρ'.low b₀).pow μ)

variable {ρ ρ' b₀}

theorem Sol.oplus {X : ρ.Sub ν} {X' : ρ'.Sub ν} {Y : ρ.Sub ν'} {Y' : ρ'.Sub ν'} (h : Sol ρ ρ' X X')
    (h' : Sol ρ ρ' Y Y') : Sol ρ ρ' (X.oplus Y) (X'.oplus Y') := by
  obtain ⟨a, b, q, p⟩ := h
  obtain ⟨a', b', q', p'⟩ := h'
  simpa only [Sum.comp_elim, cols_fromBlocks, rows_fromBlocks, oplus_inf] using
    Sol.mk (ρ := ρ) (ρ' := ρ') (Sum.elim a a') (Sum.elim b b') (fromBlocks q 0 0 q') (fromBlocks p 0 0 p')

theorem Sol.inf_rows {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : Sol ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    Sol ρ ρ' (X ⊓ rows p' (ρ.K ∘ b')) (X' ⊓ rows p' (ρ'.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  simpa only [Sum.comp_elim, rows_fromRows, inf_assoc] using
    Sol.mk (ρ := ρ) (ρ' := ρ') a (Sum.elim b b') q (fromRows p p')

namespace Normal
variable {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}

theorem sup (hA : Normal ρ ρ' b₀ A A') (hB : Normal ρ ρ' b₀ B B') : Normal ρ ρ' b₀ (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  simpa only [map_fromCols, ← sup_sup_distrib_right] using Normal.mk (b₀ := b₀) (h.oplus h') (fromCols m m')

theorem map (t : Matrix κ ι ℚ) (hA : Normal ρ ρ' b₀ A A') :
    Normal ρ ρ' b₀ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ) := by
  obtain ⟨h, m⟩ := hA
  simpa only [Sub.map_sup, Sub.map_map, sup_assoc, sup_eq_right.2 (map_pow_le t _)] using
    Normal.mk (b₀ := b₀) h (t * m)

theorem comap (t : Matrix κ ι ℚ) {B : ρ.Sub κ} {B' : ρ'.Sub κ} (hA : Normal ρ ρ' b₀ A A')
    (hB : Normal ρ ρ' b₀ B B') : Normal ρ ρ' b₀ (A ⊓ B.comap t) (A' ⊓ B'.comap t) := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  rw [inf_comap_eq, inf_comap_eq, comap_low, comap_low]
  exact .mk ((h.oplus h').inf_rows _ _) _

theorem inf (hA : Normal ρ ρ' b₀ A A') (hB : Normal ρ ρ' b₀ B B') : Normal ρ ρ' b₀ (A ⊓ B) (A' ⊓ B') := by
  classical
  simpa only [comap_one] using hA.comap 1 hB

theorem low_le (hA : Normal ρ ρ' b₀ A A') : (ρ.low b₀).pow ι ≤ A ∧ (ρ'.low b₀).pow ι ≤ A' := by
  obtain ⟨h, m⟩ := hA
  exact ⟨le_sup_right, le_sup_right⟩
end Normal

theorem Sol.rel_ne_top {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : Sol ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ.M.rel X (rows p' (ρ.K ∘ b')) ≠ ∞ := by
  obtain ⟨a, b, q, p⟩ := h
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans (rel_basic ρ a b b' q p p').le)

theorem Normal.rel_ne_top {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : Normal ρ ρ' b₀ A A') :
    ρ.M.rel A ((ρ.low b₀).pow ι) ≠ ∞ := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, comap_low]
  exact h.rel_ne_top _ _

variable {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = c * r.N b a m)
include hN

theorem Sol.rel_eq {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : Sol ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ'.M.rel X' (rows p' (ρ'.K ∘ b')) = c * ρ.M.rel X (rows p' (ρ.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  refine (ENNReal.add_right_inj (ENNReal.coe_ne_top (r := r'.N b a (p * q)))).1 ?_
  rw [rel_basic, hN, hN, ENNReal.coe_mul, ENNReal.coe_mul, ← mul_add, rel_basic]

theorem Normal.rel_low {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : Normal ρ ρ' b₀ A A') :
    ρ'.M.rel A' ((ρ'.low b₀).pow ι) = c * ρ.M.rel A ((ρ.low b₀).pow ι) := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, ρ'.M.rel_map, comap_low, comap_low]
  exact h.rel_eq hN _ _

theorem Normal.rel_eq {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι} (hA : Normal ρ ρ' b₀ A A') (hB : Normal ρ ρ' b₀ B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have h := (hA.sup hB).rel_low hN
  rw [ρ.M.rel_add hB.low_le.1 le_sup_right, ρ'.M.rel_add hB.low_le.2 le_sup_right, hB.rel_low hN, mul_add,
    ρ.M.rel_sup_left, ρ'.M.rel_sup_left] at h
  exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top hB.rel_ne_top)).1 h

end AbcFoundations.Tiling.IntrinsicWords
