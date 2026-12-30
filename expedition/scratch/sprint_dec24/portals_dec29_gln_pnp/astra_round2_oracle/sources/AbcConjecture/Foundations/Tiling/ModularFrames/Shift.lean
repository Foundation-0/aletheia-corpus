module

public import AbcConjecture.Foundations.Tiling.IntrinsicCalculus
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus
public import AbcConjecture.Foundations.Tiling.ModularFrames.LatticeFrames

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.ModularFrames

def relLat (M : Len.{0} ℚ) : RelLat (M.toPP.Sub Unit) where
  rel := M.rel
  of_le := M.rel_of_le
  inf := M.rel_inf
  sup A B := by simpa only [PP.Sub.map_one, PP.Sub.comap_one] using M.rel_map 1 A B
  add := M.rel_add
  strict := M.strict

section words
variable {C R : Type} [Preorder C] [Preorder R] {r r' : TwoSided C R} {ι κ κ₀ : Type}
  [Fintype ι] [Fintype κ] [Fintype κ₀]

theorem cols_ones {M : PP.{0} ℚ} (U : ι → M.Sub Unit) : cols (fun _ _ => 1) U = univ.sup U := by
  have e : (fun _ _ => 1 : Matrix Unit Unit ℚ) = 1 := by ext; simp
  exact congrArg _ (funext fun i => (congrArg (PP.Sub.map · (U i)) e).trans (PP.Sub.map_one _))

theorem rows_ones {M : PP.{0} ℚ} (K : κ → M.Sub Unit) : rows (fun _ _ => 1) K = univ.inf K := by
  have e : (fun _ _ => 1 : Matrix Unit Unit ℚ) = 1 := by ext; simp
  exact congrArg _ (funext fun k => (congrArg (PP.Sub.comap · (K k)) e).trans (PP.Sub.comap_one _))

theorem corr_high_inf_low_sup_low (ρ : LengthRealization r) (ρ' : LengthRealization r') (b₀ : κ₀ → R) (a : ι → C) (b : κ → R) :
    ρ.RealizationWordCorrespondence ρ' b₀ Unit (ρ.high a ⊓ ρ.low b ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.low b ⊔ ρ'.low b₀) := by
  have h := LengthRealization.RealizationWordCorrespondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := b₀) a b (fun (_ : Unit) _ => 1) (fun _ _ => 1)
    (1 : Matrix Unit Unit ℚ)
  rwa [cols_ones, cols_ones, rows_ones, rows_ones, PP.Sub.map_one, PP.Sub.map_one, PP.Sub.pow_unit,
    PP.Sub.pow_unit] at h

theorem corr_U_sup_low (ρ : LengthRealization r) (ρ' : LengthRealization r') (b₀ : κ₀ → R) (u : C) :
    ρ.RealizationWordCorrespondence ρ' b₀ Unit (ρ.U u ⊔ ρ.low b₀) (ρ'.U u ⊔ ρ'.low b₀) := by
  simpa [LengthRealization.high, LengthRealization.low] using corr_high_inf_low_sup_low ρ ρ' b₀ (fun _ : Unit => u) (Empty.elim : Empty → R)

theorem corr_high_inf_K_sup_low (ρ : LengthRealization r) (ρ' : LengthRealization r') (b₀ : κ₀ → R) (a : ι → C) (k : R) :
    ρ.RealizationWordCorrespondence ρ' b₀ Unit (ρ.high a ⊓ ρ.K k ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.K k ⊔ ρ'.low b₀) := by
  simpa [LengthRealization.low] using corr_high_inf_low_sup_low ρ ρ' b₀ a (fun _ : Unit => k)

theorem high_elim (ρ : LengthRealization r) (u : C) (a : ι → C) : ρ.high (fun o : Option ι => o.elim u a) = ρ.U u ⊔ ρ.high a :=
  le_antisymm
    (Finset.sup_le fun o _ => o.rec le_sup_left fun i => le_sup_of_le_right (le_sup (f := ρ.U ∘ a) (mem_univ i)))
    (sup_le (le_sup (f := ρ.U ∘ fun o : Option ι => o.elim u a) (mem_univ none))
      (Finset.sup_le fun i _ => le_sup (f := ρ.U ∘ fun o : Option ι => o.elim u a) (mem_univ (some i))))

theorem low_elim (ρ : LengthRealization r) (k : R) (b : κ → R) : ρ.low (fun o : Option κ => o.elim k b) = ρ.K k ⊓ ρ.low b :=
  le_antisymm (le_inf (inf_le (f := ρ.K ∘ fun o : Option κ => o.elim k b) (mem_univ none))
      (Finset.le_inf fun i _ => inf_le (f := ρ.K ∘ fun o : Option κ => o.elim k b) (mem_univ (some i))))
    (Finset.le_inf fun o _ => o.rec inf_le_left fun i => inf_le_of_right_le (inf_le (mem_univ i)))

theorem high_pair (ρ : LengthRealization r) (u u' : C) : ρ.high ![u, u'] = ρ.U u ⊔ ρ.U u' := by
  simp [LengthRealization.high, Finset.univ_fin2]

theorem low_pair (ρ : LengthRealization r) (k k' : R) : ρ.low ![k, k'] = ρ.K k ⊓ ρ.K k' := by
  simp [LengthRealization.low, Finset.univ_fin2]

theorem ones_nonneg (r : TwoSided C R) (b : κ → R) (a : ι → C) : 0 ≤ r.ones b a := NNReal.coe_nonneg _

theorem ones_col (ρ : LengthRealization r) (b : κ → R) (a : ι → C) (i : ι) :
    r.ones b (fun o : Option ι => o.elim (a i) a) = r.ones b a := by
  refine (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1
    ((ρ.rel_high_low _ _).symm.trans (Eq.trans ?_ (ρ.rel_high_low _ _)))
  rw [high_elim, sup_eq_right.2 (show ρ.U (a i) ≤ ρ.high a from le_sup (f := ρ.U ∘ a) (mem_univ i))]

theorem ones_row (ρ : LengthRealization r) (b : κ → R) (a : ι → C) (k : κ) :
    r.ones (fun o : Option κ => o.elim (b k) b) a = r.ones b a := by
  refine (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1
    ((ρ.rel_high_low _ _).symm.trans (Eq.trans ?_ (ρ.rel_high_low _ _)))
  rw [low_elim, inf_eq_right.2 (show ρ.low b ≤ ρ.K (b k) from inf_le (mem_univ k))]

variable (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = 1 * r.N b a m) (ρ : LengthRealization r) (ρ' : LengthRealization r')
include hN

theorem rel_meet_eq (u₀ u₁ u : C) (k : R) (b : κ → R) (i : κ) (hi : b i ≤ k) :
    ρ'.M.rel ((ρ'.U u₀ ⊔ ρ'.low b) ⊓ (ρ'.U u₁ ⊔ ρ'.low b)) (ρ'.U u ⊔ ρ'.K k) =
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) := by
  have word : ∀ {r : TwoSided C R} (ρ : LengthRealization r),
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) =
        ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b))
          (ρ.U u ⊔ ρ.low b ⊔ (ρ.high ![u₀, u] ⊓ ρ.K k ⊔ ρ.low b)) := fun ρ =>
    (relLat ρ.M).rel_sup_eq_trace
      (inf_le_left.trans (sup_le_sup_right (le_sup (f := ρ.U ∘ ![u₀, u]) (mem_univ 0)) _))
      (le_sup (f := ρ.U ∘ ![u₀, u]) (mem_univ 1)) ((inf_le (mem_univ i)).trans (ρ.monoK hi))
  rw [word, word, LengthRealization.RealizationWordCorrespondence.rel_eq hN ((corr_U_sup_low ρ ρ' b u₀).inf (corr_U_sup_low ρ ρ' b u₁))
    ((corr_U_sup_low ρ ρ' b u).sup (corr_high_inf_K_sup_low ρ ρ' b _ k)), ENNReal.coe_one, one_mul]

theorem rel_join_eq (k₀ k₁ k : R) (u : C) (a : ι → C) (i : ι) (hi : u ≤ a i) :
    ρ'.M.rel (ρ'.K k ⊓ ρ'.U u) (ρ'.K k₀ ⊓ ρ'.high a ⊔ ρ'.K k₁ ⊓ ρ'.high a) =
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) := by
  let b : Unit → R := fun _ => k₀
  have word : ∀ {r : TwoSided C R} (ρ : LengthRealization r),
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) =
        ρ.M.rel (ρ.high (fun _ : Unit => u) ⊓ ρ.K k ⊔ ρ.low b)
          ((ρ.high a ⊓ ρ.K k₀ ⊔ ρ.low b) ⊔ (ρ.high a ⊓ ρ.K k₁ ⊔ ρ.low b)) := fun ρ => by
    have e : ρ.high (fun _ : Unit => u) = ρ.U u := by simp [LengthRealization.high]
    rw [e, ← sup_sup_distrib_right, inf_comm (ρ.U u), inf_comm (ρ.high a), inf_comm (ρ.high a)]
    exact (relLat ρ.M).rel_eq_mod (S := ρ.high a)
      (inf_le_right.trans ((ρ.monoU hi).trans (le_sup (f := ρ.U ∘ a) (mem_univ i))))
      (sup_le inf_le_right inf_le_right) (le_sup_of_le_left (inf_le_inf_right _ (inf_le (mem_univ ()))))
  rw [word, word, LengthRealization.RealizationWordCorrespondence.rel_eq hN (corr_high_inf_K_sup_low ρ ρ' b _ k) ((corr_high_inf_K_sup_low ρ ρ' b a k₀).sup (corr_high_inf_K_sup_low ρ ρ' b a k₁)),
    ENNReal.coe_one, one_mul]
end words

def upHom (C : Type) (c : ℝ) : Tag C →o Tag C := ⟨Tag.up c, fun _ _ h => ⟨h.1, add_le_add_left h.2 c⟩⟩

theorem neg_up {C : Type} (c : ℝ) (t : Tag C) : (t.up c).neg = t.neg.up (-c) := Tag.ext rfl (neg_add _ _)

variable {C R : Type} {r : HeightedRankFunction C R} (h : r.Shifts) (ρ : LengthRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem pull_up (c : ℝ) (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.pull (upHom C c) (upHom R c)).N b a m = 1 * r.N b a m := by
  refine NNReal.eq ?_
  change (r.N (Tag.up c ∘ b) (Tag.up c ∘ a) m : ℝ) = _
  rw [h.col, h.row, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, one_mul]

theorem rel_high_up (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high (Tag.up c ∘ a)) (ρ.low b) = .ofReal (Real.exp c) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.rel_high_low, ρ.rel_high_low, ← ENNReal.ofReal_mul (Real.exp_pos c).le]
  exact congrArg _ (h.col _ _ _ _)

theorem rel_low_up (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high a) (ρ.low (Tag.up c ∘ b)) = .ofReal (Real.exp (-c)) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.rel_high_low, ρ.rel_high_low, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.row _ _ _ _)

end AbcFoundations.Tiling.ModularFrames
