/- Reading edition
Bounds valuations of twisted doubly copied tensors by those of plain doubly copied ones
plus g times log |J|, using diagonal indicator tensors and products with them.
-/

module

public import P.Auxiliary.L.LabelCopyTensorConstructionsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorLabelExtension
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Group G] [MulAction G I]

theorem restricts_attach_label {W Y M : Type} [Fintype W] [DecidableEq W] [Fintype Y] [Fintype M] [DecidableEq M]
    (S : (W → Y) → ℚ) (j : (W → Y) → M) (q : W) :
    RatRestricts S fun z : W → Y × M =>
      if j (fun v => (z v).1) = (z q).2 then S fun v => (z v).1 else 0 := by
  have h := RatRestricts.linear_combination2 (X := fun _ : W => Y) q (fun _ (_ : M) => (1 : ℚ))
    fun m x => if j x = m then S x else 0
  simp only [one_mul, sum_ite_eq, mem_univ, ite_true] at h
  exact h

theorem diagonal_indicator_erase_apply {W M : Type} [Fintype W] [DecidableEq W] [DecidableEq M] {p u : W} (hu : u ≠ p)
    (z : W → M) :
    diagonalIndicator (univ.erase p) z = if ∀ a, a ≠ p → z a = z u then 1 else 0 := by
  simp only [diagonalIndicator, mem_erase, mem_univ, and_true]
  congr 1
  exact propext ⟨fun h a ha => h a ha u hu, fun h a ha b hb => (h a ha).trans (h b hb).symm⟩

variable (F : TensorValuation P) (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I) (y : V → P) (q p : P)

theorem val_double_copy_tensor_diagonal (o : Option (Option V)) {b : P}
    (h : (Set.range fun v : (univ.erase o : Finset _) => extendLabelsTwice q p y v) = Set.range (extendLabels b y)) :
    F.val (mkLabeled (tensor2 (copyColorTwiceTensor T u c) (diagonalIndicator (A := J) (univ.erase o))) (extendLabelsTwice q p y)) ≤
      F.val (mkLabeled (copyColorTwiceTensor T u c) (extendLabelsTwice q p y)) + F.g (extendLabels b y) * Real.log (Fintype.card J) := by
  exact (F.val_prod_le_add _ _ _).trans (by rw [F.val_uniform, F.g_eq_of_range_eq h])

theorem val_twisted_copy_le_of_outer_label :
    F.val (mkLabeled (frobeniusRootMatrix w T u c) (extendLabelsTwice q p y)) ≤
      F.val (mkLabeled (copyColorTwiceTensor T u c) (extendLabelsTwice q p y)) + F.g (extendLabels q y) * Real.log (Fintype.card J) := by
  refine le_trans (F.upper_companion (restricts_attach_label _ (fun z => (z (some (some u))).2) none) _) <| le_trans
    (F.upper_companion (RatRestricts.sub' (fun a z => a.elim ((z.1.1.1, (w z.2)⁻¹ • z.1.1.2), z.2) fun _ => z.1) ?_) _)
    (val_double_copy_tensor_diagonal F T u c y q p (some none) ?_)
  · intro z
    simp only [frobeniusRootMatrix, copyColorTwiceTensor, tensor2, diagonal_indicator_erase_apply (u := some (some u)) (p := some none) (by simp),
      Option.forall, Option.elim, eq_inv_smul_iff, mul_ite, mul_one, mul_zero, ← ite_and]
    congr 1
    grind
  · ext; simp [Option.exists]

theorem val_twisted_copy_le_of_symmetry (hG : HasLabelSymmetry G T u c) :
    F.val (mkLabeled (frobeniusRootMatrix w T u c) (extendLabelsTwice q p y)) ≤
      F.val (mkLabeled (copyColorTwiceTensor T u c) (extendLabelsTwice q p y)) + F.g (extendLabels p y) * Real.log (Fintype.card J) := by
  choose r hr hc using hG
  refine le_trans (F.upper_companion (restricts_attach_label _ (fun z => (z (some (some u))).2) (some none)) _) <| le_trans
    (F.upper_companion (RatRestricts.sub' (fun a z => a.elim z.1 fun b => b.elim ((z.1.1.1, w z.2 • z.1.1.2), z.2)
      fun v => ((r (w z.1.2) v z.1.1.1, z.1.1.2), z.1.2)) ?_) _)
    (val_double_copy_tensor_diagonal F T u c y q p none ?_)
  · intro z
    simp only [frobeniusRootMatrix, copyColorTwiceTensor, tensor2, diagonal_indicator_erase_apply (u := some (some u)) (p := none) (by simp),
      Option.forall, Option.elim, hc, mul_ite, mul_one, mul_zero, ← ite_and]
    split_ifs with h1 h2 h2
    · exact (hr (w (z (some (some u))).1.2) _).symm.trans
        (congrArg T (funext fun v => by rw [h1.2.1 v]))
    all_goals grind [smul_left_cancel_iff]
  · ext; simp [Option.exists]

end AuxiliaryTheory.PlanarValuation.TensorLabelExtension
