/- Reading edition
Establishes monotonicity for two families of box bounds, converts between them, and
combines consecutive bounds on a flat frame with explicit additional costs.
-/

module

public import P.Auxiliary.S.SpreadGainToGlobalBoxBound
public import P.Auxiliary.F.FlaggedConsistencyExactReductions

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace StageRecursion

def scaledBoxBudget (K E Y : ℕ) : BoxBudget := ⟨E, K * Y, K * Y, 0, Y⟩

section forward_step_size_bounds
variable (p q : BoxBudget)
@[simp] lemma add_span : (p + q).span = p.span + q.span := rfl
@[simp] lemma add_cm : (p + q).cm = p.cm + q.cm := rfl
@[simp] lemma add_s : (p + q).s = p.s + q.s := rfl
@[simp] lemma add_alpha : (p + q).α = p.α + q.α := rfl
@[simp] lemma add_aux_size : (p + q).S = p.S + q.S := rfl
end forward_step_size_bounds

lemma flat_subinterval {Frame2 : Frame} {i₀ i₁ i e h : ℕ} (H : Frame2.Flat i₀ i₁ h) (a : i₀ ≤ i) (b : i + e ≤ i₁) :
    Frame2.Flat i (i + e) h := H.sub2 a ((Nat.le_add_right i e).trans b) b

lemma dim_mono {a b : ℕ} (h : a ≤ b) : size2 a ≤ size2 b :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right h)) 3

lemma one_le_dim (a : ℕ) : 1 ≤ size2 a := Nat.one_le_pow _ _ (Nat.succ_pos _)

variable [V : Val] {Frame2 : Frame} {T h i W W' N N' τ τ' v v' b b' k : ℕ} {p q : BoxBudget}

lemma FlaggedBoxBound.mono (H : FlaggedBoxBound Frame2 T h i p W N τ v) (e : p.Le q) (hF : Frame2.Flat i (i + q.span) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : τ' ≤ τ) (h4 : v' ≤ v) : FlaggedBoxBound Frame2 T h i q W' N' τ' v' := fun Q J CodeBit Kv _ _ _ _ a b c d =>
  (H Q J CodeBit Kv (a.trans h1) (b.trans h2) (c.trans h3) (d.trans h4)).mono e hF

lemma DeductionBoxBound.mono (H : DeductionBoxBound Frame2 T h i p W N b) (e : p.Le q) (hF : Frame2.Flat i (i + q.span) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : b' ≤ b) : DeductionBoxBound Frame2 T h i q W' N' b' := fun Q J CodeBit Kv _ _ _ _ a b c =>
  (H Q J CodeBit Kv (a.trans h1) (b.trans h2) (c.trans h3)).mono e hF

lemma DeductionBoxBound.basis2 (hN : N ≤ 2 ^ k) : DeductionBoxBound Frame2 T h i ⟨0, 0, W * (1000 * N * (b + 1) * (k + 1) ^ 2), 0, 0⟩ W N b := by
  intro Q J CodeBit Kv _ _ _ _ hQ hIndexJ hb
  have hp : hasPlainSizeBound (W * (1000 * N * (b + 1) * (k + 1) ^ 2)) fun x : Q × J × (CodeBit ⊕ Kv) → F =>
      ∏ q, Deduction2 fun p => x (q, p) := by
    let := Val.empty2
    refine of_size_le (prod_uniform fun q => reindex_vars (deduction_cost_bound (hIndexJ.trans hN)) fun p => (q, p)) ?_
    gcongr
  exact Box.of_dist_le2 (@hasFamilySizeWithAdvice.prod_of_hasSizeBound Val.empty2 _ _ _ _ _ hp) fun x => IsSign.abelianProd fun g => IsSign.abelianProd fun q => IsSign.indicator2 _

lemma DeductionBoxBound.to_flagged_boxes (H : DeductionBoxBound Frame2 T h i p W N b) (hN : N ≤ 2 ^ k) (hb : τ + v + 2 * k + 3 ≤ b) :
    FlaggedBoxBound Frame2 T h i (p + ⟨0, W * N * b, W * N * b + W * N * b, 0, 0⟩) W N τ v := by
  intro Q J CodeBit Kv _ _ _ _ hQ hIndexJ ht hWitness
  refine Box.use ((pair_reduction_of_card_le_two_pow T k Q J CodeBit Kv (hIndexJ.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ hQ hIndexJ ?_)
  · gcongr; omega
  · gcongr; omega
  · simp; omega

lemma plain_boxes_of_two_flagged_bounds {G β L B n d τ₁ τ₂ s a : ℕ} (hGPos4 : 0 < G) (hBetaPos : 0 < β) (hBPos : 0 < B) (hN : N ≤ G * B * β)
    (hWitness : b' + 1 ≤ L * d) (hb : L * d + b' + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁)
    (h2 : G * n ≤ 2 ^ τ₂) (hs : 10 ^ 8 * (L + 1) * W * (G * n * β) * (b + τ₁ + τ₂) ≤ s)
    (ha : 10 * L * W * (G * n * β) * (b + τ₁ + τ₂) ≤ a)
    (H : FlaggedBoxBound Frame2 T h i p (W * (L * G)) (2 * (n * β)) τ₁ b)
    (H' : FlaggedBoxBound Frame2 T h (i + p.span) q (W * L) (2 * (G * n)) τ₂ (β * b)) (hF : Frame2.Flat i (i + (p.span + q.span)) h) :
    DeductionBoxBound Frame2 T h i (p + q + ⟨0, a, s + a, 0, 0⟩) W N b' := by
  intro Q J CodeBit Kv _ _ _ _ hQ hIndexJ ht
  have R := layered_reduction_bounds (T := T) (b := b) Q J CodeBit Kv hGPos4 hBetaPos hBPos (hIndexJ.trans hN) (le_trans (by omega) hWitness)
    (le_trans (by omega) hb) hn h1 h2
  refine Box.use (R.mono (le_trans (by gcongr) hs) le_rfl (le_trans (by gcongr) ha)) (Box.both (H _ _ _ _ ?_ ?_ ?_ ?_)
    (H' _ _ _ _ ?_ ?_ ?_ ?_) (fun x => IsSign.abelianProd fun g => IsSign.abelianProd fun q => IsSign.indicator2 _)
    (fun x => IsSign.abelianProd fun g => IsSign.abelianProd fun q => IsSign.indicator2 _) hF)
  all_goals simp only [Fintype.card_prod, Fintype.card_fin, le_refl]
  all_goals gcongr

end StageRecursion
end
end AuxiliaryTheory.SignedSumProduct
