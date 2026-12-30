module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.ThickPairConditions
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.RadixSort

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ThinAux

def bk (K E Y : ℕ) : BoxParameters := ⟨E, K * Y, K * Y, 0, Y⟩

section books
variable (p q : BoxParameters)
@[simp] lemma epochs_add : (p + q).ep = p.ep + q.ep := rfl
@[simp] lemma add_cm : (p + q).cm = p.cm + q.cm := rfl
@[simp] lemma add_s : (p + q).s = p.s + q.s := rfl
@[simp] lemma add_α : (p + q).α = p.α + q.α := rfl
@[simp] lemma add_S : (p + q).S = p.S + q.S := rfl
end books

lemma flat_sub {Fr : Frame} {i₀ i₁ i e h : ℕ} (H : Fr.Flat i₀ i₁ h) (a : i₀ ≤ i) (b : i + e ≤ i₁) :
    Fr.Flat i (i + e) h := H.sub a ((Nat.le_add_right i e).trans b) b

lemma log_mono_radixBounds {a b : ℕ} (h : a ≤ b) : lg a ≤ lg b :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right h)) 3

lemma one_le_logBound (a : ℕ) : 1 ≤ lg a := Nat.one_le_pow _ _ (Nat.succ_pos _)

variable [V : Val] {Fr : Frame} {T h i W W' N N' τ τ' v v' b b' k : ℕ} {p q : BoxParameters}

lemma ThinPairCheckBoxes.mono (H : PairCheckBoxes Fr T h i p W N τ v) (e : p.EntrywiseLe q) (hF : Fr.Flat i (i + q.ep) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : τ' ≤ τ) (h4 : v' ≤ v) : PairCheckBoxes Fr T h i q W' N' τ' v' := fun Q J Kt Kv _ _ _ _ a b c d =>
  (H Q J Kt Kv (a.trans h1) (b.trans h2) (c.trans h3) (d.trans h4)).mono e hF

lemma ThinConsistencyBoxes.mono (H : ConsistencyCheckBoxes Fr T h i p W N b) (e : p.EntrywiseLe q) (hF : Fr.Flat i (i + q.ep) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : b' ≤ b) : ConsistencyCheckBoxes Fr T h i q W' N' b' := fun Q J Kt Kv _ _ _ _ a b c =>
  (H Q J Kt Kv (a.trans h1) (b.trans h2) (c.trans h3)).mono e hF

lemma ThinConsistencyBoxes.plain (hN : N ≤ 2 ^ k) : ConsistencyCheckBoxes Fr T h i ⟨0, 0, W * (1000 * N * (b + 1) * (k + 1) ^ 2), 0, 0⟩ W N b := by
  intro Q J Kt Kv _ _ _ _ hQ hJ hb
  have hp : IsTableFreeNet (W * (1000 * N * (b + 1) * (k + 1) ^ 2)) fun x : Q × J × (Kt ⊕ Kv) → F =>
      ∏ q, Cons fun p => x (q, p) := by
    let := Val.nil
    refine isPlainNet_mono (isPlainNet_prod fun q => plainNet_rename (isPlainNet_consistency (hJ.trans hN)) fun p => (q, p)) ?_
    gcongr
  exact Box.of (@HasAdviceCoverNet.loc Val.nil _ _ _ _ _ hp) fun x => IsSignOrZero.prod fun g => IsSignOrZero.prod fun q => IsSignOrZero.ind _

lemma ThinConsistencyBoxes.pb (H : ConsistencyCheckBoxes Fr T h i p W N b) (hN : N ≤ 2 ^ k) (hb : τ + v + 2 * k + 3 ≤ b) :
    PairCheckBoxes Fr T h i (p + ⟨0, W * N * b, W * N * b + W * N * b, 0, 0⟩) W N τ v := by
  intro Q J Kt Kv _ _ _ _ hQ hJ ht hv
  refine Box.use ((cons_red T k Q J Kt Kv (hJ.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ hQ hJ ?_)
  · gcongr; omega
  · gcongr; omega
  · simp; omega

lemma radix_box {G β L B n d τ₁ τ₂ s a : ℕ} (G0 : 0 < G) (β0 : 0 < β) (B0 : 0 < B) (hN : N ≤ G * B * β)
    (hv : b' + 1 ≤ L * d) (hb : L * d + b' + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁)
    (h2 : G * n ≤ 2 ^ τ₂) (hs : 10 ^ 8 * (L + 1) * W * (G * n * β) * (b + τ₁ + τ₂) ≤ s)
    (ha : 10 * L * W * (G * n * β) * (b + τ₁ + τ₂) ≤ a)
    (H : PairCheckBoxes Fr T h i p (W * (L * G)) (2 * (n * β)) τ₁ b)
    (H' : PairCheckBoxes Fr T h (i + p.ep) q (W * L) (2 * (G * n)) τ₂ (β * b)) (hF : Fr.Flat i (i + (p.ep + q.ep)) h) :
    ConsistencyCheckBoxes Fr T h i (p + q + ⟨0, a, s + a, 0, 0⟩) W N b' := by
  intro Q J Kt Kv _ _ _ _ hQ hJ ht
  have R := radix_red (T := T) (b := b) Q J Kt Kv G0 β0 B0 (hJ.trans hN) (le_trans (by omega) hv)
    (le_trans (by omega) hb) hn h1 h2
  refine Box.use (R.mono (le_trans (by gcongr) hs) le_rfl (le_trans (by gcongr) ha)) (Box.both (H _ _ _ _ ?_ ?_ ?_ ?_)
    (H' _ _ _ _ ?_ ?_ ?_ ?_) (fun x => IsSignOrZero.prod fun g => IsSignOrZero.prod fun q => IsSignOrZero.ind _)
    (fun x => IsSignOrZero.prod fun g => IsSignOrZero.prod fun q => IsSignOrZero.ind _) hF)
  all_goals simp only [Fintype.card_prod, Fintype.card_fin, le_refl]
  all_goals gcongr

end ThinAux
end
end AbcFoundations.Diagonal
