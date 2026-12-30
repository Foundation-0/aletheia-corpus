module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.StarMove
public import AbcConjecture.Foundations.DiagonalArgument.Splitting.RoutingMove
import AbcConjecture.Foundations.DiagonalArgument.Splitting.Rounds.EdgeSplitting
import AbcConjecture.Foundations.DiagonalArgument.Splitting.Rounds.StarMove
import AbcConjecture.Foundations.DiagonalArgument.Splitting.Rounds.RoutingMove
import AbcConjecture.Foundations.DiagonalArgument.Splitting.Rounds.Iteration

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : FilteredAlphabet → UseSizes → ℕ → Prop}

lemma IsSplittingMove.refl : IsSplittingMove hyp D D 0 1 1 := mv_iff.2 fun c => ⟨c + 1, 0, MvStep.refl c⟩

lemma IsSplittingMove.trans {e e' l l' w w'} (h : IsSplittingMove hyp D D' e l w) (h' : IsSplittingMove hyp D' D'' e' l' w') (hl0 : 0 ≤ l) (hl : 0 ≤ l')
    (hw0 : 0 < w) (hw : w ≤ 1) : IsSplittingMove hyp D D'' (e + e') (l' * l) (w' * w) := by
  refine mv_iff.2 fun c => ?_
  obtain ⟨a, f, first⟩ := mv_iff.1 h c
  obtain ⟨b, g, second⟩ := mv_iff.1 h' a
  obtain ⟨m, t, hc⟩ := exists_compConst hl0 hl hw0 a b
  exact ⟨t, g + f, first.trans second hc hl0 hw0.le hw⟩

theorem mvN (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) : IsSplittingMove hyp D (Σ _ : D, Fin r) 0 2 1 :=
  mv_iff.2 fun c => (mvStep_split D hr c).imp fun t h => ⟨0, h⟩

theorem mvS (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasCrossing 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ∧
    IsSplittingMove hyp D D' 1 (1 - (40960 : ℝ)⁻¹) (1 / 2) := by
  obtain ⟨σ, pos, size, move⟩ := exists_mvStep_star hh D hD
  exact ⟨StarMoveEdgeKind₂ D (Fin σ), inferInstance, pos, size, mv_iff.2 move⟩

theorem mvR (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ Bits k) {f₁ : G₁ → Equiv.Perm (Bits k)}
    {fl : G → Equiv.Perm (Bits k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasRouterGadget 𝓕 p j fl β ld)
    (hR : VertexBlockWireRouting f₁ (card G) β (ld + 1) lam) : IsSplittingMove hyp D (RoutingMoveEdgeKind G₁ G) 1 (192 * lam + 24) 1 :=
  mv_iff.2 (exists_mvStep_routing D hk port hh hR)

lemma spl {e l w} (h : IsSplittingMove hyp D D e l w) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) : ∃ c f, Spl hyp D c f e := by
  obtain ⟨c, f, move⟩ := mv_iff.1 h 0
  obtain ⟨C, hC⟩ := move.spl hl hw
  exact ⟨C, f, hC⟩

private lemma starMove_iterate (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasCrossing 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) (j : ℕ) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ^ j ∧
      IsSplittingMove hyp D D' j ((1 - (40960 : ℝ)⁻¹) ^ j) ((1 / 2) ^ j) := by
  induction j with
  | zero => exact ⟨D, inferInstance, hD, (pow_one _).ge, by simpa only [pow_zero] using IsSplittingMove.refl⟩
  | succ j ih =>
    obtain ⟨D', _, pos, size, move⟩ := ih
    obtain ⟨D'', _, pos', size', move'⟩ := mvS hh D' pos
    refine ⟨D'', inferInstance, pos', size'.trans ?_, ?_⟩
    · rw [pow_succ 5 j, pow_mul]
      exact Nat.pow_le_pow_left size 5
    · rw [pow_succ' (1 - _), pow_succ' (1 / 2)]
      exact move.trans move' (by positivity) (by norm_num) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma two_mul_le_cube {e p k g d : ℕ} (he : 2 ≤ e) (hk : (2 + 2 * (6 * e + 2) * p + 4 * p) ^ 2 ≤ k)
    (hg : g ^ (2 * p) ≤ 2 ^ k) (hd : e * d ≤ (e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) : 2 * d ≤ 2 ^ k := by
  have root := Nat.le_sqrt'.2 hk
  have exponent : (e * 6 + 2 * (k.sqrt + 1)) * (2 * p) ≤ k := by
    refine le_trans ?_ (Nat.sqrt_le k)
    nlinarith [Nat.mul_le_mul_right k.sqrt root, Nat.mul_le_mul_left (2 * (6 * e + 2) * p) (by omega : 1 ≤ k.sqrt)]
  have base : e * 6 * 4 ^ (k.sqrt + 1) ≤ 2 ^ (e * 6 + 2 * (k.sqrt + 1)) := by
    rw [pow_add 2, pow_mul 2 2]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have cloud : (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) ≤ 2 ^ k :=
    (Nat.pow_le_pow_left base _).trans (by rw [← pow_mul]; exact p2 exponent)
  refine (Nat.mul_le_mul_right _ he).trans (hd.trans ((Nat.pow_le_pow_iff_left two_ne_zero).1 ?_))
  calc ((e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) ^ 2 = (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) * g ^ (2 * p) := by
        rw [← pow_mul, mul_comm p, ← mul_pow, mul_assoc, mul_assoc]
    _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul cloud hg
    _ = (2 ^ k) ^ 2 := (sq _).symm

private lemma exists_ports {k : ℕ} (hD : 0 < card D) (hk : 2 * card D ≤ 2 ^ k) :
    ∃ r, 0 < r ∧ 2 ^ k ≤ 4 * card (Σ _ : D, Fin r) ∧ Nonempty ((Σ _ : D, Fin r) × Bool ↪ Bits k) := by
  have pos := Nat.div_pos hk (by omega)
  have low := Nat.mul_div_le (2 ^ k) (2 * card D)
  have high := Nat.lt_mul_div_succ (2 ^ k) (by omega : 0 < 2 * card D)
  generalize 2 ^ k / (2 * card D) = r at pos low high
  have cardD : card (Σ _ : D, Fin r) = card D * r := by simp
  have cardH : card (Bits k) = 2 ^ k := by simp
  refine ⟨r, pos, ?_, Function.Embedding.nonempty_of_card_le ?_⟩
  · rw [cardD]
    nlinarith
  · rw [Fintype.card_prod, cardD, cardH, Fintype.card_bool]
    linarith

theorem rounds (hC : Cloud) : Rounds := by
  intro C
  obtain ⟨lam, hC⟩ := hC C
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (16 * (192 * lam + 24)))
    (by norm_num : 1 - (40960 : ℝ)⁻¹ < 1)
  rw [lt_div_iff₀ (by positivity)] at hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hj
    linarith [lam.cast_nonneg (α := ℝ)]
  have half : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hj0
  refine ⟨2 * 5 ^ j, (2 + 2 * (6 * 40960 + 2) * 5 ^ j + 4 * 5 ^ j) ^ 2, fun k hk G _ fl β ld hG hGk hβ hld => ?_⟩
  obtain ⟨f₁, cloud⟩ := hC k (k.sqrt + 1) (card G) β (ld + 1) (Nat.lt_succ_sqrt k).le hβ hld
  have : Nonempty (Fin (2 * 4 ^ (k.sqrt + 1))) := ⟨⟨0, by positivity⟩⟩
  have : Nonempty G := Fintype.card_pos_iff.1 hG
  have cardR : card (RoutingMoveEdgeKind (Fin (2 * 4 ^ (k.sqrt + 1))) G) = 6 * (4 ^ (k.sqrt + 1) * card G) := by
    rw [card_routingKinds, Fintype.card_fin]
    ring
  have posR : 0 < 4 ^ (k.sqrt + 1) * card G := by positivity
  obtain ⟨D, _, pos, size, stars⟩ := starMove_iterate (hyp := fun 𝓕 p j => HasCrossing 𝓕 p j ∧ HasRouterGadget 𝓕 p j fl β ld)
    (fun _ _ _ => And.left) (RoutingMoveEdgeKind (Fin (2 * 4 ^ (k.sqrt + 1))) G) (by omega) j
  obtain ⟨r, hr, fill, ⟨port⟩⟩ := exists_ports pos (two_mul_le_cube (by norm_num) hk hGk (cardR ▸ size))
  have round := (stars.trans (mvN D hr) (by positivity) two_pos.le (by positivity) (by linarith)).trans
    (mvR _ fill port (fun _ _ _ => And.right) cloud) (by positivity) (by positivity) (by positivity) (by linarith)
  obtain ⟨c, f, h⟩ := spl round (by linarith) (by linarith)
  exact ⟨_, inferInstance, c, f, _, by omega, h⟩

end
end AbcFoundations.Diagonal.Splitting
