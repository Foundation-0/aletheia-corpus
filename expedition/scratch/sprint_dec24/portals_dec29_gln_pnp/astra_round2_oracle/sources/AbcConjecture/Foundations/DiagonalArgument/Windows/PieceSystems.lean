module

public import AbcConjecture.Foundations.DiagonalArgument.Windows.Evaluator
public import AbcConjecture.Foundations.DiagonalArgument.Splitting.LevelZero
import AbcConjecture.Foundations.DiagonalArgument.Windows.PieceSystems.Control

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open Splitting

def IsValidWindowSystem {Lg Tg Wi Ls Sl : Type} [Fintype Tg] [Fintype Wi] {l : ℕ} (E : (Ls ⊕ Sl × Bits l → F) → WeightRing)
    (ls : Wi → Ls → F) (tg : Wi → Sl → Option (Lg ⊕ Tg × Bool)) (v : (Lg → BitWord l) → WeightRing) : Prop :=
  (∀ o, ∃! s : Wi × Sl, tg s.1 s.2 = some (.inl o)) ∧
  (∀ t, (∀ b, ∃! s : Wi × Sl, tg s.1 s.2 = some (.inr (t, b))) ∨ ∀ b j s, tg j s ≠ some (.inr (t, b))) ∧
  ∀ x, v x = ∑ y : Tg → BitWord l, ind (∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) → y t = 0) *
    ∏ j, E (Sum.elim (ls j) fun p => (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)

def windowControl {Lg Tg Wi Ls Sl Tc Tw : Type} (cL : Option Lg → Tc → F) (cw : Option Tg → Tw → F) (ls : Wi → Ls → F)
    (tg : Wi → Sl → Option (Lg ⊕ Tg × Bool)) (y : Wi × (Ls ⊕ Sl × (Tc ⊕ Tw ⊕ Unit))) : F :=
  y.2.elim (ls y.1) fun z => z.2.elim (cL ((tg y.1 z.1).bind Sum.getLeft?)) (Sum.elim
    (cw (((tg y.1 z.1).bind Sum.getRight?).map Prod.fst)) fun _ =>
      ind (((tg y.1 z.1).bind Sum.getRight?).map Prod.snd = some true))

def Splits (P : SplittingParameters) (k σ₁ nR nT G q₀ u : ℕ) (cap : Bool → ℕ) {Lg Ls Sl : Type} [Fintype Lg] [Fintype Sl] {l : ℕ}
    (E : (Ls ⊕ Sl × Bits l → F) → WeightRing) (f : (Lg → BitWord l) → WeightRing) : Prop :=
  ∃ (R Tg : Type) (_ : Fintype R) (_ : Fintype Tg) (lab : R → Option (ℕ × Bool)) (V : (R → F) → (Lg → BitWord l) → WeightRing),
    Ref P k f lab V ∧ card R ≤ nR ∧ card Tg ≤ nR ∧
    ∀ (big : Bool) (Wi Tc Tw : Type) [Fintype Wi] [Fintype Tc] [Fintype Tw] (cL : Option Lg ↪ (Tc → F))
      (cw : Option Tg ↪ (Tw → F)) (N q σ : ℕ), cL none = 0 → cw none = 0 → cap big ≤ card Wi → card Wi * u ≤ N →
      q₀ + card Tc + card Tw + σ ≤ q → 2 * N ≤ 2 ^ σ → q₀ ≤ 2 ^ σ →
      ∃ (ls : (R → F) → Wi → Ls → F) (tg : (R → F) → Wi → Sl → Option (Lg ⊕ Tg × Bool)),
        Fn (N * q ^ 1020) (fun κ => windowControl cL cw (ls κ) (tg κ)) ∧
        (∀ κ, Good σ₁ lab κ → G * #{s : Wi × Sl | ∃ t, tg κ s.1 s.2 = some (.inr t)} ≤ nT) ∧
        ∀ κ, big = true ∨ Good σ₁ lab κ → IsValidWindowSystem E (ls κ) (tg κ) (V κ)

private def slotCode {Lg Tg Tc Tw : Type} (cL : Option Lg → Tc → F) (cw : Option Tg → Tw → F)
    (o : Option (Lg ⊕ Tg × Bool)) : Tc ⊕ Tw ⊕ Unit → F :=
  Sum.elim (cL (o.bind Sum.getLeft?)) (Sum.elim (cw ((o.bind Sum.getRight?).map Prod.fst)) fun _ =>
    ind ((o.bind Sum.getRight?).map Prod.snd = some true))

private lemma slotCode_none {Lg Tg Tc Tw : Type} {cL : Option Lg → Tc → F} {cw : Option Tg → Tw → F}
    (hL : cL none = 0) (hw : cw none = 0) : slotCode cL cw none = 0 := by
  ext (k | k | k) <;> simp [slotCode, hL, hw]

private lemma windowControl_eq {Lg Tg Wi Ls Sl Tc Tw : Type} (cL : Option Lg → Tc → F) (cw : Option Tg → Tw → F)
    (ls : Wi → Ls → F) (tg : Wi → Sl → Option (Lg ⊕ Tg × Bool)) :
    windowControl cL cw ls tg = fun y => y.2.elim (ls y.1) fun z => slotCode cL cw (tg y.1 z.1) z.2 := rfl

private lemma isValidWindowSystem_of_packed {l a kb J M γ : ℕ} {𝓜 : WordOperationMenu l} (e : ∀ k, 𝓜.Ar k ↪ Fin (a + 1))
    {cd : 𝓜.Kd → Fin kb → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    {X Λ C Lg Tg Wi : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype Tg] [Fintype Wi]
    {st : X → Λ → Option (Option (Lg ⊕ Tg × Bool))} {op : X → C → (Λ → BitWord l) → WeightRing} {v : (Lg → BitWord l) → WeightRing}
    (h : Wins.Packed γ st op Wi J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (hop : ∀ v c, op v c = 1 ∨ 𝓜.At Λ (op v c)) (hin : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (htg : ∀ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i ≠ some (some (.inr (t, b))))
    (hv : ∀ x, v x = ∑ y : Tg → BitWord l, ind (∀ t, (∀ b v i, st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, Wins.pieceValue st op (Sum.elim x fun t => y t.1) v) :
    IsValidWindowSystem (WindowEvaluator e cd J M γ) (Wins.windowLists (Wi := Wi) e cd γ st op cl) (Wins.globalWordAtSlot γ st op) v := by
  refine ⟨fun o => Wins.existsUnique_windowTag h (hin o), fun t => (htg t).imp
    (fun ht b => Wins.existsUnique_windowTag h (ht b)) fun ht b => (Wins.forall_wtg_ne_iff h _).2 (ht b), fun x => ?_⟩
  simp only [hv, Wins.forall_wtg_ne_iff h, Wins.prod_windowEvaluator e cd h hl hc h0 hγ hop]

private lemma weight_le_good {l a I n γ : ℕ} (hG : γ ≤ 2 ^ I) {X Λ C Lg Tg : Type} [Fintype X] [Fintype Λ] [Fintype C]
    [Fintype Lg] {st : X → Λ → Option (Option (Lg ⊕ Tg))} {op : X → C → (Λ → BitWord l) → WeightRing}
    (hX : 2 ^ I * card X ≤ a * n) (hin : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (h1 : #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} ≤ a * I * n)
    (h2 : 2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} ≤ a * n) :
    ∑ v, (γ * (1 + cn (Wins.activeItems st op v true)) + cn (Wins.activeItems st op v false)) ≤ a * (I + 2) * n + γ * card Lg := by
  have c1 := (Nat.mul_le_mul_right _ hG).trans hX
  have c2 := (Nat.mul_le_mul_right _ hG).trans h2
  have c3 := Nat.mul_le_mul_left γ (Wins.card_pinned_le hin)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, Wins.sum_cn_activeItems_false, Wins.sum_cn_activeItems_true]
  nlinarith

private lemma big_room {x a n Z γ c : ℕ} (hx : x ≤ a * n) (h : 16 * a * Z * n ≤ c) : 2 * (x * (5 * Z * γ)) ≤ c * γ :=
  calc 2 * (x * (5 * Z * γ)) ≤ 2 * (a * n * (8 * Z * γ)) := by gcongr; omega
    _ = 16 * a * Z * n * γ := by ring
    _ ≤ c * γ := Nat.mul_le_mul_right γ h

theorem windows {l a a' kb I n₀ k σ₁ J M γ : ℕ} {𝓜 : WordOperationMenu l} {P : SplittingParameters} (e : ∀ k, 𝓜.Ar k ↪ Fin (a' + 1))
    {cd : 𝓜.Kd → Fin kb → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) {Lg : Type} [Fintype Lg]
    {f : (Lg → BitWord l) → WeightRing} (h : Pcs 𝓜 P k σ₁ a I n₀ f) (hJ : J = a * I + 1) (hγ : 1 ≤ γ) (hG : γ ≤ 2 ^ I)
    (h1 : J ≤ M) (cap : Bool → ℕ) (h2 : 2 * (a * (I + 2) * n₀ + γ * card Lg) ≤ cap false * (2 ^ M * γ))
    (h3 : 16 * a * 2 ^ (a * I) * n₀ ≤ cap true * 2 ^ M) :
    Splits P k σ₁ (2 ^ (a * I) * n₀) (a * n₀) (2 ^ I) (10 ^ 5 + 4 * 2 ^ J * γ + kb + (a' + 1) * (l + J)) (2 ^ M) cap
      (WindowEvaluator e cd J M γ) f := by
  obtain ⟨R, X, Λ, C, Tg, iR, _, _, _, iTg, st, op, lab, V, hRef, hR, hTg, hX, hΛ, hC, hst, hop, hAt, hgood, hin,
    htg, hV⟩ := h
  refine ⟨R, Tg, iR, iTg, lab, V, hRef, hR, hTg, ?_⟩
  intro big Wi Tc Tw _ _ _ cL cw N q σ hL hw hcap hN hq hσ hq₀
  have p0 : 0 < 2 ^ (a * I) := by positivity
  have pJ : 2 ^ J = 2 ^ (a * I) * 2 := by rw [hJ, pow_succ]
  have hJγ := Nat.le_mul_of_pos_right (2 ^ J) hγ
  obtain ⟨cl, hl⟩ := exists_code_embedding_none_eq_zero (A := Λ) (K := Fin J) (by simp; omega)
  have hXγ : γ * card X ≤ a * n₀ := (Nat.mul_le_mul_right _ hG).trans hX
  have hXn : card X ≤ a * n₀ := (Nat.le_mul_of_pos_left _ hγ).trans hXγ
  have hcapM := Nat.mul_le_mul_right (2 ^ M * γ) hcap
  have hpack : ∀ κ, big = true ∨ Good σ₁ lab κ → Wins.Packed γ (st · · κ) (op · · κ) Wi J M := fun κ hκ => by
    refine Wins.packed hγ h1 (by simp; omega) (le_trans ?_ hcapM)
    cases big
    · obtain ⟨g1, g2⟩ := hgood κ (hκ.resolve_left (by simp))
      exact (Nat.mul_le_mul_left 2 (weight_le_good (st := (st · · κ)) (op := (op · · κ)) hG hX (hin κ) g1
        (by convert g2))).trans h2
    · have c1 := Wins.weight_le_any (st := (st · · κ)) (op := (op · · κ)) hγ p0 (by simp; omega)
      exact (Nat.mul_le_mul_left 2 c1).trans (mul_assoc (cap true) _ γ ▸ big_room hXn h3)
  have hXN : card X ≤ N := by
    refine le_trans ?_ ((Nat.mul_le_mul_right _ hcap).trans hN)
    cases big
    · refine Nat.le_of_mul_le_mul_left (hXγ.trans (le_trans ?_ (h2.trans_eq (by ring)))) hγ
      rw [mul_add a, add_mul]
      have : a * 2 * n₀ = 2 * (a * n₀) := by ring
      omega
    · refine hXn.trans (le_trans ?_ h3)
      exact Nat.mul_le_mul_right _ ((by omega : a ≤ 16 * a).trans (Nat.le_mul_of_pos_right _ p0))
  refine ⟨fun κ => Wins.windowLists e cd γ (st · · κ) (op · · κ) cl, fun κ => Wins.globalWordAtSlot γ (st · · κ) (op · · κ), ?_,
    fun κ hκ => ?_, fun κ hκ => ?_⟩
  · rw [mul_assoc 4, mul_add (a' + 1)] at hq hq₀
    simp only [windowControl_eq]
    exact Wins.fn_window_control e cd hst hop hJ hΛ hC cl (slotCode_none hL hw) hγ h1 hN hXN (by omega) (by simp; omega)
      (by omega) (by omega) hσ (by omega)
  · refine le_trans (Nat.mul_le_mul_left _ ?_) (hgood κ hκ).2
    convert Wins.card_windowTag_le (hpack κ (.inr hκ)) Sum.inr
  · exact isValidWindowSystem_of_packed e hc h0 hγ (hpack κ hκ) hl (hAt · · κ) (hin κ) (htg κ) (hV κ)

end
end AbcFoundations.Diagonal
