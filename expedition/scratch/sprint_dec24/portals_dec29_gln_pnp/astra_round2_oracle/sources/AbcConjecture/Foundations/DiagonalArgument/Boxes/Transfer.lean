module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Cycles
public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.RemovalExchange
public import AbcConjecture.Foundations.DiagonalArgument.Expansion
import AbcConjecture.Foundations.DiagonalArgument.Boxes.Transfer.Assembly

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
variable [Val]

abbrev TSl (x : ℕ) := (Bool × Bool) ⊕ Fin (4 * x + 6)
def trN {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F) (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, c)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, c)), .inl (.inl false)) = 1}

def AnonymousTransfer (D i : ℕ) (p : UseSizes) (x x' w s q C : ℕ) : Prop := ∀ (J Kt : Type) [Fintype J] [Fintype Kt] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card Kt ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ Lc : ((J × (Bool ⊕ Kt) ⊕ J × Ln x' w) ⊕ (J × TSl x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → WeightRing,
  IsPlainNet (C * N * (s + w)) Lc ∧ (∀ z, VariablesInRange i (i + 1) (Lc z) ∧ nrm D (Lc z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : J × (Bool ⊕ Kt) → F, IsValidPairControl (fun j k => c (j, k)) →
    Exp D i p (2 * N) (N * (x * w)) (fun z : J × Ln x' w → F => ind (∀ a b, Mate (fun j k => c (j, k)) a b →
      ∀ k, z (a, k) = z (b, k))) (fun z y => Lc (Sum.elim (Sum.elim c z) y) * PairCheckIndicator y) (fun _ y => trN y) ∧
    (∀ z y, Lc (Sum.elim (Sum.elim c z) y) * PairCheckIndicator y ≠ 0 →
      ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * trN y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, Lc (Sum.elim (Sum.elim c z) y) * PairCheckIndicator y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α : J × TSl x → F, Cut (fun r : J × Ln x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, ind (∀ j, y (j, .inl (.inl true)) = α j) * (Lc (Sum.elim (Sum.elim c z) y) * PairCheckIndicator y)

private def slotEquiv (R : Type) : Transfer.NodeSlot (Bool ⊕ R) ≃ (Bool × Bool) ⊕ Transfer.NodeSlot R where
  toFun
    | .inl b => .inr (.inl b)
    | .inr (s, none) => .inr (.inr (s, none))
    | .inr (s, some (.inl b)) => .inl (s, b)
    | .inr (s, some (.inr r)) => .inr (.inr (s, some r))
  invFun
    | .inl (s, b) => .inr (s, some (.inl b))
    | .inr (.inl b) => .inl b
    | .inr (.inr (s, o)) => .inr (s, o.map .inr)
  left_inv := by rintro (b | ⟨s, _ | b | r⟩) <;> rfl
  right_inv := by rintro (⟨s, b⟩ | b | ⟨s, _ | r⟩) <;> rfl

private lemma nonempty_layout₂ {Kt : Type} [Fintype Kt] {x k τ C w : ℕ} (h1 : card Kt ≤ τ) (h2 : 2 * k ≤ τ)
    (h3 : 100 * (x + 1) ≤ C) (h4 : C + 99 * τ ≤ w) :
    Nonempty (Transfer.TransferBitLayout Kt (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1) w) := by
  have emb := fun (A B : Type) [Fintype A] [Fintype B] (h : card A ≤ card B) =>
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega),
    emb _ _ (by simp; omega),
    (slotEquiv _).trans ((Equiv.refl _).sumCongr (Fintype.equivFinOfCardEq (by simp; omega))),
    emb _ _ (by simp; omega), fun _ _ => rfl⟩

private lemma node_size {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w) (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a)
    (hC : C = 10 ^ 5 * (x + 1) * a) (w1 : C + 99 * τ ≤ w) :
    card (TSl x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) + 50 * a * (k + 1 + card (Transfer.NodeLeg (τ + 1 + 1) L) + 1) +
      1000 * (s + card (Transfer.NodeSlot (Bool ⊕ Fin (2 * x + 1)) × Transfer.SlotBitIndex (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (Transfer.NodeSummedBitIndex (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (Transfer.NodeSummedBitIndex (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have b1 : card (Transfer.NodeSummedBitIndex (Bool ⊕ Fin (2 * x + 1)) k w L) ≤ 20 * ((x + 1) * w) := by
    have := Nat.mul_le_mul_left x (by omega : 1 ≤ w)
    simp; ring_nf; omega
  have b2 : card (TSl x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) ≤ 10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have b3 : card (Transfer.NodeSlot (Bool ⊕ Fin (2 * x + 1)) × Transfer.SlotBitIndex (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) ≤
      10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have b4 : k + 1 + card (Transfer.NodeLeg (τ + 1 + 1) L) + 1 ≤ 2 * ((x + 1) * w) := by
    simp; ring_nf; omega
  have b5 : 1 ≤ (x + 1) * w := Nat.mul_pos x.succ_pos (by omega)
  have b6 := Nat.mul_le_mul_left (50 * a) b4
  have b7 := Nat.mul_le_mul_right ((x + 1) * w) a1
  have b8 := Nat.mul_le_mul_right s (by omega : 1000 ≤ C)
  have b9 : C * w = 10 ^ 5 * (a * ((x + 1) * w)) := by rw [hC]; ring
  rw [mul_add C, b9]
  constructor <;> linarith

private lemma price {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) : (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at h1 h2 hx
  have a : (f * ((x + 3) * w) : ℝ) ≤ N * w / q := by
    rw [le_div_iff₀ (by positivity)]; linarith [mul_le_mul_of_nonneg_right h2 w.cast_nonneg]
  have b := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w)
  have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx w.cast_nonneg) f.cast_nonneg
  linarith [(by positivity : (0 : ℝ) ≤ n * w)]

theorem transfer (x q : ℕ) (hq : 0 < q) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : UseSizes) (x' w s : ℕ), x' ≤ x →
    Swap D i p x x' w s → AnonymousTransfer D i p x x' w s q C := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q * (x + 3) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Q * Q := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ Transfer.arity M := ⟨_, rfl⟩
  have a1 : 1 ≤ a := ha ▸ Nat.one_le_two_pow
  obtain ⟨C, hC⟩ : ∃ C, C = 10 ^ 5 * (x + 1) * a := ⟨_, rfl⟩
  refine ⟨C, fun V D i p x' w s hx ⟨A, A1, A2, A3, A4, A5⟩ J Kt _ _ N k τ h1 h2 h3 h4 h5 => ?_⟩
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have w1 : C + 99 * τ ≤ w := by nlinarith
  have hk := h1.trans h2
  have hn : card J < 2 ^ (k + 1) := by have := Nat.two_pow_pos k; omega
  have hL : card (Ln x' w) ≤ x * w := by simpa using Nat.mul_le_mul_right w hx
  obtain ⟨E⟩ := nonempty_layout₂ (x := x) h3 h4 (by omega) w1
  obtain ⟨g₀, hg₀⟩ := hM ▸ mixing (J := J) Q
  let g : ℕ → Equiv.Perm J := fun r => if h : r < M then g₀ ⟨r, h⟩ else 1
  have hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < M, ∃ a ∈ A, g r a ∈ B := fun A B hA hB =>
    let ⟨r, hr⟩ := hg₀ A B hA hB
    ⟨r, r.2, by simpa [g] using hr⟩
  have host : Transfer.Host D i p ((x + 1) * w) A := ⟨fun b a θ y h => (A3 b a θ y h).1, fun b a θ y h => (A3 b a θ y h).2,
    A4, fun a => (A5 a).mono (le_of_eq (by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring))⟩
  have size : ∀ m, m ≤ C * (s + w) → card J * m ≤ C * N * (s + w) := fun m hm =>
    (Nat.mul_le_mul h1 hm).trans_eq (by ring)
  obtain ⟨s1, s2⟩ := node_size (s := s) hL h4 a1 hC w1
  refine ⟨E.TransferNet g M A, isPlainNet_mono (Transfer.lc_size E g M A1 hk hn) (size _ (ha ▸ s1)), fun z =>
    (Transfer.lc_bd E g M A2 z).imp_right fun h => h.trans (pow_le_pow_right₀ one_le_two (size _ s2)), fun c hv => ?_⟩
  obtain ⟨μ, hμ⟩ := Transfer.partner_exists hv
  refine ⟨(Transfer.lc_exp E g M hk hn host hμ).mono (by omega) (Nat.mul_le_mul h1 hL), Transfer.lc_flags E g M hk hn host hμ,
    Transfer.lc_roles E g M hk hn host hμ, fun α => (Transfer.lc_cut E g M hk hn host hμ (by positivity) α).mono ?_⟩
  have := price hq hx (hμ.wt_cc (g := g) (D := M) E.e₄ E.e₅ (Transfer.rn g M c (k + 1))) (w := w)
    (hQ ▸ (hμ.mul_card_unmatched_le_card hg).trans h1)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  linarith

end
end AbcFoundations.Diagonal
