/- Reading edition
Defines tagged contractions and network encodings, then combines dyadic routing with
active port estimates to obtain a bounded expansion using dyadic block products.
-/

module

public import P.Auxiliary.D.DyadicBlockProductBounds
public import P.Auxiliary.C.CoreExpansionTheoremAssembly
import P.Auxiliary.E.EncodableRoutingSizeBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open DecodeBudget

def IsTaggedContraction {ExtraInput ExtraIndex GateIndex WireIndex BoxRow : Type} [Fintype ExtraIndex] [Fintype GateIndex] {l : ℕ}
    (E : (WireIndex ⊕ BoxRow × BinaryVector l → F) → LaurentPoly)
    (gateCoeffs : GateIndex → WireIndex → F) (tg : GateIndex → BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool)) (v : (ExtraInput → LatticeExpression l) → LaurentPoly) : Prop :=
  (∀ o, ∃! s : GateIndex × BoxRow, tg s.1 s.2 = some (.inl o)) ∧
  (∀ t, (∀ b, ∃! s : GateIndex × BoxRow, tg s.1 s.2 = some (.inr (t, b))) ∨ ∀ b j s, tg j s ≠ some
      (.inr (t, b))) ∧
  ∀ x, v x = ∑ y : ExtraIndex → LatticeExpression l, indicator2 (∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) → y t = 0) *
    ∏ j, E (Sum.elim (gateCoeffs j) fun p => (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)

def encodeNetwork {ExtraInput ExtraIndex GateIndex WireIndex BoxRow Alpha AuxiliaryBounds : Type} (encode3 : Option ExtraInput → Alpha → F) (extraEmbed : Option ExtraIndex → AuxiliaryBounds → F)
    (gateCoeffs : GateIndex → WireIndex → F)
    (tg : GateIndex → BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool)) (y : GateIndex × (WireIndex ⊕ BoxRow × (Alpha ⊕ AuxiliaryBounds ⊕ Unit))) : F :=
  y.2.elim (gateCoeffs y.1) fun z => z.2.elim (encode3 ((tg y.1 z.1).bind Sum.getLeft?)) (Sum.elim
    (extraEmbed (((tg y.1 z.1).bind Sum.getRight?).map Prod.fst)) fun _ =>
      indicator2 (((tg y.1 z.1).bind Sum.getRight?).map Prod.snd = some true))

def HasTaggedProductExpansion (P : ProductExpansionParams) (k σ₁ nR numRows G q₀ u : ℕ) (sideBound : Bool → ℕ) {ExtraInput WireIndex BoxRow : Type} [Fintype ExtraInput]
    [Fintype BoxRow] {l : ℕ}
    (E : (WireIndex ⊕ BoxRow × BinaryVector l → F) → LaurentPoly) (f : (ExtraInput → LatticeExpression l) → LaurentPoly) : Prop :=
  ∃ (R ExtraIndex : Type) (_ : Fintype R) (_ : Fintype ExtraIndex) (component2 : R → Option (ℕ × Bool))
      (V : (R → F) → (ExtraInput → LatticeExpression l) → LaurentPoly),
    boundedProductExpansion P k f component2 V ∧ card R ≤ nR ∧ card ExtraIndex ≤ nR ∧
    ∀ (hundred_le_lam : Bool) (GateIndex Alpha AuxiliaryBounds : Type) [Fintype GateIndex] [Fintype Alpha] [Fintype AuxiliaryBounds]
        (encode3 : Option ExtraInput ↪ (Alpha → F))
      (extraEmbed : Option ExtraIndex ↪ (AuxiliaryBounds → F)) (N q σ : ℕ), encode3 none = 0 → extraEmbed none = 0 → sideBound hundred_le_lam ≤ card GateIndex
               → card GateIndex * u ≤ N →
      q₀ + card Alpha + card AuxiliaryBounds + σ ≤ q → 2 * N ≤ 2 ^ σ → q₀ ≤ 2 ^ σ →
      ∃ (gateCoeffs : (R → F) → GateIndex → WireIndex → F) (tg : (R → F) → GateIndex → BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool)),
        hasGraphSizeBound (N * q ^ 1020) (fun κ => encodeNetwork encode3 extraEmbed (gateCoeffs κ) (tg κ)) ∧
        (∀ κ, Good σ₁ component2 κ → G * #{s : GateIndex × BoxRow | ∃ t, tg κ s.1 s.2 = some (.inr t)} ≤ numRows) ∧
        ∀ κ, hundred_le_lam = true ∨ Good σ₁ component2 κ → IsTaggedContraction E (gateCoeffs κ) (tg κ) (V κ)

private def encodeSlotTag {ExtraInput ExtraIndex Alpha AuxiliaryBounds : Type} (encode3 : Option ExtraInput → Alpha → F) (extraEmbed : Option ExtraIndex → AuxiliaryBounds → F)
    (o : Option (ExtraInput ⊕ ExtraIndex × Bool)) : Alpha ⊕ AuxiliaryBounds ⊕ Unit → F :=
  Sum.elim (encode3 (o.bind Sum.getLeft?)) (Sum.elim (extraEmbed ((o.bind Sum.getRight?).map Prod.fst)) fun _ =>
    indicator2 ((o.bind Sum.getRight?).map Prod.snd = some true))

private lemma encodeSlotTag_none {ExtraInput ExtraIndex Alpha AuxiliaryBounds : Type} {encode3 : Option ExtraInput → Alpha → F} {extraEmbed : Option ExtraIndex → AuxiliaryBounds → F}
    (hL : encode3 none = 0) (hw : extraEmbed none = 0) : encodeSlotTag encode3 extraEmbed none = 0 := by
  funext z; rcases z with z | z | z <;> simp [encodeSlotTag, hL, hw, bool_indicator_of_false]

private lemma encodeNetwork_eq_slot_codes {ExtraInput ExtraIndex GateIndex WireIndex BoxRow Alpha AuxiliaryBounds : Type} (encode3 : Option ExtraInput → Alpha → F)
    (extraEmbed : Option ExtraIndex → AuxiliaryBounds → F)
    (gateCoeffs : GateIndex → WireIndex → F) (tg : GateIndex → BoxRow → Option (ExtraInput ⊕ ExtraIndex × Bool)) :
    encodeNetwork encode3 extraEmbed gateCoeffs tg = fun y => y.2.elim (gateCoeffs y.1) fun z => encodeSlotTag encode3 extraEmbed (tg y.1 z.1) z.2 := rfl

private lemma tagged_contraction_of_packing {l a codeLength J M γ : ℕ} {𝓜 : BaseFamily l} (e : ∀ k, 𝓜.RelationInput k ↪ Fin (a + 1))
    {cd : 𝓜.squareCoords → Fin codeLength → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    {X Λ C ExtraInput ExtraIndex GateIndex : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype ExtraIndex] [Fintype GateIndex]
    {st : X → Λ → Option (Option (ExtraInput ⊕ ExtraIndex × Bool))} {op : X → C → (Λ → LatticeExpression l) → LaurentPoly}
        {v : (ExtraInput → LatticeExpression l) → LaurentPoly}
    (h : ShiftedNames.UniqueBlockPlacement γ st op GateIndex J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (hab2 : ∀ v c, op v c = 1 ∨ 𝓜.FieldInequalityAt Λ (op v c))
        (hBounds2 : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (hTagSpec : ∀ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i ≠ some (some (.inr (t, b))))
    (hWitness : ∀ x, v x = ∑ y : ExtraIndex → LatticeExpression l, indicator2
             (∀ t, (∀ b v i, st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ShiftedNames.vertexSaturatedSum st op (Sum.elim x fun t => y t.1) v) :
    IsTaggedContraction (dyadicBlockProduct e cd J M γ) (ShiftedNames.initialLabelBit (GateIndex := GateIndex) e cd γ st op cl) (ShiftedNames.blockOutput γ st op) v := by
  refine ⟨fun o => ShiftedNames.unique_block_output_of_unique_state h (hBounds2 o), fun t => (hTagSpec t).imp
    (fun h' b => ShiftedNames.unique_block_output_of_unique_state h (h' b)) fun h' b => (ShiftedNames.no_block_output_iff h _).2 (h' b),
    fun x => ?_⟩
  simp_rw [hWitness, ShiftedNames.no_block_output_iff h, ShiftedNames.prod_dyadic_eq_prod_vertex_sums e cd h hl hc h0 hγ hab2]

private lemma weighted_active_count_bound {l a I n γ : ℕ} (hG : γ ≤ 2 ^ I) {X Λ C ExtraInput ExtraIndex : Type} [Fintype X]
    [Fintype Λ] [Fintype C]
    [Fintype ExtraInput] {st : X → Λ → Option (Option (ExtraInput ⊕ ExtraIndex))} {op : X → C → (Λ → LatticeExpression l) → LaurentPoly}
    (hX : 2 ^ I * card X ≤ a * n) (hBounds2 : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (h1 : #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} ≤ a * I * n)
    (h2 : 2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} ≤ a * n) :
    ∑ v, (γ * (1 + predCount (ShiftedNames.activePort st op v true)) + predCount (ShiftedNames.activePort st op v false)) ≤
      a * (I + 2) * n + γ * card ExtraInput := by
  have := ShiftedNames.output_count_le_of_unique_left hBounds2
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ShiftedNames.sum_active_input_count, ShiftedNames.sum_active_output_count, sum_const,
    card_univ, smul_eq_mul, mul_one]
  nlinarith [Nat.mul_le_mul_left γ this, (Nat.mul_le_mul_right _ hG).trans hX,
      (Nat.mul_le_mul_right _ hG).trans h2]

theorem exists_bounded_tagged_contractions {l a a' codeLength I n₀ k σ₁ J M γ : ℕ} {𝓜 : BaseFamily l} {P : ProductExpansionParams}
    (e : ∀ k, 𝓜.RelationInput k ↪ Fin (a' + 1))
    {cd : 𝓜.squareCoords → Fin codeLength → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) {ExtraInput : Type} [Fintype ExtraInput]
    {f : (ExtraInput → LatticeExpression l) → LaurentPoly} (h : hasBoundedEncoding 𝓜 P k σ₁ a I n₀ f) (hIndexJ : J = a * I + 1) (hγ : 1 ≤ γ)
        (hG : γ ≤ 2 ^ I)
    (h1 : J ≤ M) (sideBound : Bool → ℕ)
        (h2 : 2 * (a * (I + 2) * n₀ + γ * card ExtraInput) ≤ sideBound false * (2 ^ M * γ))
    (h3 : 16 * a * 2 ^ (a * I) * n₀ ≤ sideBound true * 2 ^ M) :
    HasTaggedProductExpansion P k σ₁ (2 ^ (a * I) * n₀) (a * n₀) (2 ^ I)
        (10 ^ 5 + 4 * 2 ^ J * γ + codeLength + (a' + 1) * (l + J)) (2 ^ M) sideBound
      (dyadicBlockProduct e cd J M γ) f := by
  obtain ⟨R, X, Λ, C, ExtraIndex, _, _, _, _, _, st, op, component2, V, hR, hcR, hRSpec, hX, hΛ, hC, hst, hab2, hOpSpec,
    hgd, hBounds2, hTagSpec, hV⟩ := h
  refine ⟨R, ExtraIndex, inferInstance, inferInstance, component2, V, hR, hcR, hRSpec,
    fun hundred_le_lam GateIndex Alpha AuxiliaryBounds _ _ _ encode3 extraEmbed N q σ hL hw hcap hN hq hσ hq₀ => ?_⟩
  have hCardXLeAMulNZero : card X ≤ a * n₀ := le_trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow) hX
  have hTwoPowAIPos : 0 < 2 ^ (a * I) := by positivity
  have hCardSumLe2 : card (C ⊕ Λ) ≤ 2 ^ J := by rw [Fintype.card_sum, hIndexJ, pow_succ]; omega
  obtain ⟨cl, hClSpec⟩ := exists_option_embedding_none_zero (A := Λ) (K := Fin J) (by rw [Fintype.card_fin, hIndexJ, pow_succ]; omega)
  have hCardXLeCardMulPow : card X ≤ card GateIndex * 2 ^ M := by
    cases hundred_le_lam
    · refine Nat.le_of_mul_le_mul_right (c := γ) ?_ hγ
      linarith [Nat.mul_le_mul_right (card X) hG, Nat.mul_le_mul_right (2 ^ M * γ) hcap,
        Nat.zero_le (a * I * n₀), Nat.zero_le (γ * card ExtraInput)]
    · linarith [Nat.mul_le_mul_left (a * n₀) (Nat.one_le_two_pow (n := a * I)),
        Nat.mul_le_mul_right (2 ^ M) hcap]
  have hpk : ∀ κ, hundred_le_lam = true ∨ Good σ₁ component2 κ → ShiftedNames.UniqueBlockPlacement γ (st · · κ) (op · · κ) GateIndex J M := by
    refine fun κ hκ => ShiftedNames.unique_block_placement_of_capacity hγ h1 hCardSumLe2 ?_
    cases hundred_le_lam
    · obtain ⟨g1, g2⟩ := hgd κ (by simpa using hκ)
      have := weighted_active_count_bound (st := (st · · κ)) (op := (op · · κ)) hG hX (hBounds2 κ) g1 (by convert g2)
      linarith [Nat.mul_le_mul_right (2 ^ M * γ) hcap]
    · have := ShiftedNames.total_weighted_port_count_le (st := (st · · κ)) (op := (op · · κ)) hγ (Z := 2 ^ (a * I)) hTwoPowAIPos
        (by rw [Fintype.card_sum]; omega)
      linarith [Nat.mul_le_mul_right (5 * 2 ^ (a * I) * γ) hCardXLeAMulNZero, Nat.mul_le_mul_right γ h3,
        Nat.mul_le_mul_right (2 ^ M * γ) hcap, Nat.zero_le (a * n₀ * 2 ^ (a * I) * γ)]
  refine ⟨fun κ => ShiftedNames.initialLabelBit e cd γ (st · · κ) (op · · κ) cl,
    fun κ => ShiftedNames.blockOutput γ (st · · κ) (op · · κ), ?_, fun κ hg => ?_,
    fun κ hκ => tagged_contraction_of_packing e hc h0 hγ (hpk κ hκ) hClSpec (hOpSpec · · κ) (hBounds2 κ) (hTagSpec κ) (hV κ)⟩
  · rw [mul_assoc 4] at hq hq₀
    rw [mul_add] at hq
    have hCardSumLeQ : card (ShiftedBaseIndex codeLength l (a' + 1) J) + card (Alpha ⊕ AuxiliaryBounds ⊕ Unit) ≤ q := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; omega
    exact ShiftedNames.graph_size_dyadic_labels_and_outputs (q := q) e cd hst hab2 hIndexJ hΛ hC cl (encodeSlotTag_none hL hw) hγ h1 hN
      (hCardXLeCardMulPow.trans hN) (by omega) hCardSumLeQ (by omega) (by omega) hσ (by omega)
  · refine le_trans (Nat.mul_le_mul_left _ ?_) (hgd κ hg).2
    convert ShiftedNames.card_block_outputs_le_state_count (st := (st · · κ)) (op := (op · · κ)) (hpk κ (.inr hg))
        (Sum.inr (α := ExtraInput))

end
end AuxiliaryTheory.SignedSumProduct
