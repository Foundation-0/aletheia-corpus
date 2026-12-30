module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Transfer.Control
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Transfer.PermutationCut

@[expose] public section

namespace AbcFoundations.Diagonal.Transfer
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

section
variable {I I' T T' U : Type} (eI : I ≃ I') (eT : T ↪ T')
def padEmbedding : I × ((Bool ⊕ T) ⊕ U) ↪ I' × ((Bool ⊕ T') ⊕ U) :=
  eI.toEmbedding.prodMap (((Function.Embedding.refl Bool).sumMap eT).sumMap (.refl U))
def padByZero (y : I × ((Bool ⊕ T) ⊕ U) → F) : I' × ((Bool ⊕ T') ⊕ U) → F := Function.extend (padEmbedding eI eT) y 0
lemma padByZero_padEmbedding (y : I × ((Bool ⊕ T) ⊕ U) → F) (p) : padByZero eI eT y (padEmbedding eI eT p) = y p :=
  (padEmbedding eI eT).injective.extend_apply ..
lemma padV_apply_control (y : I × ((Bool ⊕ T) ⊕ U) → F) (i b) : padByZero eI eT y (eI i, .inl (.inl b)) = y (i, .inl (.inl b)) :=
  padByZero_padEmbedding eI eT y (i, .inl (.inl b))
lemma padByZero_val (y : I × ((Bool ⊕ T) ⊕ U) → F) (i u) : padByZero eI eT y (eI i, .inr u) = y (i, .inr u) :=
  padByZero_padEmbedding eI eT y (i, .inr u)
lemma padByZero_tag (y : I × ((Bool ⊕ T) ⊕ U) → F) (i t) :
    padByZero eI eT y (eI i, .inl (.inr t)) = Function.extend eT (fun t => y (i, .inl (.inr t))) 0 t := by
  by_cases q : ∃ s, eT s = t
  · obtain ⟨s, rfl⟩ := q
    exact (padByZero_padEmbedding eI eT y (i, .inl (.inr s))).trans
      (eT.injective.extend_apply (fun t => y (i, .inl (.inr t))) 0 s).symm
  · rw [Function.extend_apply' _ _ _ q, padByZero, Function.extend_apply']; · rfl
    rintro ⟨⟨_, (_ | s) | _⟩, h⟩ <;> simp [padEmbedding] at h
    exact q ⟨s, h.2⟩
lemma pairCheckIndicator_padByZero (y : I × ((Bool ⊕ T) ⊕ U) → F) : PairCheckIndicator (padByZero eI eT y) = PairCheckIndicator y := by
  rw [pairCheckIndicator_eq, pairCheckIndicator_eq]
  simp only [PrP, eI.surjective.forall, eI.surjective.exists, padV_apply_control, padByZero_val, padByZero_tag, funext_iff, ext_eq,
    eI.injective.eq_iff]
lemma eq_padByZero {y : I' × ((Bool ⊕ T') ⊕ U) → F} (h : ∀ p, (¬ ∃ a, padEmbedding eI eT a = p) → y p = 0) :
    y = padByZero eI eT fun p => y (padEmbedding eI eT p) := funext fun p => by
  by_cases q : ∃ a, padEmbedding eI eT a = p
  · obtain ⟨a, rfl⟩ := q; rw [padByZero_padEmbedding]
  · rw [h p q, padByZero, Function.extend_apply' _ _ _ q]; rfl
end

variable {J Kt R L S T : Type} [Fintype J] [Fintype Kt] [Fintype R] [Fintype L] [Fintype S] [Fintype T]
  {k t n w s D i : ℕ} {p : UseSizes} {γ : ℝ}

structure TransferBitLayout (Kt R S T : Type) (k t n w : ℕ) where
  e₁ : Bool × Fin k ↪ Fin (t + 1)
  e₂ : Fin 3 × Fin k ↪ Fin w
  e₃ : Bool ⊕ R ↪ Fin w
  e₄ : Kt ↪ Fin t
  e₅ : Fin n ↪ Fin t
  e₆ : NodeSlot (Bool ⊕ R) ≃ (Bool × Bool) ⊕ S
  e₇ : SlotTagIndex (Bool ⊕ R) (t + 1) ↪ T
  flag : ∀ s b, e₆ (.inr (s, some (.inl b))) = .inl (s, b)

variable (E : TransferBitLayout Kt R S T k t n w) (g : ℕ → Equiv.Perm J) (M : ℕ)
  (A : Bool → (SwapAuxiliaryIndex (Bool ⊕ R) w ⊕ Bool × L → F) → WeightRing)

def TransferBitLayout.eI (J : Type) : J × NodeSlot (Bool ⊕ R) ≃ J × ((Bool × Bool) ⊕ S) := (Equiv.refl J).prodCongr E.e₆
def TransferBitLayout.core (c : J × (Bool ⊕ Kt) → F) (z : J × L → F) (y : (J × NodeSlot (Bool ⊕ R)) × SlotBitIndex (Bool ⊕ R) (t + 1) w → F) : WeightRing :=
  net E.e₁ E.e₂ E.e₃ A (cc g M E.e₄ E.e₅ c (rn g M c n)) (fun p => ld g M c (fun y => z (y, p.2.2)) p.2.1 p.1) y
def TransferBitLayout.TransferNet (z : (J × (Bool ⊕ Kt) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) : WeightRing :=
  ind (∀ p, (¬ ∃ a, padEmbedding (E.eI J) E.e₇ a = p) → z (.inr p) = 0) *
    E.core g M A (fun p => z (.inl (.inl p))) (fun p => z (.inl (.inr p))) fun p => z (.inr (padEmbedding (E.eI J) E.e₇ p))

variable {A}
lemma lc_size (hA : ∀ b, IsPlainNet s (A b)) (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) :
    IsPlainNet (card J * (card (((Bool × Bool) ⊕ S) × ((Bool ⊕ T) ⊕ Fin w)) + 50 * 2 ^ arity M * (n + card (NodeLeg (t + 1) L) + 1) +
      1000 * (s + card (NodeSlot (Bool ⊕ R) × SlotBitIndex (Bool ⊕ R) (t + 1) w) + card (NodeSummedBitIndex (Bool ⊕ R) k w L) + 1)))
      (E.TransferNet g M A) := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact plainNet_congr plainNet_one fun z => by simp [TransferBitLayout.TransferNet, TransferBitLayout.core, net]
  let ι := (J × (Bool ⊕ Kt) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w)
  have nodes := isPlainNet_prod fun j : J => plainNet_rename (κ := ι ⊕ J × NodeLeg (t + 1) L)
    (isPlainNet_transferNode E.e₁ E.e₂ E.e₃ A hA ((Fintype.equivFin J j).2.trans_le hk))
    (Sum.elim (fun i => .inr (j, i)) fun p => .inl (.inr (padEmbedding (E.eI J) E.e₇ ((j, p.1), p.2))))
  have ctl := net_comp_legs g M E.e₄ E.e₅ (ι := ι) (fun p => .inl (.inl p)) (fun p => .inl (.inr p)) hn nodes
  have zero := isPlainNet_forall fun p => isPlainNet_one_ind (ι := ι) (.var (.inr p)) (.var (.inr p)) (.var (.inr p)) fun a _ _ =>
    (¬ ∃ a, padEmbedding (E.eI J) E.e₇ a = p) → a = 0
  refine isPlainNet_mono (plainNet_congr (zero.mul ctl) fun z => congrArg (_ * ·) (prod_congr rfl fun j _ => congrArg _ ?_))
    (le_of_eq ?_)
  · ext ((i | i) | i) <;> rfl
  · simp only [Fintype.card_prod J, Fintype.card_prod (J × _), Fintype.card_prod (_ ⊕ S)]; ring

lemma lc_bd (hA : ∀ b y, VariablesInRange i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s)) (z) :
    VariablesInRange i (i + 1) (E.TransferNet g M A z) ∧ nrm D (E.TransferNet g M A z) ≤ 2 ^ (card J * (card (NodeSummedBitIndex (Bool ⊕ R) k w L) + 4 * s)) :=
  ⟨(IsSignOrZero.ind _).ep.mul (.prod fun _ _ => (variablesInRange_and_norm_transferNode _ _ _ A hA ..).1),
    nrm_ind_mul.trans (nrm_prod_pow fun _ => (variablesInRange_and_norm_transferNode _ _ _ A hA ..).2)⟩

lemma lc_sum (c z) (G : ((J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) → WeightRing) :
    ∑ y, G y * (E.TransferNet g M A (Sum.elim (Sum.elim c z) y) * PairCheckIndicator y) =
      ∑ y, G (padByZero (E.eI J) E.e₇ y) * (E.core g M A c z y * PairCheckIndicator y) := by
  simp only [TransferBitLayout.TransferNet, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm (G _) (ind _), pad_sum]
  exact sum_congr rfl fun y _ => by
    change G (padByZero _ _ y) * (E.core g M A c z (fun p => padByZero _ _ y _) * PairCheckIndicator (padByZero _ _ y)) = _
    simp only [padByZero_padEmbedding, pairCheckIndicator_padByZero]

lemma lc_supp {c z y} (h : E.TransferNet g M A (Sum.elim (Sum.elim c z) y) * PairCheckIndicator y ≠ 0) :
    ∃ y₀, y = padByZero (E.eI J) E.e₇ y₀ ∧ E.core g M A c z y₀ * PairCheckIndicator y₀ ≠ 0 := by
  rw [TransferBitLayout.TransferNet, mul_assoc] at h
  have e := eq_padByZero (y := y) _ _ (ind_ne (left_ne_zero_of_mul h))
  refine ⟨_, e, ?_⟩
  rw [← pairCheckIndicator_padByZero (E.eI J) E.e₇, ← e]
  exact right_ne_zero_of_mul h

lemma padByZero_flag (y : (J × NodeSlot (Bool ⊕ R)) × SlotBitIndex (Bool ⊕ R) (t + 1) w → F) (j s b r) :
    padByZero (E.eI J) E.e₇ y ((j, .inl (s, b)), .inl (.inl r)) = y ((j, .inr (s, some (.inl b))), .inl (.inl r)) := by
  rw [← E.flag]; exact padV_apply_control (E.eI J) E.e₇ y (j, _) r

def heavySlotCount (y : (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, b)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, b)), .inl (.inl false)) = 1}
lemma heavySlotCount_padByZero (y : (J × NodeSlot (Bool ⊕ R)) × SlotBitIndex (Bool ⊕ R) (t + 1) w → F) : heavySlotCount (padByZero (E.eI J) E.e₇ y) = cnt y := by
  funext b; simp only [heavySlotCount, cnt, padByZero_flag]

variable (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) (h : Host D i p γ A) {c : J × (Bool ⊕ Kt) → F} {μ : J → J}
  (hμ : Partner c μ)
include hk hn h hμ

theorem lc_exp : Exp D i p (2 * card J) (card J * card L)
    (fun z : J × L → F => ind (∀ a b, Mate (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => E.TransferNet g M A (Sum.elim (Sum.elim c z) y) * PairCheckIndicator y) fun _ y => heavySlotCount y := by
  obtain ⟨π, h1, h2⟩ := hμ.perm (g := g) (D := M) E.e₄ E.e₅ hn
  refine (exp_comp (perm_exp E.e₁ E.e₂ E.e₃ hk h h1) fun (z : J × L → F) p =>
    ld g M c (fun y => z (y, p.2.2)) p.2.1 p.1).congr (fun z => ind_congr ?_) fun z m => ?_
  · exact ⟨fun H y k => (h2 fun y => z (y, k)).1 (fun a b m => H a b m k) y,
      fun H a b m k => (h2 fun y => z (y, k)).2 (fun y => H y k) a b m⟩
  · simp only [lc_sum, heavySlotCount_padByZero, TransferBitLayout.core]

theorem lc_flags (z y) (H : E.TransferNet g M A (Sum.elim (Sum.elim c z) y) * PairCheckIndicator y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * heavySlotCount y b := by
  obtain ⟨π, h1, -⟩ := hμ.perm (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨y, rfl, H'⟩ := lc_supp E g M H
  simp only [heavySlotCount_padByZero, padByZero_flag]
  exact perm_flags E.e₁ E.e₂ E.e₃ hk h.mask h1 H' b

theorem lc_roles : ∃ ρ : J × Bool × Bool → F, ∀ z y, E.TransferNet g M A (Sum.elim (Sum.elim c z) y) * PairCheckIndicator y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r := by
  obtain ⟨π, h1, -⟩ := hμ.perm (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨ρ, hρ⟩ := perm_roles E.e₁ E.e₂ E.e₃ hk h.mask h1
  refine ⟨fun r => ρ r.1 r.2.1, fun z y H r => ?_⟩
  obtain ⟨y, rfl, H'⟩ := lc_supp E g M H
  exact (padByZero_flag E y r.1 r.2.1 r.2.2 _).trans (hρ _ _ H' ..)

theorem lc_cut (γ0 : 0 ≤ γ) (α : J × ((Bool × Bool) ⊕ S) → F) :
    Cut (fun r : J × L => decide (c (r.1, .inl false) = 1))
      (wt (cc g M E.e₄ E.e₅ c (rn g M c n) · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, ind (∀ j, y (j, .inl (.inl true)) = α j) * (E.TransferNet g M A (Sum.elim (Sum.elim c z) y) * PairCheckIndicator y) := by
  obtain ⟨π, h1, -⟩ := hμ.perm (g := g) (D := M) E.e₄ E.e₅ hn
  refine (((perm_cut E.e₁ E.e₂ E.e₃ hk γ0 h h1 fun j => α (E.eI J j)).sub (fun (z : J × L → F) p =>
    ld g M c (fun y => z (y, p.2.2)) p.2.1 p.1) ?_).mono (le_of_eq ?_)).congr fun z => ?_
  · rintro ⟨y, _ | _, i⟩ x x' e
    · simp only [ld_false_eq_ite]
      split_ifs with t
      exacts [e _ (by simp [(ty_org_false t).2]), rfl]
    · simp only [ld_true_eq_ite]
      split_ifs with t
      exacts [e _ (by simp [t.2, cc_none, t]), rfl]
  · have e1 : wt (fun j => α (E.eI J j)) = wt α := card_equiv (E.eI J) (by simp)
    rw [e1]
    simp [TransferBitLayout.eI, E.flag]
  · simp only [lc_sum, (E.eI J).surjective.forall, padV_apply_control, TransferBitLayout.core]

end
end AbcFoundations.Diagonal.Transfer
