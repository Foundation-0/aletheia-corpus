module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Cycles
public import AbcConjecture.Foundations.DiagonalArgument.WeightAlgebraDigits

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

abbrev SwapAuxiliaryIndex (R : Type) (w : ℕ) := R ⊕ R × Fin w
abbrev NodeSlot (R : Type) := Bool ⊕ Bool × Option R
abbrev SlotTagIndex (R : Type) (τ : ℕ) := Option (Bool × Option R) ⊕ Fin τ
abbrev SlotBitIndex (R : Type) (τ w : ℕ) := (Bool ⊕ SlotTagIndex R τ) ⊕ Fin w
abbrev NodeLeg (τ : ℕ) (L : Type) := Option (Bool × Fin τ) ⊕ Bool × L
abbrev NodeSummedBitIndex (R : Type) (k w : ℕ) (L : Type) := Bool × Fin 3 × Fin k ⊕ L ⊕ Bool × SwapAuxiliaryIndex R w

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (SwapAuxiliaryIndex R w ⊕ Bool × L → F) → WeightRing)

def lb (u : Bool × Fin 3 × Fin k → F) (b i) := nv fun j => u (b, i, j)
def cb (e : ℕ) (u : Bool × Fin 3 × Fin k → F) : Option (Bool × Bool) → F :=
  (·.elim (ind (lb u false 0 < e)) fun p => ind (cond p.2 (lb u false 1 < lb u p.1 2) (lb u p.1 2 < lb u false 1)))
def pairTag (u : Bool × Fin 3 × Fin k → F) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
def slot (c : Option (Bool × Fin τ) → F) (u : Bool × Fin 3 × Fin k → F) (m : Bool × SwapAuxiliaryIndex R w → F)
    (g : Option (Bool × Bool) → F) : NodeSlot R → SlotBitIndex R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (ind b)) (Sum.elim (ind <| none = ·) fun i => c (b, i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j => m (p.1, .inl j)) (g (p.1, true)))
      (Sum.elim (ind <| some p = ·) (pairTag e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
def swapStageWeight (g g' : F) (m : SwapAuxiliaryIndex R w → F) (x : Bool × L → F) : WeightRing :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else ind (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
def IsValidTransferNode (e : ℕ) (c : Option (Bool × Fin τ) → F) (y : NodeSlot R × SlotBitIndex R τ w → F) (u : Bool × Fin 3 × Fin k → F)
    (m : Bool × SwapAuxiliaryIndex R w → F) : Prop :=
  (∀ p, y p = slot e₁ e₂ e₃ c u m (cb e u) p.1 p.2) ∧ CycleLabelTest e (lb u true) (lb u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
def node (e : ℕ) (x : NodeLeg τ L ⊕ NodeSlot R × SlotBitIndex R τ w → F) (u : Bool × Fin 3 × Fin k → F) (v : L → F)
    (m : Bool × SwapAuxiliaryIndex R w → F) : WeightRing :=
  ind (IsValidTransferNode e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, swapStageWeight A (cb e u (s, true)) (cb e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
def TransferNode (e : ℕ) (x : NodeLeg τ L ⊕ NodeSlot R × SlotBitIndex R τ w → F) : WeightRing := ∑ u, ∑ v, ∑ m, node e₁ e₂ e₃ A e x u v m

lemma pc_stage {ι : Type} [Nonempty ι] (hA : ∀ b, IsPlainNet s (A b)) {g g' : (ι → F) → F} {m : (ι → F) → SwapAuxiliaryIndex R w → F}
    {x : (ι → F) → Bool × L → F} (hg : Lit g) (hg' : Lit g') (hm : ∀ j, Lit (m · j)) (hx : ∀ j, Lit (x · j)) :
    IsPlainNet (10 * s + 10 * (10 * s + 10 * (card (SwapAuxiliaryIndex R w) + card L))) fun z => swapStageWeight A (g z) (g' z) (m z) (x z) := by
  have host : ∀ b, IsPlainNet s fun z => A b (Sum.elim (m z) (x z)) := fun b =>
    (hA b).comp (by rintro (j | j); exacts [hm j, hx j])
  exact plainNet_ite hg (host _) (plainNet_ite hg' (host _) (plainNet_and (isPlainNet_eq hm fun _ => .const 0)
    (isPlainNet_eq (fun i => hx (false, i)) fun i => hx (true, i))))

lemma tableFree_comparisons {ι : Type} {e : ℕ} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    Fn (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F => cb e fun p => x (r p) := by
  let _ := Val.nil
  have lt : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} o, (∀ i, Lit (a · i)) → (∀ i, Lit (b · i)) →
      IsPlainNet (5 * k + 1) fun x => ind (x o = ind (nv (a x) < nv (b x))) := fun o a b =>
    plainNet_congr (NetAux.cmp_aux k a b (.const 0) (.var o)) fun x => by simp [eq_ind]
  have lu : ∀ b i j, Lit fun x : ι ⊕ Option (Bool × Bool) → F => x (.inl (r (b, i, j))) := fun _ _ _ => .var _
  refine plainNet_congr (isPlainNet_forall ?_) fun x => ind_congr funext_iff
  rintro (_ | ⟨s, _ | _⟩)
  exacts [plainNet_congr (lt (b := fun _ => vn k e) _ (lu false 0) fun _ => .const _) fun x => by rw [nv_vn_of_lt_two_pow he]; rfl,
    lt _ (lu s 2) (lu false 1), lt _ (lu false 1) (lu s 2)]

lemma pc_slot_three_bits {ι : Type} (rc : Option (Bool × Fin τ) → ι) (ru : Bool × Fin 3 × Fin k → ι) (rm : Bool × SwapAuxiliaryIndex R w → ι)
    (rg : Option (Bool × Bool) → ι) (o : ι) (p : NodeSlot R × SlotBitIndex R τ w) : IsPlainNet 128 fun x : ι → F => ind (x o =
      slot e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (ru i)) (fun i => x (rm i)) (fun i => x (rg i)) p.1 p.2) := by
  have : Nonempty ι := ⟨o⟩
  have c0 : Lit fun _ : ι → F => (0 : F) := .const _
  have v : ∀ {f : _ → F}, Lit f → IsPlainNet 128 fun x => ind (x o = f x) := fun h =>
    pc4 (.var o) h c0 c0 fun a b _ _ => a = b
  obtain ⟨b | ⟨s, t⟩, ((_ | _) | i | i) | i⟩ := p
  · exact v (.const _)
  · exact v (.var _)
  · exact v (.const _)
  · exact v (.var _)
  · exact v (lit_extend₂ e₂ (fun p => ru (b, p)) i)
  · exact v (.var _)
  · exact pc4 (.var _) (.var _) (.var _) (by cases t; exacts [.const _, .var _]) fun a b c e => a = (b + c) * e
  · exact v (.const _)
  · exact pc4 (.var _) (.var _) (lit_extend₂ e₁ (fun q => ru (false, cond q.1 1 0, q.2)) i)
      (lit_extend₂ e₁ (fun q => ru (cond q.1 (s, 2, q.2) (false, 0, q.2))) i) fun a b c e => a = if b = 1 then c else e
  · exact v (by cases t; exacts [lit_extend₂ e₃ (fun j => rm (s, .inl j)) i, .var _])

lemma net_labelTest {ι : Type} {e : ℕ} (he : e < 2 ^ k) (ru : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → WeightRing, IsPlainNet (200 * k + 100) Φ ∧ ∀ x, x g = ind (lb (fun i => x (ru i)) false 0 < e) →
      Φ x = ind (CycleLabelTest e (lb (fun i => x (ru i)) true) (lb (fun i => x (ru i)) false)) := by
  have : Nonempty ι := ⟨g⟩
  have c0 : Lit fun _ : ι → F => (0 : F) := .const _
  have lu : ∀ b i j, Lit fun x : ι → F => x (ru (b, i, j)) := fun _ _ _ => .var _
  refine ⟨_, isPlainNet_mono ((isPlainNet_eq (lu false 0) (lu true 0)).mul (plainNet_ite (.var g)
    (plainNet_and (isPlainNet_add k (lu true 1) (fun _ => c0) (lu false 1) (.const 1))
      (isPlainNet_add k (lu false 2) (fun _ => c0) (lu true 2) (.const 1)))
    (plainNet_and (isPlainNet_eq (lu false 0) fun i => .const (vn k e i))
      (plainNet_and (isPlainNet_eq (lu false 1) fun _ => c0) (isPlainNet_eq (lu true 2) fun _ => c0))))) (by simp; omega), fun x hx => ?_⟩
  have z : nv (fun _ : Fin k => (0 : F)) = 0 := by simp [Comp.binaryValue_eq_sum]
  rw [ite_ind_eq_ind_and, ind_mul, hx]
  refine ind_congr ?_
  simp only [← binaryValue_injective.eq_iff, z, nv_vn_of_lt_two_pow he, CycleLabelTest, lb, ind_eq_one, ZMod.val_one]
  omega

lemma isPlainNet_transferNode (hA : ∀ b, IsPlainNet s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    IsPlainNet (1000 * (s + card (NodeSlot R × SlotBitIndex R τ w) + card (NodeSummedBitIndex R k w L) + 1)) (TransferNode e₁ e₂ e₃ A e) := by
  let ι := (NodeLeg τ L ⊕ NodeSlot R × SlotBitIndex R τ w) ⊕ NodeSummedBitIndex R k w L
  let κ := ι ⊕ Option (Bool × Bool)
  let ru : Bool × Fin 3 × Fin k → κ := fun p => .inl (.inr (.inl p))
  obtain ⟨Φ, h1, h2⟩ := net_labelTest he ru (.inr none)
  have slots := isPlainNet_forall fun p => pc_slot_three_bits e₁ e₂ e₃ (ι := κ) (fun i => .inl (.inl (.inl (.inl i)))) ru
    (fun p => .inl (.inr (.inr (.inr p)))) .inr (.inl (.inl (.inr p))) p
  have idle := isPlainNet_forall fun p : Fin 3 × Fin k => isPlainNet_one_ind (ι := κ) (.var (.inl (.inl (.inl (.inl none)))))
    (.var (ru (true, p))) (.var (ru (false, p))) fun a b c => a ≠ 1 → b = c
  have stages := isPlainNet_prod fun s : Bool => pc_stage A (ι := κ) hA (.var (.inr (some (s, true))))
    (.var (.inr (some (s, false)))) (m := fun x j => x (.inl (.inr (.inr (.inr (s, j)))))) (fun _ => .var _)
    (x := fun x p => if p.1 = s then x (.inl (.inl (.inl (.inr p)))) else x (.inl (.inr (.inr (.inl p.2)))))
    fun p => by split_ifs <;> exact .var _
  refine isPlainNet_mono (plainNet_congr (isPlainNet_sum ((tableFree_comparisons he fun p => (.inr (.inl p) : ι)).use
    (((slots.mul h1).mul idle).mul stages))) fun x => ?_) (by simp; omega)
  simp only [sum_sum_pi, TransferNode, node]
  refine sum_congr rfl fun u _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [h2 _ rfl]
  simp only [Sum.elim_inl, Sum.elim_inr, ru, ind_mul, IsValidTransferNode, and_assoc, forall_comm (β := _ ≠ _)]

variable {D i : ℕ}
lemma stage_epoch_and_norm_le (hA : ∀ b y, VariablesInRange i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s)) (g g' m x) :
    VariablesInRange i (i + 1) (swapStageWeight A g g' m x) ∧ nrm D (swapStageWeight A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold swapStageWeight
  split_ifs
  exacts [hA .., hA .., ⟨(IsSignOrZero.ind _).ep, (nrm_ind_le _).trans (one_le_pow₀ one_le_two)⟩]

lemma nrm_bits {B : Type} [Fintype B] {f : (B → F) → WeightRing} {n : ℕ} (h : ∀ b, nrm D (f b) ≤ 2 ^ n) :
    nrm D (∑ b, f b) ≤ 2 ^ (card B + n) :=
  (nrm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq (by simp [pow_add]))
lemma nrm_prod_pow {B : Type} [Fintype B] {f : B → WeightRing} {n : ℕ} (h : ∀ b, nrm D (f b) ≤ 2 ^ n) :
    nrm D (∏ b, f b) ≤ 2 ^ (card B * n) :=
  (nrm_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ => nrm_nonneg _ _) fun b _ => h b).trans_eq
    (by rw [prod_const, card_univ, ← pow_mul, mul_comm]))
lemma nrm_ind_mul {p : Prop} {a : WeightRing} : nrm D (ind p * a) ≤ nrm D a :=
  nrm_mul_le.trans (mul_le_of_le_one_left (nrm_nonneg _ _) (nrm_ind_le _))

lemma variablesInRange_and_norm_transferNode (hA : ∀ b y, VariablesInRange i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s)) (e x) :
    VariablesInRange i (i + 1) (TransferNode e₁ e₂ e₃ A e x) ∧ nrm D (TransferNode e₁ e₂ e₃ A e x) ≤ 2 ^ (card (NodeSummedBitIndex R k w L) + 4 * s) := by
  refine ⟨.sum fun _ _ => .sum fun _ _ => .sum fun _ _ => (IsSignOrZero.ind _).ep.mul
    (.prod fun _ _ => (stage_epoch_and_norm_le A hA ..).1), ?_⟩
  refine (nrm_bits fun _ => nrm_bits fun _ => nrm_bits fun _ =>
    nrm_ind_mul.trans (nrm_prod_pow fun _ => (stage_epoch_and_norm_le A hA ..).2)).trans_eq ?_
  congr 1
  simp only [Fintype.card_sum, Fintype.card_bool]
  omega

end
end AbcFoundations.Diagonal.Transfer
