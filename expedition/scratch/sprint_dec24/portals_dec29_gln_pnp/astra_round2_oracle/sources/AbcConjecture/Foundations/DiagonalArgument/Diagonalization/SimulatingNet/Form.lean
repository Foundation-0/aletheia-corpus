module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.SimulatingNet.Factors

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

namespace SimulatingNet
variable {𝓛 : CellLayout} {x c s α sc αc : ℕ}

def idx (γ : 𝓛.IndexBitsAndBus) (g : Bits 𝓛.T) (k : Fin 𝓛.k₀) : F := γ g (.inl k)

def term (P : Prog 𝓛 x) (Bx : Fin (𝓛.H + 1) → (Bits 𝓛.T → 𝓛.Cv ⊕ Bool × 𝓛.CellFaceIndex → F) → WeightRing)
    (w : Bits 𝓛.T → GatheredWordBit 𝓛 → F) (γ : 𝓛.IndexBitsAndBus) (u : Bits 𝓛.T → StrandSegmentIndex 𝓛 → F) : WeightRing :=
  ind (P.good (idx γ)) * ((P.plan (idx γ)).busRemainderWeight γ (gatheredAdviceWord w) * (P.plan (idx γ)).endMover 0 γ (strandWordHalf 0 w) (seg u 0)) *
    (P.plan (idx γ)).endMover 1 γ (strandWordHalf 1 w) (seg u (.last _)) *
    ∏ c, Bx c fun g i => fullVariableAssignment (P.plan (idx γ)) w γ u g (rCell c i)

def segEquiv (𝓛 : CellLayout) : (Bits 𝓛.T → StrandSegmentIndex 𝓛 → F) ≃ (Fin (𝓛.H + 1 + 1) → 𝓛.StrandState) where
  toFun := seg
  invFun sg g k := sg k.1 g k.2
  left_inv _ := rfl
  right_inv _ := rfl

lemma form_eq (P : Prog 𝓛 x) (Bx : Fin (𝓛.H + 1) → (Bits 𝓛.T → 𝓛.Cv ⊕ Bool × 𝓛.CellFaceIndex → F) → WeightRing)
    (w : Bits 𝓛.T → GatheredWordBit 𝓛 → F) :
    ∑ b : Bits 𝓛.T → CopyIndexBitsAndBus 𝓛 ⊕ StrandSegmentIndex 𝓛 → F, term P Bx w (fun g k => b g (.inl k)) (fun g k => b g (.inr k)) =
      P.form (gatheredAdviceWord w) (fun c z a b => Bx c (join z a b)) (strandWordHalf 0 w) (strandWordHalf 1 w) := by
  rw [@sum_sum_fun Val.nil]
  refine sum_congr rfl fun γ _ => Fintype.sum_equiv (segEquiv 𝓛) _ _ fun u => ?_
  simp only [term, asg_rCell_eq]
  rfl

def HasControlNet (𝓛 : CellLayout) (x sc αc : ℕ) : Prop :=
  @HasAdviceCoverNet Val.nil _ _ _ sc αc fun (P : Prog 𝓛 x) (y : Bits 𝓛.T → Fin 𝓛.k₀ ⊕ CopyControlBit 𝓛 → F) =>
    ind (P.good (fun g k => y g (.inl k)) ∧ (fun g k => y g (.inr k)) = bits (P.plan fun g k => y g (.inl k)))

lemma bits_iff {p : SlotAssignment 𝓛} {y : Bits 𝓛.T → CopyControlBit 𝓛 → F} : y = bits p ↔ ∀ g,
    (∀ c k, y g (.inl (c, k)) = p.cellControl c g k) ∧ (∀ q t, y g (.inr (.inl (q, t))) = p.key (g, q) t) ∧
    ∀ r, y g (.inr (.inr r)) = ind (p.cellOf (g, .inr (.inl (r, false))) ≠ none) := by
  refine ⟨fun h g => by subst h; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, fun h => ?_⟩
  funext g i
  rcases i with k | k | r
  exacts [(h g).1 _ _, (h g).2.1 _ _, (h g).2.2 r]

lemma nil_le (V : Val) : Val.nil.ValuesSubset V := fun t => Empty.elim t

variable [V : Val] {Bx : Fin (𝓛.H + 1) → (Bits 𝓛.T → 𝓛.Cv ⊕ Bool × 𝓛.CellFaceIndex → F) → WeightRing}

lemma term_net (hc : HasControlNet 𝓛 x sc αc) (hn : 𝓛.PsiNet c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, IsSingleAdviceNet s α (Bx c)) :
    HasAdviceCoverNet (card (CopyControlBit 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.Rt + 𝓛.qa) + 2 * (c * card 𝓛.StrandWordIndex * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
                       (𝓛.H + 1) * s))) (αc + (𝓛.H + 1) * α)
      fun (P : Prog 𝓛 x) (y : Bits 𝓛.T → GatheredWordBit 𝓛 ⊕ CopyIndexBitsAndBus 𝓛 ⊕ StrandSegmentIndex 𝓛 → F) => term P Bx (fun g k => y g (.inl k))
        (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
  obtain ⟨Θb, b1, b2⟩ := exists_coverNet_busRemainderWeight (𝓛 := 𝓛)
  obtain ⟨Θl, l1, l2⟩ := end_net hn hb 0 0
  obtain ⟨Θr, r1, r2⟩ := end_net hn hb 1 (.last _)
  have ctl := (HasAdviceCoverNet.lift' (nil_le V) hc).adviceCoverNet_rename
    (κ := CopyVariable 𝓛) (Sum.elim (fun k => .inl (.inr (.inl (.inl k)))) .inr)
  have cells := HasAdviceCoverNet.prod fun c => ((hB c).fam fun _ : Prog 𝓛 x => ()).adviceCoverNet_rename (rCell c)
  have net := ctl.mul ((HasAdviceCoverNet.of (rc.mul (rc.mul b1 l1) r1)).mul cells)
  refine (HasAdviceCoverNet.elim net (fun P y => bits (P.plan fun g k => y g (.inr (.inl (.inl k))))) fun P y b => ?_).mono
    (by simp only [Fintype.card_fin]; omega) (by simp) fun _ _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases hg : P.good (fun g k => y g (.inr (.inl (.inl k)))) ∧ b = bits (P.plan fun g k => y g (.inr (.inl (.inl k))))
  · obtain ⟨hg, rfl⟩ := hg
    have e : (fun g => Sum.elim (y g) (bits (P.plan fun g k => y g (.inr (.inl (.inl k)))) g)) =
        fullVariableAssignment (P.plan (idx fun g k => y g (.inr (.inl k)))) (fun g k => y g (.inl k))
          (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
      funext g i
      rcases i with (i | i | i) | i <;> rfl
    have hg' : P.good (idx fun g k => y g (.inr (.inl k))) := hg
    rw [ind_pos ⟨hg, rfl⟩, ind_pos rfl, term, ind_pos hg', e, b2, l2 _ (P.ok _ hg'), r2 _ (P.ok _ hg')]
    simp only [congrFun e, one_mul]
  · rw [ind_neg hg, zero_mul]
    by_cases h : b = bits (P.plan fun g k => y g (.inr (.inl (.inl k))))
    · have hg' : ¬ P.good (idx fun g k => y g (.inr (.inl k))) := fun h' => hg ⟨h', h⟩
      rw [term, ind_neg hg']
      simp only [zero_mul, mul_zero]
    · rw [ind_neg h, zero_mul]

lemma gatheredWords_net (𝓛 : CellLayout) : IsSingleAdviceNet (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.StrandWordIndex + 𝓛.qa)) 𝓛.T
    fun y : Bits 𝓛.T → 𝓛.CopyInputBit ⊕ GatheredWordBit 𝓛 → F =>
      ind ((fun g k => y g (.inr k)) = fun g (k : GatheredWordBit 𝓛) => 𝓛.gatheredWords (fun g i => y g (.inl i)) (g, k.1) k.2) := by
  refine ((HasAdviceCoverNet.lift' (nil_le V) (gather 𝓛.ε (𝓛.StrandWordIndex ⊕ Fin 𝓛.qa) fun _ => True)).adviceCoverNet_rename
    (Sum.map id fun k => (k.1, k.2.1))).mono (by simp) le_rfl fun _ y => ind_congr ⟨fun h => ?_, fun h g a q j => ?_⟩
  · funext g k
    simpa [CellLayout.gatheredWords] using h (𝓛.ε.symm g).1 (𝓛.ε.symm g).2 k.1 ⟨k.2, trivial⟩
  · simpa [CellLayout.gatheredWords] using congrFun₂ h (𝓛.ε (g, a)) (q, j.1)

lemma form_net (hc : HasControlNet 𝓛 x sc αc) (hn : 𝓛.PsiNet c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, IsSingleAdviceNet s α (Bx c)) :
    HasAdviceCoverNet (card (GatheredWordBit 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.StrandWordIndex + 𝓛.qa) + (card (CopyIndexBitsAndBus 𝓛 ⊕ StrandSegmentIndex 𝓛) +
                       (card (CopyControlBit 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.Rt + 𝓛.qa) + 2 * (c * card 𝓛.StrandWordIndex * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
                       (𝓛.H + 1) * s)))))) (𝓛.T + (αc + (𝓛.H + 1) * α)) fun (P : Prog 𝓛 x) (y : Bits 𝓛.T → 𝓛.CopyInputBit → F) =>
      P.form (fun a => 𝓛.gatheredWords y (a.1, .inr a.2)) (fun c z a b => Bx c (join z a b)) (𝓛.half 0 y) (𝓛.half 1 y) := by
  have words : HasAdviceCoverNet _ _ fun (P : Prog 𝓛 x) (w : Bits 𝓛.T → GatheredWordBit 𝓛 → F) =>
      P.form (gatheredAdviceWord w) (fun c z a b => Bx c (join z a b)) (strandWordHalf 0 w) (strandWordHalf 1 w) :=
    (term_net hc hn hb hB).sum.mono le_rfl le_rfl fun P w => form_eq P Bx w
  refine HasAdviceCoverNet.elim (((gatheredWords_net 𝓛).fam fun _ => ()).mul (words.adviceCoverNet_rename (κ := 𝓛.CopyInputBit ⊕ GatheredWordBit 𝓛) .inr))
    (fun _ y g k => 𝓛.gatheredWords y (g, k.1) k.2) fun P y w => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases h : w = fun g k => 𝓛.gatheredWords y (g, k.1) k.2
  · subst h; rfl
  · rw [ind_neg h, zero_mul, zero_mul]

omit V in
lemma control_size_le {k₀ A W b c T x : ℕ} (h5 : 10 ^ 8 ≤ T) (h6 : b ≤ T) {A' : ℕ} (hA : A ≤ A')
    (h7 : (k₀ + A' + (c + 1) * (W + 1)) * T ^ 5 ≤ x) : k₀ + A + W * b + 2 * (c * W * (T + 1) ^ 4) ≤ 10 * x * T ^ 4 := by
  have hT : 1 ≤ T := by omega
  have t4 : (T + 1) ^ 4 ≤ T ^ 5 := calc
    (T + 1) ^ 4 ≤ (2 * T) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = 16 * T ^ 4 := by ring
    _ ≤ T * T ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = T ^ 5 := by ring
  have t5 : T ≤ T ^ 5 := Nat.le_self_pow (by omega) T
  have a1 : k₀ + A ≤ x := calc
    k₀ + A ≤ (k₀ + A' + (c + 1) * (W + 1)) * 1 := by omega
    _ ≤ _ := (Nat.mul_le_mul_left _ (hT.trans t5)).trans h7
  have a2 : W * b ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (h6.trans t5)).trans h7
  have a3 : c * W * (T + 1) ^ 4 ≤ x := (Nat.mul_le_mul (by nlinarith) t4).trans h7
  have a4 : 10 * x * 1 ≤ 10 * x * T ^ 4 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hT)
  omega

omit V in
lemma word_size (W qa Rm Rt H l c : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (W + qa) * (L * 2) + 1000 * (l + 2) * (L * 2) * (W + qa) + (Rm + (Rt + qa)) * (L * 2) + (H + 1 + 1) * (W * L) + Rt +
      L * 2 * (Rt + qa) + 2 * (c * W * L) ≤ 10 ^ 4 * L * ((c + l + H + 2) * W + (l + 2) * (Rm + (Rt + qa))) := by
  have := Nat.mul_le_mul_left Rt hL
  nlinarith [Nat.zero_le (W * L), Nat.zero_le (qa * L), Nat.zero_le (Rm * L), Nat.zero_le (Rt * L),
    Nat.zero_le (l * W * L), Nat.zero_le (l * qa * L), Nat.zero_le (l * Rm * L), Nat.zero_le (l * Rt * L),
    Nat.zero_le (H * W * L), Nat.zero_le (c * W * L)]

omit V in
lemma size_le (h5 : 10 ^ 8 ≤ 𝓛.T) (h6 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.CellControlIndex + 1) + (c + 1) * (card 𝓛.StrandWordIndex + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (GatheredWordBit 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.StrandWordIndex + 𝓛.qa) + (card (CopyIndexBitsAndBus 𝓛 ⊕ StrandSegmentIndex 𝓛) +
        (card (CopyControlBit 𝓛) + (10 * x * 𝓛.T ^ 4 + (2 ^ (𝓛.l + 1) * (𝓛.Rt + 𝓛.qa) +
        2 * (c * card 𝓛.StrandWordIndex * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) + (𝓛.H + 1) * s))))) ≤
      20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
        10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.StrandWordIndex + (𝓛.l + 2) * card 𝓛.Bus) := by
  have h1 := control_size_le (A := (𝓛.H + 1) * card 𝓛.CellControlIndex) h5 h6 (Nat.mul_le_mul_left _ (Nat.le_succ _)) h7
  have h2 := word_size (card 𝓛.StrandWordIndex) 𝓛.qa 𝓛.Rm 𝓛.Rt 𝓛.H 𝓛.l c (Nat.one_le_two_pow (n := 𝓛.l))
  have c1 : card (GatheredWordBit 𝓛) = (card 𝓛.StrandWordIndex + 𝓛.qa) * (2 ^ 𝓛.l * 2) := by simp [pow_succ]
  have c2 : card (CopyIndexBitsAndBus 𝓛 ⊕ StrandSegmentIndex 𝓛) = 𝓛.k₀ + (𝓛.Rm + (𝓛.Rt + 𝓛.qa)) * (2 ^ 𝓛.l * 2) +
      (𝓛.H + 1 + 1) * (card 𝓛.StrandWordIndex * 2 ^ 𝓛.l) := by simp [pow_succ]
  have c3 : card (CopyControlBit 𝓛) = (𝓛.H + 1) * card 𝓛.CellControlIndex + (card 𝓛.StrandWordIndex * 𝓛.b + 𝓛.Rt) := by simp
  have c4 : card 𝓛.Bus = 𝓛.Rm + (𝓛.Rt + 𝓛.qa) := by simp
  have e : 20 * x * 𝓛.T ^ 4 = 10 * x * 𝓛.T ^ 4 + 10 * x * 𝓛.T ^ 4 := by ring
  rw [c1, c2, c3, c4, e, pow_succ 2 𝓛.l, mul_add (c * card 𝓛.StrandWordIndex)]
  omega

omit V in
lemma advice_le {A W T : ℕ} (h5 : 10 ^ 8 ≤ T) (h7 : (A + (c + 1) * (W + 1)) * T ^ 5 ≤ x) :
    T + (2 * x * T ^ 2 + α) ≤ 3 * x * T ^ 2 + α := by
  have a1 : 1 * T ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (Nat.le_self_pow (by omega) T)).trans h7
  have a2 : x * 1 ≤ x * T ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  nlinarith

end SimulatingNet

end
end AbcFoundations.Diagonal
