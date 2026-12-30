module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Defs
public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size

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

lemma HasAdviceCoverNet.elim [Val] {ι κ I : Type} {T s α : ℕ} [Fintype κ] {Φ : I → (Bits T → ι ⊕ κ → F) → WeightRing}
    {Ψ : I → (Bits T → ι → F) → WeightRing} (h : HasAdviceCoverNet s α Φ) (G : I → (Bits T → ι → F) → Bits T → κ → F)
    (e : ∀ i x b, Φ i (fun g => Sum.elim (x g) (b g)) = ind (b = G i x) * Ψ i x) : HasAdviceCoverNet (card κ + s) α Ψ :=
  h.sum.mono le_rfl le_rfl fun i x => by
    simp only [e]
    exact sum_ind' (G i x) fun _ => Ψ i x

namespace SimulatingNet
variable (𝓛 : CellLayout)

abbrev GatheredWordBit := (𝓛.StrandWordIndex ⊕ Fin 𝓛.qa) × Bits (𝓛.l + 1)
abbrev CopyIndexBitsAndBus := Fin 𝓛.k₀ ⊕ 𝓛.Bus × Bits (𝓛.l + 1)
abbrev StrandSegmentIndex := Fin (𝓛.H + 1 + 1) × 𝓛.StrandWordIndex × Bits 𝓛.l
abbrev CopyControlBit := Fin (𝓛.H + 1) × 𝓛.CellControlIndex ⊕ 𝓛.StrandWordIndex × Fin 𝓛.b ⊕ Fin 𝓛.Rt
abbrev CopyVariable := (GatheredWordBit 𝓛 ⊕ CopyIndexBitsAndBus 𝓛 ⊕ StrandSegmentIndex 𝓛) ⊕ CopyControlBit 𝓛

variable {𝓛}

def bits (p : SlotAssignment 𝓛) (g : Bits 𝓛.T) : CopyControlBit 𝓛 → F :=
  Sum.elim (fun k => p.cellControl k.1 g k.2) (Sum.elim (fun k => p.key (g, k.1) k.2)
    fun r => ind (p.cellOf (g, .inr (.inl (r, false))) ≠ none))
def strandWordHalf (s : F) (w : Bits 𝓛.T → GatheredWordBit 𝓛 → F) : 𝓛.StrandState := fun g k => w g (.inl k.1, Fin.cons s k.2)
def gatheredAdviceWord (w : Bits 𝓛.T → GatheredWordBit 𝓛 → F) (a : Bits 𝓛.T × Fin 𝓛.qa) : BitWord (𝓛.l + 1) := fun j => w a.1 (.inr a.2, j)
def seg (u : Bits 𝓛.T → StrandSegmentIndex 𝓛 → F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.StrandState := fun g k => u g (e, k)
def fullVariableAssignment (p : SlotAssignment 𝓛) (w : Bits 𝓛.T → GatheredWordBit 𝓛 → F) (γ : 𝓛.IndexBitsAndBus) (u : Bits 𝓛.T → StrandSegmentIndex 𝓛 → F) (g : Bits 𝓛.T) : CopyVariable 𝓛 → F :=
  Sum.elim (Sum.elim (w g) (Sum.elim (γ g) (u g))) (bits p g)

lemma keyValue_cellOf (p : SlotAssignment 𝓛) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : Bits 𝓛.T × 𝓛.StrandWordIndex) :
    nv (p.key o) = (p.cellOf (o.1, .inl o.2)).elim 0 Fin.val ∧ nv (p.key o) < 𝓛.H + 1 := by
  have h : (p.cellOf (o.1, .inl o.2)).elim 0 Fin.val < 𝓛.H + 1 := by
    cases p.cellOf (o.1, .inl o.2) with
    | none => exact Nat.succ_pos _
    | some c => exact c.2
  have e : nv (p.key o) = _ := nv_vn_of_lt_two_pow (h.trans_le hb)
  exact ⟨e, e ▸ h⟩

lemma card_key_eq_le₂ {p : SlotAssignment 𝓛} (hp : p.IsBalancedSlotAssignment) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (c : Fin (𝓛.H + 1)) :
    #{o : Bits 𝓛.T × 𝓛.StrandWordIndex | nv (p.key o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  refine le_trans (card_le_card fun o ho => ?_) (hp.2.2.2.2 c)
  rw [mem_filter, (keyValue_cellOf p hb o).1] at ho
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [hd] at ho
  exact mem_filter.2 ⟨mem_univ _, hd.trans (congrArg some (Fin.ext ho.2))⟩

def rEnd (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.StrandWordIndex × Fin 𝓛.b ⊕ (𝓛.StrandWordIndex ⊕ 𝓛.StrandWordIndex ⊕ Fin 𝓛.Rm) × Bits 𝓛.l → CopyVariable 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))

lemma end_net [V : Val] {c : ℕ} (hn : 𝓛.PsiNet c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (Bits 𝓛.T → CopyVariable 𝓛 → F) → WeightRing, HasCoverNet (c * card 𝓛.StrandWordIndex * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : SlotAssignment 𝓛, p.IsBalancedSlotAssignment → ∀ w γ u, Θ (fullVariableAssignment p w γ u) = p.endMover s γ (strandWordHalf s w) (seg u e) := by
  obtain ⟨Θ, h1, h2⟩ := hn (Bits 𝓛.l)
  refine ⟨fun x => Θ fun g i => x g (rEnd s e i), ?_, fun p hp w γ u => ?_⟩
  · refine rc.mono (rc.comp (f := fun x i => x (rEnd s e i)) (HasCoverNet.lift h1) fun _ => .var _) (le_of_eq ?_)
    simp
  · have hk : ∀ o : Bits 𝓛.T × 𝓛.StrandWordIndex,
        (fun t => fullVariableAssignment p w γ u o.1 (rEnd s e (.inl (o.2, t)))) = p.key o := fun _ => rfl
    refine (h2 (fun g i => fullVariableAssignment p w γ u g (rEnd s e i)) (by simpa only [hk] using card_key_eq_le₂ hp hb)
      fun o => by simpa only [hk] using (keyValue_cellOf p hb o).2).trans (ind_congr ?_)
    exact ⟨fun h g j => ⟨fun q => h g (.inl q) j, fun r => h g (.inr r) j⟩, fun h g q j => by
      cases q with
      | inl q => exact (h g j).1 q
      | inr r => exact (h g j).2 r⟩

lemma exists_coverNet_busRemainderWeight [V : Val] : ∃ Θ : (Bits 𝓛.T → CopyVariable 𝓛 → F) → WeightRing, HasCoverNet (2 ^ (𝓛.l + 1) * (𝓛.Rt + 𝓛.qa)) Θ ∧
    ∀ (p : SlotAssignment 𝓛) w γ u, Θ (fullVariableAssignment p w γ u) = p.busRemainderWeight γ (gatheredAdviceWord w) := by
  have auxiliaryFunction₃ : ∀ k : 𝓛.Bus × Bits (𝓛.l + 1), Lit fun x : CopyVariable 𝓛 → F => x (.inl (.inr (.inl (.inr k)))) :=
    fun _ => .var _
  have h := isPlainNet_forall fun j : Bits (𝓛.l + 1) => plainNet_and
    (isPlainNet_forall fun r : Fin 𝓛.Rt => isPlainNet_one_ind (Lit.var (.inr (.inr (.inr r)))) (auxiliaryFunction₃ (.inr (.inl r), j))
      (auxiliaryFunction₃ (.inr (.inl r), j)) fun a b _ => a ≠ 1 → b = 0)
    (isPlainNet_forall fun a : Fin 𝓛.qa => isPlainNet_one_ind (auxiliaryFunction₃ (.inr (.inr a), j)) (Lit.var (.inl (.inl (.inr a, j))))
      (auxiliaryFunction₃ (.inr (.inr a), j)) fun a b _ => a = b)
  refine ⟨_, rc.mono (rc.loc h) (by simp), fun p w γ u => ?_⟩
  rw [prod_ind]
  refine ind_congr (forall₂_congr fun g j => and_congr_left' (forall_congr' fun r => imp_congr_left ?_))
  simp [fullVariableAssignment, bits, ind_eq_one]

def rCell (c : Fin (𝓛.H + 1)) : 𝓛.Cv ⊕ Bool × 𝓛.CellFaceIndex → CopyVariable 𝓛 :=
  Sum.elim (Sum.elim (fun k => .inr (.inl (c, k))) (Sum.elim (fun k => .inl (.inr (.inl (.inr k))))
      fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c, k.2.1), k.2.2)))))
    fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c.succAbove k.2.1, k.2.2.1), k.2.2.2)))

lemma asg_rCell_eq (p : SlotAssignment 𝓛) (w γ u) (c : Fin (𝓛.H + 1)) : (fun g i => fullVariableAssignment p w γ u g (rCell c i)) =
    join (p.cv c (γ, (𝓛.cutAt c (seg u c.castSucc)).1, (𝓛.cutAt c (seg u c.succ)).1))
      (𝓛.cutAt c (seg u c.castSucc)).2 (𝓛.cutAt c (seg u c.succ)).2 := by
  funext g i
  rcases i with (k | k | ⟨_ | _, k⟩) | ⟨_ | _, k⟩ <;> rfl

end SimulatingNet

end
end AbcFoundations.Diagonal
