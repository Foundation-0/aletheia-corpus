module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Defs
public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size

@[expose] public section

namespace AbcFoundations.Diagonal.CenterLineConclusion
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
noncomputable section
variable {𝓛 : CellLayout}

abbrev AdviceBitIndex (𝓛 : CellLayout) := Bits 𝓛.T → Bits (𝓛.l + 1) × Fin 𝓛.qa → F

def input (δ : AdviceBitIndex 𝓛) (xl xr : 𝓛.StrandState) : Bits 𝓛.T → 𝓛.CopyInputBit → F := fun g p =>
  p.2.elim (fun q => (if (𝓛.ε.symm g).2 0 = 0 then xl else xr) (𝓛.ε ((𝓛.ε.symm g).1, p.1))
    (q, Fin.tail (𝓛.ε.symm g).2)) fun a => δ g (p.1, a)

def words (δ : AdviceBitIndex 𝓛) (a : Bits 𝓛.T × Fin 𝓛.qa) : BitWord (𝓛.l + 1) :=
  fun j => δ (𝓛.ε ((𝓛.ε.symm a.1).1, j)) ((𝓛.ε.symm a.1).2, a.2)

lemma gatheredWords_input (δ : AdviceBitIndex 𝓛) (xl xr : 𝓛.StrandState) : (fun a => 𝓛.gatheredWords (input δ xl xr) (a.1, .inr a.2)) = words δ := rfl

lemma half_input (δ : AdviceBitIndex 𝓛) (xl xr : 𝓛.StrandState) (s : F) : 𝓛.half s (input δ xl xr) = if s = 0 then xl else xr := by
  funext g p
  simp [CellLayout.half, CellLayout.gatheredWords, input]

def Twin (x : Bits 𝓛.T → 𝓛.CopyInputBit → F) : Prop :=
  ∀ g (p : Bits (𝓛.l + 1) × 𝓛.StrandWordIndex), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

lemma twin_input (δ : AdviceBitIndex 𝓛) (xl xr : 𝓛.StrandState) : Twin (input δ xl xr) ↔ xl = xr := by
  have ht : ∀ j : Bits (𝓛.l + 1), Fin.tail (j + Pi.single 0 1 : Bits (𝓛.l + 1)) = Fin.tail j := fun j =>
    funext fun k => by simp [Fin.tail]
  refine ⟨fun H => funext₂ fun g p => ?_, ?_⟩
  · have := H (𝓛.ε ((𝓛.ε.symm g).1, Fin.cons 0 p.2)) ((𝓛.ε.symm g).2, p.1)
    simpa [input, ht] using this
  · rintro rfl g p
    simp [input, ht]

lemma twin_net : @HasCoverNet Val.nil _ _ (card 𝓛.CopyInputBit) fun x : Bits 𝓛.T → 𝓛.CopyInputBit → F => ind (Twin x) := by
  let _ := Val.nil
  refine rc_congr (rc_of (isPlainNet_forall fun p : Bits (𝓛.l + 1) × 𝓛.StrandWordIndex =>
    isPlainNet_one_ind (Lit.var (0, (p.1, .inl p.2))) (Lit.var (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2)))
      (Lit.var (0, (p.1, .inl p.2))) fun a b _ => a = b)) ?_ fun x => ?_
  · rw [mul_one]
    exact Fintype.card_le_of_injective (fun p => (p.1, .inl p.2)) fun p q e => by
      simpa [Prod.ext_iff] using e
  · simp only [prod_ind, add_zero, Twin]

lemma rc_free {T s h₀ : ℕ} {ι : Type} {Θ : (Bits T → ι → F) → WeightRing} (H : @HasCoverNet Val.nil _ _ s Θ) :
    @HasCoverNet Val.nil _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ := Val.nil
  refine rc_congr (rc_sum (B := Fin h₀) (rc_comp (f := fun x i => x (.inl i)) H fun _ => Lit.var _)) (by simp)
    fun x => ?_
  simp [pow_mul]

lemma exists_net {I : Type} {s α h₀ y : ℕ} {Ψ : I → (Bits 𝓛.T → 𝓛.CopyInputBit → F) → ℤ}
    (H : @HasAdviceCoverNet Val.nil _ _ _ s α fun i x => (Ψ i x : WeightRing)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.qa)
    (hy : 10 * (h₀ + card 𝓛.CopyInputBit + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (Bits 𝓛.T → 𝓛.CopyInputBit → F) → WeightRing, @HasCoverNet Val.nil _ _ y U ∧ ∀ i, ∃ δ : AdviceBitIndex 𝓛, ∀ xl xr, U (input δ xl xr) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * ind (xl = xr) + Ψ i (input δ xl xr) : ℤ) : WeightRing) := by
  let _ := Val.nil
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := Bits (𝓛.l + 1) × Fin 𝓛.qa)
    (by simpa using hD.trans hα)
  have hSim := rc_comp (f := fun x : 𝓛.CopyInputBit → F => Sum.elim (fun a => x ((em a).1, .inr (em a).2)) x) hΘ
    (by rintro (_ | _) <;> exact Lit.var _)
  refine ⟨_, rc_congr (rc_add (rc_free (h₀ := h₀) twin_net) hSim) hy fun _ => rfl,
    fun i => ⟨fun g => Function.extend em (d i g) 0, fun xl xr => ?_⟩⟩
  have e : ∀ g a, input (fun g => Function.extend em (d i g) 0) xl xr g ((em a).1, .inr (em a).2) = d i g a :=
    fun g a => em.injective.extend_apply ..
  simp only [e, hd, twin_input]
  by_cases q : xl = xr <;> simp [q]

end
end AbcFoundations.Diagonal.CenterLineConclusion
