import Ising.PaperI.Anisotropic.Transfer.GapProduct
import Ising.Shared.Strips.Bonds.BondAmp

/-!
# Sum over the local-order families of the ordered partitions (audit gap G1(c), abstract part)

`manuscript/ising_obstructions_combined.tex`, l.2753-2756 (proof of Lemma
`aniso:tree-amplitude`): "every ordered partition belongs to a unique local-order family, so we
may sum the specialised identities over all such families".

Let `V` be a finite set (in the manuscript: the edges of the all-odd tree) and let a finite type
`ι` index families of arcs `arcs σ ⊆ V × V` (the comparison arcs of the local-order family `σ`)
with gap bounds `ε a ∈ {0, 1}` (the label indicators). Assume that every integer time
assignment `T : V → ℤ` satisfies the gap conditions `ε_a ≤ T(head) - T(tail)` of exactly one
family. An ordered partition `(B₁, …, B_s)` of `V` is a chain `∅ = C₀ ⊂ C₁ ⊂ ⋯ ⊂ C_s = V`
(`C_i = B₁ ∪ ⋯ ∪ B_i`), and it lies in the block sum `combQA_blockSum (arcs σ) ε` of the family
`σ` exactly when its block-index function satisfies the gap conditions of `σ`. Hence:

* `combQ2A_tree_family_sum`: `chainSum g V = Σ_σ combQA_blockSum (arcs σ) ε g V` for every
  weight `g` on the subsets of `V` (the chain sum `chainSum` is the library's sum over ordered
  partitions defining the tree amplitude `bondAmp`).

Auxiliary results: the chain sum transported along an embedding (`combQ2A_tree_chainSum_map`)
and the block sum only depends on the weights of the non-empty order ideals
(`combQ2A_tree_blockSum_congr_ideal`).

## Proof

Induction on the last element `C` of a partial chain, carrying the block indices `τ` of the
part of the partition above `C` (`τ = 0` exactly on `C`, `τ ≥ 1` on the later blocks): the
claim is `chainSum g C = Σ_σ [τ fits σ above C] · combQA_blockSum (arcs σ) ε g C`, where
`combQ2A_tree_TailOK` is the gap condition restricted to arcs with head above `C`. Removing the
last block `C ∖ C'` shifts `τ` (`combQ2A_tree_shift`), and the block-sum recursion step at `C`
is exactly the change of the tail condition (`combQ2A_tree_step_iff`). For `C = ∅` the
uniqueness hypothesis gives `Σ_σ [τ fits σ] = 1`; for `C = V`, `τ = 0` fits every family.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### Chain sums along an embedding -/

/-- The chain sum of the image of `C` under an embedding `f` is the chain sum of `C` for the
pulled-back weight `X ↦ G (f X)`. -/
theorem combQ2A_tree_chainSum_map {α β R : Type*} [DecidableEq α] [DecidableEq β]
    [CommSemiring R] (f : α ↪ β) (G : Finset β → R) (C : Finset α) :
    chainSum G (C.map f) = chainSum (fun X ↦ G (X.map f)) C := by
  induction C using Finset.strongInduction with
  | H C ih =>
    by_cases hC : C = ∅
    · subst hC
      rw [Finset.map_empty, chainSum_empty, chainSum_empty]
    have hCm : C.map f ≠ ∅ := by
      rw [Ne, Finset.map_eq_empty]
      exact hC
    rw [chainSum_of_ne_empty G hCm, chainSum_of_ne_empty _ hC]
    symm
    refine Finset.sum_bij (fun X _ ↦ X.map f) (fun X hX ↦ ?_) (fun X _ Y _ h ↦ ?_)
      (fun F hF ↦ ?_) (fun X hX ↦ ?_)
    · exact Finset.mem_ssubsets.2 (Finset.map_ssubset_map.2 (Finset.mem_ssubsets.1 hX))
    · exact Finset.map_injective f h
    · have hF' := Finset.mem_ssubsets.1 hF
      obtain ⟨u, -, rfl⟩ := Finset.subset_map_iff.1 hF'.subset
      exact ⟨u, Finset.mem_ssubsets.2 (Finset.map_ssubset_map.1 hF'), rfl⟩
    · rw [ih X (Finset.mem_ssubsets.1 hX)]
      by_cases hX0 : X = ∅
      · simp only [hX0, Finset.map_empty, ↓reduceIte]
      · have hXm : X.map f ≠ ∅ := by
          rw [Ne, Finset.map_eq_empty]
          exact hX0
        simp only [hX0, hXm, ↓reduceIte]

/-- For the bonds of a finite set `J`, the chain sum of `J` is the chain sum over the subsets of
the type `↥J`, with the weight of `X ⊆ ↥J` the weight of its image in the bonds. -/
theorem combQ2A_tree_chainSum_subtype {α R : Type*} [DecidableEq α] [CommSemiring R]
    (J : Finset α) (G : Finset α → R) :
    chainSum G J =
      chainSum (fun X : Finset J ↦ G (X.map (Function.Embedding.subtype (· ∈ J))))
        (Finset.univ : Finset J) := by
  rw [← combQ2A_tree_chainSum_map, Finset.univ_eq_attach, Finset.attach_map_val]

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]

/-! ### The block sum only sees the order ideals -/

/-- The block sum of `C` is unchanged if the weight is changed away from the non-empty order
ideals strictly inside `C`. -/
theorem combQ2A_tree_blockSum_congr_ideal (arcs : Finset (V × V)) (ε : V × V → ℕ)
    (g₁ g₂ : Finset V → K) (C : Finset V)
    (h : ∀ X, X ⊂ C → X ≠ ∅ → combQA_gap_IsIdeal arcs X → g₁ X = g₂ X) :
    combQA_blockSum arcs ε g₁ C = combQA_blockSum arcs ε g₂ C := by
  induction C using Finset.strongInduction with
  | H C ih =>
    by_cases hC : C = ∅
    · subst hC
      rw [combQA_gap_blockSum_empty, combQA_gap_blockSum_empty]
    by_cases hI : combQA_gap_IsIdeal arcs C
    · rw [combQA_gap_blockSum_ideal arcs ε g₁ hC hI, combQA_gap_blockSum_ideal arcs ε g₂ hC hI]
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      have hXC := Finset.mem_ssubsets.1 hX
      have hterm : combQA_gap_term arcs ε g₁ X = combQA_gap_term arcs ε g₂ X := by
        unfold combQA_gap_term
        by_cases hX0 : X = ∅
        · subst hX0
          simp only [combQA_gap_blockSum_empty, ↓reduceIte]
        by_cases hXI : combQA_gap_IsIdeal arcs X
        · rw [ih X hXC fun Y hY hY0 hYI ↦ h Y (hY.trans hXC) hY0 hYI]
          simp only [hX0, ↓reduceIte, h X hXC hX0 hXI]
        · rw [combQA_gap_blockSum_eq_zero arcs ε g₁ hX0 hXI,
            combQA_gap_blockSum_eq_zero arcs ε g₂ hX0 hXI, zero_mul, zero_mul]
      simp only [hterm]
    · rw [combQA_gap_blockSum_eq_zero arcs ε g₁ hC hI, combQA_gap_blockSum_eq_zero arcs ε g₂ hC hI]

/-- The recursion of the block sum of a non-empty set with the order-ideal and admissibility
conditions as a factor: `combQA_blockSum C = Σ_{X ⊂ C} [C ideal ∧ X admissible] ·
combQA_blockSum X · g̃(X)`, `g̃(∅) = 1`. -/
theorem combQ2A_tree_blockSum_rec (arcs : Finset (V × V)) (ε : V × V → ℕ) (g : Finset V → K)
    {C : Finset V} (hC : C ≠ ∅) :
    combQA_blockSum arcs ε g C = ∑ X ∈ C.ssubsets,
      (if combQA_gap_IsIdeal arcs C ∧ combQA_gap_Compat arcs ε X C then 1 else 0) *
        (combQA_blockSum arcs ε g X * if X = ∅ then 1 else g X) := by
  rw [combQA_gap_blockSum_eq arcs ε g hC]
  by_cases hI : combQA_gap_IsIdeal arcs C
  · simp only [hI, true_and, ↓reduceIte]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    by_cases hc : combQA_gap_Compat arcs ε X C
    · simp only [hc, ↓reduceIte, one_mul, combQA_gap_term]
    · simp only [hc, ↓reduceIte, zero_mul]
  · simp only [hI, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]

/-! ### The tail condition and one step of the recursion -/

omit [Fintype V] [DecidableEq V] in
/-- The gap conditions of the arcs on the block indices `τ` of the part of an ordered partition
lying above a set `C` (where `τ = 0`): every arc whose head has a positive index satisfies
`τ(tail) + ε_a ≤ τ(head)`. -/
def combQ2A_tree_TailOK (arcs : Finset (V × V)) (ε : V × V → ℕ) (τ : V → ℕ) : Prop :=
  ∀ a ∈ arcs, 0 < τ a.2 → τ a.1 + ε a ≤ τ a.2

omit [Fintype V] [DecidableEq V] in
/-- The tail condition is decidable. -/
instance combQ2A_tree_decTailOK (arcs : Finset (V × V)) (ε : V × V → ℕ) (τ : V → ℕ) :
    Decidable (combQ2A_tree_TailOK arcs ε τ) :=
  inferInstanceAs (Decidable (∀ a ∈ arcs, 0 < τ a.2 → τ a.1 + ε a ≤ τ a.2))

omit [Fintype V] in
/-- The block indices after removing the last block `C ∖ X` of a chain ending at `C`: `0` on
`X`, `1` on `C ∖ X`, and the old index plus one above `C`. -/
def combQ2A_tree_shift (X C : Finset V) (τ : V → ℕ) (x : V) : ℕ :=
  if x ∈ X then 0 else if x ∈ C then 1 else τ x + 1

omit [Fintype V] in
/-- The shifted block indices vanish exactly on `X`. -/
theorem combQ2A_tree_shift_eq_zero (X C : Finset V) (τ : V → ℕ) (x : V) :
    combQ2A_tree_shift X C τ x = 0 ↔ x ∈ X := by
  unfold combQ2A_tree_shift
  by_cases hX : x ∈ X
  · simp [hX]
  · by_cases hC : x ∈ C <;> simp [hX, hC]

omit [Fintype V] in
/-- One step of the recursion: for `X ⊂ C` with `X` empty or an order ideal, and `τ` vanishing
exactly on `C`, the tail condition of `τ` together with "`C` is an order ideal and `X` is an
admissible prefix of `C`" is the tail condition of the shifted indices. -/
theorem combQ2A_tree_step_iff (arcs : Finset (V × V)) (ε : V × V → ℕ)
    (hε : ∀ a ∈ arcs, ε a ≤ 1) {X C : Finset V} (hXC : X ⊆ C) (τ : V → ℕ)
    (hτ : ∀ x, τ x = 0 ↔ x ∈ C) (hX : X = ∅ ∨ combQA_gap_IsIdeal arcs X) :
    (combQ2A_tree_TailOK arcs ε τ ∧ combQA_gap_IsIdeal arcs C ∧ combQA_gap_Compat arcs ε X C) ↔
      combQ2A_tree_TailOK arcs ε (combQ2A_tree_shift X C τ) := by
  have v0 : ∀ x, x ∈ X → combQ2A_tree_shift X C τ x = 0 := fun x hx ↦ by
    simp [combQ2A_tree_shift, hx]
  have v1 : ∀ x, x ∉ X → x ∈ C → combQ2A_tree_shift X C τ x = 1 := fun x hx hc ↦ by
    simp [combQ2A_tree_shift, hx, hc]
  have v2 : ∀ x, x ∉ C → combQ2A_tree_shift X C τ x = τ x + 1 := fun x hc ↦ by
    have hx : x ∉ X := fun h ↦ hc (hXC h)
    simp [combQ2A_tree_shift, hx, hc]
  have hpos : ∀ x, x ∉ C → 0 < τ x := fun x hc ↦ Nat.pos_of_ne_zero fun h ↦ hc ((hτ x).1 h)
  have hzero : ∀ x, x ∈ C → τ x = 0 := fun x hc ↦ (hτ x).2 hc
  have hXI : ∀ a ∈ arcs, a.2 ∈ X → a.1 ∈ X := by
    intro a ha h2
    rcases hX with hX | hX
    · simp [hX] at h2
    · exact hX a ha h2
  constructor
  · rintro ⟨hT, hI, hc⟩ a ha h2
    have he := hε a ha
    have h2X : a.2 ∉ X := fun h ↦ by rw [v0 _ h] at h2; exact lt_irrefl 0 h2
    by_cases h2C : a.2 ∈ C
    · rw [v1 _ h2X h2C]
      have h1C := hI a ha h2C
      by_cases he0 : ε a = 0
      · by_cases h1X : a.1 ∈ X
        · rw [v0 _ h1X]; omega
        · rw [v1 _ h1X h1C]; omega
      · rw [v0 _ (hc a ha he0 h2C)]; omega
    · rw [v2 _ h2C]
      have hT1 := hT a ha (hpos _ h2C)
      by_cases h1X : a.1 ∈ X
      · rw [v0 _ h1X]; omega
      · by_cases h1C : a.1 ∈ C
        · rw [v1 _ h1X h1C]; rw [hzero _ h1C] at hT1; omega
        · rw [v2 _ h1C]; omega
  · intro hT
    refine ⟨fun a ha h2 ↦ ?_, fun a ha h2C ↦ ?_, fun a ha he0 h2C ↦ ?_⟩
    · have h2C : a.2 ∉ C := fun h ↦ by rw [hzero _ h] at h2; exact lt_irrefl 0 h2
      have he := hε a ha
      have h := hT a ha (by rw [v2 _ h2C]; omega)
      rw [v2 _ h2C] at h
      by_cases h1C : a.1 ∈ C
      · rw [hzero _ h1C]
        have := hpos _ h2C
        omega
      · rw [v2 _ h1C] at h; omega
    · by_cases h2X : a.2 ∈ X
      · exact hXC (hXI a ha h2X)
      · have h := hT a ha (by rw [v1 _ h2X h2C]; omega)
        rw [v1 _ h2X h2C] at h
        by_contra h1C
        rw [v2 _ h1C] at h
        have := hpos _ h1C
        omega
    · by_cases h2X : a.2 ∈ X
      · exact hXI a ha h2X
      · have h := hT a ha (by rw [v1 _ h2X h2C]; omega)
        rw [v1 _ h2X h2C] at h
        by_contra h1X
        have h0 : combQ2A_tree_shift X C τ a.1 ≠ 0 := fun h0 ↦
          h1X ((combQ2A_tree_shift_eq_zero X C τ a.1).1 h0)
        omega

/-- The factor form of one recursion step: multiplied by the block sum of `X`, the indicator of
the tail condition of `τ` times the indicator of the step `X ⊂ C` is the indicator of the tail
condition of the shifted indices. -/
theorem combQ2A_tree_step_factor (arcs : Finset (V × V)) (ε : V × V → ℕ)
    (hε : ∀ a ∈ arcs, ε a ≤ 1) (g : Finset V → K) {X C : Finset V} (hXC : X ⊆ C)
    (τ : V → ℕ) (hτ : ∀ x, τ x = 0 ↔ x ∈ C) :
    (if combQ2A_tree_TailOK arcs ε τ then (1 : K) else 0) *
        ((if combQA_gap_IsIdeal arcs C ∧ combQA_gap_Compat arcs ε X C then 1 else 0) *
          combQA_blockSum arcs ε g X) =
      (if combQ2A_tree_TailOK arcs ε (combQ2A_tree_shift X C τ) then 1 else 0) *
        combQA_blockSum arcs ε g X := by
  by_cases hb : combQA_blockSum arcs ε g X = 0
  · rw [hb, mul_zero, mul_zero, mul_zero]
  have hX : X = ∅ ∨ combQA_gap_IsIdeal arcs X := by
    by_contra hcon
    push Not at hcon
    exact hb (combQA_gap_blockSum_eq_zero arcs ε g (Finset.ne_empty_iff_nonempty.2 hcon.1)
      hcon.2)
  have key := combQ2A_tree_step_iff arcs ε hε hXC τ hτ hX
  by_cases h1 : combQ2A_tree_TailOK arcs ε τ ∧ combQA_gap_IsIdeal arcs C ∧
      combQA_gap_Compat arcs ε X C
  · simp only [h1.1, h1.2, and_self, ↓reduceIte, key.1 h1, one_mul]
  · have h2 : ¬ combQ2A_tree_TailOK arcs ε (combQ2A_tree_shift X C τ) := fun h ↦ h1 (key.2 h)
    simp only [h2, ↓reduceIte, zero_mul]
    by_cases hT : combQ2A_tree_TailOK arcs ε τ
    · have h3 : ¬ (combQA_gap_IsIdeal arcs C ∧ combQA_gap_Compat arcs ε X C) :=
        fun h ↦ h1 ⟨hT, h⟩
      simp only [hT, h3, ↓reduceIte, zero_mul, mul_zero]
    · simp only [hT, ↓reduceIte, zero_mul]

/-! ### The sum over the families -/

/-- The induction behind `combQ2A_tree_family_sum`: for every `C` and every family of block
indices `τ` vanishing exactly on `C`, the chain sum of `C` is the sum over the families `σ` of
the block sum of `C` for `σ`, restricted to the families whose gap conditions hold above `C`. -/
theorem combQ2A_tree_family_sum_aux {ι : Type*} [Fintype ι] (arcs : ι → Finset (V × V))
    (ε : V × V → ℕ) (hε : ∀ σ, ∀ a ∈ arcs σ, ε a ≤ 1)
    (huniq : ∀ T : V → ℤ, ∃! σ, ∀ a ∈ arcs σ, (ε a : ℤ) ≤ T a.2 - T a.1)
    (g : Finset V → K) (C : Finset V) :
    ∀ τ : V → ℕ, (∀ x, τ x = 0 ↔ x ∈ C) →
      chainSum g C = ∑ σ, (if combQ2A_tree_TailOK (arcs σ) ε τ then 1 else 0) *
        combQA_blockSum (arcs σ) ε g C := by
  classical
  induction C using Finset.strongInduction with
  | H C ih =>
    intro τ hτ
    by_cases hC : C = ∅
    · subst hC
      have hpos : ∀ x, 0 < τ x := fun x ↦
        Nat.pos_of_ne_zero fun h ↦ by simpa using (hτ x).1 h
      obtain ⟨σ₀, h₀, hu⟩ := huniq fun x ↦ (τ x : ℤ)
      have hiff : ∀ σ, combQ2A_tree_TailOK (arcs σ) ε τ ↔ σ = σ₀ := by
        intro σ
        constructor
        · intro hT
          refine hu σ fun a ha ↦ ?_
          have := hT a ha (hpos _)
          omega
        · rintro rfl a ha _
          have := h₀ a ha
          omega
      simp only [chainSum_empty, combQA_gap_blockSum_empty, mul_one, hiff]
      rw [Finset.sum_ite_eq' Finset.univ σ₀ fun _ ↦ (1 : K)]
      simp
    rw [chainSum_of_ne_empty g hC]
    simp only [combQ2A_tree_blockSum_rec _ ε g hC, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    have hXC := Finset.mem_ssubsets.1 hX
    rw [ih X hXC (combQ2A_tree_shift X C τ) (combQ2A_tree_shift_eq_zero X C τ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← mul_assoc ((if combQA_gap_IsIdeal (arcs σ) C ∧ combQA_gap_Compat (arcs σ) ε X C then
      (1 : K) else 0)), ← mul_assoc, combQ2A_tree_step_factor (arcs σ) ε (hε σ) g hXC.subset τ hτ,
      mul_assoc]

/-- **Sum over the local-order families** (l.2753-2756, abstract form). Let a finite type `ι`
index families of arcs `arcs σ` on a finite set `V`, with gap bounds `ε_a ∈ {0, 1}`, such that
every integer time assignment `T : V → ℤ` satisfies the gap conditions
`ε_a ≤ T(head) - T(tail)` of exactly one family. Then for every weight `g` on the subsets of `V`
the sum over all ordered partitions of `V` (`chainSum g V`) is the sum over the families of
their block sums (the ordered partitions compatible with the family). -/
theorem combQ2A_tree_family_sum {ι : Type*} [Fintype ι] (arcs : ι → Finset (V × V))
    (ε : V × V → ℕ) (hε : ∀ σ, ∀ a ∈ arcs σ, ε a ≤ 1)
    (huniq : ∀ T : V → ℤ, ∃! σ, ∀ a ∈ arcs σ, (ε a : ℤ) ≤ T a.2 - T a.1)
    (g : Finset V → K) :
    chainSum g Finset.univ = ∑ σ, combQA_blockSum (arcs σ) ε g Finset.univ := by
  rw [combQ2A_tree_family_sum_aux arcs ε hε huniq g Finset.univ (fun _ ↦ 0) (by simp)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hT : combQ2A_tree_TailOK (arcs σ) ε (fun _ ↦ 0) := fun a _ h ↦ absurd h (lt_irrefl 0)
  simp only [hT, ↓reduceIte, one_mul]

end Ising3D
