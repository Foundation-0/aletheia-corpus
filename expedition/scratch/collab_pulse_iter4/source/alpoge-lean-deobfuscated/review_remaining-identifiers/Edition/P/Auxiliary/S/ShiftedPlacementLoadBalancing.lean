/- Reading edition
Bounds residue class counts for contiguous fibers and defines shift functions from
residues. Proves two-stage shifting with injective offsets yields per-translate load at
most p+m1+m2, and that such offsets exist in binary cubes.
-/

module
public import P.Auxiliary.S.SortingIntoContiguousFibers

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.IndexSet
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {J J' : Type} [Fintype J] {n b T : ℕ}

lemma output_eq_of_injective_placement {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} (h : IsPartialInjection Ψ) (c : O → C → F) {o : O}
    {p : G × J} (e : restrictLeft Ψ o = some p) : leftOutputKeys Ψ c p = c o := by
  funext t
  exact action_eq_of_partial_injection h.exists_int_lift_of_reduction e
lemma exists_preimage_of_output_eq_one {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} {c : O → C → F} {p : G × J} {t : C}
    (e : leftOutputKeys Ψ c p t = 1) : ∃ o, restrictLeft Ψ o = some p := by
  exact exists_preimage_of_action_eq_one e

lemma HasContiguousFibers.card_residue_class_mul_le {R : Type} {e : J ≃ Fin n} {k : J → R} (h : HasContiguousFibers e k) (r : R) (m j : ℕ) :
    m * predCount (fun s => k s = r ∧ (e s : ℕ) % m = j) ≤ predCount (k · = r) + m := by
  set f : J → ℕ := fun s => (e s : ℕ) with hf
  have hi : Function.Injective f := fun a b hab => e.injective (Fin.ext hab)
  have key := Comp.card_residue_class_mul_le (q := m) (j := j) ((univ.filter (k · = r)).image f) ?_
  · rw [Finset.filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi, filter_filter] at key
    unfold predCount
    simpa [mul_comm, f] using key
  · intro a ha c hc x hax hxc
    simp only [mem_image, mem_filter, mem_univ, true_and] at ha hc ⊢
    obtain ⟨sa, ha, rfl⟩ := ha
    obtain ⟨sc, hc, rfl⟩ := hc
    have hx : x < n := lt_of_le_of_lt hxc (e sc).2
    refine ⟨e.symm ⟨x, hx⟩, ?_, by simp [f]⟩
    rw [h sa (e.symm ⟨x, hx⟩) sc (by simpa [f, Fin.le_def] using hax) (by simpa [f, Fin.le_def] using hxc)
      (ha.trans hc.symm), ha]

def shift (e : J ≃ Fin n) (m : ℕ) (ι : ℕ → BinaryVector T) : J ⊕ J' → BinaryVector T := Sum.elim (fun s => ι (e s % m)) 0

lemma shifted_label_count_le (e : J ≃ Fin n) {m : ℕ} (hm : 0 < m) (ι : ℕ → BinaryVector T) (c : BinaryVector T × J → Option (Fin b) → F)
    (k : BinaryVector T → J → Option (Fin b) → F) (φ : BinaryVector T → J → Option (J ⊕ J'))
    (hφ : ∀ g, IsKeyedRouting (k g) (fun a => c (g, a)) (φ g)) (hk : ∀ g, HasContiguousFibers e (k g)) (γ : Fin b → F) (g : BinaryVector T) :
    m * predCount (fun s => leftOutputKeys (shiftPlacement (shift e m ι) φ) c (g, s) = act2 γ) ≤
      ∑ j ∈ range m, predCount (k (g - ι j) · = act2 γ) + m * m := by
  have hΨ : IsPartialInjection (shiftPlacement (shift e m ι) φ) := IsPartialInjection.shiftPlacement fun g => (hφ g).inj
  have sub : (univ.filter fun s => leftOutputKeys (shiftPlacement (shift e m ι) φ) c (g, s) = act2 γ) ⊆
      (range m).biUnion fun j => univ.filter fun s => k (g - ι j) s = act2 γ ∧ (e s : ℕ) % m = j := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    have h1 : leftOutputKeys (shiftPlacement (shift e m ι) φ) c (g, s) none = 1 := by rw [hs]; rfl
    obtain ⟨o, ho⟩ := exists_preimage_of_output_eq_one h1
    have hc := output_eq_of_injective_placement hΨ c ho
    rw [restrict_left_eq_some_iff, shift_placement_eq_some_iff] at ho
    obtain ⟨hm1, hAddResidueEqG⟩ := ho
    have hOEqGSubResidue : o.1 = g - ι ((e s : ℕ) % m) := eq_sub_of_add_eq hAddResidueEqG
    have hKeyLeft := ((hφ o.1).key o.2 s hm1).1
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
    refine ⟨(e s : ℕ) % m, Nat.mod_lt _ hm, ?_, rfl⟩
    rw [← hOEqGSubResidue, ← hKeyLeft, ← hs, hc]
  calc m * predCount (fun s => leftOutputKeys (shiftPlacement (shift e m ι) φ) c (g, s) = act2 γ)
      ≤ m * ∑ j ∈ range m, predCount (fun s => k (g - ι j) s = act2 γ ∧ (e s : ℕ) % m = j) :=
        Nat.mul_le_mul_left _ (by unfold predCount; convert (card_le_card sub).trans card_biUnion_le)
    _ = ∑ j ∈ range m, m * predCount (fun s => k (g - ι j) s = act2 γ ∧ (e s : ℕ) % m = j) := mul_sum _ _ _
    _ ≤ ∑ j ∈ range m, (predCount (k (g - ι j) · = act2 γ) + m) := sum_le_sum fun j _ => (hk _).card_residue_class_mul_le _ _ _
    _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]

lemma two_shift_count_le {G : Type} [Fintype G] [AddCommGroup G] {m₁ m₂ p : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ι₁ ι₂ : ℕ → G)
    (hι : ∀ i < m₁, ∀ j < m₂, ∀ i' < m₁, ∀ j' < m₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j')
    (a₀ a₁ a₂ : G → ℕ) (e₀ : ∑ g, a₀ g ≤ p * (m₁ * m₂))
    (e₁ : ∀ g, m₁ * a₁ g ≤ ∑ i ∈ range m₁, a₀ (g - ι₁ i) + m₁ * m₁)
    (e₂ : ∀ g, m₂ * a₂ g ≤ ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₂ * m₂) (g : G) : a₂ g ≤ p + m₁ + m₂ := by
  have inj : ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) ≤ ∑ g, a₀ g := by
    rw [← sum_product', ← sum_image (f := a₀) (g := fun x : ℕ × ℕ => g - ι₂ x.1 - ι₁ x.2)]
    · exact sum_le_sum_of_subset (subset_univ _)
    · intro x hx y hy hxy
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hx hy
      have h' : ι₁ x.2 + ι₂ x.1 = ι₁ y.2 + ι₂ y.1 := by
        simp only at hxy; rw [sub_sub, sub_sub, sub_right_inj] at hxy; rw [add_comm, hxy, add_comm]
      obtain ⟨a, b⟩ := hι x.2 hx.2 x.1 hx.1 y.2 hy.2 y.1 hy.1 h'
      exact Prod.ext b a
  have s1 : m₁ * (m₂ * a₂ g) ≤ m₁ * ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₁ * (m₂ * m₂) := by
    rw [← mul_add]; exact Nat.mul_le_mul_left _ (e₂ g)
  have s2 : m₁ * ∑ j ∈ range m₂, a₁ (g - ι₂ j) ≤
      ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) + m₂ * (m₁ * m₁) := by
    rw [mul_sum]
    calc ∑ j ∈ range m₂, m₁ * a₁ (g - ι₂ j) ≤ ∑ j ∈ range m₂, (∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) + m₁ * m₁) :=
          sum_le_sum fun j _ => e₁ _
      _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have : m₁ * m₂ * a₂ g ≤ m₁ * m₂ * (p + m₁ + m₂) := by nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

lemma exists_injective_shift_sums {T₁ T₂ : ℕ} (h : T₁ + T₂ = T) : ∃ ι₁ ι₂ : ℕ → BinaryVector T, ∀ i < 2 ^ T₁, ∀ j < 2 ^ T₂, ∀ i' < 2 ^ T₁,
    ∀ j' < 2 ^ T₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j' := by
  subst h
  refine ⟨fun i => Fin.append (binaryDecode T₁ i) 0, fun j => Fin.append 0 (binaryDecode T₂ j), ?_⟩
  intro i hi j hj i' hi' j' hj' e
  have e1 : binaryDecode T₁ i = binaryDecode T₁ i' := funext fun x => by simpa using congrFun e (Fin.castAdd T₂ x)
  have e2 : binaryDecode T₂ j = binaryDecode T₂ j' := funext fun x => by simpa using congrFun e (Fin.natAdd T₁ x)
  exact ⟨by rw [← binaryEncode_binaryDecode hi, e1, binaryEncode_binaryDecode hi'], by rw [← binaryEncode_binaryDecode hj, e2, binaryEncode_binaryDecode hj']⟩

end
end AuxiliaryTheory.SignedSumProduct.IndexSet
