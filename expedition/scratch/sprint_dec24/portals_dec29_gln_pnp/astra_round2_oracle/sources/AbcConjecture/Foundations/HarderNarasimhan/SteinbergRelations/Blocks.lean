module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.IntegerGradings

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open PP
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem im_smul_le (c : K) (f : M.toPP.defEnd) : im (c • f) ≤ im f := Sub.mapEnd_smul_le c f ⊤

theorem im_zero : im (0 : M.toPP.defEnd) = ⊥ := Sub.mapEnd_zero ⊤

namespace Stab
variable {S : M.Sub Unit}

theorem top (f : M.toPP.defEnd) : Stab f ⊤ := le_top

theorem bot (f : M.toPP.defEnd) : Stab f ⊥ := (Sub.mapEnd_bot f).le

theorem unit_eq {u : M.toPP.defEndˣ} (h : Stab u.1 S) : S.mapEnd u.1 = S :=
  FiniteLengthSystem.eq_of_le_of_length_le₂ h (length_mapEnd_unit u S).ge

theorem inv {u : M.toPP.defEndˣ} (h : Stab u.1 S) : Stab (u⁻¹).1 S := by
  unfold Stab
  nth_rw 1 [← h.unit_eq]
  rw [← Sub.mapEnd_mul, Units.inv_mul, Sub.mapEnd_one]
end Stab

def stabAlg (S : M.Sub Unit) : Subalgebra K M.toPP.defEnd where
  carrier := {f | Stab f S}
  mul_mem' := Stab.mul
  add_mem' := Stab.add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.one S).smul c

namespace IntGrading
variable (G : IntGrading M) {f g : M.toPP.defEnd}

theorem ext_blocks (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.ext_left fun a => G.ext_right (h a)

theorem block_fn_mul (φ : ℤ → K) (f : M.toPP.defEnd) (a b : ℤ) :
    G.π a * (G.fn φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, G.π_mul_fn, smul_mul_assoc, smul_mul_assoc]

theorem block_mul_fn (φ : ℤ → K) (f : M.toPP.defEnd) (a b : ℤ) :
    G.π a * (f * G.fn φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [mul_assoc, mul_assoc, G.fn_mul_π, mul_smul_comm, mul_smul_comm, mul_assoc]

theorem mul_eq_sum (s : Finset ℤ) (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  classical
  let χ : ℤ → K := fun m => if f * G.π m = 0 then 0 else 1
  have hχ : ∀ m, χ m • (f * G.π m) = f * G.π m := fun m => by
    by_cases hm : f * G.π m = 0 <;> simp [χ, hm]
  have h₁ : f = f * G.fn χ := G.ext_right fun m => by rw [mul_assoc, G.fn_mul_π, mul_smul_comm, hχ]
  have h₂ : G.fn χ * g = ∑ m ∈ s, χ m • (G.π m * g) := G.ext_left fun k => by
    simp only [← mul_assoc, G.π_mul_fn, Finset.mul_sum, mul_smul_comm, G.π_mul_π, smul_mul_assoc, ite_mul,
      zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rcases h k hk with h₀ | h₀ <;> simp [χ, h₀]
  calc f * g = f * (G.fn χ * g) := by rw [← mul_assoc, ← h₁]
    _ = _ := by
      rw [h₂, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, hχ]

theorem mul_π_of_blocks {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    (b : ℤ) : f * G.π b = G.π (σ b) * f := by
  refine G.ext_blocks fun a c => ?_
  rw [mul_assoc, mul_assoc, G.π_mul_π, ← mul_assoc (G.π a) (G.π (σ b)), G.π_mul_π]
  by_cases hb : b = c
  · subst hb
    by_cases ha : a = σ b
    · simp [ha, mul_assoc]
    · simp [ha, ← mul_assoc, h a b ha]
  · by_cases ha : a = σ b
    · simp [ha, hb, h _ c (hσ.ne hb)]
    · simp [ha, hb]

def cell (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, im (G.π l)

theorem ge_eq_cell (i : ℤ) : G.ge i = G.cell (Set.Ici i) := rfl

theorem lt_eq_cell (i : ℤ) : G.lt i = G.cell (Set.Iio i) := rfl

theorem mapEnd_cell (f : M.toPP.defEnd) (s : Set ℤ) : (G.cell s).mapEnd f = ⨆ l ∈ s, im (f * G.π l) := by
  simp only [cell, FiniteLengthSystem.mapEnd_iSup, im_mul]

theorem im_le_cell {s : Set ℤ} {l : ℤ} (h : l ∈ s) : im (G.π l) ≤ G.cell s :=
  le_iSup₂ (f := fun l (_ : l ∈ s) => im (G.π l)) l h

theorem im_le_cell_iff {s : Set ℤ} : im f ≤ G.cell s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  have blk : ∀ a, G.π a * (G.pr s * f) = s.indicator (1 : ℤ → K) a • (G.π a * f) := fun a => by
    rw [← mul_assoc, pr, G.π_mul_fn, smul_mul_assoc]
  rw [cell, ← G.im_proj₂, im_le_iff (G.proj_mul_self₂ s)]
  refine ⟨fun h a ha => ?_, fun h => G.ext_left fun a => ?_⟩
  · rw [← h, blk, Set.indicator_of_notMem ha, zero_smul]
  · by_cases ha : a ∈ s <;> simp [blk, ha, h a]

theorem mapEnd_cell_le_iff {s t : Set ℤ} :
    (G.cell s).mapEnd f ≤ G.cell t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  simp only [G.mapEnd_cell, iSup_le_iff, G.im_le_cell_iff, mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem mapEnd_ge_le_ge_iff {i j : ℤ} :
    (G.ge i).mapEnd f ≤ G.ge j ↔ ∀ a < j, ∀ b ≥ i, G.π a * f * G.π b = 0 := by
  simp only [ge_eq_cell, mapEnd_cell_le_iff, Set.mem_Ici, not_le, ge_iff_le]

theorem mapEnd_lt_le_lt_iff {i j : ℤ} :
    (G.lt i).mapEnd f ≤ G.lt j ↔ ∀ a ≥ j, ∀ b < i, G.π a * f * G.π b = 0 := by
  simp only [lt_eq_cell, mapEnd_cell_le_iff, Set.mem_Iio, not_lt, ge_iff_le]

theorem stab_fn_cell (φ : ℤ → K) (s : Set ℤ) : Stab (G.fn φ) (G.cell s) :=
  G.mapEnd_cell_le_iff.2 fun a ha b hb => by
    rw [G.π_mul_fn, smul_mul_assoc, G.orth a b (by rintro rfl; exact ha hb), smul_zero]

def Uni (g : M.toPP.defEnd) : Prop := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}

theorem uni_iff : G.Uni g ↔ ∀ i, (G.ge i).mapEnd (g - 1) ≤ G.ge (i + 1) := by
  simp only [mapEnd_ge_le_ge_iff, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem Uni.stab (h : G.Uni g) (i : ℤ) : Stab g (G.ge i) :=
  G.mapEnd_ge_le_ge_iff.2 fun a ha b hb => by rw [h a b (by omega), G.orth a b (by omega)]

theorem Uni.mul (hf : G.Uni f) (hg : G.Uni g) : G.Uni (f * g) := by
  refine uni_iff.2 fun i => ?_
  rw [show f * g - 1 = (f - 1) * g + (g - 1) by noncomm_ring]
  refine (Sub.mapEnd_add_le _ _ _).trans (sup_le ?_ (uni_iff.1 hg i))
  rw [Sub.mapEnd_mul]
  exact (Sub.mapEnd_mono _ (hg.stab i)).trans (uni_iff.1 hf i)

theorem Uni.eq_one (h : G.Uni g) (h' : ∀ i, Stab g (G.lt i)) : g = 1 := by
  refine G.ext_blocks fun a b => ?_
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.mapEnd_lt_le_lt_iff.1 (h' a) a le_rfl b hab, G.orth a b hab.ne']
end IntGrading
end AbcFoundations.JetTheory
