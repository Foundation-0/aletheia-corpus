module

public import AbcConjecture.Foundations.WittJets.LengthDimension.FiniteGradings
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.EndomorphismImages

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.ShiftOperators
open FiniteLengthSystem PP

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι : Type} (G : Grd M ι)

theorem proj_empty_eq_zero : G.pr ∅ = 0 := by simp [Grd.pr]

theorem proj_mul_pi_of_mem {s : Set ι} {i : ι} (h : i ∈ s) : G.pr s * G.π i = G.π i := by
  rw [← G.projection_singleton, G.projection_mul_eq_inter, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]

theorem proj_mul_pi_of_notMem {s : Set ι} {i : ι} (h : i ∉ s) : G.pr s * G.π i = 0 := by
  rw [← G.projection_singleton, G.projection_mul_eq_inter, Set.inter_singleton_eq_empty.2 h, proj_empty_eq_zero G]

theorem mul_proj_congr {f g : M.toPP.defEnd} {s : Set ι} (h : ∀ i ∈ s, f * G.π i = g * G.π i) :
    f * G.pr s = g * G.pr s := by
  simp only [Grd.pr, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · rw [mul_zero, mul_zero]

theorem eq_zero_of_mul_π {f : M.toPP.defEnd} (h : ∀ i, f * G.π i = 0) : f = 0 := by
  rw [← mul_one f, ← G.projection_univ, mul_proj_congr G (g := 0) fun i _ => by rw [h, zero_mul], zero_mul]

section shift
variable {f : M.toPP.defEnd} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) {s s' : Set ι}
include h

theorem shift_left (i : ι) : f * G.π i = G.π (φ i) * f * G.π i := by
  rw [← h, mul_assoc, G.idem]

theorem proj_mul_shift_mul_proj (hs : ∀ i ∈ s, φ i ∈ s') : G.pr s' * f * G.pr s = f * G.pr s :=
  mul_proj_congr G fun i hi => by rw [mul_assoc, h, ← mul_assoc, proj_mul_pi_of_mem G (hs i hi)]

theorem proj_mul_shift_mul_proj_eq_zero (hs : ∀ i ∈ s, φ i ∉ s') : G.pr s' * f * G.pr s = 0 := by
  rw [mul_proj_congr G (g := 0) fun i hi => by
    rw [mul_assoc, h, ← mul_assoc, proj_mul_pi_of_notMem G (hs i hi), zero_mul, zero_mul], zero_mul]

theorem mapEnd_sub_le_of_shift (hs : ∀ i ∈ s, φ i ∈ s') : (G.sub s).mapEnd f ≤ G.sub s' :=
  (G.mapEnd_sub_of_shift (shift_left G h) s).trans (G.sub_mono fun _ ⟨i, hi, e⟩ _ => e ▸ hs i hi)

end shift

def mapsTo (A B : M.Sub Unit) : Submodule K M.toPP.defEnd where
  carrier := {f | A.mapEnd f ≤ B}
  add_mem' {f g} hf hg := (Sub.mapEnd_add_le f g A).trans (sup_le hf hg)
  zero_mem' := (Sub.mapEnd_zero A).trans_le bot_le
  smul_mem' c f hf := (Sub.mapEnd_smul_le c f A).trans hf

def killed (e' e : M.toPP.defEnd) : Submodule K M.toPP.defEnd where
  carrier := {f | e' * f * e = 0}
  add_mem' {f g} (hf : _ = _) (hg : _ = _) := show _ = _ by rw [mul_add, add_mul, hf, hg, add_zero]
  zero_mem' := show _ = _ by rw [mul_zero, zero_mul]
  smul_mem' c f (hf : _ = _) := show _ = _ by rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero]

theorem mem_killed {e' e f : M.toPP.defEnd} : f ∈ killed e' e ↔ e' * f * e = 0 := .rfl

end AbcFoundations.WittJets.AutomorphicFormDictionary.ShiftOperators
