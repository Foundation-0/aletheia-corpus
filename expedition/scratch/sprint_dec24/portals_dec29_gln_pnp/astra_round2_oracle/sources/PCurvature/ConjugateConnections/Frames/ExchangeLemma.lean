import PCurvature.ConjugateConnections.Frames.Norms
import Mathlib.Analysis.LocallyConvex.HahnBanach

namespace PCurvatureTheory.Conjugate.Frames
open Polynomial Matrix Finset

variable {μ : Type} [Fintype μ] [DecidableEq μ] {D : ℕ} {r t : ℝ} {S : Set (μ → ℂ[X])}

theorem exists_division {c : ℂ[X]} (hc : 0 < c.mahlerMeasure) (D : ℕ) :
    ∃ P : ℂ[X] →ₗ[ℂ] ℂ[X], (∀ f : ℂ[X], f.natDegree ≤ D → P (f * c) = f) ∧ ∀ g, l1 (P g) ≤ (D + 1) * (2 ^ D / c.mahlerMeasure * l1 g) := by
  obtain ⟨Q, hQ⟩ := (LinearMap.mulRight ℂ c).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (mul_left_injective₀ fun h => by simp [h] at hc))
  replace hQ (f) : Q (f * c) = f := LinearMap.congr_fun hQ f
  let p : Seminorm ℂ ℂ[X] := .of (fun g => 2 ^ D / c.mahlerMeasure * l1 g) (fun f g => by grw [map_add_le_add, mul_add])
    fun a f => by rw [l1_smul]; ring
  have (k : ℕ) := Module.Dual.exists_extension_of_le_seminorm ((degreeLE ℂ D).map (.mulRight ℂ c)) ((lcoeff ℂ k ∘ₗ Q).domRestrict _) (p := p) (by
    rintro ⟨_, f, hf, rfl⟩
    change ‖(Q (f * c)).coeff k‖ ≤ 2 ^ D / c.mahlerMeasure * l1 (f * c)
    grw [hQ, coeff_le_l1, l1_le_mahler (natDegree_le_of_degree_le (mem_degreeLE.1 hf)), ← mahler_le_l1, mahlerMeasure_mul]
    exact le_of_eq (by field_simp))
  choose g eq le using this
  refine ⟨∑ k ∈ range (D + 1), monomial k ∘ₗ g k, fun f hf => ?_, fun f => ?_⟩
  · have (k : ℕ) : g k (f * c) = (Q (f * c)).coeff k := eq k ⟨_, f, mem_degreeLE.2 (degree_le_of_natDegree_le hf), rfl⟩
    simpa [this, hQ] using (f.as_sum_range' _ (Nat.lt_add_one_of_le hf)).symm
  · grw [LinearMap.sum_apply, l1.sum_le, sum_le_card_nsmul _ _ (p f) fun k _ => by simpa using le k f]
    simp; rfl

def Thin (D : ℕ) (t : ℝ) (S : Set (μ → ℂ[X])) : Prop :=
  ∃ (j : μ) (b : {i // i ≠ j} × Fin (D + 1) → μ → ℂ[X]), ∀ h ∈ S, ∃ g, l1 g ≤ t ∧ h - Pi.single j g ∈ Submodule.span ℂ (Set.range b)

variable (hS : ∀ h ∈ S, ∀ i, (h i).natDegree ≤ D)
include hS

theorem thin_of_form (φ : (μ → ℂ[X]) →ₗ[ℂ[X]] ℂ[X]) {j : μ} {c : ℂ[X]} (hφ : φ (Pi.single j 1) = c) (hc : 0 < c.mahlerMeasure)
    (small : ∀ h ∈ S, l1 (φ h) ≤ r * c.mahlerMeasure) (ht : (D + 1) * 2 ^ D * r ≤ t) : Thin D t S := by
  obtain ⟨P, eq, le⟩ := exists_division hc D
  let π : (μ → ℂ[X]) →ₗ[ℂ] μ → ℂ[X] := .id - LinearMap.single ℂ (fun _ => ℂ[X]) j ∘ₗ P ∘ₗ φ.restrictScalars ℂ
  refine ⟨j, fun x => π (Pi.single x.1.1 (X ^ x.2.1)), fun h hh => ⟨P (φ h), ?_, show π h ∈ _ from ?_⟩⟩
  · grw [le, small h hh, ← ht]
    exact le_of_eq (by field_simp)
  rw [← univ_sum_single h, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain rfl | hi := eq_or_ne i j
  · have : φ (Pi.single i (h i)) = h i * c := by rw [← hφ, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    simp [π, this, eq _ (hS h hh i)]
  rw [(h i).as_sum_range' _ (Nat.lt_add_one_of_le (hS h hh i)), ← LinearMap.single_apply ℂ, map_sum, map_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [← smul_X_eq_monomial, map_smul, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨i, hi⟩, ⟨k, mem_range.1 hk⟩), rfl⟩)

theorem exchange (hr : 0 < r) (ht : (D + 1) * 2 ^ D * 2 ^ (Fintype.card μ * D) * r ≤ t) (thick : ¬Thin D t S) (s : Finset μ) :
    ∃ H : Matrix μ μ ℂ[X], (∀ i, if i ∈ s then H i ∈ S else H i = Pi.single i 1) ∧ r ^ #s ≤ H.det.mahlerMeasure := by
  induction s using Finset.induction with
  | empty => exact ⟨1, fun i => by simp [funext_iff, one_apply, Pi.single_apply, eq_comm], by simp⟩
  | insert j s hj ih =>
    obtain ⟨H, hH, le⟩ := ih
    have deg (i k) : (H i k).natDegree ≤ D := by
      have := hH i
      split_ifs at this
      exacts [hS _ this k, by rw [this, Pi.single_apply]; split_ifs <;> simp]
    contrapose! thick
    refine thin_of_form hS (detRowAlternating.toMultilinearMap.toLinearMap H j) (j := j) (c := H.det) ?_ ((pow_pos hr _).trans_le le)
      (fun h hh => ?_) ((mul_assoc _ _ _).ge.trans ht)
    · rw [← show H j = Pi.single j 1 by simpa [hj] using hH j]
      exact congrArg det (updateRow_eq_self H j)
    have := thick (H.updateRow j h) fun i => by
      obtain rfl | hi := eq_or_ne i j
      exacts [by simpa, by simpa [hi] using hH i]
    refine (l1_le_mahler (degree_det_le (M := H.updateRow j h) (d := D) fun i k => ?_)).trans ?_
    · rw [updateRow_apply]; split_ifs; exacts [hS h hh k, deg i k]
    · grw [this, card_insert_of_notMem hj, pow_succ', le, mul_assoc]

end PCurvatureTheory.Conjugate.Frames
