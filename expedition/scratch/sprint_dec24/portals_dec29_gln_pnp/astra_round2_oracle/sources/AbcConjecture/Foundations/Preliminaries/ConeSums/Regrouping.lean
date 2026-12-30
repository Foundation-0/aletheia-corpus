module

public import AbcConjecture.Foundations.JetTheory.Rigidity
public import AbcConjecture.Foundations.Preliminaries.ConeSums.FiniteSums

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard JetTheory
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {σ τ : Type}

namespace HCone.FlatCone
variable {𝒦 : Set X} (h : FlatCone 𝒦)
include h
theorem finsetBoxSum_eq_of_inner {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hv : ∀ i ∈ t, v i ∈ 𝒦) (e : ∀ z ∈ 𝒦, ∑ i ∈ s, ip z (u i) = ∑ i ∈ t, ip z (v i)) : finsetBoxSum s u = finsetBoxSum t v :=
  h.ext (h.finsetBoxSum_mem hu) (h.finsetBoxSum_mem hv) fun z hz => by rw [h.inner_finsetBoxSum hz hu, h.inner_finsetBoxSum hz hv, e z hz]
theorem finsetBoxSum_comm {s : Finset σ} {t : Finset τ} {u : σ → τ → X} (hu : ∀ i ∈ s, ∀ k ∈ t, u i k ∈ 𝒦) :
    (finsetBoxSum s fun i => finsetBoxSum t fun k => u i k) = finsetBoxSum t fun k => finsetBoxSum s fun i => u i k := by
  refine h.finsetBoxSum_eq_of_inner (fun i hi => h.finsetBoxSum_mem (hu i hi)) (fun k hk => h.finsetBoxSum_mem fun i hi => hu i hi k hk) fun z hz => ?_
  rw [Finset.sum_congr rfl fun i hi => h.inner_finsetBoxSum hz (hu i hi),
    Finset.sum_congr rfl fun k hk => h.inner_finsetBoxSum hz fun i hi => hu i hi k hk, Finset.sum_comm]
theorem finsetBoxSum_union [DecidableEq σ] {s t : Finset σ} (hd : Disjoint s t) {u : σ → X} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) :
    finsetBoxSum (s ∪ t) u = finsetBoxSum s u ⊞₂ finsetBoxSum t u := by
  have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_left t hi)
  have ht : ∀ i ∈ t, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_right s hi)
  refine h.ext (h.finsetBoxSum_mem hu) (h.box _ (h.finsetBoxSum_mem hs) _ (h.finsetBoxSum_mem ht)) fun z hz => ?_
  rw [h.add _ (h.finsetBoxSum_mem hs) _ (h.finsetBoxSum_mem ht) _ hz, h.inner_finsetBoxSum hz hu, h.inner_finsetBoxSum hz hs, h.inner_finsetBoxSum hz ht,
    Finset.sum_union hd]
theorem finsetBoxSum_map (f : τ ↪ σ) {t : Finset τ} {u : σ → X} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    finsetBoxSum (t.map f) u = finsetBoxSum t fun i => u (f i) :=
  h.finsetBoxSum_eq_of_inner (by simpa using hu) hu fun z _ => Finset.sum_map t f fun i => ip z (u i)
theorem inner_boxF_boxF_eq_sum {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hv : ∀ i ∈ t, v i ∈ 𝒦) : ip (finsetBoxSum s u) (finsetBoxSum t v) = ∑ i ∈ s, ∑ k ∈ t, ip (u i) (v k) := by
  rw [coneInner_comm, h.inner_finsetBoxSum (h.finsetBoxSum_mem hv) hu]
  exact Finset.sum_congr rfl fun i hi => by rw [coneInner_comm, h.inner_finsetBoxSum (hu i hi) hv]
end HCone.FlatCone

namespace JetTheory
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}
theorem finsetBoxSum_const (s : Finset σ) (x : M.F) : (finsetBoxSum s fun _ => x) = (s.card : ℝ≥0) • x := by
  have flat := flat_pair x x
  have mem : x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} := ⟨1, 0, by simp⟩
  refine flat.ext (flat.finsetBoxSum_mem fun _ _ => mem) (flat.smul _ _ mem) fun z hz => ?_
  rw [flat.inner_finsetBoxSum hz fun _ _ => mem, coneInner_smul_right]
  simp
theorem finsetBoxSum_fin_two (u : Fin 2 → M.F) : finsetBoxSum Finset.univ u = u 0 ⊞₂ u 1 := by
  have flat := flat_pair (u 0) (u 1)
  have m₀ : u 0 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨1, 0, by simp⟩
  have m₁ : u 1 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨0, 1, by simp⟩
  have mem := fun (i : Fin 2) (_ : i ∈ Finset.univ) => (Fin.forall_fin_two (p := fun i => u i ∈ _)).2 ⟨m₀, m₁⟩ i
  refine flat.ext (flat.finsetBoxSum_mem mem) (flat.box _ m₀ _ m₁) fun z hz => ?_
  rw [flat.inner_finsetBoxSum hz mem, flat.add _ m₀ _ m₁ _ hz, Fin.sum_univ_two]
end JetTheory

end AbcFoundations
