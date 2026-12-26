/- Reading edition
Defines enumerations of finite node sets on the projective line, proves sum reindexing and
embedding extension lemmas, and identifies finset-indexed interpolations and fibre limits
with their enumerated versions.
-/

module
public import P.PrimeCoordinates.F.FibreLimitStructuralProperties

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FibreLimits
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}

def Enumerates (nd : Fin k ↪ OnePoint K) (N : Finset (OnePoint K)) : Prop := ∀ v, v ∈ N ↔ v ∈ Set.range nd

def finsetEnum (N : Finset (OnePoint K)) : Fin N.card ↪ OnePoint K := N.equivFin.symm.toEmbedding.trans (.subtype _)

omit [Field K] in
theorem enumerates_finsetEnum (N : Finset (OnePoint K)) : Enumerates (finsetEnum N) N := fun v =>
  ⟨fun hVMem => ⟨N.equivFin ⟨v, hVMem⟩, by simp [finsetEnum]⟩, fun ⟨i, hi⟩ => hi ▸ (N.equivFin.symm i).2⟩

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
theorem Enumerates.mem_hom_iff_intertwines (h : Enumerates nd N) (i : Fin k) : nd i ∈ N := (h _).2 ⟨i, rfl⟩

theorem Enumerates.sum_eq_sum_enum (h : Enumerates nd N) (F : OnePoint K → ℝ) : ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  rw [show N = Finset.univ.map nd from Finset.ext fun v => by simp [h v], Finset.sum_map]

theorem Enumerates.imported_height_final_tail [DecidableEq (OnePoint K)] (h : Enumerates nd N) (r : OnePoint K ↪ OnePoint K) :
    Enumerates (nd.trans r) (N.image r) := by
  intro v
  simp [h _]

theorem Enumerates.exists_embedding_of_subset {k' : ℕ} {nodeEmbedding : Fin k' ↪ OnePoint K} {N' : Finset (OnePoint K)} (h : Enumerates nd N)
    (h' : Enumerates nodeEmbedding N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, nodeEmbedding (e v) = nd v) ∧
      ∀ w ∉ Set.range e, nodeEmbedding w ∉ N := by
  have hx : ∀ v, ∃ w, nodeEmbedding w = nd v := fun v => (h' (nd v)).1 (sub (h.mem_hom_iff_intertwines v))
  choose f hf using hx
  refine ⟨⟨f, fun a b hab => nd.injective (by rw [← hf a, ← hf b, hab])⟩, hf, ?_⟩
  intro w hw hN
  obtain ⟨i, hi⟩ := (h _).1 hN
  exact hw ⟨i, nodeEmbedding.injective ((hf i).trans hi)⟩
end Sets

variable [Infinite K] (h : Enumerates nd N) (z : OnePoint K → TriBits M) (s : OnePoint K)
include h

theorem Enumerates.truncatedSupportFiber_eq_filtration (R : ℕ) : truncatedSupportFiber N z R s = chartInterp nd (fun v => z (nd v)) R s := by
  obtain ⟨e, he, hout⟩ := h.exists_embedding_of_subset (enumerates_finsetEnum N) subset_rfl
  refine (genericFiber_eq_chartInterp (finsetEnum N) (fun v => z (finsetEnum N v)) R s (chartSupportData N z R)
    (fun v => chartData_ratio_vanishes (finsetEnum N) (fun v => z (finsetEnum N v)) R v) fun _ => rfl).trans ?_
  refine chartInterp_extend_zero nd _ R s e he (fun v => by simp only [he]) fun w hw => ?_
  exact absurd ((enumerates_finsetEnum N).mem_hom_iff_intertwines w) (hout w hw)

theorem Enumerates.rescaledSupportFiber_eq_approxFibre (Λ : FrobeniusData K) : rescaledSupportFiber Λ N z s = approxFibre Λ nd (fun v => z (nd v)) s := by
  classical
  funext f
  have key := (h.imported_height_final_tail (frobIterEmbedding Λ f)).truncatedSupportFiber_eq_filtration (fun v => Λ.Q f • z (Λ.up f v)) (Λ.onePointInverseIterate f s) (f * Λ.q ^ f)
  refine congrArg (fun x => (Λ.Q f)⁻¹ • x) (key.trans (congrArg
    (fun y => chartInterp (nd.trans (frobIterEmbedding Λ f)) y (f * Λ.q ^ f) (Λ.onePointInverseIterate f s)) (funext fun v => ?_)))
  show Λ.Q f • z (Λ.up f (Λ.onePointInverseIterate f (nd v))) = Λ.Q f • z (nd v)
  rw [Λ.up_down2]

theorem Enumerates.supportFiberLimit_add_weighted (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    supportFiberLimit p N z s = fibreLimit p nd (fun v => z (nd v)) s := by
  unfold supportFiberLimit fibreLimit
  rw [h.rescaledSupportFiber_eq_approxFibre z s]

end AuxiliaryTheory.PrimeCoordinates.FibreLimits
