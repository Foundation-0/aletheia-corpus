module

public import AbcConjecture.Foundations.HarderNarasimhan.EnumeratedFibers.Laws

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.EnumeratedFibers
open HCone Hadamard HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ}

def Runs (nd : Fin k ↪ OnePoint K) (N : Finset (OnePoint K)) : Prop := ∀ v, v ∈ N ↔ v ∈ Set.range nd

def enum (N : Finset (OnePoint K)) : Fin N.card ↪ OnePoint K := N.equivFin.symm.toEmbedding.trans (.subtype _)

omit [Field K] in
theorem runs_enum (N : Finset (OnePoint K)) : Runs (enum N) N := fun v =>
  ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp [enum]⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
theorem Runs.mem (h : Runs nd N) (i : Fin k) : nd i ∈ N := (h _).2 ⟨i, rfl⟩

theorem Runs.sum_eq (h : Runs nd N) (F : OnePoint K → ℝ) : ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  have : N = Finset.univ.map nd := Finset.ext fun v => by simpa using h v
  rw [this, Finset.sum_map]

theorem Runs.image [DecidableEq (OnePoint K)] (h : Runs nd N) (r : OnePoint K ↪ OnePoint K) :
    Runs (nd.trans r) (N.image r) := fun v => by
  simp only [Finset.mem_image, h _, Set.mem_range, exists_exists_eq_and, Function.Embedding.trans_apply]

theorem Runs.exists_emb {k' : ℕ} {nd' : Fin k' ↪ OnePoint K} {N' : Finset (OnePoint K)} (h : Runs nd N)
    (h' : Runs nd' N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, nd' (e v) = nd v) ∧
      ∀ w ∉ Set.range e, nd' w ∉ N := by
  choose e he using fun v => (h' _).1 (sub (h.mem v))
  refine ⟨⟨e, fun v w hvw => nd.injective (by rw [← he, ← he, hvw])⟩, he, fun w hw hN => ?_⟩
  obtain ⟨v, hv⟩ := (h _).1 hN
  exact hw ⟨v, nd'.injective ((he v).trans hv)⟩
end Sets

variable [Infinite K] (h : Runs nd N) (z : OnePoint K → FiberFiltration M) (s : OnePoint K)
include h

theorem Runs.hFin_eq (R : ℕ) : hFin N z R s = eFin nd (fun v => z (nd v)) R s := by
  obtain ⟨e, he, onto⟩ := h.exists_emb (runs_enum N) subset_rfl
  exact eFin_emb (nd' := enum N) (y' := fun v => z (enum N v)) _ _ _ _ e he (fun v => by rw [he])
    fun w hw => (onto w hw ((runs_enum N).mem w)).elim

theorem Runs.hLev_eq (Λ : Lev K) : hLev Λ N z s = eLev Λ nd (fun v => z (nd v)) s := funext fun f => by
  classical
  have := (h.image (frobeniusRootEmbedding Λ f)).hFin_eq (fun v => Λ.Q f • z (Λ.up f v)) (Λ.root f s) (f * Λ.q ^ f)
  simp only [Function.Embedding.trans_apply, frobeniusRootEmbedding, Function.Embedding.coeFn_mk, Λ.up_root] at this
  exact congrArg ((Λ.Q f)⁻¹ • ·) this

theorem Runs.hInf_eq (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    hInf p N z s = eInf p nd (fun v => z (nd v)) s := by
  rw [hInf, h.hLev_eq, eInf]

end AbcFoundations.JetTheory.EnumeratedFibers
