module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationMetric

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Fil.FilGeometry
variable {L : Type*} [RkLat L]
open ValLat

theorem exists_step_near (x : Fil L) {D : Set ℝ} (hD : Dense D) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ D, d1 (x.step a) (x.step b) < ε := by
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := (x.anti.comp_monotone (Subtype.mono_coe _)).directed_ge
  have glb := RkLat.isGLB_val_iInf dir
  rw [show ⨅ b : Iio a, x.step b = x.step a from ((x.left a).trans iInf_subtype').symm] at glb
  obtain ⟨_, ⟨b₀, rfl⟩, -, h₀⟩ := glb.exists_between (lt_add_of_pos_right _ hε)
  obtain ⟨b, hb, h₁, h₂⟩ := hD.exists_between (show b₀.1 < a from b₀.2)
  refine ⟨b, hb, ?_⟩
  have := val_mono (x.anti h₁.le)
  rw [d1_of_le (x.anti h₂.le)]
  linarith

theorem isClosed_steps {S : Set L} (hS : cl S ⊆ S) : IsClosed {x : Fil L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun x y hx lim a => ?_
  obtain ⟨k, -, conv⟩ := exists_subseq_step lim
  have mem : ∀ᵐ b, y.step b ∈ S := by
    filter_upwards [conv] with b hb
    refine hS fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hb.eventually (gt_mem_nhds hε)).exists
    exact ⟨_, hx (k n) b, by rwa [d1_comm]⟩
  refine hS fun ε hε => ?_
  obtain ⟨b, hb, near⟩ := exists_step_near y (Measure.dense_of_ae mem) a hε
  exact ⟨_, hb, near⟩

theorem isClosed_le : IsClosed {p : Fil L × Fil L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun p q hp lim => ?_
  obtain ⟨k, hk, conv₁⟩ := exists_subseq_step lim.fst_nhds
  obtain ⟨m, hm, conv₂⟩ := exists_subseq_step (lim.snd_nhds.comp hk.tendsto_atTop)
  have le : ∀ᵐ a, q.1.step a ≤ q.2.step a := by
    filter_upwards [conv₁, conv₂] with a h₁ h₂
    exact le_of_tendsto_d1 (h₁.comp hm.tendsto_atTop) h₂ (.of_forall fun n => hp (k (m n)) a)
  exact le_of_dense (Measure.dense_of_ae le) fun _ h => h

end Fil.FilGeometry
end AbcFoundations
