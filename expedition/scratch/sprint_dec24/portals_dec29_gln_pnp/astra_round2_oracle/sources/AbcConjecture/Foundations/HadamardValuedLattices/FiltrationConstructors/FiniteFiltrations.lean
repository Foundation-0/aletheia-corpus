module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationConstructors.TailCriterion

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace AbcFoundations.FilConstructors
open ValLat RkLat

variable {L : Type*} [RkLat L]

theorem step_le_of_dense {x y : Fil L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a ≤ y.step a) (a : ℝ) :
    x.step a ≤ y.step a := by
  refine le_step y fun b hb => ?_
  obtain ⟨d, hd, hbd, hda⟩ := hD.exists_between hb
  exact (x.anti hda.le).trans ((h d hd).trans (y.anti hbd.le))

theorem exists_step_eq_top {x : Fil L} (hx : (range x.step).Finite) : ∃ a, x.step a = ⊤ := by
  obtain ⟨a, -, hmax⟩ := Set.Finite.exists_maximalFor' x.step univ (by rwa [image_univ]) univ_nonempty
  refine ⟨a, top_le_iff.1 ?_⟩
  rw [← x.top]
  refine iSup_le fun b => ?_
  rcases le_total a b with h | h
  · exact x.anti h
  · exact hmax (mem_univ b) (x.anti h)

def lastLevel (x : Fil L) (S : L) : ℝ := sSup {b | S ≤ x.step b}

theorem isGreatest_lastLevel (x : Fil L) {a : ℝ} (ha : x.step a ≠ ⊥) :
    IsGreatest {b | x.step a ≤ x.step b} (lastLevel x (x.step a)) := by
  have bdd : BddAbove {b | x.step a ≤ x.step b} := by
    by_contra h
    refine ha (le_bot_iff.1 ?_)
    rw [← x.bot]
    refine le_iInf fun b => ?_
    obtain ⟨c, hc, hbc⟩ := not_bddAbove_iff.1 h b
    exact le_trans hc (x.anti hbc.le)
  have lub := isLUB_csSup ⟨a, le_refl (x.step a)⟩ bdd
  refine ⟨le_step x fun b hb => ?_, lub.1⟩
  obtain ⟨c, hc, hbc⟩ := (lt_isLUB_iff lub).1 hb
  exact le_trans hc (x.anti hbc.le)

theorem exists_levels {x : Fil L} (hx : (range x.step).Finite) : ∃ B : Finset ℝ, (∃ b ∈ B, x.step b = ⊤) ∧
    ∀ a, x.step a ≠ ⊥ → ∃ b ∈ B, a ≤ b ∧ x.step a ≤ x.step b := by
  obtain ⟨a₀, h₀⟩ := exists_step_eq_top hx
  refine ⟨insert a₀ (hx.toFinset.image (lastLevel x)), ⟨a₀, by simp, h₀⟩, fun a ha => ?_⟩
  have h := isGreatest_lastLevel x ha
  exact ⟨_, by simp, h.2 (le_refl (x.step a)), h.1⟩

theorem exists_chain_of_finite {x : Fil L} (hx : (range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) := by
  obtain ⟨B, ⟨b₀, hb₀, top⟩, hB⟩ := exists_levels hx
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨b₀, hb₀⟩)
  have onto {b : ℝ} (hb : b ∈ B) : ∃ i, B.orderEmbOfFin hn i = b := by
    rwa [← Finset.mem_coe, ← B.range_orderEmbOfFin hn] at hb
  refine ⟨n, B.orderEmbOfFin hn, (B.orderEmbOfFin hn).strictMono, ?_, fun a => ?_⟩
  · obtain ⟨i, rfl⟩ := onto hb₀
    exact top_le_iff.1 (top.ge.trans (x.anti ((B.orderEmbOfFin hn).monotone (Fin.zero_le i))))
  · refine le_antisymm ?_ (iSup₂_le fun i hi => x.anti hi)
    by_cases ha : x.step a = ⊥
    · exact ha.trans_le bot_le
    · obtain ⟨b, hb, hab, hle⟩ := hB a ha
      obtain ⟨i, rfl⟩ := onto hb
      exact le_iSup₂_of_le i hab hle

end AbcFoundations.FilConstructors
