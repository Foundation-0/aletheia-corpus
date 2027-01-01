import Erdos1183.Rank
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order

/-! A single rank colouring works across all dimensions once each finite
range of dimensions admits a simultaneous choice. -/
namespace Erdos1183
open Filter
open scoped Topology Classical

def UniversalWords : Prop :=
  ∃ (B : ℕ) (w : ℕ → Bool), ∀ n, WordBound n w (B*(n+1))

theorem UniversalWords.linear (h : UniversalWords) : LinearWords := by
  obtain ⟨B,w,hw⟩ := h
  exact ⟨B,fun n => ⟨w,hw n⟩⟩

theorem uniform_prefixes {B : ℕ}
    (h : ∀ m, ∃ w, ∀ n ≤ m, WordBound n w (B*(n+1))) : UniversalWords := by
  choose words hw using h
  obtain ⟨w,φ,hs,hl⟩ := CompactSpace.tendsto_subseq words
  refine ⟨B,w,?_⟩
  intro n α _ _ wt a b hwt ha hb
  have ht : ∀ᶠ j in atTop, ∀ I : Finset α, words (φ j) (a+weight wt I) = w (a+weight wt I) := by
    refine eventually_all.mpr ?_
    intro I
    let v := a+weight wt I
    have hm : {w v} ∈ 𝓝 (w v) := mem_nhds_discrete.mpr rfl
    exact (tendsto_pi_nhds.mp hl v) hm
  obtain ⟨j,hj,h₁⟩ := (ht.and (eventually_ge_atTop n)).exists
  exact hw (φ j) n (h₁.trans (hs.id_le _)) α wt a b hwt ha
    (fun I hi => (hj I).trans (hb I hi))

end Erdos1183
