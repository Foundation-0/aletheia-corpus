import Erdos1183.PrefixShift
import Erdos1183.UniformPrefixes

/-! Turn each finite interval certificate into a single infinite
word, with all initial segments satisfying the ideal estimate. -/
namespace Erdos1183.Tree
open Finset Filter
open scoped Classical BigOperators

variable {N m j B : ℕ} {f : ℕ → ℝ} {w : ℕ → Bool} {H K : ℝ}

theorem one_word (hH : 0 ≤ H) (hK : 0 ≤ K)
    (h : ∀ N : ℕ, GoodWord N H K 64) : UniversalWords := by
  obtain ⟨B,hb⟩ := exists_nat_gt (H+5*K+2*K*128)
  apply uniform_prefixes (B := B)
  intro m
  obtain ⟨w,f,hf,ht,hc⟩ := h (2*m+1)
  obtain ⟨j,hj,ha⟩ := balanced_origin m hf ht
  exact ⟨fun z => w (j+z),fun n hn =>
    hc.prefix hf hH hK hb.le (by omega : j+n ≤ 2*m+1) (ha n hn)⟩

end Erdos1183.Tree
