import Conjectures.GrekosTypicalOrder.LogIx
import Conjectures.GrekosTypicalOrder.PairCount

/-!
# Finite richness

`PairCnt V k i j s` counts the unordered pairs `{u, s - u}` in `V` (`u < s - u`) with `u ≡ i`
and `s - u ≡ j` modulo `k`.  `Rich V m d Ks lo hi Ex f` says that for every modulus `k ∈ Ks`,
all residues `i, j < k`, and every sum `s ∈ [lo, hi]` outside the finite exceptional list `Ex`
with `s ≡ 2d (mod m)` and `s ≡ i + j (mod k)`, there are at least `f s` such pairs.  This is the
finite-window form of the richness of `lower.md`.

* `rich_window`: a full residue-class window is rich.
* `thin_rich`: thinning a rich set (single-vertex deletions, forbidden sums and differences)
  keeps it rich, with `f s` replaced by `(f s - 2|Del| - |Ds|) / Gf Δ s`.
-/

namespace GrekosTypicalOrder

open Finset Classical

def PairCnt (V : Finset ℕ) (k i j s : ℕ) : ℕ :=
  (V.filter (fun u => u ≡ i [MOD k] ∧ s - u ∈ V ∧ s - u ≡ j [MOD k] ∧ u < s - u)).card

def Rich (V : Finset ℕ) (ok : ℕ → ℕ → ℕ → ℕ → Prop) (lo hi : ℕ) (Ex : Finset ℕ)
    (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ k, ∀ i < k, ∀ j < k, ∀ s, lo ≤ s → s ≤ hi → s ∉ Ex → ok k i j s →
    s ≡ i + j [MOD k] → f k s ≤ PairCnt V k i j s

/-- The usual admissibility predicate: modulus `k ∈ Ks`, sum in class `2d` mod `m`. -/
def okC (Ks : Finset ℕ) (m d : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop :=
  fun k _ _ s => k ∈ Ks ∧ s ≡ 2 * d [MOD m]

theorem Rich.mono {V V' : Finset ℕ} {ok ok' : ℕ → ℕ → ℕ → ℕ → Prop} {lo hi lo' hi' : ℕ}
    {Ex Ex' : Finset ℕ} {f g : ℕ → ℕ → ℕ} (h : Rich V ok lo hi Ex f)
    (hV : V ⊆ V') (hok : ∀ k i j s, ok' k i j s → ok k i j s)
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) (hEx : Ex ⊆ Ex') (hfg : ∀ k s, g k s ≤ f k s) :
    Rich V' ok' lo' hi' Ex' g := by
  intro k i hi_ j hj s h1 h2 h3 h4 h5
  refine (hfg k s).trans ((h k i hi_ j hj s (hlo.trans h1) (h2.trans hhi)
      (fun hs => h3 (hEx hs)) (hok k i j s h4) h5).trans ?_)
  apply card_le_card
  intro u hu
  simp only [mem_filter] at hu ⊢
  exact ⟨hV hu.1, hu.2.1, hV hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩

/-- A full class window is rich. -/
theorem rich_window {m : ℕ} (hm : 0 < m) (d J Y : ℕ) (Ks : Finset ℕ) (B : ℕ)
    (hKs : ∀ k ∈ Ks, 0 < k ∧ Nat.Coprime m k ∧ m * k ≤ B) :
    Rich ((Ico J (Y + 1)).filter (fun x => x ≡ d [MOD m])) (okC Ks m d) (2 * J) (Y + J) ∅
      (fun _ s => ((s + 1) / 2 - J) / B) := by
  intro k i hi j hj s h1 h2 _ ⟨hk, hs1⟩ hs2
  obtain ⟨hk0, hcop, hB⟩ := hKs k hk
  set L := ((s + 1) / 2 - J) / (m * k) with hL
  have hfB : ((s + 1) / 2 - J) / B ≤ L := Nat.div_le_div_left hB (Nat.mul_pos hm hk0)
  refine hfB.trans ?_
  have hc := le_card_pairs_class hm hk0 hcop d i J L
  refine hc.trans (card_le_card ?_)
  intro u hu
  simp only [mem_filter, mem_Ico] at hu ⊢
  obtain ⟨⟨hu1, hu2⟩, hu3, hu4⟩ := hu
  have hlm : L * (m * k) ≤ (s + 1) / 2 - J := Nat.div_mul_le_self _ _
  have hu5 : 2 * u < s := by omega
  have hmod : s - u ≡ d [MOD m] := by
    have e1 : s - u + u ≡ 2 * d [MOD m] := by rw [show s - u + u = s by omega]; exact hs1
    have e2 : s - u + u ≡ d + d [MOD m] := by rw [← two_mul]; exact e1
    exact Nat.ModEq.add_right_cancel hu3 e2
  have hmodk : s - u ≡ j [MOD k] := by
    have e1 : s - u + u ≡ i + j [MOD k] := by rw [show s - u + u = s by omega]; exact hs2
    have e2 : s - u + u ≡ j + i [MOD k] := by rw [add_comm j i]; exact e1
    exact Nat.ModEq.add_right_cancel hu4 e2
  refine ⟨⟨⟨hu1, by omega⟩, hu3⟩, hu4, ⟨⟨by omega, by omega⟩, hmod⟩, hmodk, by omega⟩

end GrekosTypicalOrder
