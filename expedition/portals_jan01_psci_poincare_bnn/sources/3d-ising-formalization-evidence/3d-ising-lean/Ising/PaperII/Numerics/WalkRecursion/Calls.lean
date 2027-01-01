import Ising.PaperII.Numerics.WalkRecursion.Lattice

/-!
# Stage SawT: the number of calls of the recursion

`evidence/compnote_2026_12_03/ANCHOR.md`, section "The algorithm". One level of the recursion
(`sawT_step`) calls its children at the neighbours `u + δ ∉ P ∪ {u}` of the current site, with
the removed set `P ∪ {u}`: the calls are indexed by self-avoiding walks. The boosts do not
influence which calls are made.

* `sawT_calls r P u`: the number of calls made by the recursion with budget `r` at `u` for the
  removed set `P`, the call itself included: a call with budget zero makes no further call, a
  call with budget `r + 1` calls each visited neighbour with budget `r`.
* `sawT_calls_le_of_nbr`: if a neighbour of `u` is removed (every call except the first one:
  the previous site of the walk), at most five neighbours are visited and
  `4 · calls + 1 ≤ 5^{r+1}`.
* `sawT_calls_le`, `sawT_calls_le_div`: for every start, `2 · calls + 1 ≤ 3 · 5^r`, i.e.
  `calls ≤ (3 · 5^r - 1)/2`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The number of calls made by the recursion with budget `r` at the site `u` for the removed
set `P`: one for the call itself and, when the budget is positive, the calls made by each
visited neighbour `u + δ ∉ P ∪ {u}` with one unit of budget less and the removed set
`P ∪ {u}`. A call with budget zero makes no further call. -/
def sawT_calls : ℕ → Finset Site → Site → ℕ
  | 0 => fun _ _ ↦ 1
  | r + 1 => fun P u ↦ 1 + (sawT_dirs.map fun δ ↦
      if u + δ ∈ insert u P then 0 else sawT_calls r (insert u P) (u + δ)).sum

/-- A call with budget zero counts for one. -/
theorem sawT_calls_zero (P : Finset Site) (u : Site) : sawT_calls 0 P u = 1 := rfl

/-- The calls of a call with positive budget. -/
theorem sawT_calls_succ (r : ℕ) (P : Finset Site) (u : Site) :
    sawT_calls (r + 1) P u = 1 + (sawT_dirs.map fun δ ↦
      if u + δ ∈ insert u P then 0 else sawT_calls r (insert u P) (u + δ)).sum := rfl

/-- A sum over the six steps of terms bounded by `c` is at most `6 c`. -/
theorem sawT_dirs_sum_le (g : Site → ℕ) (c : ℕ) (hg : ∀ δ ∈ sawT_dirs, g δ ≤ c) :
    (sawT_dirs.map g).sum ≤ 6 * c := by
  simp only [sawT_dirs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hg
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg
  simp only [sawT_dirs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- A sum over the six steps of terms bounded by `c`, one of which vanishes, is at most
`5 c`. -/
theorem sawT_dirs_sum_le_of_zero (g : Site → ℕ) (c : ℕ) (hg : ∀ δ ∈ sawT_dirs, g δ ≤ c)
    (δ₀ : Site) (h0 : δ₀ ∈ sawT_dirs) (hz : g δ₀ = 0) : (sawT_dirs.map g).sum ≤ 5 * c := by
  simp only [sawT_dirs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hg h0
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg
  simp only [sawT_dirs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **Calls after the first step.** If a neighbour of `u` is removed, at most five neighbours
are visited at every level and the number of calls satisfies `4 · calls + 1 ≤ 5^{r+1}`, i.e.
`calls ≤ 1 + 5 + ⋯ + 5^r`. -/
theorem sawT_calls_le_of_nbr (r : ℕ) :
    ∀ (P : Finset Site) (u : Site), (∃ δ ∈ sawT_dirs, u + δ ∈ P) →
      4 * sawT_calls r P u + 1 ≤ 5 ^ (r + 1) := by
  induction r with
  | zero =>
    intro P u _
    rw [sawT_calls_zero]
    norm_num
  | succ r ih =>
    rintro P u ⟨δ₀, hδ₀, hmem⟩
    have hg : ∀ δ ∈ sawT_dirs,
        (if u + δ ∈ insert u P then 0 else sawT_calls r (insert u P) (u + δ)) ≤
          (5 ^ (r + 1) - 1) / 4 := by
      intro δ hδ
      by_cases h : u + δ ∈ insert u P
      · simp only [h, ↓reduceIte, Nat.zero_le]
      · have h1 := ih (insert u P) (u + δ)
          ⟨-δ, sawT_neg_mem_dirs hδ, by rw [add_neg_cancel_right]; exact Finset.mem_insert_self u P⟩
        simp only [h, ↓reduceIte]
        omega
    have hz : (if u + δ₀ ∈ insert u P then 0 else sawT_calls r (insert u P) (u + δ₀)) = 0 := by
      simp only [Finset.mem_insert_of_mem hmem, ↓reduceIte]
    have hsum := sawT_dirs_sum_le_of_zero _ _ hg δ₀ hδ₀ hz
    have h5 : 5 ^ (r + 1 + 1) = 5 * 5 ^ (r + 1) := by ring
    have hpos : 1 ≤ 5 ^ (r + 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [sawT_calls_succ, h5]
    omega

/-- **The number of calls.** For every budget `r`, removed set `P` and site `u`:
`2 · calls + 1 ≤ 3 · 5^r`. The first call visits at most six neighbours, every later call at
most five. -/
theorem sawT_calls_le (r : ℕ) (P : Finset Site) (u : Site) :
    2 * sawT_calls r P u + 1 ≤ 3 * 5 ^ r := by
  cases r with
  | zero =>
    rw [sawT_calls_zero]
    norm_num
  | succ r =>
    have hg : ∀ δ ∈ sawT_dirs,
        (if u + δ ∈ insert u P then 0 else sawT_calls r (insert u P) (u + δ)) ≤
          (5 ^ (r + 1) - 1) / 4 := by
      intro δ hδ
      by_cases h : u + δ ∈ insert u P
      · simp only [h, ↓reduceIte, Nat.zero_le]
      · have h1 := sawT_calls_le_of_nbr r (insert u P) (u + δ)
          ⟨-δ, sawT_neg_mem_dirs hδ, by rw [add_neg_cancel_right]; exact Finset.mem_insert_self u P⟩
        simp only [h, ↓reduceIte]
        omega
    have hsum := sawT_dirs_sum_le _ _ hg
    have hpos : 1 ≤ 5 ^ (r + 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [sawT_calls_succ]
    omega

/-- **The number of calls, closed form.** The recursion with budget `r` makes at most
`(3 · 5^r - 1)/2` calls, whatever the start (in particular from the origin with nothing
removed). -/
theorem sawT_calls_le_div (r : ℕ) (P : Finset Site) (u : Site) :
    sawT_calls r P u ≤ (3 * 5 ^ r - 1) / 2 := by
  have h := sawT_calls_le r P u
  omega

end

end Ising3D
