import Ising.Shared.Lattice.SiteInsertion.Trace

/-!
# Site insertion, stage S2: the lexicographic site telescope

Adding the sites of a finite region `Λ` one at a time in lexicographic order, the site added
last is the lexicographic maximum, so none of its successors is present and the one-site trace
applies. Hence, for every finite region,

`Z_Λ = ∏_{y ∈ Λ} q(Λ_{<y}, y)`, `Λ_{<y} = {x ∈ Λ : x <_lex y}`

(`siteIns_telescope`). The lexicographic order is transported to the linear order of
`ℤ ×ₗ ℤ ×ₗ ℤ` by the key `siteIns_key`, and the induction is `Finset.induction_on_max_value`.
-/

open Filter Topology

namespace Ising3D

/-- The lexicographic key `(x₀, x₁, x₂) ∈ ℤ ×ₗ ℤ ×ₗ ℤ` of a site. -/
def siteIns_key (x : Site) : ℤ ×ₗ ℤ ×ₗ ℤ := toLex (x 0, toLex (x 1, x 2))

/-- The key is strictly increasing exactly along the lexicographic order of sites. -/
theorem siteIns_key_lt_iff (x y : Site) :
    siteIns_key x < siteIns_key y ↔ siteIns_lexLt x y := by
  simp only [siteIns_key, siteIns_lexLt, Prod.Lex.toLex_lt_toLex]

/-- A site whose key is at most the key of a different site lies lexicographically below it. -/
theorem siteIns_lexLt_of_key_le {x a : Site} (h : siteIns_key x ≤ siteIns_key a)
    (hne : x ≠ a) : siteIns_lexLt x a := by
  rcases siteIns_lexLt_trichotomy x a with h1 | h1 | h1
  · exact h1
  · exact absurd h1 hne
  · exact absurd ((siteIns_key_lt_iff a x).2 h1) (not_lt.2 h)

/-- The partition function of the empty region is `1`. -/
theorem siteIns_partitionFn_empty (K : Fin 3 → ℝ) (h : ℝ) : partitionFn ∅ K h = 1 := by
  simp [partitionFn, boltzmann, bonds]

/-- **The lexicographic site telescope.** For every finite region `Λ`,
`Z_Λ = ∏_{y ∈ Λ} q(Λ_{<y}, y)`, where `Λ_{<y}` is the set of sites of `Λ` lexicographically
below `y` and `q` is the site factor of the one-site trace. -/
theorem siteIns_telescope (Λ : Finset Site) (K : ℝ) :
    partitionFn Λ (fun _ ↦ K) 0 =
      ∏ y ∈ Λ, siteIns_q (Λ.filter fun x ↦ siteIns_lexLt x y) y K := by
  refine Finset.induction_on_max_value siteIns_key Λ ?_ ?_
  · rw [siteIns_partitionFn_empty, Finset.prod_empty]
  · intro a s ha hmax ih
    have hlt : ∀ x ∈ s, siteIns_lexLt x a := fun x hx ↦
      siteIns_lexLt_of_key_le (hmax x hx) (ne_of_mem_of_not_mem hx ha)
    have hsucc : ∀ d : Fin 3, a + unitVec d ∉ s := fun d hd ↦
      siteIns_lexLt_asymm (hlt _ hd) (siteIns_lexLt_add_unitVec a d)
    have hfa : (insert a s).filter (fun x ↦ siteIns_lexLt x a) = s := by
      rw [Finset.filter_insert]
      simp only [siteIns_lexLt_irrefl a, ↓reduceIte]
      exact Finset.filter_true_of_mem hlt
    have hfy : ∀ y ∈ s, (insert a s).filter (fun x ↦ siteIns_lexLt x y) =
        s.filter (fun x ↦ siteIns_lexLt x y) := by
      intro y hy
      rw [Finset.filter_insert]
      simp only [siteIns_lexLt_asymm (hlt y hy), ↓reduceIte]
    have hprod : ∏ y ∈ s, siteIns_q ((insert a s).filter fun x ↦ siteIns_lexLt x y) y K =
        ∏ y ∈ s, siteIns_q (s.filter fun x ↦ siteIns_lexLt x y) y K :=
      Finset.prod_congr rfl fun y hy ↦ by rw [hfy y hy]
    rw [siteIns_partitionFn_insert s a ha hsucc K, Finset.prod_insert ha, hfa, hprod, ih,
      mul_comm]

end Ising3D
