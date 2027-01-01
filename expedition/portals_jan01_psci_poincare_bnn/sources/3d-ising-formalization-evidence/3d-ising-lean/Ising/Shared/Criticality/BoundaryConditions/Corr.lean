import Ising.Shared.Criticality.BoundaryConditions.Switch
import Ising.Shared.Criticality.BoundaryConditions.Flip

/-!
# FV-ADCS, current layer: connectivity and correlations (assembly of L1, L2)

Everything here is proved from the nested switching lemma `adcsMixedWeight_switch` and the
single-bond flip `adcsMixedWeight_flip_le`, for bond sets `E_H ⊆ E_G` on an arbitrary vertex
type.

* `adcsMixedWeight_walk_le` (L2, iteration): along a walk `u → v` of `E_G` the sources of the
  second current move from `A` to `A Δ ({u} Δ {v})`, at the price of the product of the
  `tanh (J_e / 2)` over the bonds of the walk.
* `adcsProb_conn_eq` (L1): `μ(c ↔ d in ω ∩ E_H) = (Z_H(cd)/Z_H(∅)) · (Z_G(cd)/Z_G(∅))`.
* `adcsConn_of_sources_pair` (L2b, current part): a current with sources `{u, v}` connects `u`
  to `v` in its support.
* `adcs_corr_sub_le` (L2-id + L2b + L2): if every bond of `E_G \ E_H` contains the ghost `g`,
  then `(∏ tanh (J_e/2)) · (Z_G(uv)/Z_G(∅) - Z_H(uv)/Z_H(∅)) ≤ μ(u ↔ g)` for every walk
  `u → v` of `E_G`.
-/

open Finset

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- `tanh` is nonnegative on the nonnegative reals. -/
theorem adcs_tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))) (by positivity)

/-- `tanh` is positive on the positive reals. -/
theorem adcs_tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq]
  exact div_pos (sub_pos.2 (Real.exp_lt_exp.2 (by linarith))) (by positivity)

omit [DecidableEq V] in
/-- A pair of distinct points as a symmetric difference of singletons. -/
theorem adcs_pair_eq_symmDiff {a b : V} (hab : a ≠ b) :
    ({a, b} : Set V) = symmDiff {a} {b} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_symmDiff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, hab⟩
    · exact Or.inr ⟨rfl, fun h ↦ hab h.symm⟩
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h

omit [DecidableEq V] in
/-- The bonds of a walk of `E_G` lie in `E_G`. -/
theorem adcs_mem_of_mem_edges {EG : Finset (Sym2 V)} {u v : V}
    (w : (SimpleGraph.fromEdgeSet (EG : Set (Sym2 V))).Walk u v) {e : Sym2 V}
    (he : e ∈ w.edges) : e ∈ EG := by
  have h := w.edges_subset_edgeSet he
  rw [SimpleGraph.edgeSet_fromEdgeSet] at h
  exact Finset.mem_coe.1 h.1

omit [DecidableEq V] in
/-- The product of the factors `tanh (J_e / 2)` along a walk of `E_G` is nonnegative. -/
theorem adcs_walk_prod_nonneg {EG : Finset (Sym2 V)} {J : Sym2 V → ℝ} (hJ : ∀ e ∈ EG, 0 ≤ J e)
    {u v : V} (w : (SimpleGraph.fromEdgeSet (EG : Set (Sym2 V))).Walk u v) :
    0 ≤ (w.edges.map fun e ↦ Real.tanh (J e / 2)).prod := by
  refine List.prod_nonneg fun x hx ↦ ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact adcs_tanh_nonneg (div_nonneg (hJ e (adcs_mem_of_mem_edges w he)) zero_le_two)

/-- **Path flip** (L2, iteration of the single-bond flip). For a walk `w : u → v` of `E_G`,
arbitrary sources `A₁`, `A` and an increasing event `Q`,
`(∏_{e ∈ w} tanh (J_e / 2)) · W^{A₁, A}[Q] ≤ W^{A₁, A Δ ({u} Δ {v})}[Q]`. -/
theorem adcsMixedWeight_walk_le (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) (A₁ : Set V)
    (Q : Finset (Sym2 V) → Prop) (hQ : ∀ ξ ξ', ξ ⊆ ξ' → Q ξ → Q ξ') {u v : V}
    (w : (SimpleGraph.fromEdgeSet (EG : Set (Sym2 V))).Walk u v) (A : Set V) :
    (w.edges.map fun e ↦ Real.tanh (J e / 2)).prod * adcsMixedWeight EH EG J A₁ A Q ≤
      adcsMixedWeight EH EG J A₁ (symmDiff A (symmDiff {u} {v})) Q := by
  induction w generalizing A with
  | nil =>
    simp only [SimpleGraph.Walk.edges_nil, List.map_nil, List.prod_nil, one_mul, symmDiff_self,
      symmDiff_bot, le_refl]
  | @cons a b c hadj p ih =>
    have hab := (SimpleGraph.fromEdgeSet_adj _).1 hadj
    have h1 := adcsMixedWeight_flip_le EH EG J hHG hJ (Finset.mem_coe.1 hab.1) A₁ A Q hQ
    have h2 := ih (symmDiff A {a, b})
    have hset : symmDiff (symmDiff A {a, b}) (symmDiff {b} {c}) =
        symmDiff A (symmDiff ({a} : Set V) {c}) := by
      rw [adcs_pair_eq_symmDiff hab.2, symmDiff_assoc, symmDiff_assoc,
        symmDiff_symmDiff_cancel_left]
    rw [hset] at h2
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.prod_cons]
    calc Real.tanh (J s(a, b) / 2) * (p.edges.map fun e ↦ Real.tanh (J e / 2)).prod *
          adcsMixedWeight EH EG J A₁ A Q
        = (p.edges.map fun e ↦ Real.tanh (J e / 2)).prod *
            (Real.tanh (J s(a, b) / 2) * adcsMixedWeight EH EG J A₁ A Q) := by ring
      _ ≤ (p.edges.map fun e ↦ Real.tanh (J e / 2)).prod *
            adcsMixedWeight EH EG J A₁ (symmDiff A {a, b}) Q :=
          mul_le_mul_of_nonneg_left h1 (adcs_walk_prod_nonneg hJ p)
      _ ≤ _ := h2

/-- **L1** (identity). For `c ≠ d`, the probability that `c` and `d` are connected by the bonds
of the trace in `E_H` is the product of the two-point ratios of the two graphs:
`μ(c ↔_H d) = (Z_H(cd)/Z_H(∅)) · (Z_G(cd)/Z_G(∅))`. -/
theorem adcsProb_conn_eq (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hE : ∀ e ∈ EG, ¬ e.IsDiag) (hJ : ∀ e ∈ EG, 0 ≤ J e) {c d : V} (hcd : c ≠ d) :
    adcsProb EH EG J (fun ξ ↦ adcsConn (ξ ∩ EH) c d) =
      currentSum EH J {c, d} / currentSum EH J ∅ *
        (currentSum EG J {c, d} / currentSum EG J ∅) := by
  have h := adcsMixedWeight_switch EH EG J hHG hE hJ {c, d} c d hcd (fun _ ↦ True)
  rw [adcsMixedWeight_true EH EG J hHG hJ, symmDiff_self, Set.bot_eq_empty] at h
  simp only [true_and] at h
  have hH := currentSum_empty_pos EH J fun e he ↦ hJ e (hHG he)
  have hG := currentSum_empty_pos EG J hJ
  rw [adcsProb, ← h]
  field_simp

/-- **L2b** (current part). A current with sources `{u, v}` connects `u` to `v` by the bonds
of its support. -/
theorem adcsConn_of_sources_pair (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (n : E → ℕ)
    {u v : V} (h : currentSources E n = {u, v}) :
    adcsConn (adcsSupp E n) u v := by
  classical
  have h1 := even_card_sources_reachable E hE n {u, v} (by rw [h, Finset.coe_pair]) u
  rw [adcsConn, ← adcs_currentGraph_eq_fromEdgeSet]
  by_contra hn
  rw [Finset.filter_insert, ite_eq_left (SimpleGraph.Reachable.refl u), Finset.filter_singleton,
    ite_eq_right hn] at h1
  simp at h1

/-- A mixed weight is subadditive in the event; the covering of the event is only needed on the
traces of the pairs of currents with the prescribed sources. -/
theorem adcsMixedWeight_le_add_of (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) (A B : Set V) {Q Q₁ Q₂ : Finset (Sym2 V) → Prop}
    (h : ∀ p : (EH → ℕ) × (EG → ℕ), currentSources EH p.1 = A → currentSources EG p.2 = B →
      Q (adcsTrace EH EG p) → Q₁ (adcsTrace EH EG p) ∨ Q₂ (adcsTrace EH EG p)) :
    adcsMixedWeight EH EG J A B Q ≤
      adcsMixedWeight EH EG J A B Q₁ + adcsMixedWeight EH EG J A B Q₂ := by
  classical
  unfold adcsMixedWeight
  rw [← (adcs_summable_mixed EH EG J hHG hJ _).tsum_add (adcs_summable_mixed EH EG J hHG hJ _)]
  refine (adcs_summable_mixed EH EG J hHG hJ _).tsum_le_tsum (fun p ↦ ?_)
    ((adcs_summable_mixed EH EG J hHG hJ _).add (adcs_summable_mixed EH EG J hHG hJ _))
  have h0 := adcs_mixed_term_nonneg EH EG J hHG hJ p
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases hs : currentSources EH p.1 = A ∧ currentSources EG p.2 = B
  · by_cases hQ : Q (adcsTrace EH EG p)
    · rcases h p hs.1 hs.2 hQ with h1 | h2
      · simp only [hs.1, hs.2, hQ, h1, and_self, true_and, ↓reduceIte]
        split_ifs <;> linarith
      · simp only [hs.1, hs.2, hQ, h2, and_self, true_and, ↓reduceIte]
        split_ifs <;> linarith
    · simp only [hs.1, hs.2, hQ, and_false, true_and, ↓reduceIte]
      split_ifs <;> linarith
  · have hf : ∀ R : Prop, ¬ (currentSources EH p.1 = A ∧ currentSources EG p.2 = B ∧ R) :=
      fun R hR ↦ hs ⟨hR.1, hR.2.1⟩
    simp only [hf, ↓reduceIte, add_zero, le_refl]

/-- **L2** (general graph form). Let every bond of `E_G \ E_H` contain the ghost `g`, and let
`w` be a walk of `E_G` from `u` to `v ≠ u`. Then
`(∏_{e ∈ w} tanh (J_e/2)) · (Z_G(uv)/Z_G(∅) - Z_H(uv)/Z_H(∅)) ≤ μ(u ↔ g)`.

Indeed `Z_H(∅) Z_G(uv) - Z_H(uv) Z_G(∅) = W^{∅,uv}[u ↮_H v]` by the switching lemma (L2-id); a
current with sources `{u, v}` that does not connect `u` to `v` inside `E_H` connects `u` to
the ghost (L2b); and the path flip moves the sources `{u, v}` away (L2). -/
theorem adcs_corr_sub_le (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hE : ∀ e ∈ EG, ¬ e.IsDiag) (hJ : ∀ e ∈ EG, 0 ≤ J e) (g : V)
    (hg : ∀ e ∈ EG, e ∉ EH → g ∈ e) {u v : V} (huv : u ≠ v)
    (w : (SimpleGraph.fromEdgeSet (EG : Set (Sym2 V))).Walk u v) :
    (w.edges.map fun e ↦ Real.tanh (J e / 2)).prod *
        (currentSum EG J {u, v} / currentSum EG J ∅ -
          currentSum EH J {u, v} / currentSum EH J ∅) ≤
      adcsProb EH EG J (fun ξ ↦ adcsConn ξ u g) := by
  have hH := currentSum_empty_pos EH J fun e he ↦ hJ e (hHG he)
  have hG := currentSum_empty_pos EG J hJ
  have hprod := adcs_walk_prod_nonneg hJ w
  -- L2-id, first half: `W^{∅,uv}[True] = Z_H(∅) Z_G(uv)`
  have ha := adcsMixedWeight_true EH EG J hHG hJ ∅ {u, v}
  -- L2-id, second half: `Z_H(uv) Z_G(∅) = W^{∅,uv}[u ↔_H v]`
  have hb := adcsMixedWeight_switch EH EG J hHG hE hJ ∅ u v huv (fun _ ↦ True)
  rw [adcsMixedWeight_true EH EG J hHG hJ, ← Set.bot_eq_empty, bot_symmDiff] at hb
  simp only [true_and] at hb
  -- L2b: on sources `(∅, {u, v})`, either `u ↔_H v` or `u ↔ g`
  have hc : adcsMixedWeight EH EG J ∅ {u, v} (fun _ ↦ True) ≤
      adcsMixedWeight EH EG J ∅ {u, v} (fun ξ ↦ adcsConn (ξ ∩ EH) u v) +
        adcsMixedWeight EH EG J ∅ {u, v} (fun ξ ↦ adcsConn ξ u g) := by
    refine adcsMixedWeight_le_add_of EH EG J hHG hJ ∅ {u, v} fun p _ h2 _ ↦ ?_
    by_cases hn : adcsConn (adcsTrace EH EG p ∩ EH) u v
    · exact Or.inl hn
    · exact Or.inr (adcs_conn_ghost_of_not_conn (adcsSupp_subset_adcsTrace EH EG p)
        (fun e he ↦ hg e (adcsTrace_subset hHG p he))
        (adcsConn_of_sources_pair EG hE p.2 h2) hn)
  -- L2: the path flip
  have hd := adcsMixedWeight_walk_le EH EG J hHG hJ ∅ (fun ξ ↦ adcsConn ξ u g)
    (fun ξ ξ' hξ h ↦ adcsConn_mono hξ h) w {u, v}
  rw [← adcs_pair_eq_symmDiff huv, symmDiff_self, Set.bot_eq_empty] at hd
  rw [Set.bot_eq_empty] at hb
  have key : (w.edges.map fun e ↦ Real.tanh (J e / 2)).prod *
      (currentSum EH J ∅ * currentSum EG J {u, v} - currentSum EH J {u, v} * currentSum EG J ∅) ≤
      adcsMixedWeight EH EG J ∅ ∅ (fun ξ ↦ adcsConn ξ u g) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hprod) hd
    rw [← ha, hb]
    linarith
  rw [adcsProb, le_div_iff₀ (mul_pos hH hG)]
  refine le_trans (le_of_eq ?_) key
  field_simp

end Ising3D
