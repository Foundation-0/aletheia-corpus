import Ising.Shared.Lattice.CurrentResponse.Definitions

/-!
# Random-current responses: switching with test functions (stage U1)

The switching lemma of `SwitchingLemma.lean` carries over to double-current sums weighted by a
bounded test function `F` of the total current `m = n₁ + n₂`:
`Σ_{∂n₁ = A, ∂n₂ = {u,v}} w(n₁) w(n₂) F(n₁ + n₂) = Σ_{∂n₁ = A Δ {u,v}, ∂n₂ = ∅} w w F 1[u ↔ v]`.

* `curResp_summable_weightF`: bounded test functions keep the double-current family summable.
* `curResp_weightF_eq_tsum`: the weighted sum as a sum over the total current, with the
  binomial multiplicity `2^{Σ (m_e - 1)} #{H ⊆ supp m | ∂H = B}`.
* `curResp_switch` (locked, P2-CURRENT-RESPONSE (4)).
-/

open Filter Topology Finset

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- For a bounded test function `F` of the total current, every restriction of the family
`(n₁, n₂) ↦ w(n₁) w(n₂) F(n₁ + n₂)` is summable. -/
theorem curResp_summable_weightF (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (F : (E → ℕ) → ℝ) (hF : ∃ C, ∀ m, |F m| ≤ C)
    (T : Set ((E → ℕ) × (E → ℕ))) :
    Summable (Set.indicator T (fun p : (E → ℕ) × (E → ℕ) ↦
      currentWeight E J p.1 * currentWeight E J p.2 * F (p.1 + p.2))) := by
  obtain ⟨C, hC⟩ := hF
  refine Summable.of_norm_bounded ((summable_doubleCurrent E J hJ T).mul_right C) fun p ↦ ?_
  have hw : 0 ≤ currentWeight E J p.1 * currentWeight E J p.2 :=
    mul_nonneg (currentWeight_nonneg E J hJ _) (currentWeight_nonneg E J hJ _)
  by_cases hp : p ∈ T
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (hC _) hw
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, norm_zero, zero_mul]

open Classical in
/-- The weighted double-current sum as a sum over the total current `m = n₁ + n₂`: each `m`
with `∂m = A Δ B` contributes `F(m) w(m) 2^{Σ (m_e - 1)} #{H ⊆ supp m | ∂H = B}`. -/
theorem curResp_weightF_eq_tsum (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A B : Set V) (F : (E → ℕ) → ℝ) (hF : ∃ C, ∀ m, |F m| ≤ C) :
    curResp_weightF E J A B F = ∑' m : E → ℕ,
      if currentSources E m = symmDiff A B then
        F m * (currentWeight E J m * ((2 ^ (∑ e, (m e - 1)) *
          #{H ∈ (univ.filter fun e : E ↦ 0 < m e).powerset |
            currentSources E (indCurrent E H) = B} : ℕ) : ℝ))
      else 0 := by
  unfold curResp_weightF
  set f := Set.indicator {p : (E → ℕ) × (E → ℕ) | currentSources E p.1 = A ∧
        currentSources E p.2 = B}
      (fun p ↦ currentWeight E J p.1 * currentWeight E J p.2 * F (p.1 + p.2)) with hf
  have hs : Summable fun s ↦ f (currentPairEquiv E s) :=
    (currentPairEquiv E).summable_iff.2 (curResp_summable_weightF E J hJ F hF _)
  rw [← (currentPairEquiv E).tsum_eq, hs.tsum_sigma]
  refine tsum_congr fun m ↦ ?_
  change ∑' n : ↥(Fintype.piFinset fun e : E ↦ range (m e + 1)), f (m - n, n) = _
  rw [Finset.tsum_subtype (Fintype.piFinset fun e : E ↦ range (m e + 1)) fun n ↦ f (m - n, n)]
  have hterm : ∀ n ∈ Fintype.piFinset (fun e : E ↦ range (m e + 1)), f (m - n, n) =
      if currentSources E m = symmDiff A B ∧ currentSources E n = B
      then F m * (currentWeight E J m * ((∏ e, (m e).choose (n e) : ℕ) : ℝ)) else 0 := by
    intro n hn
    have hle : n ≤ m := le_of_mem_piFinset_range hn
    have hadd := currentSources_add E (m - n) n
    rw [tsub_add_cancel_of_le hle] at hadd
    rw [hf, Set.indicator_apply]
    simp only [tsub_add_cancel_of_le hle]
    rw [currentWeight_sub_mul_eq E J m n hle]
    refine if_congr ?_ (by ring) rfl
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [hadd, h1, h2], h2⟩
    · rintro ⟨h4, h2⟩
      refine ⟨?_, h2⟩
      rw [h4, h2] at hadd
      exact (symmDiff_left_injective B hadd).symm
  rw [Finset.sum_congr rfl hterm, ← sum_choose_sources_eq]
  by_cases hQ : currentSources E m = symmDiff A B
  · simp only [hQ, true_and, ite_true]
    rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
  · simp [hQ]

open Classical in
/-- **Switching with bounded test functions (4).** For distinct `u, v` and a bounded function
`F` of the total current, `Σ_{∂n₁=A, ∂n₂={u,v}} w w F = Σ_{∂n₁=A△{u,v}, ∂n₂=∅} w w F 1[u↔v]`. -/
theorem curResp_switch (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A : Set V) {u v : V} (huv : u ≠ v) (F : (E → ℕ) → ℝ)
    (hF : ∃ C, ∀ m, |F m| ≤ C) :
    curResp_weightF E J A {u, v} F =
      curResp_weightF E J (symmDiff A {u, v}) ∅
        (fun m ↦ if (currentGraph E m).Reachable u v then F m else 0) := by
  have hF' : ∃ C, ∀ m,
      |(fun m ↦ if (currentGraph E m).Reachable u v then F m else 0) m| ≤ C := by
    obtain ⟨C, hC⟩ := hF
    refine ⟨C, fun m ↦ ?_⟩
    by_cases hR : (currentGraph E m).Reachable u v
    · simp only [hR, ↓reduceIte]
      exact hC m
    · simp only [hR, ↓reduceIte, abs_zero]
      exact (abs_nonneg _).trans (hC m)
  rw [curResp_weightF_eq_tsum E J hJ _ _ F hF, curResp_weightF_eq_tsum E J hJ _ _ _ hF']
  refine tsum_congr fun m ↦ ?_
  have h0 : symmDiff (symmDiff A {u, v}) (∅ : Set V) = symmDiff A {u, v} := symmDiff_bot _
  rw [card_filter_sources_pair E hE _ u v huv, ← currentGraph_eq_indCurrent, h0]
  by_cases hR : (currentGraph E m).Reachable u v <;>
    by_cases hS : currentSources E m = symmDiff A {u, v} <;> simp [hR, hS]

end Ising3D
