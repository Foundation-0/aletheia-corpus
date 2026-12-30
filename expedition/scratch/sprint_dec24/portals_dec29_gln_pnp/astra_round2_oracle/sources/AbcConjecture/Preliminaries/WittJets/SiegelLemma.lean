module
public import AbcConjecture.Preliminaries.WittJets.Defs

@[expose] public section

noncomputable section
namespace WittJetsTheory
open MvPolynomial
open scoped Polynomial ENNReal

namespace Siegel

lemma tsum_ge (x : ℝ≥0∞) (d : ℕ) :
    ∑' s : ℕ, (if d ≤ s then x ^ s else 0) = x ^ d * (1 - x)⁻¹ := by
  have hg : Function.Injective (fun t : ℕ => t + d) := add_left_injective d
  rw [← hg.tsum_eq]
  · simp only [le_add_iff_nonneg_left, zero_le, if_true, pow_add]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_comm]
  · intro s hs
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hs
    exact ⟨s - d, Nat.sub_add_cancel hs.1⟩

open Classical in
lemma key {A : Type*} (σ : A → ℕ) (x : ℝ≥0∞) :
    ∑' s : ℕ, x ^ s * ∑' a, (if σ a ≤ s then (1:ℝ≥0∞) else 0) = (1 - x)⁻¹ * ∑' a, x ^ σ a := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  congr 1; ext a
  rw [mul_comm ((1 - x)⁻¹), ← tsum_ge x (σ a)]
  congr 1; ext s; split_ifs <;> simp

end Siegel

theorem exists_kernel {A C k : Type*} [Field k] (σ : A → ℕ) (lev : C → ℕ) {x : ℝ≥0∞} (hx0 : 0 < x)
    (hx : x < 1) (h : ∑' c, x ^ lev c < ∑' a, x ^ σ a) (M : C → A → k)
    (hM : ∀ c a, M c a ≠ 0 → lev c ≤ σ a) :
    ∃ u : A →₀ k, u ≠ 0 ∧ ∀ c, (u.sum fun a t => t * M c a) = 0 := by
  classical
  set NA : ℕ → ℝ≥0∞ := fun s => ∑' a, if σ a ≤ s then (1:ℝ≥0∞) else 0 with hNA
  set NC : ℕ → ℝ≥0∞ := fun s => ∑' c, if lev c ≤ s then (1:ℝ≥0∞) else 0 with hNC
  have h1x : (1 - x)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have h1x' : (1 - x)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx).ne'
  have hlt : ∑' s, x ^ s * NC s < ∑' s, x ^ s * NA s := by
    simp only [hNA, hNC]
    rw [Siegel.key, Siegel.key]; exact ENNReal.mul_lt_mul_right h1x h1x' h
  obtain ⟨s, hs⟩ : ∃ s, NC s < NA s := by
    by_contra hne; push Not at hne
    exact hlt.not_ge (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (hne s) _)
  have hfin : {c | (1:ℝ≥0∞) ≤ if lev c ≤ s then 1 else 0}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top (hs.trans_le le_top).ne one_ne_zero
  set Cs := hfin.toFinset with hCsdef
  have hCs : ∀ c, c ∈ Cs ↔ lev c ≤ s := by
    intro c; simp only [hCsdef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    split_ifs with hc <;> simp [hc]
  have hNCs : NC s = Cs.card := by
    simp only [hNC]
    rw [tsum_eq_sum (s := Cs)]
    · rw [Finset.sum_congr rfl (fun c hc => if_pos ((hCs c).1 hc))]; simp
    · intro c hc; rw [if_neg (fun h' => hc ((hCs c).2 h'))]
  rw [hNCs] at hs
  simp only [hNA] at hs
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hs
  obtain ⟨t, ht⟩ := hs
  rw [Finset.sum_boole] at ht
  set t' := t.filter (fun a => σ a ≤ s) with ht'
  have hcard : Cs.card < t'.card := by exact_mod_cast ht
  let ψ : (t' → k) →ₗ[k] (Cs → k) :=
    { toFun := fun v c => ∑ a : t', v a * M c a
      map_add' := by intro v w; ext c; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r v; ext c; simp [Finset.mul_sum, mul_assoc] }
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := ψ) (by simpa using hcard)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨Finsupp.embDomain (Function.Embedding.subtype (· ∈ t'))
    (Finsupp.equivFunOnFinite.symm v), ?_, ?_⟩
  · rw [Ne, Finsupp.embDomain_eq_zero]
    intro h0; apply hv0
    have := congrArg Finsupp.equivFunOnFinite h0
    rw [Equiv.apply_symm_apply] at this
    rw [this]; ext; simp
  · intro c
    rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Function.Embedding.subtype_apply]
    by_cases hc : c ∈ Cs
    · have := congrFun (LinearMap.mem_ker.1 hv) ⟨c, hc⟩
      simpa [ψ] using this
    · refine Finset.sum_eq_zero fun a _ => ?_
      have ha : σ a.1 ≤ s := (Finset.mem_filter.1 a.2).2
      have : M c a.1 = 0 := by
        by_contra hne
        exact hc ((hCs c).2 ((hM c a.1 hne).trans ha))
      simp [this]

end WittJetsTheory
