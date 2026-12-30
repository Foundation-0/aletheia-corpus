import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.LinearAlgebra
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Lattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z Module

noncomputable section

variable {l : ℂ} (Λ : Lat l)

theorem blk_lo {i : Fin 4} (hi : (i : ℕ) < 2) : Λ.blk i = Λ.L1 := by
  simp [Lat.blk, hi]

theorem blk_hi {i : Fin 4} (hi : ¬ (i : ℕ) < 2) : Λ.blk i = Λ.L2 := by
  simp [Lat.blk, hi]

theorem single_mem_Lam (j : Fin 4) {t : ℂ} (ht : t ∈ (Λ.blk j).lattice) :
    Pi.single j t ∈ Λ.Lam := by
  rw [Lat.Lam, AddSubgroup.mem_pi]
  intro i _
  by_cases hij : i = j
  · subst hij; simpa using ht
  · simp [hij]

theorem coord_mem_lattice_of_mem_coordinateSublattice {J : Finset (Fin 4)} {x : Fin 4 → ℂ} (hx : x ∈ CoordinateSublattice Λ J) (i : Fin 4) :
    x i ∈ (Λ.blk i).lattice := by
  have h1 : x ∈ Λ.Lam := (AddSubgroup.mem_inf.mp hx).1
  rw [Lat.Lam, AddSubgroup.mem_pi] at h1
  exact h1 i (Set.mem_univ i)

theorem det_ne (hN : Λ.N ≠ 0) : (Λ.M.det : ℂ) ≠ 0 := by
  have : Λ.M.det ≠ 0 := fun h => hN (by simp [Lat.N, h])
  exact_mod_cast this

theorem graphMatrix_toLin_apply (u : Fin 2 → ℂ) :
    Matrix.toLin' Λ.Mw u = ![(Λ.M 0 0 : ℂ) * u 0 + (Λ.M 0 1 : ℂ) * u 1,
      (Λ.M 1 0 : ℂ) * u 0 + (Λ.M 1 1 : ℂ) * u 1, u 0, u 1] := by
  funext k
  fin_cases k <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Lat.Mw, Fin.sum_univ_two]

theorem m_le_K (m K s : ℕ) (hs : 1 ≤ s) (h : m * (K ^ 2 + 1) ^ s ≤ K ^ 3) : m ≤ K := by
  have h1 : K ^ 2 + 1 ≤ (K ^ 2 + 1) ^ s := Nat.le_self_pow (by omega) _
  have h2 : m * (K ^ 2 + 1) ≤ K ^ 3 := le_trans (Nat.mul_le_mul_left _ h1) h
  by_contra hc
  push Not at hc
  have : (K + 1) * (K ^ 2 + 1) ≤ m * (K ^ 2 + 1) := Nat.mul_le_mul_right _ hc
  nlinarith

theorem case_line (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (v : Fin 4 → ℂ) (hv0 : v ≠ 0) (hvW : v ∈ Λ.GraphSubspace) (K : ℕ)
    (H : ∀ (J : Finset (Fin 4)) (h : IsCompl (cS J) (ℂ ∙ v)) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.Lam, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ CoordinateSublattice Λ J → γ = γ') →
        Γ.card * (K ^ 2 + 1) ^ sig Λ h ≤ K ^ J.card) :
    Λ.N ≤ K ^ 2 := by
  classical
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  let f : Fin 4 → ℝ := fun k => if (k : ℕ) < 2 then ‖v k‖ ^ 2 else (Λ.N : ℝ) * ‖v k‖ ^ 2
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ f ⟨0, Finset.mem_univ 0⟩
  have hf0 : ∀ k, f k = 0 → v k = 0 := by
    intro k hk
    simp only [f] at hk
    split_ifs at hk
    · simpa using hk
    · have : ‖v k‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp hk with h | h
        · linarith
        · exact h
      simpa using this
  have hfnn : ∀ k, 0 ≤ f k := fun k => by
    simp only [f]; split_ifs <;> positivity
  have hvj : v j ≠ 0 := by
    intro hvj
    apply hv0
    funext k
    apply hf0
    have h1 := hj k (Finset.mem_univ k)
    have h2 : f j = 0 := by simp [f, hvj]
    linarith [hfnn k]
  set J := Finset.univ.erase j with hJ
  have hjJ : j ∉ J := Finset.notMem_erase j _
  have hmemJ : ∀ y : Fin 4 → ℂ, y j = 0 → y ∈ cS J := by
    intro y hy k hk
    have : k = j := by
      by_contra hkj
      exact hk (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
    rw [this, hy]
  have hc : IsCompl (cS J) (ℂ ∙ v) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxv
      have : a * v j = 0 := by simpa using hx j hjJ
      rcases mul_eq_zero.mp this with h | h
      · rw [h, zero_smul]
      · exact absurd h hvj
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr ⟨x - (x j / v j) • v, hmemJ _ ?_, (x j / v j) • v,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v), by abel⟩
      simp [hvj]
  have hproj : ∀ x, proj hc x = x - (x j / v j) • v := by
    intro x
    apply proj_eq_of hc (hmemJ _ (by simp [hvj]))
    rw [sub_sub_cancel]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  have hWV : ¬ Λ.GraphSubspace ≤ ℂ ∙ v := by
    intro hle
    have := Submodule.finrank_mono hle
    rw [finrank_W, finrank_span_singleton hv0] at this
    omega
  have hs := sig_pos Λ hc hWV
  have hJc : J.card = 3 := by
    rw [hJ, Finset.card_erase_of_mem (Finset.mem_univ j)]; rfl
  obtain ⟨m, hm1, hmR, hmk⟩ := expo Λ hc _ _ (Nat.one_le_pow _ _ (by omega)) (H J hc)
  rw [hJc] at hmR
  have hmK := m_le_K m K _ hs hmR
  obtain ⟨u, hu⟩ := hvW
  rw [graphMatrix_toLin_apply] at hu
  have ev0 : v 0 = (Λ.M 0 0 : ℂ) * u 0 + (Λ.M 0 1 : ℂ) * u 1 := by rw [← hu]; rfl
  have ev1 : v 1 = (Λ.M 1 0 : ℂ) * u 0 + (Λ.M 1 1 : ℂ) * u 1 := by rw [← hu]; rfl
  have ev2 : v 2 = u 0 := by rw [← hu]; rfl
  have ev3 : v 3 = u 1 := by rw [← hu]; rfl
  have hdet := det_ne Λ hN
  have hother : ∃ i : Fin 4, ((i : ℕ) < 2 ↔ ¬ (j : ℕ) < 2) ∧ v i ≠ 0 := by
    by_cases hjlo : (j : ℕ) < 2
    · by_contra hno
      push Not at hno
      have h2 : v 2 = 0 := hno 2 (by simp <;> omega)
      have h3 : v 3 = 0 := hno 3 (by simp <;> omega)
      apply hv0
      rw [ev2] at h2
      rw [ev3] at h3
      funext k
      fin_cases k
      · simp [ev0, h2, h3]
      · simp [ev1, h2, h3]
      · simp [ev2, h2]
      · simp [ev3, h3]
    · by_contra hno
      push Not at hno
      have h0 : v 0 = 0 := hno 0 (by simp <;> omega)
      have h1 : v 1 = 0 := hno 1 (by simp <;> omega)
      apply hv0
      rw [ev0] at h0
      rw [ev1] at h1
      rw [Matrix.det_fin_two] at hdet
      push_cast at hdet
      have hu0 : u 0 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * u 0 = 0 := by
          linear_combination (Λ.M 1 1 : ℂ) * h0 - (Λ.M 0 1 : ℂ) * h1
        exact (mul_eq_zero.mp this).resolve_left hdet
      have hu1 : u 1 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * u 1 = 0 := by
          linear_combination (Λ.M 0 0 : ℂ) * h1 - (Λ.M 1 0 : ℂ) * h0
        exact (mul_eq_zero.mp this).resolve_left hdet
      funext k
      fin_cases k
      · simp [ev0, hu0, hu1]
      · simp [ev1, hu0, hu1]
      · simp [ev2, hu0]
      · simp [ev3, hu1]
  obtain ⟨i, hib, hvi⟩ := hother
  have hij : i ≠ j := by
    rintro rfl
    tauto
  have hβ : ∀ t ∈ (Λ.blk j).lattice, ((m : ℂ) * v i / v j) * t ∈ (Λ.blk i).lattice := by
    intro t ht
    have := coord_mem_lattice_of_mem_coordinateSublattice Λ (hmk _ (single_mem_Lam Λ j ht)) i
    rw [hproj] at this
    have e : (((m : ℂ) • ((Pi.single j t : Fin 4 → ℂ) - ((Pi.single j t : Fin 4 → ℂ) j / v j) • v) :
        Fin 4 → ℂ) i) =
        -(((m : ℂ) * v i / v j) * t) := by
      simp [Pi.single_apply, hij]
      ring
    rw [e] at this
    simpa using (Λ.blk i).lattice.neg_mem this
  have hne : ((m : ℂ) * v i / v j) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero (mul_ne_zero this hvi) hvj
  have hfi := hj i (Finset.mem_univ i)
  have hmm : m ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hmK 2
  by_cases hjlo : (j : ℕ) < 2
  · have hilo : ¬ (i : ℕ) < 2 := fun h => (hib.mp h) hjlo
    rw [blk_lo Λ hjlo, blk_hi Λ hilo] at hβ
    obtain ⟨k, hk⟩ := fact1 Λ hN hE _ hβ
    have hk0 : k ≠ 0 := by rintro rfl; exact hne (by rw [hk]; simp)
    simp only [f, if_pos hjlo, if_neg hilo] at hfi
    exact le_trans (bound1 m Λ.N k _ _ hvj hk.symm hk0 hfi) hmm
  · have hilo : (i : ℕ) < 2 := hib.mpr hjlo
    rw [blk_hi Λ hjlo, blk_lo Λ hilo] at hβ
    obtain ⟨k, hk, hNk⟩ := fact2 Λ hE _ hβ
    have hk0 : k ≠ 0 := by rintro rfl; exact hne (by rw [hk]; simp)
    simp only [f, if_neg hjlo, if_pos hilo] at hfi
    exact le_trans (bound2 m Λ.N k _ _ hvj hk.symm hk0 hNk (Nat.one_le_iff_ne_zero.mpr hN) hfi) hmm

end

end IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor

namespace IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z Module

noncomputable section

variable {l : ℂ} (Λ : Lat l)

theorem dual_single (ℓ : Module.Dual ℂ (Fin 4 → ℂ)) (k : Fin 4) (t : ℂ) :
    ℓ (Pi.single k t) = t * ℓ (Pi.single k 1) := by
  have : (Pi.single k t : Fin 4 → ℂ) = t • Pi.single k 1 := by
    funext i
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  rw [this, map_smul, smul_eq_mul]

theorem dual_apply (ℓ : Module.Dual ℂ (Fin 4 → ℂ)) (x : Fin 4 → ℂ) :
    ℓ x = ∑ k, x k * ℓ (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => dual_single ℓ k (x k)

theorem case_hyp (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (ℓ : Module.Dual ℂ (Fin 4 → ℂ)) (hℓ : ℓ ≠ 0) (hW : Λ.GraphSubspace ≤ LinearMap.ker ℓ) (K : ℕ)
    (H : ∀ (J : Finset (Fin 4)) (h : IsCompl (cS J) (LinearMap.ker ℓ)) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.Lam, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ CoordinateSublattice Λ J → γ = γ') →
        Γ.card * (K ^ 2 + 1) ^ sig Λ h ≤ K ^ J.card) :
    Λ.N ≤ K ^ 2 := by
  classical
  set c : Fin 4 → ℂ := fun k => ℓ (Pi.single k 1) with hcdef
  have hℓx : ∀ x, ℓ x = ∑ k, x k * c k := dual_apply ℓ
  let g : Fin 4 → ℝ := fun k => if (k : ℕ) < 2 then (Λ.N : ℝ) * ‖c k‖ ^ 2 else ‖c k‖ ^ 2
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ g ⟨0, Finset.mem_univ 0⟩
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hg0 : ∀ k, g k = 0 → c k = 0 := by
    intro k hk
    simp only [g] at hk
    split_ifs at hk
    · have : ‖c k‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp hk with h | h
        · linarith
        · exact h
      simpa using this
    · simpa using hk
  have hgnn : ∀ k, 0 ≤ g k := fun k => by
    simp only [g]; split_ifs <;> positivity
  have hci : c i ≠ 0 := by
    intro hci
    apply hℓ
    refine LinearMap.ext fun x => ?_
    rw [hℓx]
    simp only [LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 := hi k (Finset.mem_univ k)
    have h2 : g i = 0 := by simp [g, hci]
    rw [hg0 k (by linarith [hgnn k]), mul_zero]
  have hw1 := hW (LinearMap.mem_range_self (Matrix.toLin' Λ.Mw) ![1, 0])
  have hw2 := hW (LinearMap.mem_range_self (Matrix.toLin' Λ.Mw) ![0, 1])
  rw [LinearMap.mem_ker, hℓx, graphMatrix_toLin_apply] at hw1 hw2
  simp [Fin.sum_univ_four] at hw1 hw2
  have hdet := det_ne Λ hN
  rw [Matrix.det_fin_two] at hdet
  push_cast at hdet
  have hother : ∃ j : Fin 4, ((j : ℕ) < 2 ↔ ¬ (i : ℕ) < 2) ∧ c j ≠ 0 := by
    by_cases hilo : (i : ℕ) < 2
    · by_contra hno
      push Not at hno
      have h2 : c 2 = 0 := hno 2 (by simp <;> omega)
      have h3 : c 3 = 0 := hno 3 (by simp <;> omega)
      rw [h2] at hw1
      rw [h3] at hw2
      have hc0 : c 0 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * c 0 = 0 := by
          linear_combination (Λ.M 1 1 : ℂ) * hw1 - (Λ.M 1 0 : ℂ) * hw2
        exact (mul_eq_zero.mp this).resolve_left hdet
      have hc1 : c 1 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * c 1 = 0 := by
          linear_combination (Λ.M 0 0 : ℂ) * hw2 - (Λ.M 0 1 : ℂ) * hw1
        exact (mul_eq_zero.mp this).resolve_left hdet
      apply hci
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact hc0
      · exact hc1
    · by_contra hno
      push Not at hno
      have h0 : c 0 = 0 := hno 0 (by simp <;> omega)
      have h1 : c 1 = 0 := hno 1 (by simp <;> omega)
      rw [h0, h1] at hw1 hw2
      simp at hw1 hw2
      apply hci
      have : i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl
      · exact hw1
      · exact hw2
  obtain ⟨j, hjb, hcj⟩ := hother
  have hij : j ≠ i := by
    rintro rfl
    tauto
  set J : Finset (Fin 4) := {i} with hJ
  have hmemJ : ∀ y : Fin 4 → ℂ, (∀ k, k ≠ i → y k = 0) → y ∈ cS J := by
    intro y hy k hk
    exact hy k (by simpa [hJ] using hk)
  have hsing : ∀ x : Fin 4 → ℂ, x ∈ cS J → ℓ x = x i * c i := by
    intro x hx
    rw [hℓx, Finset.sum_eq_single i]
    · intro k _ hki
      rw [hx k (by simpa [hJ] using hki), zero_mul]
    · simp
  have hc : IsCompl (cS J) (LinearMap.ker ℓ) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxk
      rw [LinearMap.mem_ker, hsing x hx] at hxk
      have hxi : x i = 0 := (mul_eq_zero.mp hxk).resolve_right hci
      funext k
      by_cases hki : k = i
      · rw [hki, hxi]; rfl
      · exact hx k (by simpa [hJ] using hki)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr ⟨(ℓ x / c i) • Pi.single i 1, hmemJ _ ?_,
        x - (ℓ x / c i) • Pi.single i 1, ?_, by abel⟩
      · intro k hk; simp [hk]
      · rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
        simp only [c] at hci ⊢
        field_simp
        ring
  have hproj : ∀ x, proj hc x = (ℓ x / c i) • Pi.single i 1 := by
    intro x
    apply proj_eq_of hc (hmemJ _ (fun k hk => by simp [hk]))
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
    simp only [c] at hci ⊢
    field_simp
    ring
  have hs := sig_zero Λ hc hW
  obtain ⟨m, hm1, hmR, hmk⟩ := expo Λ hc _ _ (Nat.one_le_pow _ _ (by omega)) (H J hc)
  rw [hs, pow_zero, mul_one, hJ, Finset.card_singleton, pow_one] at hmR
  have hβ : ∀ t ∈ (Λ.blk j).lattice, ((m : ℂ) * c j / c i) * t ∈ (Λ.blk i).lattice := by
    intro t ht
    have := coord_mem_lattice_of_mem_coordinateSublattice Λ (hmk _ (single_mem_Lam Λ j ht)) i
    rw [hproj, dual_single] at this
    have e : (((m : ℂ) • ((t * ℓ (Pi.single j 1) / c i) • (Pi.single i 1 : Fin 4 → ℂ)) :
        Fin 4 → ℂ) i) = ((m : ℂ) * c j / c i) * t := by
      simp [c]
      ring
    rwa [e] at this
  have hne : ((m : ℂ) * c j / c i) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero (mul_ne_zero this hcj) hci
  have hgj := hi j (Finset.mem_univ j)
  have hmm : m ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hmR 2
  by_cases hilo : (i : ℕ) < 2
  · have hjlo : ¬ (j : ℕ) < 2 := fun h => (hjb.mp h) hilo
    rw [blk_hi Λ hjlo, blk_lo Λ hilo] at hβ
    obtain ⟨k, hk, hNk⟩ := fact2 Λ hE _ hβ
    have hk0 : k ≠ 0 := by rintro rfl; exact hne (by rw [hk]; simp)
    simp only [g, if_neg hjlo, if_pos hilo] at hgj
    exact le_trans (bound2 m Λ.N k _ _ hci hk.symm hk0 hNk (Nat.one_le_iff_ne_zero.mpr hN) hgj) hmm
  · have hjlo : (j : ℕ) < 2 := hjb.mpr hilo
    rw [blk_lo Λ hjlo, blk_hi Λ hilo] at hβ
    obtain ⟨k, hk⟩ := fact1 Λ hN hE _ hβ
    have hk0 : k ≠ 0 := by rintro rfl; exact hne (by rw [hk]; simp)
    simp only [g, if_pos hjlo, if_neg hilo] at hgj
    exact le_trans (bound1 m Λ.N k _ _ hci hk.symm hk0 hgj) hmm

end

end IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor

namespace IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z Module

noncomputable section

variable {l : ℂ} (Λ : Lat l)

theorem from_beta (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (m : ℕ) (x : ℤ) (hx : ∀ t ∈ Λ.L1.lattice, ((m : ℂ) * x / Λ.M.det) * t ∈ Λ.L2.lattice) :
    Λ.M.det ∣ (m : ℤ) * x := by
  obtain ⟨k, hk⟩ := fact1 Λ hN hE _ hx
  have hd := det_ne Λ hN
  refine ⟨k, ?_⟩
  rw [div_eq_iff hd] at hk
  have : (((m : ℤ) * x : ℤ) : ℂ) = ((Λ.M.det * k : ℤ) : ℂ) := by
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hk]; ring
  exact Int.cast_injective this

theorem case_W (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k) (K : ℕ)
    (H : ∀ (J : Finset (Fin 4)) (h : IsCompl (cS J) Λ.GraphSubspace) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.Lam, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ CoordinateSublattice Λ J → γ = γ') →
        Γ.card * (K ^ 2 + 1) ^ sig Λ h ≤ K ^ J.card) :
    Λ.N ≤ K ^ 2 := by
  classical
  have hd := det_ne Λ hN
  have hdd : (Λ.M.det : ℂ) = (Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  set Δ : ℂ := (Λ.M.det : ℂ) with hΔ
  set a : ℂ := (Λ.M 0 0 : ℂ)
  set b : ℂ := (Λ.M 0 1 : ℂ)
  set c : ℂ := (Λ.M 1 0 : ℂ)
  set d : ℂ := (Λ.M 1 1 : ℂ)
  set J : Finset (Fin 4) := {2, 3} with hJ
  have hmemJ : ∀ y : Fin 4 → ℂ, y 0 = 0 → y 1 = 0 → y ∈ cS J := by
    intro y h0 h1 k hk
    fin_cases k
    · exact h0
    · exact h1
    · exact absurd (by simp [hJ]) hk
    · exact absurd (by simp [hJ]) hk
  have hWmem : ∀ u : Fin 2 → ℂ, ![a * u 0 + b * u 1, c * u 0 + d * u 1, u 0, u 1] ∈ Λ.GraphSubspace := by
    intro u
    have := LinearMap.mem_range_self (Matrix.toLin' Λ.Mw) u
    rwa [graphMatrix_toLin_apply] at this
  have hc : IsCompl (cS J) Λ.GraphSubspace := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxW
      obtain ⟨u, hu⟩ := hxW
      rw [graphMatrix_toLin_apply] at hu
      have h0 : a * u 0 + b * u 1 = 0 := by rw [← hx 0 (by simp [hJ]), ← hu]; rfl
      have h1 : c * u 0 + d * u 1 = 0 := by rw [← hx 1 (by simp [hJ]), ← hu]; rfl
      have hu0 : u 0 = 0 := by
        have : Δ * u 0 = 0 := by rw [hdd]; linear_combination d * h0 - b * h1
        exact (mul_eq_zero.mp this).resolve_left hd
      have hu1 : u 1 = 0 := by
        have : Δ * u 1 = 0 := by rw [hdd]; linear_combination a * h1 - c * h0
        exact (mul_eq_zero.mp this).resolve_left hd
      rw [← hu]
      funext k
      fin_cases k <;> simp [hu0, hu1]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      set u : Fin 2 → ℂ := ![(d * x 0 - b * x 1) / Δ, (-(c * x 0) + a * x 1) / Δ]
      refine Submodule.mem_sup.mpr ⟨x - ![a * u 0 + b * u 1, c * u 0 + d * u 1, u 0, u 1],
        hmemJ _ ?_ ?_, _, hWmem u, by abel⟩
      · simp only [Pi.sub_apply, u]
        simp
        field_simp
        rw [hdd]; ring
      · simp only [Pi.sub_apply, u]
        simp
        field_simp
        rw [hdd]; ring
  have hs := sig_zero Λ hc le_rfl
  obtain ⟨m, hm1, hmR, hmk⟩ := expo Λ hc _ _ (Nat.one_le_pow _ _ (by omega)) (H J hc)
  have hJc : J.card = 2 := by rw [hJ]; rfl
  rw [hs, pow_zero, mul_one, hJc] at hmR
  have hL1 : ∀ t, t ∈ Λ.L1.lattice → t ∈ (Λ.blk 0).lattice := fun t ht => by
    rw [blk_lo Λ (by decide)]; exact ht
  have hL1' : ∀ t, t ∈ Λ.L1.lattice → t ∈ (Λ.blk 1).lattice := fun t ht => by
    rw [blk_lo Λ (by decide)]; exact ht
  have hB2 : (Λ.blk 2) = Λ.L2 := blk_hi Λ (by decide)
  have hB3 : (Λ.blk 3) = Λ.L2 := blk_hi Λ (by decide)
  have hp0 : ∀ t : ℂ, proj hc (Pi.single 0 t) = ![0, 0, -(d * t / Δ), c * t / Δ] := by
    intro t
    apply proj_eq_of hc (hmemJ _ rfl rfl)
    have := hWmem ![d * t / Δ, -(c * t / Δ)]
    convert this using 1
    funext k
    fin_cases k <;> simp <;> field_simp <;> rw [hdd] <;> ring
  have hp1 : ∀ t : ℂ, proj hc (Pi.single 1 t) = ![0, 0, b * t / Δ, -(a * t / Δ)] := by
    intro t
    apply proj_eq_of hc (hmemJ _ rfl rfl)
    have := hWmem ![-(b * t / Δ), a * t / Δ]
    convert this using 1
    funext k
    fin_cases k <;> simp <;> field_simp <;> rw [hdd] <;> ring
  have hdv : ∀ i j, Λ.M.det ∣ (m : ℤ) * Λ.M i j := by
    intro i j
    apply from_beta Λ hN hE m
    intro t ht
    have h0 := hmk _ (single_mem_Lam Λ 0 (hL1 t ht))
    have h1 := hmk _ (single_mem_Lam Λ 1 (hL1' t ht))
    rw [hp0] at h0
    rw [hp1] at h1
    have c02 := coord_mem_lattice_of_mem_coordinateSublattice Λ h0 2
    have c03 := coord_mem_lattice_of_mem_coordinateSublattice Λ h0 3
    have c12 := coord_mem_lattice_of_mem_coordinateSublattice Λ h1 2
    have c13 := coord_mem_lattice_of_mem_coordinateSublattice Λ h1 3
    rw [hB2] at c02 c12
    rw [hB3] at c03 c13
    simp at c02 c03 c12 c13
    fin_cases i <;> fin_cases j
    · convert c13 using 1; simp only [a, Δ]; simp; ring
    · convert c12 using 1; simp only [b, Δ]; simp; ring
    · convert c03 using 1; simp only [c, Δ]; simp; ring
    · convert c02 using 1; simp only [d, Δ]; simp; ring
  have h1 := prim_dvd Λ (m : ℤ) Λ.M.det hdv
  have h2 : (Λ.N : ℤ) ∣ (m : ℤ) := Int.natAbs_dvd.mpr h1
  have h3 : Λ.N ∣ m := Int.natCast_dvd_natCast.mp h2
  exact le_trans (Nat.le_of_dvd (by omega) h3) hmR

end

end IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor

namespace IsogenyEstimate.TranscendenceArgument.Z

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor Module

theorem zero_estimate_conclusion : Z6 := by
  intro l Λ D V hV hE H
  classical
  by_cases hN : Λ.N = 0
  · rw [hN]; exact Nat.zero_le _
  set K := 144 * D with hKdef
  have hK : 1 ≤ K := by
    by_contra hK0
    have hK0' : K = 0 := by omega
    obtain ⟨J0, h0⟩ := exists_compl V
    have hJ0 : J0.card ≠ 0 := by
      intro hc
      rw [Finset.card_eq_zero] at hc
      subst hc
      apply hV
      have := h0.sup_eq_top
      rwa [cS_empty, bot_sup_eq] at this
    have := H J0 h0 {0}
      (fun γ hγ => ⟨0, Λ.Lam.zero_mem, by rw [Finset.mem_singleton.mp hγ, map_zero]⟩)
      (fun γ hγ γ' hγ' _ => by rw [Finset.mem_singleton.mp hγ, Finset.mem_singleton.mp hγ'])
    rw [hK0'] at this
    simp [zero_pow hJ0] at this
  suffices h2 : Λ.N ≤ K ^ 2 from le_trans h2 (Nat.pow_le_pow_right hK (by norm_num))
  by_cases hWV : Λ.GraphSubspace ≤ V
  · by_cases hVW : V ≤ Λ.GraphSubspace
    · obtain rfl : V = Λ.GraphSubspace := le_antisymm hVW hWV
      exact case_W Λ hN hE K H
    · obtain ⟨ℓ, hℓ, hle⟩ := Submodule.exists_le_ker_of_lt_top V (lt_top_iff_ne_top.mpr hV)
      have hlt : Λ.GraphSubspace < V := lt_of_le_of_ne hWV (fun h => hVW (h ▸ le_rfl))
      have h3 : 3 ≤ finrank ℂ V := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        rw [finrank_W] at this
        omega
      have hker : LinearMap.ker ℓ ≠ ⊤ := fun h => hℓ (LinearMap.ker_eq_top.mp h)
      have h4 : finrank ℂ (LinearMap.ker ℓ) ≤ 3 := by
        have := Submodule.finrank_lt hker
        simp at this
        omega
      have hVeq : V = LinearMap.ker ℓ := Submodule.eq_of_le_of_finrank_le hle (by omega)
      subst hVeq
      exact case_hyp Λ hN hE ℓ hℓ hWV K H
  · obtain ⟨J0, h0⟩ := exists_compl V
    have hs := sig_pos Λ h0 hWV
    have hb := H J0 h0 {0}
      (fun γ hγ => ⟨0, Λ.Lam.zero_mem, by rw [Finset.mem_singleton.mp hγ, map_zero]⟩)
      (fun γ hγ γ' hγ' _ => by rw [Finset.mem_singleton.mp hγ, Finset.mem_singleton.mp hγ'])
    rw [Finset.card_singleton, one_mul] at hb
    have hJ3 : 3 ≤ J0.card := by
      by_contra hlt
      push Not at hlt
      have h1 : K ^ J0.card ≤ K ^ 2 := Nat.pow_le_pow_right hK (by omega)
      have h2 : K ^ 2 + 1 ≤ (K ^ 2 + 1) ^ sig Λ h0 := Nat.le_self_pow (by omega) _
      omega
    have hdim := Submodule.finrank_add_eq_of_isCompl h0
    rw [finrank_cS, Module.finrank_fin_fun] at hdim
    have hV1 : finrank ℂ V ≤ 1 := by omega
    have hWV' : Λ.GraphSubspace ⊓ V ≠ ⊥ := by
      intro hbot
      rw [sig_two Λ h0 hbot] at hb
      have hJ4 : J0.card ≤ 4 := by
        have := Finset.card_le_univ J0
        simpa using this
      have h1 : K ^ J0.card ≤ K ^ 4 := Nat.pow_le_pow_right hK hJ4
      nlinarith
    obtain ⟨v, hvWV, hv0⟩ := (Submodule.ne_bot_iff _).mp hWV'
    have hvV : v ∈ V := (Submodule.mem_inf.mp hvWV).2
    have hvW : v ∈ Λ.GraphSubspace := (Submodule.mem_inf.mp hvWV).1
    have hVeq : V = ℂ ∙ v := by
      symm
      apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hvV)
      rw [finrank_span_singleton hv0]
      exact hV1
    subst hVeq
    exact case_line Λ hN hE v hv0 hvW K H

end IsogenyEstimate.TranscendenceArgument.Z
