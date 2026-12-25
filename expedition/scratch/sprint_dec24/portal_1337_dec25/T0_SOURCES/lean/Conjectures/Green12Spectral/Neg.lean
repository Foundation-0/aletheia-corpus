import Conjectures.Green12Spectral.KA
import Conjectures.Green12Spectral.Top
import Conjectures.Green12Spectral.Conv

/-!
# The negative spectrum of the symmetrised rung operator
-/

open Finset
open scoped BigOperators

namespace Green12Spectral

set_option linter.unusedSectionVars false

namespace Host

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (H : Host X Y) (S : SVDData H.gh)

theorem quad_eig_self (M : X × Y → X × Y → ℝ) (lam : X × Y → ℝ) (w : X × Y → X × Y → ℝ)
    (horth : ∀ j k, ∑ a, w j a * w k a = if j = k then 1 else 0)
    (heig : ∀ j a, ∑ b, M a b * w j b = lam j * w j a) (j : X × Y) :
    quad M (w j) = lam j := by
  unfold quad
  rw [eig_quad M lam w horth heig (w j)]
  rw [Finset.sum_eq_single j]
  · rw [horth j j]; simp
  · intro k _ hk
    rw [horth k j]; simp [hk]
  · simp

theorem sig_lt_one {s : ℝ} (hs1 : s < 1) (hB : OpB H.gh s) (hs : 0 ≤ s) (k : Y) :
    S.sig k < 1 := lt_of_le_of_lt (S.sig_le hs hB k) hs1

include S in
theorem neg_bound {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) (hB : OpB H.gh s)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ σ : ℝ, 0 ≤ σ → σ ≤ s → σ ^ 5 * (1 - σ) ^ 5 ≤ α ^ 5 * σ ^ 4)
    (hb : (H.C * s) ^ 3 * H.Mc s * s ≤ β ^ 5)
    (lamT : X × Y → ℝ) (w : X × Y → X × Y → ℝ)
    (hw : ∀ j k, ∑ a, w j a * w k a = if j = k then 1 else 0)
    (hweig : ∀ j a, ∑ b, H.Tt a b * w j b = lamT j * w j a) :
    ∑ j, (max (-lamT j) 0) ^ 5 ≤ (α + β) ^ 5 * ∑ k, S.sig k ^ 4 := by
  obtain ⟨lamS, z, hzo, hze⟩ := exists_eig H.Ss H.Ss_symm
  have hlam5 := H.lam5_bound S z hzo hs hB.opT lamS hze
  have hsig : ∀ k, S.sig k ≤ s := fun k => S.sig_le hs hB k
  have hsig1 : ∀ k, S.sig k < 1 := fun k => lt_of_le_of_lt (hsig k) hs1
  set σ4 : ℝ := ∑ k, S.sig k ^ 4 with hσ4
  have hσ4nn : 0 ≤ σ4 := Finset.sum_nonneg (fun k _ => by positivity)
  -- bound for the B-part
  have hBsum : ∑ j, (max (H.QB S (w j)) 0) ^ 5 ≤ α ^ 5 * σ4 := by
    set T := Finset.univ.filter (fun k => 0 < S.sig k) with hT
    have h1 := sum_f_le T (fun k p => H.Uk S k p) (fun k => 2 - 2 * S.sig k)
      (fun k => S.sig k / 2) (fun k hk => by have := hsig1 k; linarith)
      (fun k hk l hl hkl => by
        have := H.sum_UU S k l (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hl).2
        simpa [hkl] using this)
      (fun k hk => by
        have := H.sum_UU S k k (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hk).2
        simpa using this)
      w hw (H.QB S) (fun φ => H.QB_eq S φ)
    refine h1.trans ?_
    calc ∑ k ∈ T, (max (S.sig k / 2 * (2 - 2 * S.sig k)) 0) ^ 5
        ≤ ∑ k ∈ T, α ^ 5 * S.sig k ^ 4 := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk0 : 0 < S.sig k := (Finset.mem_filter.mp hk).2
          have h2 : S.sig k / 2 * (2 - 2 * S.sig k) = S.sig k * (1 - S.sig k) := by ring
          have h3 : 0 ≤ S.sig k * (1 - S.sig k) :=
            mul_nonneg hk0.le (by linarith [hsig1 k])
          rw [h2, max_eq_left h3, mul_pow]
          exact ha _ (S.sig_nonneg k) (hsig k)
      _ ≤ ∑ k, α ^ 5 * S.sig k ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun k _ _ => by positivity)
      _ = α ^ 5 * σ4 := by rw [← Finset.mul_sum]
  -- bound for the S-part
  have hSsum : ∑ j, (max (-quad H.Ss (w j)) 0) ^ 5 ≤ β ^ 5 * σ4 := by
    have h1 := sum_f_le (Finset.univ : Finset (X × Y)) z (fun _ => (1 : ℝ)) (fun k => -lamS k)
      (fun _ _ => one_pos) (fun k _ l _ hkl => by rw [hzo k l]; simp [hkl])
      (fun k _ => by rw [hzo k k]; simp) w hw (fun φ => -quad H.Ss φ)
      (fun φ => by
        unfold quad
        rw [eig_quad H.Ss lamS z hzo hze φ, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun k _ => by ring))
    refine h1.trans ?_
    calc ∑ k, (max (-lamS k * 1) 0) ^ 5 ≤ ∑ k, |lamS k| ^ 5 := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have : max (-lamS k * 1) 0 ≤ |lamS k| := by
            rw [mul_one]; exact max_le (neg_le_abs _) (abs_nonneg _)
          exact pow_le_pow_left₀ (le_max_right _ _) this 5
      _ ≤ (H.C * s) ^ 3 * H.Mc s * ∑ i, S.sig i ^ 5 := hlam5
      _ ≤ (H.C * s) ^ 3 * H.Mc s * (s * σ4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by
            have := H.C_ge_one
            have := H.Mc_nonneg s hs
            positivity)
          rw [hσ4, Finset.mul_sum]
          refine Finset.sum_le_sum (fun k _ => ?_)
          have : S.sig k ^ 5 = S.sig k * S.sig k ^ 4 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (hsig k) (by positivity)
      _ = ((H.C * s) ^ 3 * H.Mc s * s) * σ4 := by ring
      _ ≤ β ^ 5 * σ4 := mul_le_mul_of_nonneg_right hb hσ4nn
  -- pointwise
  have hpt : ∀ j, (max (-lamT j) 0) ^ 5 ≤ (α + β) ^ 4 *
      ((max (H.QB S (w j)) 0) ^ 5 / α ^ 4 + (max (-quad H.Ss (w j)) 0) ^ 5 / β ^ 4) := by
    intro j
    have hq := quad_eig_self H.Tt lamT w hw hweig j
    have hge := H.QT_ge S (w j)
    have hQB := H.QB_nonneg S (w j)
    have h1 : max (-lamT j) 0 ≤ max (H.QB S (w j) + -quad H.Ss (w j)) 0 := by
      refine max_le_max ?_ le_rfl
      linarith
    have h2 := convex_split α β (H.QB S (w j)) (-quad H.Ss (w j)) hα hβ hQB
    rw [max_eq_left hQB]
    exact (pow_le_pow_left₀ (le_max_right _ _) h1 5).trans h2
  calc ∑ j, (max (-lamT j) 0) ^ 5
      ≤ ∑ j, (α + β) ^ 4 *
      ((max (H.QB S (w j)) 0) ^ 5 / α ^ 4 + (max (-quad H.Ss (w j)) 0) ^ 5 / β ^ 4) :=
        Finset.sum_le_sum (fun j _ => hpt j)
    _ = (α + β) ^ 4 * ((∑ j, (max (H.QB S (w j)) 0) ^ 5) / α ^ 4 +
        (∑ j, (max (-quad H.Ss (w j)) 0) ^ 5) / β ^ 4) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    _ ≤ (α + β) ^ 4 * (α ^ 5 * σ4 / α ^ 4 + β ^ 5 * σ4 / β ^ 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact add_le_add (div_le_div_of_nonneg_right hBsum (by positivity))
          (div_le_div_of_nonneg_right hSsum (by positivity))
    _ = (α + β) ^ 5 * σ4 := by field_simp

end Host

end Green12Spectral
