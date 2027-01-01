import Ising.Shared.Consequences.Correlations.Ott
import Ising.Shared.Foundations.PressureSeries
import Ising.PaperII.ClosedForms.Criteria.Definitions
import Ising.PaperII.Arithmetic.FoldedAlgebra.Roots
import Ising.PaperII.Numerics.WalkRecursion.Definitions
import Ising.PaperII.Numerics.WalkRecursion.Exact
import Ising.PaperII.Numerics.WalkRecursion.Lattice
import Ising.PaperII.Numerics.WalkRecursion.Trunc
import Ising.PaperII.Numerics.CoefficientTables.Code

/-!
# The table rows `B_n`, `n ≤ 9`, from the walk-tree recursion: TbnKSim

Part of the extension of C54 (the order-32 table equals `Bpoly n`) beyond `n = 3`. Route: the
library's walk-tree recursion (`sawT_main_trunc`, `sawT_C_eq`) evaluated at the integer
`Y = B = 2^{8N}` by a computable list model `tbnK_R`; the height bound `exAF_height` turns the
integer identity into the polynomial identity. Design (17 December 2026):
`IsingNonDFinite_data/evidence/paper2_2026_12_18/design_tableBn/PLAN.md`.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

/-- The simulation invariant at budget `r`: the site is within `ℓ¹`-distance `N - r` of the
origin, the mask codes `P` and the fields code `d` on the region, and every boost is at most
`N - r`. -/
def tbnK_Inv (N r : ℕ) (P : Finset Site) (d : Site → ℕ) (u : Site) (mP D : ℕ) : Prop :=
  |u 0| + |u 1| + |u 2| + r ≤ N ∧
    (∀ v, tbnK_InReg v → (tbnK_tb mP (tbnK_code v) = true ↔ v ∈ P)) ∧
    (∀ v, tbnK_InReg v → tbnK_bst D (tbnK_code v) = d v) ∧
    ∀ v, d v + r ≤ N

/-! ### Helpers for the simulation -/

/-- A site of `ℓ¹`-norm at most `15` lies in the region. -/
theorem tbnK_aux_s_inReg {v : Site} (h : |v 0| + |v 1| + |v 2| ≤ 15) : tbnK_InReg v := by
  have h0 := abs_nonneg (v 0)
  have h1 := abs_nonneg (v 1)
  have h2 := abs_nonneg (v 2)
  intro i
  fin_cases i
  · show |v 0| ≤ 15
    linarith
  · show |v 1| ≤ 15
    linarith
  · show |v 2| ≤ 15
    linarith

/-- A lattice step raises the `ℓ¹`-norm by at most one. -/
theorem tbnK_aux_s_l1_dir (v : Site) (i : ℕ) (hi : i < 6) :
    |(v + sawT_dirs.getD i 0) 0| + |(v + sawT_dirs.getD i 0) 1| +
      |(v + sawT_dirs.getD i 0) 2| ≤ |v 0| + |v 1| + |v 2| + 1 := by
  have a0 := abs_add_le (v 0) 1
  have a1 := abs_add_le (v 1) 1
  have a2 := abs_add_le (v 2) 1
  have b0 := abs_sub (v 0) 1
  have b1 := abs_sub (v 1) 1
  have b2 := abs_sub (v 2) 1
  interval_cases i <;>
    simp [sawT_dirs, unitVec, ← sub_eq_add_neg] at a0 a1 a2 b0 b1 b2 ⊢ <;>
    linarith

/-- Two different lattice steps lead to different neighbours. -/
theorem tbnK_aux_s_dir_ne (v : Site) (i j : ℕ) (hi : i < 6) (hj : j < 6) (hij : i ≠ j) :
    v + sawT_dirs.getD i 0 ≠ v + sawT_dirs.getD j 0 := by
  intro h
  have h' := add_left_cancel h
  revert h'
  interval_cases i <;> interval_cases j <;> first | omega | decide

/-- The mask of `insert u P`. -/
theorem tbnK_aux_s_mask {P : Finset Site} {mP : ℕ} {u : Site} (hu : tbnK_InReg u)
    (hP : ∀ v, tbnK_InReg v → (tbnK_tb mP (tbnK_code v) = true ↔ v ∈ P)) (v : Site)
    (hv : tbnK_InReg v) :
    tbnK_tb (mP ||| 2 ^ tbnK_code u) (tbnK_code v) = true ↔ v ∈ insert u P := by
  rw [tbnK_tb_or_pow, Bool.or_eq_true, hP v hv, Nat.beq_eq, Finset.mem_insert, or_comm]
  exact or_congr_left ⟨fun h ↦ tbnK_code_injOn hv hu h, fun h ↦ h ▸ rfl⟩

/-- The fields after one boost. -/
theorem tbnK_aux_s_fields {D : ℕ} {d : Site → ℕ}
    (hD : ∀ v, tbnK_InReg v → tbnK_bst D (tbnK_code v) = d v) {w : Site} (hw : tbnK_InReg w)
    (hlt : d w < 15) (v : Site) (hv : tbnK_InReg v) :
    tbnK_bst (D + 2 ^ (4 * tbnK_code w)) (tbnK_code v) = Function.update d w (d w + 1) v := by
  rw [tbnK_bst_add_pow _ _ _ (by rw [hD w hw]; exact hlt)]
  by_cases hvw : v = w
  · subst hvw
    simp [hD v hv]
  · have hc : tbnK_code v ≠ tbnK_code w := fun h ↦ hvw (tbnK_code_injOn hv hw h)
    simp only [hc, ↓reduceIte, Function.update_of_ne hvw, hD v hv]

/-- Truncation to the listed length does not change the agreement. -/
theorem tbnK_aux_s_agree_cut {B : ℤ} {L : ℕ} {l : List ℤ} {f : (ℤ[X])⟦X⟧}
    (h : tbnK_Agree B L l f) : tbnK_Agree B L l (sawT_cut L f) := by
  refine ⟨h.1, fun k hk ↦ ?_⟩
  rw [sawT_coeff_cut]
  simp only [hk, ↓reduceIte]
  exact h.2 k hk

/-- The truncated recursion has no constant term. -/
theorem tbnK_aux_s_const (r : ℕ) (P : Finset Site) (d : Site → ℕ) (u : Site) :
    PowerSeries.constantCoeff (sawT_Rt r P d u) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, sawT_Rt_coeff r P d u 0 (Nat.zero_le _),
    sawT_R_coeff_zero]

/-- The six directions as a map over their indices. -/
theorem tbnK_aux_s_dirs : sawT_dirs = (List.range' 0 6).map fun i ↦ sawT_dirs.getD i 0 := rfl

/-- Splitting off the first index of `range' (6 - (k + 1)) (k + 1)`. -/
theorem tbnK_aux_s_range (k : ℕ) (hk : k + 1 ≤ 6) :
    List.range' (6 - (k + 1)) (k + 1) = (5 - k) :: List.range' (6 - k) k := by
  have e1 : 6 - (k + 1) = 5 - k := by omega
  have e2 : 6 - k = 5 - k + 1 := by omega
  rw [e1, e2, List.range'_succ]

/-- The scan of budget two over the directions `6 - k, …, 5`. -/
theorem tbnK_aux_s_scan2 (B : ℤ) (u : Site) (Q : Finset Site) (d : Site → ℕ) (mQ D : ℕ)
    (hu : tbnK_InReg u) (hreg : ∀ i < 6, tbnK_InReg (u + sawT_dirs.getD i 0))
    (hQ : ∀ v, tbnK_InReg v → (tbnK_tb mQ (tbnK_code v) = true ↔ v ∈ Q))
    (hD : ∀ v, tbnK_InReg v → tbnK_bst D (tbnK_code v) = d v) :
    ∀ k ≤ 6, tbnK_scan2 B (tbnK_code u) mQ D k = ((((List.range' (6 - k) k).map
      fun i ↦ sawT_dirs.getD i 0).map fun δ ↦
        if u + δ ∈ Q then 0 else (X : ℤ[X]) ^ d (u + δ)).sum).eval B
  | 0, _ => by simp [tbnK_scan2]
  | k + 1, hk => by
    rw [tbnK_aux_s_range k hk, List.map_cons, List.map_cons, List.sum_cons, eval_add,
      ← tbnK_aux_s_scan2 B u Q d mQ D hu hreg hQ hD k (by omega)]
    have hw := hreg (5 - k) (by omega)
    simp only [tbnK_scan2]
    rw [← tbnK_code_dir u (5 - k) (by omega) hu hw]
    by_cases hm : u + sawT_dirs.getD (5 - k) 0 ∈ Q
    · rw [ite_eq_left ((hQ _ hw).2 hm), ite_eq_left hm, eval_zero, zero_add]
    · have hm' : ¬ tbnK_tb mQ (tbnK_code (u + sawT_dirs.getD (5 - k) 0)) = true :=
        fun h ↦ hm ((hQ _ hw).1 h)
      rw [ite_eq_right hm', ite_eq_right hm, eval_pow, eval_X, hD _ hw]

/-- **The fold over the directions.** `tbnK_go` over the directions `6 - k, …, 5` simulates the
fold of `sawT_step`, provided the children are simulated at budget `r + 2`. -/
theorem tbnK_aux_s_go (B : ℤ) (N r : ℕ) (u : Site) (Q : Finset Site) (mQ : ℕ) (d : Site → ℕ)
    (hN : N ≤ 15) (hu : |u 0| + |u 1| + |u 2| + (r + 3) ≤ N) (hd : ∀ v, d v + (r + 3) ≤ N)
    (hQ : ∀ v, tbnK_InReg v → (tbnK_tb mQ (tbnK_code v) = true ↔ v ∈ Q))
    (hchild : ∀ (d' : Site → ℕ) (D' : ℕ) (w : Site), tbnK_Inv N (r + 2) Q d' w mQ D' →
      tbnK_Agree B (r + 2 + 1) (tbnK_R B (r + 2) mQ D' (tbnK_code w))
        (sawT_Rt (r + 2) Q d' w)) :
    ∀ k ≤ 6, ∀ (D : ℕ) (acc : List ℤ) (dc : Site → ℕ) (F : (ℤ[X])⟦X⟧),
      tbnK_Agree B (r + 4) acc F →
      (∀ v, tbnK_InReg v → tbnK_bst D (tbnK_code v) = dc v) →
      (∀ v, dc v ≤ d v + 1) →
      (∀ i, 6 - k ≤ i → i < 6 → dc (u + sawT_dirs.getD i 0) = d (u + sawT_dirs.getD i 0)) →
      tbnK_Agree B (r + 4) (tbnK_go B (tbnK_R B (r + 2)) (tbnK_code u) mQ k D acc)
        ((((List.range' (6 - k) k).map fun i ↦ sawT_dirs.getD i 0).foldl
          (fun (st : (Site → ℕ) × (ℤ[X])⟦X⟧) (δ : Site) ↦
            if u + δ ∈ Q then st
            else (Function.update st.1 (u + δ) (st.1 (u + δ) + 1),
              st.2 * sawT_factor (sawT_Rt (r + 2) Q st.1 (u + δ)))) (dc, F)).2)
  | 0, _, _, _, _, _, hacc, _, _, _ => hacc
  | k + 1, hk, D, acc, dc, F, hacc, hD, hle, heq => by
    have hureg : tbnK_InReg u := tbnK_aux_s_inReg (by omega)
    have hl1 := tbnK_aux_s_l1_dir u (5 - k) (by omega)
    have hw : tbnK_InReg (u + sawT_dirs.getD (5 - k) 0) := tbnK_aux_s_inReg (by omega)
    have hih := tbnK_aux_s_go B N r u Q mQ d hN hu hd hQ hchild k (by omega)
    have hdw : dc (u + sawT_dirs.getD (5 - k) 0) = d (u + sawT_dirs.getD (5 - k) 0) :=
      heq (5 - k) (by omega) (by omega)
    have hne : ∀ i, 6 - k ≤ i → i < 6 →
        u + sawT_dirs.getD i 0 ≠ u + sawT_dirs.getD (5 - k) 0 :=
      fun i hi hi6 ↦ tbnK_aux_s_dir_ne u i (5 - k) hi6 (by omega) (by omega)
    rw [tbnK_aux_s_range k hk, List.map_cons, List.foldl_cons]
    simp only [tbnK_go]
    rw [← tbnK_code_dir u (5 - k) (by omega) hureg hw]
    generalize u + sawT_dirs.getD (5 - k) 0 = w at hl1 hw hdw hne ⊢
    by_cases hm : w ∈ Q
    · rw [ite_eq_left ((hQ w hw).2 hm), ite_eq_left hm]
      exact hih D acc dc F hacc hD hle fun i hi hi6 ↦ heq i (by omega) hi6
    · have hm' : ¬ tbnK_tb mQ (tbnK_code w) = true := fun h ↦ hm ((hQ w hw).1 h)
      rw [ite_eq_right hm', ite_eq_right hm]
      have hdw' := hd w
      refine hih _ _ _ _ ?_ (tbnK_aux_s_fields hD hw (by omega)) ?_ ?_
      · have hc := hchild dc D w
          ⟨by omega, hQ, hD, fun v ↦ by have := hle v; have := hd v; omega⟩
        have hpad := tbnK_pad_agree hc (sawT_Rt_coeff_of_lt _ _ _ _ _ (by omega))
        exact tbnK_mulT_agree hacc (tbnK_factorL_agree hpad (tbnK_aux_s_const _ _ _ _))
      · intro v
        by_cases hvw : v = w
        · rw [hvw, Function.update_self]
          omega
        · rw [Function.update_of_ne hvw]
          exact hle v
      · intro i hi hi6
        rw [Function.update_of_ne (hne i (by omega) hi6)]
        exact heq i (by omega) hi6

/-- A successful lookup returns an entry of the table. -/
theorem tbnK_aux_s_lookup (r P D u : ℕ) (l : List ℤ) :
    ∀ tbl : List (ℕ × ℕ × ℕ × ℕ × List ℤ), tbnK_lookup r P D u tbl = some l →
      (r, P, D, u, l) ∈ tbl
  | [], h => by simp [tbnK_lookup] at h
  | (r', P', D', u', l') :: t, h => by
    simp only [tbnK_lookup] at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true, Nat.beq_eq] at hc
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hc
      cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (tbnK_aux_s_lookup r P D u l t h)

/-- **(M4) The simulation theorem**: the list model computes the recursion as run, at `Y = B`. -/
theorem tbnK_R_agree (B : ℤ) (N : ℕ) (hN : N ≤ 15) (r : ℕ) (P : Finset Site) (d : Site → ℕ)
    (u : Site) (mP D : ℕ) (h : tbnK_Inv N r P d u mP D) :
    tbnK_Agree B (r + 1) (tbnK_R B r mP D (tbnK_code u)) (sawT_Rt r P d u) := by
  induction r using Nat.strong_induction_on generalizing P d u mP D with
  | _ r ih =>
  obtain ⟨hu, hP, hD, hd⟩ := h
  have hureg : tbnK_InReg u := tbnK_aux_s_inReg (by omega)
  have hdu := hD u hureg
  obtain _ | _ | _ | r := r
  · refine ⟨rfl, fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := by omega
    simp [tbnK_R, sawT_Rt_zero]
  · rw [tbnK_Rt_one]
    refine ⟨rfl, fun k hk ↦ ?_⟩
    interval_cases k <;> simp [tbnK_R, sawT_act, hdu]
  · obtain ⟨h0, h1, h2⟩ := tbnK_Rt_two P d u
    refine ⟨rfl, fun k hk ↦ ?_⟩
    interval_cases k
    · simp [tbnK_R, h0]
    · simp [tbnK_R, h1, hdu]
    · have hreg : ∀ i < 6, tbnK_InReg (u + sawT_dirs.getD i 0) := fun i hi ↦
        tbnK_aux_s_inReg (by have := tbnK_aux_s_l1_dir u i hi; omega)
      have hs : tbnK_scan2 B (tbnK_code u) (mP ||| 2 ^ tbnK_code u) D 6 =
          ((sawT_dirs.map fun δ ↦
            if u + δ ∈ insert u P then 0 else (X : ℤ[X]) ^ d (u + δ)).sum).eval B :=
        tbnK_aux_s_scan2 B u (insert u P) d _ D hureg hreg (tbnK_aux_s_mask hureg hP) hD 6 le_rfl
      rw [h2]
      show B ^ tbnK_bst D (tbnK_code u) * (B - 1) *
        tbnK_scan2 B (tbnK_code u) (mP ||| 2 ^ tbnK_code u) D 6 = _
      rw [hs, hdu, eval_mul, eval_mul, eval_pow, eval_X, eval_sub, eval_X, eval_one]
  · show tbnK_Agree B (r + 4) (((0 : ℤ) :: (tbnK_go B (tbnK_R B (r + 2)) (tbnK_code u)
        (mP ||| 2 ^ tbnK_code u) 6 D (1 :: List.replicate (r + 3) 0)).map
          (fun x ↦ B ^ tbnK_bst D (tbnK_code u) * x)).take (r + 4))
      (sawT_cut (r + 4) (sawT_act (d u) * (sawT_dirs.foldl
        (fun (st : (Site → ℕ) × (ℤ[X])⟦X⟧) (δ : Site) ↦
          if u + δ ∈ insert u P then st
          else (Function.update st.1 (u + δ) (st.1 (u + δ) + 1),
            st.2 * sawT_factor (sawT_Rt (r + 2) (insert u P) st.1 (u + δ)))) (d, 1)).2))
    rw [hdu]
    refine tbnK_aux_s_agree_cut (tbnK_act_agree (d u) ?_)
    rw [tbnK_aux_s_dirs]
    refine tbnK_aux_s_go B N r u (insert u P) (mP ||| 2 ^ tbnK_code u) d hN (by omega)
      (fun v ↦ by have := hd v; omega) (tbnK_aux_s_mask hureg hP)
      (fun d' D' w hw ↦ ih (r + 2) (by omega) (insert u P) d' w (mP ||| 2 ^ tbnK_code u) D' hw)
      6 le_rfl D _ d 1 ?_ hD (fun v ↦ by omega) (fun _ _ _ ↦ rfl)
    refine ⟨by simp, fun k hk ↦ ?_⟩
    rcases k with _ | k
    · simp
    · simp [PowerSeries.coeff_one]

/-- (M4') The density list: `[z^m] sawT_rhot N` at `Y = B`, `m ≤ N`. -/
theorem tbnK_rhoL_spec (B : ℤ) (N : ℕ) (hN : N ≤ 15) (m : ℕ) (hm : m ≤ N) :
    (tbnK_rhoL B N).getD m 0 = (PowerSeries.coeff m (sawT_rhot N)).eval B := by
  have hinv : tbnK_Inv N N ∅ (fun _ ↦ 0) 0 0 0 :=
    ⟨by simp, fun v _ ↦ by simp [tbnK_tb], fun v _ ↦ by simp [tbnK_bst], fun v ↦ by simp⟩
  have h := tbnK_R_agree B N hN N ∅ (fun _ ↦ 0) 0 0 0 hinv
  have hc : tbnK_code 0 = tbnK_org := rfl
  rw [hc] at h
  exact (tbnK_mulT_agree h (tbnK_invL_agree h (tbnK_aux_s_const _ _ _ _))).2 m (by omega)

/-- **(M5) The table.** If every entry of the table is a value of `tbnK_R`, the recursion with
lookups is `tbnK_R`. -/
theorem tbnK_Rm_eq (B : ℤ) (tbl : List (ℕ × ℕ × ℕ × ℕ × List ℤ))
    (h : ∀ e ∈ tbl, tbnK_R B e.1 e.2.1 e.2.2.1 e.2.2.2.1 = e.2.2.2.2) :
    tbnK_Rm B tbl = tbnK_R B := by
  funext r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  obtain _ | _ | _ | r := r
  · rfl
  · rfl
  · rfl
  · funext P D u
    rw [tbnK_Rm, tbnK_R]
    beta_reduce
    rcases hl : tbnK_lookup (r + 3) P D u tbl with _ | l
    · rw [ih (r + 2) (by omega)]
    · exact (h _ (tbnK_aux_s_lookup _ _ _ _ _ tbl hl)).symm

end Ising3D
