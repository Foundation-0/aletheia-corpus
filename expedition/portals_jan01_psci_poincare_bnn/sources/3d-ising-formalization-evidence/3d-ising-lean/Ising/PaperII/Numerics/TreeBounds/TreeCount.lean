import Ising.PaperII.Numerics.TreeBounds.TreeDecomp
import Ising.PaperII.Numerics.TreeBounds.TreeEgf

/-!
# Order-34 speed-up S4, step II.5: the count of admissible trees

Design of 17 December 2026 (`IsingNonDFinite_data/evidence/paper2_2026_12_17/design_bounds/`,
`PLAN.md` section 3.2). **The counting inequality**: on the torus of even side, for `z ≥ 0`, the
weighted count of the admissible trees on `n` labels with the root at a site `s` is at most
`(n - 1)! [x^n] S`, where `S` is `B_H`, `A_H`, `B_L`, `A_L` (`bnd_cntSer`) according to the parity
of `s` and whether there is a phantom parent (`bnd_cnt_le`).

Proof (strong induction on `n`): decompose at the root cluster (`bnd_cnt_decomp_odd`,
`bnd_cnt_decomp_even`); bound each occupied slot by the induction hypothesis on the branch (the
branch root sits at a neighbour `t` of `s`, of the other parity, with `s` as phantom parent),
`fib(B) ≤ |B|! [x^{|B|}] (1 + r z A_H)` resp. `(1 + z A_L)`; sum over the distributions of the
labels with `bnd_labelled_prod` (`6` or `5` slots `(1 + r z A_H)`, resp. `6r` or `6r - 1` slots
`(1 + z A_L)`, `bnd_slotL_card`, `bnd_slotH_card`); sum over the root cluster with
`bnd_sum_clusters`; identify the result with the series by `bnd_AL_coeff`, `bnd_BL_coeff`,
`bnd_AH_coeff`, `bnd_BH_coeff`.

The brute-force check `design_bndTree/check_adm.py` (scratch of the design) finds the count of
admissible trees **equal** to `(n - 1)! [x^n] S` for all four series, `n ≤ 5`, `L = 4, 6`, with
a random tie-break.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

noncomputable section

/-- The majorant series for a root at the site `s` with phantom parent `par`: `B_H` (even, no
parent), `A_H` (even, parent), `B_L` (odd, no parent), `A_L` (odd, parent). -/
def bnd_cntSer (L : ℕ) [NeZero L] (z : ℝ) (s : InfraSite L) (par : Option (InfraSite L)) :
    PowerSeries ℝ :=
  if bnd_even L s then (if par = none then bnd_BH z else bnd_AH z)
  else (if par = none then bnd_BL z else bnd_AL z)

/-- An odd cluster has `6` free directions, `5` below a parent at a neighbouring site. -/
theorem bnd_slotL_card (L : ℕ) [NeZero L] (hL : 3 ≤ L) (s : InfraSite L)
    (par : Option (InfraSite L)) (hpar : ∀ p, par = some p → p ∈ bnd_nbr L s) :
    (bnd_slotL L s par).card = if par = none then 6 else 5 := by
  rcases par with _ | p
  · simp [bnd_slotL, bnd_nbr_card L hL s]
  · have hp := hpar p rfl
    have h : (bnd_nbr L s).filter (fun t ↦ some p ≠ some t) = (bnd_nbr L s).erase p := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Option.some.injEq]
      tauto
    rw [bnd_slotL, h, Finset.card_erase_of_mem hp, bnd_nbr_card L hL s]
    simp

/-- An even cluster of `|C|` members has `6|C|` slots, `6|C| - 1` below a parent at a neighbouring
site (the root `ρ ∈ C` loses the parent's direction). -/
theorem bnd_slotH_card (L : ℕ) [NeZero L] (hL : 3 ≤ L) {ι : Type*} [DecidableEq ι]
    (C : Finset ι) (ρ : ι) (hρ : ρ ∈ C) (s : InfraSite L) (par : Option (InfraSite L))
    (hpar : ∀ p, par = some p → p ∈ bnd_nbr L s) :
    (bnd_slotH L C ρ s par).card = if par = none then 6 * C.card else 6 * C.card - 1 := by
  rcases par with _ | p
  · simp [bnd_slotH, Finset.card_product, bnd_nbr_card L hL s, mul_comm]
  · have hp := hpar p rfl
    have h : (C ×ˢ bnd_nbr L s).filter (fun q ↦ ¬ (q.1 = ρ ∧ some p = some q.2)) =
        (C ×ˢ bnd_nbr L s).erase (ρ, p) := by
      ext ⟨a, t⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_product, ne_eq,
        Option.some.injEq, Prod.mk.injEq]
      tauto
    have hmem : (ρ, p) ∈ C ×ˢ bnd_nbr L s := Finset.mem_product.mpr ⟨hρ, hp⟩
    rw [bnd_slotH, h, Finset.card_erase_of_mem hmem, Finset.card_product, bnd_nbr_card L hL s]
    simp [mul_comm]

/-- A slot weight `1` (empty slot) or `a V` (occupied slot) is bounded by the coefficient of
`1 + a A`, for `A` without constant term and `V ≤ |B|! [x^{|B|}] A`. -/
theorem bnd_aux_tc_fib_le {ι : Type*} [DecidableEq ι] (B : Finset ι) {a V : ℝ} (ha : 0 ≤ a)
    (hV0 : 0 ≤ V) (A : PowerSeries ℝ) (hA : PowerSeries.coeff 0 A = 0)
    (hV : B ≠ ∅ → V ≤ (B.card.factorial : ℝ) * PowerSeries.coeff B.card A) :
    0 ≤ (if B = ∅ then 1 else a * V) ∧
      (if B = ∅ then 1 else a * V) ≤
        (B.card.factorial : ℝ) * PowerSeries.coeff B.card (1 + PowerSeries.C a * A) := by
  refine ⟨by split_ifs <;> positivity, ?_⟩
  split_ifs with hB
  · have hA' : PowerSeries.constantCoeff A = 0 := by
      rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [hB, hA']
  · have hc : B.card ≠ 0 := fun h ↦ hB (Finset.card_eq_zero.mp h)
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul]
    simp only [hc, ↓reduceIte, zero_add]
    calc a * V ≤ a * ((B.card.factorial : ℝ) * PowerSeries.coeff B.card A) :=
          mul_le_mul_of_nonneg_left (hV hB) ha
      _ = _ := by ring

/-- **Distributing the labels outside a cluster `C` over the slots** (`bnd_labelled_prod`): if
every set `B` of labels outside `C` has the slot weight `0 ≤ W σ B ≤ |B|! [x^{|B|}] F`, then
`Σ_φ Π_σ W σ (φ⁻¹ σ) ≤ (n - |C|)! [x^{n - |C|}] F^{|S|}`. -/
theorem bnd_aux_tc_slots {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Finset ι) {S : Type*}
    [Fintype S] [DecidableEq S] (W : S → Finset ι → ℝ) (F : PowerSeries ℝ)
    (hW : ∀ σ (B : Finset ι), (∀ i ∈ B, i ∉ C) →
      0 ≤ W σ B ∧ W σ B ≤ (B.card.factorial : ℝ) * PowerSeries.coeff B.card F) :
    ∑ φ : {i // i ∉ C} → S, ∏ σ, W σ (bnd_fib φ σ) ≤
      ((Fintype.card ι - C.card).factorial : ℝ) *
        PowerSeries.coeff (Fintype.card ι - C.card) (F ^ Fintype.card S) := by
  have hmem : ∀ B' : Finset {i // i ∉ C}, ∀ i ∈ B'.map (Function.Embedding.subtype _),
      i ∉ C := by
    intro B' i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
    exact j.2
  have h := bnd_labelled_prod (fun σ B' ↦ W σ (B'.map (Function.Embedding.subtype _)))
    (fun _ ↦ F) (fun σ B' ↦ (hW σ _ (hmem B')).1) (fun σ B' ↦ by
      have := (hW σ _ (hmem B')).2
      rwa [Finset.card_map] at this)
  have hcard : Fintype.card {i // i ∉ C} = Fintype.card ι - C.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [Finset.prod_const, Finset.card_univ, hcard] at h
  exact h

/-- **One branch** under the induction hypothesis: for a nonempty set `B` of fewer than `|ι|`
labels and a neighbour `t` of `s`, `0 ≤ Σ_{c ∈ B} cnt(B, c, t, some s) ≤
|B|! [x^{|B|}] S(t, some s)`. -/
theorem bnd_aux_tc_branch (L : ℕ) [NeZero L] {z : ℝ} (hz : 0 ≤ z) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (ih : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ < Fintype.card ι →
      ∀ (τ : Sym2 κ → ℝ), bnd_IsTie τ → ∀ (c : κ) (t : InfraSite L)
        (q : Option (InfraSite L)), (∀ p, q = some p → p ∈ bnd_nbr L t) →
        bnd_cnt L z κ τ c t q ≤ ((Fintype.card κ - 1).factorial : ℝ) *
          PowerSeries.coeff (Fintype.card κ) (bnd_cntSer L z t q))
    {τ : Sym2 ι → ℝ} (hτ : bnd_IsTie τ) (B : Finset ι) (hB : B ≠ ∅)
    (hBlt : B.card < Fintype.card ι) {s t : InfraSite L} (ht : t ∈ bnd_nbr L s) :
    0 ≤ ∑ c : B, bnd_cnt L z B (bnd_tauSub τ B) c t (some s) ∧
      ∑ c : B, bnd_cnt L z B (bnd_tauSub τ B) c t (some s) ≤
        (B.card.factorial : ℝ) * PowerSeries.coeff B.card (bnd_cntSer L z t (some s)) := by
  have hcard : Fintype.card B = B.card := Fintype.card_coe B
  refine ⟨Finset.sum_nonneg fun c _ ↦ bnd_cnt_nonneg L hz _ _ _ _ _, ?_⟩
  have hpar : ∀ p, some s = some p → p ∈ bnd_nbr L t := by
    rintro p ⟨⟩
    exact (bnd_mem_nbr_comm L).mp ht
  calc ∑ c : B, bnd_cnt L z B (bnd_tauSub τ B) c t (some s)
        ≤ ∑ _c : B, ((B.card - 1).factorial : ℝ) *
          PowerSeries.coeff B.card (bnd_cntSer L z t (some s)) :=
        Finset.sum_le_sum fun c _ ↦ by
          have := ih B (by rwa [hcard]) (bnd_tauSub τ B) (hτ.sub B) c t (some s) hpar
          rwa [hcard] at this
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← mul_assoc]
      congr 1
      have hne : B.card ≠ 0 := fun h ↦ hB (Finset.card_eq_zero.mp h)
      exact_mod_cast Nat.mul_factorial_pred hne

/-- **The induction step** of the counting inequality: if it holds for all label types with
fewer than `|ι|` elements, it holds for `ι` (decomposition at the root cluster, the induction
hypothesis on each branch, the labelled product over the slots, the sum over the root cluster). -/
theorem bnd_aux_tc_step (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hLe : Even L) {z : ℝ} (hz : 0 ≤ z)
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (ih : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ < Fintype.card ι →
      ∀ (τ : Sym2 κ → ℝ), bnd_IsTie τ → ∀ (c : κ) (t : InfraSite L)
        (q : Option (InfraSite L)), (∀ p, q = some p → p ∈ bnd_nbr L t) →
        bnd_cnt L z κ τ c t q ≤ ((Fintype.card κ - 1).factorial : ℝ) *
          PowerSeries.coeff (Fintype.card κ) (bnd_cntSer L z t q))
    (τ : Sym2 ι → ℝ) (hτ : bnd_IsTie τ) (ρ : ι) (s : InfraSite L) (par : Option (InfraSite L))
    (hpar : ∀ p, par = some p → p ∈ bnd_nbr L s) :
    bnd_cnt L z ι τ ρ s par ≤ ((Fintype.card ι - 1).factorial : ℝ) *
        PowerSeries.coeff (Fintype.card ι) (bnd_cntSer L z s par) := by
  classical
  have hL3 : 3 ≤ L := by omega
  have hlt : ∀ C : Finset ι, ρ ∈ C → ∀ B : Finset ι, (∀ i ∈ B, i ∉ C) →
      B.card < Fintype.card ι := fun C hC B hB ↦
    Finset.card_lt_univ_of_notMem fun h ↦ hB ρ h hC
  have hV0 : ∀ (B : Finset ι) (t : InfraSite L),
      0 ≤ ∑ c : B, bnd_cnt L z B (bnd_tauSub τ B) c t (some s) := fun B t ↦
    Finset.sum_nonneg fun c _ ↦ bnd_cnt_nonneg L hz _ _ _ _ _
  by_cases hs : bnd_even L s
  · refine (bnd_cnt_decomp_even L hL hLe hz ι τ hτ ρ s hs par).trans ?_
    refine (Finset.sum_le_sum (g := fun C ↦ ((C.card - 1).factorial : ℝ) *
      ((Fintype.card ι - C.card).factorial : ℝ) *
        PowerSeries.coeff (Fintype.card ι - C.card) ((1 + PowerSeries.C z * bnd_AL z) ^
          (if par = none then 6 * C.card else 6 * C.card - 1))) fun C hC ↦ ?_).trans ?_
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hρC : ρ ∈ C := (Finset.mem_filter.mp hC).2
      have h := bnd_aux_tc_slots C
        (fun (σ : bnd_slotH L C ρ s par) (B : Finset ι) ↦ bnd_fibH L z τ s σ.1.2 B)
        (1 + PowerSeries.C z * bnd_AL z) fun σ B hB ↦ ?_
      · rwa [Fintype.card_coe, bnd_slotH_card L hL3 C ρ hρC s par hpar] at h
      · have ht : σ.1.2 ∈ bnd_nbr L s :=
          (Finset.mem_product.mp (Finset.mem_filter.mp σ.2).1).2
        have hodd : ¬ bnd_even L σ.1.2 := fun h ↦ ((bnd_even_nbr L hL hLe ht).mp h) hs
        refine bnd_aux_tc_fib_le B hz (hV0 B _) _ (bnd_AL_coeff_zero z) fun hB0 ↦ ?_
        have h := (bnd_aux_tc_branch L hz ih hτ B hB0 (hlt C hρC B hB) ht).2
        simpa [bnd_cntSer, hodd] using h
    · rw [bnd_sum_clusters ρ (fun r ↦ PowerSeries.coeff (Fintype.card ι - r)
        ((1 + PowerSeries.C z * bnd_AL z) ^ (if par = none then 6 * r else 6 * r - 1)))]
      rcases par with _ | p
      · simp [bnd_cntSer, hs, bnd_BH_coeff]
      · simp [bnd_cntSer, hs, bnd_AH_coeff]
  · refine (bnd_cnt_decomp_odd L hL hLe hz ι τ hτ ρ s hs par).trans ?_
    refine (Finset.sum_le_sum (g := fun C ↦ ((C.card - 1).factorial : ℝ) *
      ((Fintype.card ι - C.card).factorial : ℝ) *
        PowerSeries.coeff (Fintype.card ι - C.card)
          ((1 + PowerSeries.C ((C.card : ℝ) * z) * bnd_AH z) ^
            (if par = none then 6 else 5))) fun C hC ↦ ?_).trans ?_
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hρC : ρ ∈ C := (Finset.mem_filter.mp hC).2
      have h := bnd_aux_tc_slots C
        (fun (σ : bnd_slotL L s par) (B : Finset ι) ↦ bnd_fibL L z τ C.card s σ.1 B)
        (1 + PowerSeries.C ((C.card : ℝ) * z) * bnd_AH z) fun σ B hB ↦ ?_
      · rwa [Fintype.card_coe, bnd_slotL_card L hL3 s par hpar] at h
      · have ht : σ.1 ∈ bnd_nbr L s := (Finset.mem_filter.mp σ.2).1
        have hev : bnd_even L σ.1 := (bnd_even_nbr L hL hLe ht).mpr hs
        refine bnd_aux_tc_fib_le B (by positivity) (hV0 B _) _ (bnd_AH_coeff_zero z)
          fun hB0 ↦ ?_
        have h := (bnd_aux_tc_branch L hz ih hτ B hB0 (hlt C hρC B hB) ht).2
        simpa [bnd_cntSer, hev] using h
    · rw [bnd_sum_clusters ρ (fun r ↦ PowerSeries.coeff (Fintype.card ι - r)
        ((1 + PowerSeries.C ((r : ℝ) * z) * bnd_AH z) ^ (if par = none then 6 else 5)))]
      rcases par with _ | p
      · simp [bnd_cntSer, hs, bnd_BL_coeff]
      · simp [bnd_cntSer, hs, bnd_AL_coeff]

/-- **The counting inequality** (design II.5). On the torus of even side `L ≥ 4`, for `z ≥ 0`,
every tie-break `τ`, every root `ρ` at a site `s` and every phantom parent `par` at a neighbouring
site (or none): `cnt(ι, ρ, s, par) ≤ (|ι| - 1)! [x^{|ι|}] S(s, par)`. -/
theorem bnd_cnt_le (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hLe : Even L) {z : ℝ} (hz : 0 ≤ z)
    (ι : Type) [Fintype ι] [DecidableEq ι] (τ : Sym2 ι → ℝ) (hτ : bnd_IsTie τ) (ρ : ι)
    (s : InfraSite L) (par : Option (InfraSite L)) (hpar : ∀ p, par = some p → p ∈ bnd_nbr L s) :
    bnd_cnt L z ι τ ρ s par ≤
      ((Fintype.card ι - 1).factorial : ℝ) *
        PowerSeries.coeff (Fintype.card ι) (bnd_cntSer L z s par) := by
  have key : ∀ (n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ = n →
      ∀ (τ : Sym2 κ → ℝ), bnd_IsTie τ → ∀ (c : κ) (t : InfraSite L)
        (q : Option (InfraSite L)), (∀ p, q = some p → p ∈ bnd_nbr L t) →
        bnd_cnt L z κ τ c t q ≤ ((Fintype.card κ - 1).factorial : ℝ) *
          PowerSeries.coeff (Fintype.card κ) (bnd_cntSer L z t q) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro κ _ _ hκ τ' hτ' c t q hq
      exact bnd_aux_tc_step L hL hLe hz κ
        (fun κ' _ _ hlt ↦ ihn _ (hκ ▸ hlt) κ' rfl) τ' hτ' c t q hq
  exact key _ ι rfl τ hτ ρ s par hpar

/-- The counting inequality for the labels `Fin m`, root `0`, no parent:
`cnt ≤ (m - 1)! [x^m] B_H` (`s` even) resp. `B_L` (`s` odd). -/
theorem bnd_cnt_root_le (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hLe : Even L) {z : ℝ} (hz : 0 ≤ z)
    (m : ℕ) (hm : 1 ≤ m) (s : InfraSite L) :
    bnd_cnt L z (Fin m) (bnd_tau0 (Fin m)) ⟨0, hm⟩ s none ≤
      ((m - 1).factorial : ℝ) *
        PowerSeries.coeff m (if bnd_even L s then bnd_BH z else bnd_BL z) := by
  have h := bnd_cnt_le L hL hLe hz (Fin m) (bnd_tau0 (Fin m)) (bnd_tau0_isTie (Fin m)) ⟨0, hm⟩
    s none (fun p h ↦ by simp at h)
  rw [Fintype.card_fin] at h
  refine h.trans_eq ?_
  unfold bnd_cntSer
  split_ifs <;> simp_all

end

end Ising3D
