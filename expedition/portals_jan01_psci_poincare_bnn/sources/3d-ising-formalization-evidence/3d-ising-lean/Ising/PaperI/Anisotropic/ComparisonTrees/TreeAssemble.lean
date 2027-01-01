import Ising.PaperI.Anisotropic.ComparisonTrees.TreeLocal
import Ising.PaperI.Anisotropic.ComparisonTrees.TreeFamily

/-!
# The tree-amplitude lemma along the manuscript's route (audit gap G1(c), G1(d))

`manuscript/ising_obstructions_combined.tex`, l.2722-2781 (proof of Lemma
`aniso:tree-amplitude`). `J` is an all-odd tree on a set `S` of `2r` sites with degrees `1` or
`3`, `ζ` a primitive `r`-th root of unity, `lab` distinct integer labels of the edges. The
library's tree amplitude is `a_J = bondAmp J = chainSum bondGain J`, the sum over the ordered
partitions of the edges of the products of the prefix factors `q^{h(C)} / (1 - q^{h(C)})`
(eq. `aniso:amplitude`, `BondAmp.lean`).

* `combQ2A_tree_prefix_factor` (l.2735-2740): for the specialisation `v_e = ζ^{α_e}` of a family
  of local orders and a prefix `C` compatible with it, `U_C = ζ^{|∂C|/2}`; for a proper non-empty
  prefix `1 - U_C ≠ 0` and `U_C / (1 - U_C)` is the value at `ζ` of the prefix factor
  `bondGain C` of `aniso:amplitude`.
* `combQ2A_tree_amp_eq_sum_blockSum` (l.2738, l.2753-2756): `a_J(ζ)` is the sum over the
  local-order families `σ` of their block sums (TAp4) with the prefix factors `U_C / (1 - U_C)`
  of `v_e = ζ^{α_e}`: every ordered partition belongs to exactly one family
  (`combQ2A_tree_existsUnique_family`, `combQ2A_tree_family_sum`), and on the prefixes of that
  family the prefix factors match.
* `combQ2A_tree_amp_eq_sum_arcs` (l.2753-2756): by the block grouping on the comparison tree
  (`combQ2A_tree_block_grouping`), `a_J(ζ) = Σ_σ ∏_a U_a^{ε_a} / (1 - U_a)`: the specialised
  identities `aniso:gap-product` summed over all families.
* `combQ2A_tree_sum_arcs_eq_prod` (l.2756-2758): the local choices at distinct trivalent
  vertices are independent, so the sum over the families factors into a product over the
  trivalent vertices of the six-order sums `aniso:six-orders`.
* `combQ2A_tree_product_formula` (l.2779-2781): `u₁u₂u₃ = ζ` at each trivalent vertex, and the
  product over the trivalent vertices gives `a_J(ζ) = ∏_v -2(1 - ζ) / ∏_a (1 - ζ^{t_a(v)})`
  (the statement of `combA_main_treeAmplitude`, there proved by induction over cherries).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

section Assemble

variable {J : Finset Bond} {S : Finset Site} {r : ℕ}

/-- **The prefix factors match those of `aniso:amplitude`** (l.2735-2740). For a family of local
orders, the specialisation `v_e = ζ^{α_e}` (`ζ` a primitive `r`-th root of unity) and a prefix
`C` compatible with the local orders, `U_C = ∏_{e ∈ C} v_e = ζ^{|∂C|/2}`; if `C` is non-empty
and proper, `1 - U_C ≠ 0` (as `1 ≤ |∂C|/2 ≤ r - 1`), the prefix factor
`bondGain C = q^{|∂C|/2} / (1 - q^{|∂C|/2})` of `aniso:amplitude` is regular at `ζ`, and its
value is `U_C / (1 - U_C)`. -/
theorem combQ2A_tree_prefix_factor (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {ord : Site → Fin 3 → Bond}
    (hord : combQA_IsLocalOrder J S ord) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r)
    {C : Finset Bond} (hC : combQA_IsPrefix J S ord C) :
    ∏ e ∈ C, ζ ^ combQA_alpha J S ord e = ζ ^ ((oddSites C).card / 2) ∧
      (C ≠ ∅ → C ≠ J → 1 - ∏ e ∈ C, ζ ^ combQA_alpha J S ord e ≠ 0 ∧
        bondGain C ∈ regAt ζ ∧
        ratEval ζ (bondGain C) = (∏ e ∈ C, ζ ^ combQA_alpha J S ord e) /
          (1 - ∏ e ∈ C, ζ ^ combQA_alpha J S ord e)) := by
  have hJc := hJ.2.1
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hw := combQA_prefix_weight hJ hdeg hord hC hζ0
  refine ⟨hw, fun hne hCJ ↦ ?_⟩
  have hss : C ⊂ J := Finset.ssubset_iff_subset_ne.2 ⟨hC.1, hCJ⟩
  have hb := card_oddSites_half_of_isOddSpanTree hJ hss hne
  rw [hS] at hb
  have hlt : (oddSites C).card / 2 < r := by omega
  have hnd : ¬ r ∣ (oddSites C).card / 2 := Nat.not_dvd_of_pos_of_lt hb.1 hlt
  have h1 : ζ ^ ((oddSites C).card / 2) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hb.1.ne' hlt
  obtain ⟨hreg, hval⟩ := bondGain_mem_regAt hζ hnd
  refine ⟨by rw [hw]; exact sub_ne_zero.2 h1.symm, hreg, ?_⟩
  rw [hval, hw, bondGainAt]

/-- The gap conditions on the edge-events single out exactly one local-order family: the
hypothesis of `combQ2A_tree_family_sum` for the families `combQ2A_tree_ord`. -/
theorem combQ2A_tree_huniq {lab : Bond → ℤ} (hlab : Set.InjOn lab J) (T : J → ℤ) :
    ∃! σ : combA_trivalent J S → Equiv.Perm (Fin 3),
      ∀ a ∈ combQ2A_tree_arcsV J S (combQ2A_tree_ord J S lab σ),
        (combQ2A_tree_epsV J lab a : ℤ) ≤ T a.2 - T a.1 := by
  refine (existsUnique_congr fun σ ↦ ?_).2
    (combQ2A_tree_existsUnique_family hlab (combQ2A_tree_ext J T))
  rw [combQ2A_tree_gapV_iff (combQ2A_tree_isLocalOrder hlab σ) lab T,
    combQ2A_tree_realises_iff (combQ2A_tree_isLocalOrder hlab σ) hlab]

/-- **G1(c): the amplitude as a sum over the local-order families** (l.2738, l.2753-2756). The
value `a_J(ζ)` of the tree amplitude (the sum over all ordered partitions of the edges) is the
sum over the local-order families `σ` of their block sums (the ordered equal-time block
partitions compatible with the local orders and the label tie-break) with the prefix factors
`U_C / (1 - U_C)` of the specialisation `v_e = ζ^{α_e}` of that family. -/
theorem combQ2A_tree_amp_eq_sum_blockSum (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) {lab : Bond → ℤ} (hlab : Set.InjOn lab J) :
    ratEval ζ (bondAmp J) = ∑ σ : combA_trivalent J S → Equiv.Perm (Fin 3),
      combQA_blockSum (combQ2A_tree_arcsV J S (combQ2A_tree_ord J S lab σ))
        (combQ2A_tree_epsV J lab)
        (fun C ↦ (∏ e ∈ C, ζ ^ combQA_alpha J S (combQ2A_tree_ord J S lab σ) e.1) /
          (1 - ∏ e ∈ C, ζ ^ combQA_alpha J S (combQ2A_tree_ord J S lab σ) e.1))
        Finset.univ := by
  have hJc := hJ.2.1
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  rw [ratEval_bondAmp hζ hJ hS, combQ2A_tree_chainSum_subtype J (bondGainAt ζ),
    combQ2A_tree_family_sum (fun σ ↦ combQ2A_tree_arcsV J S (combQ2A_tree_ord J S lab σ))
      (combQ2A_tree_epsV J lab) (fun _ a _ ↦ combQ2A_tree_eps_le_one lab _)
      (combQ2A_tree_huniq hlab)]
  refine Finset.sum_congr rfl fun σ _ ↦ combQ2A_tree_blockSum_congr_ideal _ _ _ _ _
    fun X _ _ hI ↦ ?_
  have hord := combQ2A_tree_isLocalOrder (S := S) hlab σ
  have hP := (combQ2A_tree_isIdeal_iff hord X).1 hI
  have hw := combQA_prefix_weight hJ hdeg hord hP hζ0
  have hprod : ∏ e ∈ X, ζ ^ combQA_alpha J S (combQ2A_tree_ord J S lab σ) e.1 =
      ∏ e ∈ X.map (Function.Embedding.subtype (· ∈ J)),
        ζ ^ combQA_alpha J S (combQ2A_tree_ord J S lab σ) e := by
    rw [Finset.prod_map]
    rfl
  rw [hprod, hw, bondGainAt]

/-- **G1(c): the specialised gap-product identities summed over all families**
(l.2753-2756). `a_J(ζ) = Σ_σ ∏_a U_a^{ε_a} / (1 - U_a)`, the product over the comparison arcs
of the family `σ`, with `U_a` the product of `v_e = ζ^{α_e}` over the arc cut. -/
theorem combQ2A_tree_amp_eq_sum_arcs (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) {lab : Bond → ℤ} (hlab : Set.InjOn lab J) :
    ratEval ζ (bondAmp J) = ∑ σ : combA_trivalent J S → Equiv.Perm (Fin 3),
      ∏ a ∈ combQA_arcs J S (combQ2A_tree_ord J S lab σ),
        combQ2A_tree_arcFactor J S (combQ2A_tree_ord J S lab σ) lab ζ a := by
  have hJc := hJ.2.1
  have hdeg3 : ∀ v ∈ S, bondDegree J v ≤ 3 := fun v hv ↦ by
    rcases hdeg v hv with h | h <;> omega
  rw [combQ2A_tree_amp_eq_sum_blockSum hJ hS hdeg hζ hlab]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hord := combQ2A_tree_isLocalOrder (S := S) hlab σ
  have ht : ∀ v ∈ combA_trivalent J S, ∀ i : Fin 3,
      ζ ^ (((combA_branch J v (combQ2A_tree_ord J S lab σ v i)).card + 1) / 2) ≠ 1 := by
    intro v hv i
    obtain ⟨hb, -⟩ := combA_branch_t_bounds hJ hS hdeg3 hv
    obtain ⟨-, hlo, hhi⟩ := hb _ (((hord v hv).2 _).2 ⟨i, rfl⟩)
    exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have hU : ∀ a ∈ combQA_arcs J S (combQ2A_tree_ord J S lab σ),
      ∏ z ∈ combQA_arcCut J S (combQ2A_tree_ord J S lab σ) a.1 a.2,
        ζ ^ combQA_alpha J S (combQ2A_tree_ord J S lab σ) z ≠ 1 := by
    intro a ha
    obtain ⟨v, hv, rfl | rfl⟩ := combQA_ord_mem_arcs.1 ha
    · rw [(combQA_arc_weight hJ hS hdeg hord hv hζ).1]
      exact ht v hv 0
    · rw [(combQA_arc_weight hJ hS hdeg hord hv hζ).2]
      exact fun h ↦ ht v hv 2 (inv_eq_one.1 h)
  have hC : ∀ C : Finset Bond, combQA_IsPrefix J S (combQ2A_tree_ord J S lab σ) C →
      C.Nonempty → C ≠ J → ∏ e ∈ C, ζ ^ combQA_alpha J S (combQ2A_tree_ord J S lab σ) e ≠ 1 := by
    intro C hC hne hCJ
    have h := ((combQ2A_tree_prefix_factor hJ hS hdeg hord hζ hC).2
      (Finset.ne_empty_iff_nonempty.2 hne) hCJ).1
    exact fun h1 ↦ h (by rw [h1, sub_self])
  rw [combQ2A_tree_block_grouping hJ hS hdeg hord lab
    (fun e ↦ ζ ^ combQA_alpha J S (combQ2A_tree_ord J S lab σ) e)
    ((combQA_alpha_sum hJ hS hdeg hord).2.2.2 ζ hζ.pow_eq_one) hU hC]
  rfl

/-- **G1(c): the local choices are independent** (l.2756-2758). Summing the products over the
comparison arcs over all families, the factors of the two arcs at a trivalent vertex combine
into the summand of `aniso:six-orders` of its local order, and the sum over the families is the
product over the trivalent vertices of the six-order sums. -/
theorem combQ2A_tree_sum_arcs_eq_prod (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) {lab : Bond → ℤ} (hlab : Set.InjOn lab J) :
    ∑ σ : combA_trivalent J S → Equiv.Perm (Fin 3),
        ∏ a ∈ combQA_arcs J S (combQ2A_tree_ord J S lab σ),
          combQ2A_tree_arcFactor J S (combQ2A_tree_ord J S lab σ) lab ζ a =
      ∏ v : combA_trivalent J S, ∑ π : Equiv.Perm (Fin 3),
        combQA_sixTerm (combQ2A_tree_u J lab ζ v) (π 0) (π 1) (π 2) := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [combQ2A_tree_prod_arcs (combQ2A_tree_isLocalOrder hlab σ), ← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  exact combQ2A_tree_arc_factor hJ hS hdeg hlab hζ σ v.2

/-- **G1(d): the product formula along the manuscript's route** (l.2779-2781). For distinct edge
labels `lab`, `a_J(ζ)` is the product over the trivalent vertices of the local six-order sums,
each equal to `-2(1 - ζ) / ∏_{b at v} (1 - ζ^{t_b(v)})` because `u₁u₂u₃ = ζ^{r+1} = ζ`. -/
theorem combQ2A_tree_product_formula_lab (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) {lab : Bond → ℤ} (hlab : Set.InjOn lab J) :
    ratEval ζ (bondAmp J) =
      ∏ v ∈ S.filter (fun v ↦ bondDegree J v = 3),
        -2 * (1 - ζ) / ∏ b ∈ combA_incident J v,
          (1 - ζ ^ (((combA_branch J v b).card + 1) / 2)) := by
  rw [combQ2A_tree_amp_eq_sum_arcs hJ hS hdeg hζ hlab,
    combQ2A_tree_sum_arcs_eq_prod hJ hS hdeg hζ hlab]
  change _ = ∏ v ∈ combA_trivalent J S, _
  rw [← Finset.prod_coe_sort (combA_trivalent J S)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  exact (combQ2A_tree_local_sum hJ hS hdeg hlab hζ v.2).2

/-- Distinct integer labels of the bonds of a finite set exist: number them. -/
theorem combQ2A_tree_exists_labels (J : Finset Bond) : ∃ lab : Bond → ℤ, Set.InjOn lab J := by
  classical
  refine ⟨fun b ↦ if h : b ∈ J then ((J.equivFin ⟨b, h⟩ : ℕ) : ℤ) else 0, ?_⟩
  intro b hb c hc h
  simp only [Finset.mem_coe.1 hb, Finset.mem_coe.1 hc, ↓reduceDIte, Nat.cast_inj] at h
  exact congrArg Subtype.val (J.equivFin.injective (Fin.ext h))

/-- **Lemma `aniso:tree-amplitude` (eq. `aniso:product-formula-main`) along the manuscript's
route** (l.2676-2781): `a_J(ζ) = ∏_{v trivalent} -2(1 - ζ) / ∏_{b at v} (1 - ζ^{t_b(v)})` for
every primitive `r`-th root of unity `ζ`, derived from the comparison trees, the gap products,
the block grouping, the sum over the local-order families and the six local orders. -/
theorem combQ2A_tree_product_formula (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) :
    ratEval ζ (bondAmp J) =
      ∏ v ∈ S.filter (fun v ↦ bondDegree J v = 3),
        -2 * (1 - ζ) / ∏ b ∈ combA_incident J v,
          (1 - ζ ^ (((combA_branch J v b).card + 1) / 2)) := by
  obtain ⟨lab, hlab⟩ := combQ2A_tree_exists_labels J
  exact combQ2A_tree_product_formula_lab hJ hS hdeg hζ hlab

end Assemble

end Ising3D
