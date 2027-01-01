import Ising.PaperI.Anisotropic.ComparisonTrees.TreeFamily
import Ising.PaperI.Anisotropic.ComparisonTrees.TreeComp
import Ising.PaperI.Anisotropic.ComparisonTrees.TreeLocal
import Ising.PaperI.Anisotropic.ComparisonTrees.TreeAssemble

/-!
# Audit gap G1: the tree-amplitude lemma along the manuscript's route (Appendix A)

`manuscript/ising_obstructions_combined.tex`, l.2676-2781, proof of Lemma
`aniso:tree-amplitude`. The verifier's report
`IsingNonDFinite_data/evidence/audit3_2026_12_01/AUDIT4_verification_2026_12_01.txt`
(PART QA-1, RESIDUAL GAPS, item G1) found every displayed formula of Appendix A proved
(TAp2-TAp6, `CombQATreeOrder.lean`, `CombQAGapProduct.lean`, `CombQAElem.lean`) but the proof
not assembled along the manuscript's route. The four final statements below close the four
parts of G1; the product formula itself was already in the library by an induction over
cherries (`combA_main_treeAmplitude`) and is here derived a second time along the manuscript's
route (`combQ2A_tree_main_G1d`). The hand-off document is
`IsingNonDFinite_data/evidence/audit3_2026_12_01/HANDOFF_Q2ATree.md`.

| gap | tex lines | final statement | files |
|---|---|---|---|
| G1(a) | l.2668-2720 | `combQ2A_tree_main_G1a` | `CombQ2ATreeComp` |
| G1(b) | l.2677-2684 | `combQ2A_tree_main_G1b` | `CombQ2ATreeComp` |
| G1(c) | l.2735-2758 | `combQ2A_tree_main_G1c` | `…Family`, `…Local`, `…Assemble` |
| G1(d) | l.2757-2781 | `combQ2A_tree_main_G1d` | `CombQ2ATreeLocal`, `…Assemble` |

Setting: `J` an all-odd tree on a set `S` of `2r` lattice sites with degrees `1` or `3`
(`IsOddSpanTree`, the trees of the manuscript, l.641-644), `ord` a family of local orders
(`combQA_IsLocalOrder`), `lab : Bond → ℤ` labels that are distinct on `J`, `ζ` a primitive
`r`-th root of unity; the edge-events are the elements of the type `↥J`. Time assignments are
functions `T : Bond → ℤ` (only their values on `J` matter; in the gap product they are taken to
vanish off `J`), and an ordered partition `(B₁, …, B_s)` is identified with its block-index
function.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

universe u

/-- **Audit gap G1(a)** (PART QA-1, entries TAp2-TAp5; tex l.2668-2720). TAp3/TAp4 instantiated
on the comparison tree of TAp2. For an all-odd tree `J` on `2r` sites with degrees `1` or `3`, a
family of local orders `ord` and distinct edge labels `lab`:
1. the comparison graph on the edge-events `↥J` is a tree, oriented by the comparison arcs
   (`ε_a = 1_{label(e) > label(e')}` on the arc `a : e → e'`);
2. the two definitions of the cut `D_a` agree: the tail side `combQA_tailSide` of TAp3/TAp4 is
   the arc cut `combQA_arcCut` of TAp5;
3. the order ideals of the comparison orientation are the prefixes compatible with the local
   orders (l.2711), and the cut identity `U_C = ∏_{a leaves C} U_a` holds for them when
   `∏_e v_e = 1` (l.2711-2715);
4. eq. `aniso:gap-product` (l.2692-2697) for positive `v` with `∏_e v_e = 1` and all
   `U_a < 1`: the sum over the time assignments anchored at `e₀` realising the local orders
   with label tie-break of `∏_e v_e^{-T_e}` is `∏_a U_a^{ε_a} / (1 - U_a)`; on this domain
   `0 < U_C < 1` for every proper non-empty prefix (l.2716), and (l.2717-2719) the same series
   has the block sum of the ordered equal-time block partitions as its value;
5. the block grouping (l.2704-2720) over any field: the block sum with the prefix factors
   `U_C / (1 - U_C)` is `∏_a U_a^{ε_a} / (1 - U_a)` when no `U_a` and no `U_C` (`C` a proper
   non-empty prefix) equals `1`. -/
theorem combQ2A_tree_main_G1a {J : Finset Bond} {S : Finset Site} {r : ℕ}
    (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {ord : Site → Fin 3 → Bond}
    (hord : combQA_IsLocalOrder J S ord) {lab : Bond → ℤ} (hlab : Set.InjOn lab J) :
    (combQ2A_tree_graph J S ord).IsTree ∧
      combQA_IsOrientation (combQ2A_tree_graph J S ord) (combQ2A_tree_arcsV J S ord) ∧
      (∀ a : J × J, (combQA_tailSide (combQ2A_tree_graph J S ord) a).map
          (Function.Embedding.subtype (· ∈ J)) = combQA_arcCut J S ord a.1.1 a.2.1) ∧
      (∀ C : Finset J, combQA_gap_IsIdeal (combQ2A_tree_arcsV J S ord) C ↔
          combQA_IsPrefix J S ord (C.map (Function.Embedding.subtype (· ∈ J)))) ∧
      (∀ (M : Type u) [CommMonoid M] (v : Bond → M), ∏ e ∈ J, v e = 1 →
        ∀ C : Finset Bond, combQA_IsPrefix J S ord C →
          ∏ e ∈ C, v e = ∏ a ∈ (combQA_arcs J S ord).filter (fun a ↦ a.1 ∈ C ∧ a.2 ∉ C),
            ∏ z ∈ combQA_arcCut J S ord a.1 a.2, v z) ∧
      (∀ e₀ ∈ J, ∀ v : Bond → ℝ, (∀ e ∈ J, 0 < v e) → ∏ e ∈ J, v e = 1 →
        (∀ a ∈ combQA_arcs J S ord, ∏ z ∈ combQA_arcCut J S ord a.1 a.2, v z < 1) →
        (∀ C : Finset Bond, combQA_IsPrefix J S ord C → C.Nonempty → C ≠ J →
          0 < ∏ e ∈ C, v e ∧ ∏ e ∈ C, v e < 1) ∧
        HasSum (fun T : {T : Bond → ℤ // (∀ e, e ∉ J → T e = 0) ∧ T e₀ = 0 ∧
            combQ2A_tree_Realises J S ord lab T} ↦ ∏ e ∈ J, v e ^ (-(T.1 e)))
          (∏ a ∈ combQA_arcs J S ord, (∏ z ∈ combQA_arcCut J S ord a.1 a.2, v z) ^
            combQ2A_tree_eps lab a / (1 - ∏ z ∈ combQA_arcCut J S ord a.1 a.2, v z)) ∧
        HasSum (fun T : {T : Bond → ℤ // (∀ e, e ∉ J → T e = 0) ∧ T e₀ = 0 ∧
            combQ2A_tree_Realises J S ord lab T} ↦ ∏ e ∈ J, v e ^ (-(T.1 e)))
          (combQA_blockSum (combQ2A_tree_arcsV J S ord) (combQ2A_tree_epsV J lab)
            (fun C ↦ (∏ e ∈ C, v e.1) / (1 - ∏ e ∈ C, v e.1)) Finset.univ)) ∧
      ∀ (K : Type u) [Field K] (v : Bond → K), ∏ e ∈ J, v e = 1 →
        (∀ a ∈ combQA_arcs J S ord, ∏ z ∈ combQA_arcCut J S ord a.1 a.2, v z ≠ 1) →
        (∀ C : Finset Bond, combQA_IsPrefix J S ord C → C.Nonempty → C ≠ J →
          ∏ e ∈ C, v e ≠ 1) →
        combQA_blockSum (combQ2A_tree_arcsV J S ord) (combQ2A_tree_epsV J lab)
            (fun C ↦ (∏ e ∈ C, v e.1) / (1 - ∏ e ∈ C, v e.1)) Finset.univ =
          ∏ a ∈ combQA_arcs J S ord, (∏ z ∈ combQA_arcCut J S ord a.1 a.2, v z) ^
            combQ2A_tree_eps lab a / (1 - ∏ z ∈ combQA_arcCut J S ord a.1 a.2, v z) :=
  ⟨combQ2A_tree_graph_isTree hJ hS hdeg hord, combQ2A_tree_isOrientation hJ hS hdeg hord,
    combQ2A_tree_tailSide_map hord, combQ2A_tree_isIdeal_iff hord,
    fun _ _ v hprod _ hC ↦ combQ2A_tree_cut_identity hJ hS hdeg hord v hprod hC,
    fun _ he₀ v hv hprod hU ↦ ⟨fun _ hC hne hCJ ↦
        combQ2A_tree_cut_lt_one hJ hS hdeg hord v hv hprod hU hC hne hCJ,
      combQ2A_tree_gap_product hJ hS hdeg hord hlab he₀ v hv hprod hU,
      combQ2A_tree_same_sum hJ hS hdeg hord hlab he₀ v hv hprod hU⟩,
    fun _ _ v hprod hU hC ↦ combQ2A_tree_block_grouping hJ hS hdeg hord lab v hprod hU hC⟩

/-- **Audit gap G1(b)** (PART QA-1, entry TAp3; tex l.2677-2684). For a family of local orders
and labels distinct on `J`: an integer time assignment `T` realises the local orders with ties
broken by increasing edge label (at every trivalent vertex the keys `(T_e, label(e))` increase
lexicographically along the local order) iff its gap along every comparison arc `a : e → e'`
satisfies `g_a = T_{e'} - T_e ≥ ε_a = 1_{label(e) > label(e')}`. In particular the index set of
TAp3 on the comparison tree (gap conditions on the edge-events) is the set of time assignments
realising the local orders. -/
theorem combQ2A_tree_main_G1b {J : Finset Bond} {S : Finset Site} {ord : Site → Fin 3 → Bond}
    (hord : combQA_IsLocalOrder J S ord) {lab : Bond → ℤ} (hlab : Set.InjOn lab J) :
    (∀ T : Bond → ℤ, combQ2A_tree_Realises J S ord lab T ↔
        ∀ a ∈ combQA_arcs J S ord, (combQ2A_tree_eps lab a : ℤ) ≤ T a.2 - T a.1) ∧
      ∀ T : J → ℤ, (∀ p ∈ combQ2A_tree_arcsV J S ord,
          (combQ2A_tree_epsV J lab p : ℤ) ≤ T p.2 - T p.1) ↔
        combQ2A_tree_Realises J S ord lab (combQ2A_tree_ext J T) :=
  ⟨combQ2A_tree_realises_iff hord hlab, fun T ↦ by
    rw [combQ2A_tree_gapV_iff hord lab T, combQ2A_tree_realises_iff hord hlab]⟩

/-- **Audit gap G1(c)** (PART QA-1, entries TAp5, TAp6; tex l.2735-2740 and l.2753-2758). For an
all-odd tree `J` on `2r` sites with degrees `1` or `3`, a primitive `r`-th root of unity `ζ` and
labels `lab` distinct on `J`; the local-order families are `combQ2A_tree_ord J S lab σ`,
`σ_v ∈ S₃` at each trivalent vertex:
1. the prefix factors match those of `aniso:amplitude` (l.2738): for every family of local
   orders and the specialisation `v_e = ζ^{α_e}`, a proper non-empty prefix `C` has
   `U_C = ζ^{|∂C|/2}`, `1 - U_C ≠ 0`, and `U_C / (1 - U_C)` is the value at `ζ` of the prefix
   factor `bondGain C = q^{|∂C|/2} / (1 - q^{|∂C|/2})`;
2. every ordered partition belongs to a unique local-order family (l.2753): every integer time
   assignment realises the local orders of exactly one `σ`; and every family of local orders is
   `combQ2A_tree_ord J S lab σ` (at the trivalent vertices) for exactly one `σ`;
3. sum over the families (l.2753-2756): for every weight `g`, the sum over the ordered
   partitions of the edge-events (`chainSum`) is the sum over the families of their block sums;
   hence `a_J(ζ)` (`bondAmp`) is the sum over the families of the block sums with the prefix
   factors of `v_e = ζ^{α_e}`, i.e. of the specialised identities
   `Σ_σ ∏_a U_a^{ε_a} / (1 - U_a)`;
4. the local choices are independent (l.2756-2758): that sum is the product over the trivalent
   vertices of the six-order sums of `aniso:six-orders` with `u = ζ^{t}`. -/
theorem combQ2A_tree_main_G1c {J : Finset Bond} {S : Finset Site} {r : ℕ}
    (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) {lab : Bond → ℤ} (hlab : Set.InjOn lab J) :
    (∀ ord : Site → Fin 3 → Bond, combQA_IsLocalOrder J S ord → ∀ C : Finset Bond,
      combQA_IsPrefix J S ord C → C ≠ ∅ → C ≠ J →
        ∏ e ∈ C, ζ ^ combQA_alpha J S ord e = ζ ^ ((oddSites C).card / 2) ∧
        1 - ∏ e ∈ C, ζ ^ combQA_alpha J S ord e ≠ 0 ∧ bondGain C ∈ regAt ζ ∧
        ratEval ζ (bondGain C) = (∏ e ∈ C, ζ ^ combQA_alpha J S ord e) /
          (1 - ∏ e ∈ C, ζ ^ combQA_alpha J S ord e)) ∧
      (∀ T : Bond → ℤ, ∃! σ : combA_trivalent J S → Equiv.Perm (Fin 3),
        combQ2A_tree_Realises J S (combQ2A_tree_ord J S lab σ) lab T) ∧
      (∀ ord : Site → Fin 3 → Bond, combQA_IsLocalOrder J S ord →
        ∃! σ : combA_trivalent J S → Equiv.Perm (Fin 3),
          ∀ v ∈ combA_trivalent J S, ord v = combQ2A_tree_ord J S lab σ v) ∧
      (∀ g : Finset J → ℂ, chainSum g Finset.univ = ∑ σ : combA_trivalent J S →
        Equiv.Perm (Fin 3), combQA_blockSum (combQ2A_tree_arcsV J S (combQ2A_tree_ord J S lab σ))
          (combQ2A_tree_epsV J lab) g Finset.univ) ∧
      ratEval ζ (bondAmp J) = ∑ σ : combA_trivalent J S → Equiv.Perm (Fin 3),
        combQA_blockSum (combQ2A_tree_arcsV J S (combQ2A_tree_ord J S lab σ))
          (combQ2A_tree_epsV J lab)
          (fun C ↦ (∏ e ∈ C, ζ ^ combQA_alpha J S (combQ2A_tree_ord J S lab σ) e.1) /
            (1 - ∏ e ∈ C, ζ ^ combQA_alpha J S (combQ2A_tree_ord J S lab σ) e.1))
          Finset.univ ∧
      ratEval ζ (bondAmp J) = ∑ σ : combA_trivalent J S → Equiv.Perm (Fin 3),
        ∏ a ∈ combQA_arcs J S (combQ2A_tree_ord J S lab σ),
          combQ2A_tree_arcFactor J S (combQ2A_tree_ord J S lab σ) lab ζ a ∧
      ∑ σ : combA_trivalent J S → Equiv.Perm (Fin 3),
          ∏ a ∈ combQA_arcs J S (combQ2A_tree_ord J S lab σ),
            combQ2A_tree_arcFactor J S (combQ2A_tree_ord J S lab σ) lab ζ a =
        ∏ v : combA_trivalent J S, ∑ π : Equiv.Perm (Fin 3),
          combQA_sixTerm (combQ2A_tree_u J lab ζ v) (π 0) (π 1) (π 2) := by
  refine ⟨fun ord hord C hC hne hCJ ↦ ?_, combQ2A_tree_existsUnique_family hlab,
    fun ord hord ↦ combQ2A_tree_family_param hlab hord, fun g ↦ ?_,
    combQ2A_tree_amp_eq_sum_blockSum hJ hS hdeg hζ hlab,
    combQ2A_tree_amp_eq_sum_arcs hJ hS hdeg hζ hlab,
    combQ2A_tree_sum_arcs_eq_prod hJ hS hdeg hζ hlab⟩
  · obtain ⟨h1, h2⟩ := combQ2A_tree_prefix_factor hJ hS hdeg hord hζ hC
    exact ⟨h1, h2 hne hCJ⟩
  · exact combQ2A_tree_family_sum _ _ (fun _ a _ ↦ combQ2A_tree_eps_le_one lab _)
      (combQ2A_tree_huniq hlab) g

/-- **Audit gap G1(d)** (PART QA-1, entry TAp6; tex l.2757-2781). For an all-odd tree `J` on
`2r` sites with degrees `1` or `3` and a primitive `r`-th root of unity `ζ`:
1. `u₁u₂u₃ = ζ^{r+1} = ζ` at every trivalent vertex, `u_a = ζ^{t_a(v)}`, `t = (b + 1)/2`;
2. for labels distinct on `J` (the bonds at `v` relabelled by increasing label), the local sum
   of `aniso:six-orders` over the six local orders is `-2(1 - ζ) / ∏_a (1 - ζ^{t_a(v)})`;
3. taking the product over all trivalent vertices yields the formula
   `a_J(ζ) = ∏_{deg v = 3} -2(1 - ζ) / ∏_a (1 - ζ^{t_a(v)})` (eq.
   `aniso:product-formula-main`), derived here along the manuscript's route (comparison tree,
   gap product, block grouping, sum over the families, six orders); the same statement is the
   first clause of `combA_main_treeAmplitude`, proved there by induction over cherries. -/
theorem combQ2A_tree_main_G1d {J : Finset Bond} {S : Finset Site} {r : ℕ}
    (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) :
    (∀ v ∈ combA_trivalent J S,
      ∏ b ∈ combA_incident J v, ζ ^ (((combA_branch J v b).card + 1) / 2) = ζ) ∧
      (∀ lab : Bond → ℤ, Set.InjOn lab J → ∀ v ∈ combA_trivalent J S,
        combQ2A_tree_u J lab ζ v 0 * combQ2A_tree_u J lab ζ v 1 * combQ2A_tree_u J lab ζ v 2 =
          ζ ∧
        ∑ π : Equiv.Perm (Fin 3), combQA_sixTerm (combQ2A_tree_u J lab ζ v) (π 0) (π 1) (π 2) =
          -2 * (1 - ζ) / ∏ b ∈ combA_incident J v,
            (1 - ζ ^ (((combA_branch J v b).card + 1) / 2))) ∧
      ratEval ζ (bondAmp J) =
        ∏ v ∈ S.filter (fun v ↦ bondDegree J v = 3),
          -2 * (1 - ζ) / ∏ b ∈ combA_incident J v,
            (1 - ζ ^ (((combA_branch J v b).card + 1) / 2)) := by
  refine ⟨fun v hv ↦ ?_, fun lab hlab v hv ↦ combQ2A_tree_local_sum hJ hS hdeg hlab hζ hv,
    combQ2A_tree_product_formula hJ hS hdeg hζ⟩
  have hdeg3 : ∀ v ∈ S, bondDegree J v ≤ 3 := fun v hv ↦ by
    rcases hdeg v hv with h | h <;> omega
  rw [Finset.prod_pow_eq_pow_sum, (combA_branch_t_bounds hJ hS hdeg3 hv).2, pow_succ,
    hζ.pow_eq_one, one_mul]

end Ising3D
