import Ising.Shared.Criticality.InfraredBounds.Definitions
import Ising.PaperII.Pressure.TreeExpansion.Occ
import Ising.PaperII.Pressure.TreeExpansion.Tree

/-!
# Order-34 speed-up S4, step II.4a: parity-ordered Penrose weights on the even torus

Design of 17 December 2026 (`IsingNonDFinite_data/evidence/paper2_2026_12_17/design_bounds/`,
`PLAN.md` section 3.2), first part of the proof of `bnd_treebound_parity` (`BndTree.lean`).

For a position vector `x : ι → (ℤ/L)³` of the labels, the pairs of labels get the weights
`w_x = cls_x + τ`, where `cls_x(a, b) = 2` if `x_a = x_b` is an even ("heavy") site, `1` if
`x_a = x_b` is an odd site, `0` otherwise, and `τ` is a tie-break with values in `[0, 1)`,
injective on the pairs of distinct labels (`bnd_IsTie`). So coincident pairs on even sites are
heavier than coincident pairs on odd sites, which are heavier than all other pairs.

* `bnd_even`, `bnd_nbr`: the parity of a site and its six neighbours; on the even torus
  neighbours have opposite parity (`bnd_even_nbr`) and half the sites are even
  (`bnd_sum_parity`);
* `bnd_cls`, `bnd_w`, `bnd_tau0`, `bnd_tauSub`: the weights; `bnd_w_inj` makes Penrose's
  identity `p2K_treesum` applicable for every `x`;
* `bnd_ew z`: the modulus of the Mayer function `F_q` as a function of `z = |q - 1|`
  (`bnd_norm_Fq`);
* `bnd_surv`: a tree survives for `x` if no coincident pair lies in `R(T)` (otherwise its term
  carries the factor `1 + F_q = 0`);
* `bnd_connSum_le`: Penrose's identity with the weights `w_x`, one `x` at a time, bounds the
  connected sum by the surviving trees.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

noncomputable section

/-! ### Parity classes and neighbours -/

/-- A site of the torus is *even* ("heavy") if its coordinate sum is even. On the torus of even
side this is the bipartition of the lattice (`bnd_even_nbr`). -/
def bnd_even (L : ℕ) (v : InfraSite L) : Prop := Even (∑ i, (v i).val)

instance bnd_even_decidable (L : ℕ) (v : InfraSite L) : Decidable (bnd_even L v) :=
  inferInstanceAs (Decidable (Even _))

/-- The neighbours of a site `s`: the sites `t` such that `s(s, t)` is a bond of the torus. -/
def bnd_nbr (L : ℕ) [NeZero L] (s : InfraSite L) : Finset (InfraSite L) :=
  Finset.univ.filter fun t ↦ s(s, t) ∈ infraEdges L

/-- Neighbourhood is symmetric. -/
theorem bnd_mem_nbr_comm (L : ℕ) [NeZero L] {s t : InfraSite L} :
    t ∈ bnd_nbr L s ↔ s ∈ bnd_nbr L t := by
  simp [bnd_nbr, Sym2.eq_swap]

/-- A site is not its own neighbour (`L ≥ 3`). -/
theorem bnd_nbr_ne (L : ℕ) [NeZero L] (hL : 3 ≤ L) {s t : InfraSite L} (ht : t ∈ bnd_nbr L s) :
    t ≠ s := by
  rintro rfl
  have h := (Finset.mem_filter.mp ht).2
  exact p2K_torus_loopless L hL _ h (Sym2.mk_isDiag_iff.mpr rfl)

/-- Sublattice parity of a site of the torus of even side, as an element of `ℤ/2`. -/
def bnd_aux_tw_par (L : ℕ) (hL : Even L) (x : InfraSite L) : ZMod 2 :=
  ∑ i, ZMod.castHom (even_iff_two_dvd.mp hL) (ZMod 2) (x i)

/-- The sublattice parity flips along every bond. -/
theorem bnd_aux_tw_par_step (L : ℕ) (hL : Even L) (x : InfraSite L) (i : Fin 3) :
    bnd_aux_tw_par L hL (x + infraUnit L i) = bnd_aux_tw_par L hL x + 1 := by
  unfold bnd_aux_tw_par infraUnit
  simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, map_one]
  · intro j _ hj; simp [hj]
  · simp

/-- A site is even exactly when its sublattice parity vanishes. -/
theorem bnd_aux_tw_even_iff (L : ℕ) [NeZero L] (hL : Even L) (x : InfraSite L) :
    bnd_even L x ↔ bnd_aux_tw_par L hL x = 0 := by
  unfold bnd_even bnd_aux_tw_par
  simp only [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff_even]

/-- For `L ≥ 3` every site has exactly six neighbours (`bulkModTwo_degree`: the six bonds at a
site are distinct). -/
theorem bnd_nbr_card (L : ℕ) [NeZero L] (hL : 3 ≤ L) (s : InfraSite L) :
    (bnd_nbr L s).card = 6 := by
  have hinj : Function.Injective fun t : InfraSite L ↦ s(s, t) := fun t t' h ↦
    Sym2.congr_right.mp h
  rw [← Finset.card_image_of_injective _ hinj, ← bulkModTwo_degree L hL s]
  congr 1
  ext e
  simp only [bnd_nbr, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht, Sym2.mem_mk_left _ _⟩
  · rintro ⟨he, hs⟩
    obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hs
    exact ⟨t, he, rfl⟩

set_option linter.unusedVariables false in
/-- **Bipartition.** On the torus of even side, a neighbour of a site has the opposite parity:
`t = s ± e_i`, and the coordinate `s_i ∈ {0, …, L - 1}` changes by `±1` or wraps between `L - 1`
and `0`, which changes the parity because `L` is even. -/
theorem bnd_even_nbr (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hLe : Even L) {s t : InfraSite L}
    (ht : t ∈ bnd_nbr L s) : bnd_even L t ↔ ¬ bnd_even L s := by
  rw [bnd_aux_tw_even_iff L hLe, bnd_aux_tw_even_iff L hLe]
  have hflip : ∀ a b : ZMod 2, (a = b + 1 ∨ b = a + 1) → (a = 0 ↔ ¬ b = 0) := by decide
  apply hflip
  have he := (Finset.mem_filter.mp ht).2
  obtain ⟨⟨x, i⟩, -, hx⟩ := Finset.mem_image.mp he
  rcases Sym2.eq_iff.mp hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (bnd_aux_tw_par_step L hLe _ i)
  · exact Or.inr (bnd_aux_tw_par_step L hLe _ i)

set_option linter.unusedVariables false in
/-- **Half the sites are even.** On the torus of even side, for all reals `a`, `b`,
`Σ_s (a if s even, b if s odd) = (L³/2)(a + b)` (the translation `s ↦ s + e_1` exchanges the two
classes). -/
theorem bnd_sum_parity (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hLe : Even L) (a b : ℝ) :
    ∑ s : InfraSite L, (if bnd_even L s then a else b) = ((L : ℝ) ^ 3 / 2) * (a + b) := by
  have hsw : ∑ s : InfraSite L, (if bnd_even L s then a else b) =
      ∑ s : InfraSite L, (if bnd_even L s then b else a) := by
    rw [← Equiv.sum_comp (Equiv.addRight (infraUnit L 0))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h := bnd_aux_tw_par_step L hLe s 0
    have hflip : ∀ c d : ZMod 2, c = d + 1 → (c = 0 ↔ ¬ d = 0) := by decide
    have hev : bnd_even L (s + infraUnit L 0) ↔ ¬ bnd_even L s := by
      rw [bnd_aux_tw_even_iff L hLe, bnd_aux_tw_even_iff L hLe]; exact hflip _ _ h
    by_cases hs : bnd_even L s
    · simp only [Equiv.coe_addRight, hs, hev, not_true_eq_false, ite_false, ite_true]
    · simp only [Equiv.coe_addRight, hs, hev, not_false_eq_true, ite_false, ite_true]
  have hsum : ∑ s : InfraSite L, ((if bnd_even L s then a else b) +
      (if bnd_even L s then b else a)) = (L : ℝ) ^ 3 * (a + b) := by
    rw [Finset.sum_congr rfl fun s _ ↦ show ((if bnd_even L s then a else b) +
      (if bnd_even L s then b else a)) = a + b by split_ifs <;> ring]
    rw [Finset.sum_const, Finset.card_univ, bulkModTwo_card_site, nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_add_distrib, ← hsw] at hsum
  linarith

/-! ### The weights -/

section weights

variable {ι : Type*}

/-- The class of a pair of labels under the positions `x`: `2` if the two labels sit on the same
even site, `1` if they sit on the same odd site, `0` otherwise. -/
def bnd_cls (L : ℕ) (x : ι → InfraSite L) : Sym2 ι → ℕ :=
  Sym2.lift ⟨fun a b ↦ if x a = x b then (if bnd_even L (x a) then 2 else 1) else 0,
    fun a b ↦ by
      by_cases h : x a = x b
      · simp [h]
      · simp [h, Ne.symm h]⟩

/-- The class of `s(a, b)`. -/
theorem bnd_cls_mk (L : ℕ) (x : ι → InfraSite L) (a b : ι) :
    bnd_cls L x s(a, b) = if x a = x b then (if bnd_even L (x a) then 2 else 1) else 0 := rfl

/-- A tie-break: values in `[0, 1)`, injective on the pairs of distinct labels. -/
def bnd_IsTie (τ : Sym2 ι → ℝ) : Prop :=
  (∀ e, 0 ≤ τ e ∧ τ e < 1) ∧ ∀ e e' : Sym2 ι, ¬ e.IsDiag → ¬ e'.IsDiag → τ e = τ e' → e = e'

/-- The standard tie-break on a finite label type: the index of the pair in an enumeration of
`Sym2 ι`, divided by the number of pairs. -/
def bnd_tau0 (ι : Type*) [Fintype ι] [DecidableEq ι] (e : Sym2 ι) : ℝ :=
  ((Fintype.equivFin (Sym2 ι) e : ℕ) : ℝ) / (Fintype.card (Sym2 ι) : ℝ)

/-- The standard tie-break is a tie-break. -/
theorem bnd_tau0_isTie (ι : Type*) [Fintype ι] [DecidableEq ι] : bnd_IsTie (bnd_tau0 ι) := by
  have hlt : ∀ e : Sym2 ι, ((Fintype.equivFin (Sym2 ι) e : ℕ) : ℝ) < Fintype.card (Sym2 ι) :=
    fun e ↦ by exact_mod_cast (Fintype.equivFin (Sym2 ι) e).2
  have hpos : ∀ e : Sym2 ι, (0 : ℝ) < Fintype.card (Sym2 ι) := fun e ↦
    lt_of_le_of_lt (Nat.cast_nonneg _) (hlt e)
  refine ⟨fun e ↦ ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_lt_one (hpos e)).mpr (hlt e)⟩, fun e e' _ _ h ↦ ?_⟩
  unfold bnd_tau0 at h
  rw [div_left_inj₀ (hpos e).ne'] at h
  have h1 : (Fintype.equivFin (Sym2 ι) e : ℕ) = Fintype.equivFin (Sym2 ι) e' := by
    exact_mod_cast h
  exact (Fintype.equivFin _).injective (Fin.ext h1)

/-- The tie-break restricted to the pairs of a subset `B` of the labels. -/
def bnd_tauSub (τ : Sym2 ι → ℝ) (B : Finset ι) : Sym2 B → ℝ := fun e ↦ τ (e.map Subtype.val)

/-- The restriction of a tie-break is a tie-break. -/
theorem bnd_IsTie.sub {τ : Sym2 ι → ℝ} (hτ : bnd_IsTie τ) (B : Finset ι) :
    bnd_IsTie (bnd_tauSub τ B) := by
  refine ⟨fun e ↦ hτ.1 _, fun e e' he he' h ↦ ?_⟩
  have hd : ∀ f : Sym2 B, ¬ f.IsDiag → ¬ (f.map Subtype.val).IsDiag := fun f hf h ↦
    hf ((Sym2.isDiag_map Subtype.val_injective).mp h)
  exact Sym2.map.injective Subtype.val_injective (hτ.2 _ _ (hd e he) (hd e' he') h)

/-- The parity-ordered weights `w_x = cls_x + τ`. -/
def bnd_w (L : ℕ) (τ : Sym2 ι → ℝ) (x : ι → InfraSite L) (e : Sym2 ι) : ℝ :=
  (bnd_cls L x e : ℝ) + τ e

/-- A higher class means a larger weight. -/
theorem bnd_w_lt_of_cls_lt (L : ℕ) {τ : Sym2 ι → ℝ} (hτ : bnd_IsTie τ) (x : ι → InfraSite L)
    {e e' : Sym2 ι} (h : bnd_cls L x e < bnd_cls L x e') : bnd_w L τ x e < bnd_w L τ x e' := by
  have h1 : ((bnd_cls L x e : ℕ) : ℝ) + 1 ≤ (bnd_cls L x e' : ℝ) := by exact_mod_cast h
  have h2 := (hτ.1 e).2
  have h3 := (hτ.1 e').1
  unfold bnd_w
  linarith

/-- **The weights are injective** on the pairs of distinct labels, so Penrose's identity
`p2K_treesum` applies to them. -/
theorem bnd_w_inj (L : ℕ) {τ : Sym2 ι → ℝ} (hτ : bnd_IsTie τ) (x : ι → InfraSite L) :
    ∀ e e' : Sym2 ι, ¬ e.IsDiag → ¬ e'.IsDiag → bnd_w L τ x e = bnd_w L τ x e' → e = e' := by
  intro e e' he he' h
  have hc : bnd_cls L x e = bnd_cls L x e' := by
    rcases lt_trichotomy (bnd_cls L x e) (bnd_cls L x e') with h1 | h1 | h1
    · exact absurd h (bnd_w_lt_of_cls_lt L hτ x h1).ne
    · exact h1
    · exact absurd h (bnd_w_lt_of_cls_lt L hτ x h1).ne'
  refine hτ.2 e e' he he' ?_
  unfold bnd_w at h
  rw [hc] at h
  linarith

end weights

/-! ### The modulus of the Mayer function and the surviving trees -/

/-- `|F_q|` as a function of `z = |q - 1|`: `1` on the diagonal (`F_q = -1`), `z` on the bonds,
`0` otherwise. -/
def bnd_ew (L : ℕ) [NeZero L] (z : ℝ) (p : Sym2 (InfraSite L)) : ℝ :=
  if p.IsDiag then 1 else if p ∈ infraEdges L then z else 0

/-- The edge weights are nonnegative for `z ≥ 0`. -/
theorem bnd_ew_nonneg (L : ℕ) [NeZero L] {z : ℝ} (hz : 0 ≤ z) (p : Sym2 (InfraSite L)) :
    0 ≤ bnd_ew L z p := by
  unfold bnd_ew
  split_ifs <;> norm_num [hz]

/-- `|F_q(p)| = bnd_ew |q - 1| p`. -/
theorem bnd_norm_Fq (L : ℕ) [NeZero L] (q : ℂ) (p : Sym2 (InfraSite L)) :
    ‖p2K_Fq (infraEdges L) q p‖ = bnd_ew L ‖q - 1‖ p := by
  unfold p2K_Fq bnd_ew
  split_ifs <;> simp

/-- The tree `T` *survives* for the positions `x` (and the tie-break `τ`): no pair of labels at
the same site lies in Penrose's set `R(T)` of the weights `w_x`. -/
def bnd_surv {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℕ) (τ : Sym2 ι → ℝ)
    (x : ι → InfraSite L) (T : SimpleGraph ι) : Prop :=
  ∀ e ∈ p2K_heavy (bnd_w L τ x) T, ¬ (e.map x).IsDiag

open Classical in
/-- **Penrose's identity with the position-dependent weights** (design II.4). For `|q| ≤ 1`:
`|Σ_x Σ_{A connected} Π_{ab ∈ A} F_q(x_a, x_b)| ≤ Σ_x Σ_{T surviving for x} Π_{ab ∈ T}
|F_q(x_a, x_b)|`. For each `x` apply `p2K_treesum` with the weights `bnd_w (bnd_tau0) x`
(`bnd_w_inj`); a coincident pair in `R(T)` contributes the factor `1 + F_q = 0`, and all other
factors `1 + F_q ∈ {q, 1}` have modulus at most one. -/
theorem bnd_connSum_le (L : ℕ) [NeZero L] (q : ℂ) (hq : ‖q‖ ≤ 1) (m : ℕ) :
    ‖p2K_connSum (p2K_Fq (infraEdges L) q) Finset.univ m‖ ≤
      ∑ x : Fin m → InfraSite L, ∑ T : SimpleGraph (Fin m) with T.IsTree,
        if bnd_surv L (bnd_tau0 (Fin m)) x T then
          ∏ e ∈ blockEq_expf_edges T, bnd_ew L ‖q - 1‖ (e.map x) else 0 := by
  have hone : ∀ p, ‖1 + p2K_Fq (infraEdges L) q p‖ ≤ 1 := by
    intro p
    rw [p2K_one_add_Fq]
    split_ifs <;> simp [hq]
  have h1 : ∀ x : Fin m → InfraSite L,
      ∑ A ∈ blockRed_connGraphs m, ∏ e ∈ p2K_edges A, p2K_Fq (infraEdges L) q (e.map x) =
        ∑ T : SimpleGraph (Fin m) with T.IsTree,
          (∏ e ∈ blockEq_expf_edges T, p2K_Fq (infraEdges L) q (e.map x)) *
            ∏ e ∈ p2K_heavy (bnd_w L (bnd_tau0 (Fin m)) x) T,
              (1 + p2K_Fq (infraEdges L) q (e.map x)) := fun x ↦
    p2K_treesum _ (bnd_w_inj L (bnd_tau0_isTie (Fin m)) x) fun e ↦
      p2K_Fq (infraEdges L) q (e.map x)
  rw [p2K_connSum, Fintype.piFinset_univ, Finset.sum_congr rfl fun x _ ↦ h1 x]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ ↦ ?_)
  split_ifs with hs
  · rw [norm_mul, norm_prod, norm_prod]
    have h2 : ∏ e ∈ blockEq_expf_edges T, ‖p2K_Fq (infraEdges L) q (e.map x)‖ =
        ∏ e ∈ blockEq_expf_edges T, bnd_ew L ‖q - 1‖ (e.map x) :=
      Finset.prod_congr rfl fun e _ ↦ bnd_norm_Fq L q _
    rw [h2]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun e _ ↦ bnd_ew_nonneg L (norm_nonneg _) _)
      (Finset.prod_le_one₀ (fun e _ ↦ norm_nonneg _) fun e _ ↦ hone _)
  · unfold bnd_surv at hs
    push Not at hs
    obtain ⟨e, he, hd⟩ := hs
    rw [Finset.prod_eq_zero he (by rw [p2K_one_add_Fq]; simp [hd]), mul_zero, norm_zero]

end

end Ising3D
