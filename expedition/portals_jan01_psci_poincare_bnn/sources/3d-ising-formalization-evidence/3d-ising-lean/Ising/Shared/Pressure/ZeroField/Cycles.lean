import Ising.Shared.Pressure.ZeroField.CycleDims
import Ising.Shared.Pressure.ZeroField.Torus

/-!
# Zero-field reductions, stage Z4: cycle space, winding sectors and gauge duality (ZF-CYCLE-v1)

* `zeroField_code_shift_le` (FP): the Fourier-positivity lemma for binary linear codes
  (`zeroField_cyc_shift_le` for an arbitrary finite index type).
* `zeroField_torusZ_eq_W` (ZF1): `Z_L = 2^N cosh(K)^{3N} W(tanh K)`.
* `zeroField_sector_bounds` (ZF4), `zeroField_sector_pressure` (ZF5): `W₀ ≤ W ≤ 8 W₀`.
* `zeroField_gauge_eq_W0` (G2), `zeroField_gauge_duality` (G5): the plaquette gauge model on
  the dual torus and the Ising–gauge duality of the bulk pressure.

The dimensions of the cycle spaces enter only through `zeroField_cycle_dims`
(`ZeroFieldCycleDims.lean`), and the existence of the torus pressure through
`zeroField_torus_pressure_tendsto` (`ZeroFieldTorus.lean`).

Auxiliary statements (prefix `zeroField_cyc_`): the characters `zeroField_cyc_chi`,
`zeroField_cyc_chiT` of `F₂^ι` and the Fourier expansion `zeroField_cyc_pow_wt` of `t^{|c|}`;
the spin sums `zeroField_cyc_prod_pairSpin`, `zeroField_cyc_sum_prod_spin_pow` on a finite graph;
`zeroField_cyc_mem_cycles_iff` (cycles = even degrees), `zeroField_cyc_card_edges`,
`zeroField_cyc_card_cycles`, `zeroField_cyc_W0_pos`; the plaquette boundary map
`zeroField_cyc_bdry2` with `zeroField_cyc_bdry2_range`, `zeroField_cyc_card_fiber`; the
finite-volume duality `zeroField_cyc_gauge_log`.
-/

open Filter Topology MeasureTheory
open scoped Polynomial

namespace Ising3D

noncomputable section

open Classical

/-! ### Fourier positivity -/

/-- The nontrivial character `χ` of `F₂`: `χ(0) = 1`, `χ(1) = -1`. -/
def zeroField_cyc_chi (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

/-- An element of `F₂` is `0` or `1`. -/
theorem zeroField_cyc_zmod_two (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z
  decide

/-- The character `χ` is multiplicative: `χ(z + z') = χ(z) χ(z')`. -/
theorem zeroField_cyc_chi_add (z z' : ZMod 2) :
    zeroField_cyc_chi (z + z') = zeroField_cyc_chi z * zeroField_cyc_chi z' := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zeroField_cyc_zmod_two z with rfl | rfl <;>
    rcases zeroField_cyc_zmod_two z' with rfl | rfl <;>
    simp [zeroField_cyc_chi, h1, h2]

/-- The character `χ_T(c) = Π_{i ∈ T} χ(c_i)` of `F₂^ι` attached to a set `T` of coordinates. -/
def zeroField_cyc_chiT {ι : Type*} (T : Finset ι) (c : ι → ZMod 2) : ℝ :=
  ∏ i ∈ T, zeroField_cyc_chi (c i)

/-- `χ_T(c + c') = χ_T(c) χ_T(c')`. -/
theorem zeroField_cyc_chiT_add {ι : Type*} (T : Finset ι) (c c' : ι → ZMod 2) :
    zeroField_cyc_chiT T (c + c') = zeroField_cyc_chiT T c * zeroField_cyc_chiT T c' := by
  simp only [zeroField_cyc_chiT, Pi.add_apply, zeroField_cyc_chi_add, Finset.prod_mul_distrib]

/-- `χ_T(c) = ±1`. -/
theorem zeroField_cyc_chiT_eq {ι : Type*} (T : Finset ι) (c : ι → ZMod 2) :
    zeroField_cyc_chiT T c = 1 ∨ zeroField_cyc_chiT T c = -1 := by
  unfold zeroField_cyc_chiT
  refine Finset.prod_induction _ (fun x : ℝ ↦ x = 1 ∨ x = -1) ?_ (Or.inl rfl) ?_
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · intro i _
    unfold zeroField_cyc_chi
    split_ifs <;> simp

/-- Fourier expansion of the weight function: for all real `t`,
`t^{|c|} = Σ_T ((1 - t)/2)^{|T|} ((1 + t)/2)^{|Tᶜ|} χ_T(c)`. -/
theorem zeroField_cyc_pow_wt {ι : Type*} [Fintype ι] (t : ℝ) (c : ι → ZMod 2) :
    t ^ zeroField_wt c = ∑ T ∈ (Finset.univ : Finset ι).powerset,
      ((1 - t) / 2) ^ T.card * ((1 + t) / 2) ^ (Finset.univ \ T).card *
        zeroField_cyc_chiT T c := by
  have h1 : t ^ zeroField_wt c =
      ∏ i : ι, ((1 - t) / 2 * zeroField_cyc_chi (c i) + (1 + t) / 2) := by
    rw [zeroField_wt, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases h : c i = 0
    · simp only [zeroField_cyc_chi, h, ne_eq, not_true_eq_false, ↓reduceIte]
      ring
    · simp only [zeroField_cyc_chi, h, ne_eq, not_false_eq_true, ↓reduceIte]
      ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, zeroField_cyc_chiT]
  ring

/-- The sum of a character over a linear code is nonnegative (it is `|D|` or `0`). -/
theorem zeroField_cyc_chiT_sum_nonneg {ι : Type*} (D : Submodule (ZMod 2) (ι → ZMod 2))
    (s : Finset (ι → ZMod 2)) (hs : ∀ d, d ∈ s ↔ d ∈ D) (T : Finset ι) :
    0 ≤ ∑ d ∈ s, zeroField_cyc_chiT T d := by
  by_cases h : ∀ d ∈ s, zeroField_cyc_chiT T d = 1
  · rw [Finset.sum_congr rfl h]
    exact Finset.sum_nonneg fun _ _ ↦ zero_le_one
  · push Not at h
    obtain ⟨d₀, hd₀, hne⟩ := h
    have hm : zeroField_cyc_chiT T d₀ = -1 := (zeroField_cyc_chiT_eq T d₀).resolve_left hne
    have h1 : ∑ d ∈ s, zeroField_cyc_chiT T (d + d₀) = ∑ d ∈ s, zeroField_cyc_chiT T d := by
      refine Finset.sum_equiv (Equiv.addRight d₀) (fun d ↦ ?_) fun _ _ ↦ rfl
      rw [hs, hs, Equiv.coe_addRight]
      exact (D.add_mem_iff_left ((hs d₀).1 hd₀)).symm
    have h2 : ∑ d ∈ s, zeroField_cyc_chiT T (d + d₀) = -∑ d ∈ s, zeroField_cyc_chiT T d := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [zeroField_cyc_chiT_add, hm]
      ring
    linarith

/-- **(FP), general index type.** For a linear code `D ≤ F₂^ι` (enumerated by the finset `s`),
a vector `j` and `0 ≤ t ≤ 1`: `Σ_{d ∈ D} t^{|d + j|} ≤ Σ_{d ∈ D} t^{|d|}`. -/
theorem zeroField_cyc_shift_le {ι : Type*} [Fintype ι] (D : Submodule (ZMod 2) (ι → ZMod 2))
    (s : Finset (ι → ZMod 2)) (hs : ∀ d, d ∈ s ↔ d ∈ D) (j : ι → ZMod 2) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ d ∈ s, t ^ zeroField_wt (d + j) ≤ ∑ d ∈ s, t ^ zeroField_wt d := by
  simp only [zeroField_cyc_pow_wt t]
  rw [Finset.sum_comm, Finset.sum_comm (s := s)]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  have hc : 0 ≤ ((1 - t) / 2) ^ T.card * ((1 + t) / 2) ^ (Finset.univ \ T).card :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have hS := zeroField_cyc_chiT_sum_nonneg D s hs T
  have hj : zeroField_cyc_chiT T j ≤ 1 := by
    rcases zeroField_cyc_chiT_eq T j with h | h <;> rw [h]
    norm_num
  simp only [zeroField_cyc_chiT_add]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ hc
  nlinarith

/-- **(FP) Fourier-positivity lemma for linear codes.** -/
theorem zeroField_code_shift_le {m : ℕ} (D : Submodule (ZMod 2) (Fin m → ZMod 2))
    (j : Fin m → ZMod 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ d ∈ Finset.univ.filter (· ∈ D), t ^ zeroField_wt (d + j) ≤
      ∑ d ∈ Finset.univ.filter (· ∈ D), t ^ zeroField_wt d :=
  zeroField_cyc_shift_le D _ (fun d ↦ by simp) j ht0 ht1

/-! ### The high-temperature expansion on a finite graph -/

/-- On a non-diagonal pair `e = s(x, y)`, the product over all vertices of the spins of the two
ends of `e` is `σ_x σ_y`. -/
theorem zeroField_cyc_prod_mem_pair {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (e : Sym2 V) (he : ¬ e.IsDiag) :
    ∏ v : V, (if v ∈ e then spin S v else 1) = pairSpin S e := by
  induction e using Sym2.ind with
  | h x y =>
    rw [Sym2.mk_isDiag_iff] at he
    have hf : (Finset.univ.filter fun v : V ↦ v ∈ s(x, y)) = {x, y} := by
      ext v
      simp [Sym2.mem_iff]
    rw [← Finset.prod_filter, hf, Finset.prod_pair he]
    rfl

/-- Regrouping a product of bond spins by sites: `Π_{i ∈ F} σ_{g i} = Π_v σ_v^{deg_F v}` for a
family `g` of non-diagonal pairs. -/
theorem zeroField_cyc_prod_pairSpin {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*}
    (F : Finset ι) (g : ι → Sym2 V) (hg : ∀ i ∈ F, ¬ (g i).IsDiag) (S : Finset V) :
    ∏ i ∈ F, pairSpin S (g i) = ∏ v : V, spin S v ^ (F.filter fun i ↦ v ∈ g i).card := by
  have key : ∀ v : V, spin S v ^ (F.filter fun i ↦ v ∈ g i).card =
      ∏ i ∈ F, (if v ∈ g i then spin S v else 1) := by
    intro v
    rw [← Finset.prod_const, Finset.prod_filter]
  simp_rw [key]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i hi ↦ (zeroField_cyc_prod_mem_pair S (g i) (hg i hi)).symm

/-- Summing a product of spin powers over all configurations of a finite vertex set:
`Σ_S Π_v σ_v^{n_v}` is `2^{|V|}` if all `n_v` are even and `0` otherwise. -/
theorem zeroField_cyc_sum_prod_spin_pow {V : Type*} [Fintype V] [DecidableEq V] (n : V → ℕ) :
    ∑ S ∈ (Finset.univ : Finset V).powerset, ∏ v : V, spin S v ^ n v =
      if ∀ v, Even (n v) then 2 ^ Fintype.card V else 0 := by
  have h1 : ∑ S ∈ (Finset.univ : Finset V).powerset, ∏ v : V, spin S v ^ n v =
      ∏ v : V, ((-1 : ℝ) ^ n v + 1) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mem_powerset] at hS
    rw [← Finset.prod_sdiff hS, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun x hx ↦ ?_
      simp [spin, hx]
    · refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_sdiff] at hx
      simp [spin, hx.2]
  rw [h1]
  split_ifs with h
  · have h2 : ∀ v ∈ (Finset.univ : Finset V), (-1 : ℝ) ^ n v + 1 = 2 := fun v _ ↦ by
      rw [(h v).neg_one_pow]
      norm_num
    rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_univ]
  · push Not at h
    obtain ⟨v, hodd⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [hodd.neg_one_pow]; norm_num)

/-- A pair spin is `±1`. -/
theorem zeroField_cyc_pairSpin_eq {V : Type*} [DecidableEq V] (S : Finset V) (e : Sym2 V) :
    pairSpin S e = 1 ∨ pairSpin S e = -1 := by
  induction e using Sym2.ind with
  | h x y => exact spin_mul_spin_eq_one_or_neg_one S x y

/-- An edge vector is a cycle iff every vertex has even degree in its support. -/
theorem zeroField_cyc_mem_cycles_iff (L : ℕ) [NeZero L] (c : zeroField_EdgeVec L) :
    c ∈ zeroField_cycles L ↔ ∀ v : InfraSite L, Even
      ((Finset.univ.filter fun e : ↥(infraEdges L) ↦ c e ≠ 0).filter
        fun e : ↥(infraEdges L) ↦ v ∈ (e : Sym2 (InfraSite L))).card := by
  have hz : ∀ z : ZMod 2, z = ((if z ≠ 0 then 1 else 0 : ℕ) : ZMod 2) := by decide
  have hv : ∀ v : InfraSite L, zeroField_bdry L c v =
      (((Finset.univ.filter fun e : ↥(infraEdges L) ↦ c e ≠ 0).filter
        fun e : ↥(infraEdges L) ↦ v ∈ (e : Sym2 (InfraSite L))).card : ZMod 2) := by
    intro v
    rw [Finset.filter_comm, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun e _ ↦ hz (c e)
  rw [zeroField_cycles, LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [hv v, Pi.zero_apply, ZMod.natCast_eq_zero_iff_even]

/-- The torus `(ℤ/L)³`, `L ≥ 3`, has `3 L³` bonds. -/
theorem zeroField_cyc_card_edges (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (infraEdges L).card = 3 * L ^ 3 := by
  rw [infraEdges, Finset.card_image_of_injective _ (infra_bond_injective L hL)]
  simp [InfraSite, mul_comm]

/-- High-temperature expansion of one Boltzmann weight of the torus over edge vectors:
`exp(K Σ_e σ_e) = cosh(K)^{|E|} Σ_c tanh(K)^{|c|} Π_{e ∈ supp c} σ_e`. -/
theorem zeroField_cyc_exp_expand (L : ℕ) [NeZero L] (K : ℝ) (S : Finset (InfraSite L)) :
    Real.exp (∑ e ∈ infraEdges L, K * pairSpin S e) =
      Real.cosh K ^ (infraEdges L).card * ∑ c : zeroField_EdgeVec L,
        Real.tanh K ^ zeroField_wt c *
          ∏ e ∈ Finset.univ.filter (fun e : ↥(infraEdges L) ↦ c e ≠ 0),
            pairSpin S (e : Sym2 (InfraSite L)) := by
  have h1 : ∀ e ∈ infraEdges L, Real.exp (K * pairSpin S e) =
      Real.cosh K * (1 + Real.tanh K * pairSpin S e) :=
    fun e _ ↦ exp_mul_sign K _ (zeroField_cyc_pairSpin_eq S e)
  have h2 : ∀ e : ↥(infraEdges L), 1 + Real.tanh K * pairSpin S (e : Sym2 (InfraSite L)) =
      ∑ z : ZMod 2, if z = 0 then 1 else Real.tanh K * pairSpin S (e : Sym2 (InfraSite L)) := by
    intro e
    exact (Fin.sum_univ_two
      (fun z : Fin 2 ↦ if z = 0 then (1 : ℝ) else
        Real.tanh K * pairSpin S (e : Sym2 (InfraSite L)))).symm
  rw [Real.exp_sum, Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
    ← Finset.prod_coe_sort (infraEdges L), Finset.prod_congr rfl fun e _ ↦ h2 e,
    Fintype.prod_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [zeroField_wt, ← Finset.prod_const, ← Finset.prod_mul_distrib, Finset.prod_filter]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  by_cases h : c e = 0
  · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]

/-- **(ZF1)** `Z_L = 2^N cosh(K)^{3N} W(tanh K)`, `L ≥ 3`. -/
theorem zeroField_torusZ_eq_W (L : ℕ) [NeZero L] (hL : 3 ≤ L) (K : ℝ) :
    zeroField_torusZ L K =
      2 ^ (L ^ 3) * Real.cosh K ^ (3 * L ^ 3) * zeroField_W L (Real.tanh K) := by
  have hS : ∀ c : zeroField_EdgeVec L, ∑ S ∈ (Finset.univ : Finset (InfraSite L)).powerset,
      ∏ e ∈ Finset.univ.filter (fun e : ↥(infraEdges L) ↦ c e ≠ 0),
        pairSpin S (e : Sym2 (InfraSite L)) =
      if c ∈ zeroField_cycles L then 2 ^ (L ^ 3) else 0 := by
    intro c
    have hg : ∀ e ∈ Finset.univ.filter (fun e : ↥(infraEdges L) ↦ c e ≠ 0),
        ¬ (e : Sym2 (InfraSite L)).IsDiag :=
      fun e _ ↦ (infraEdges_valid L (by omega) e e.2).1
    have hc : Fintype.card (InfraSite L) = L ^ 3 := by simp [InfraSite]
    rw [Finset.sum_congr rfl fun S _ ↦ zeroField_cyc_prod_pairSpin _
      (fun e : ↥(infraEdges L) ↦ (e : Sym2 (InfraSite L))) hg S,
      zeroField_cyc_sum_prod_spin_pow, hc]
    exact if_congr (zeroField_cyc_mem_cycles_iff L c).symm rfl rfl
  rw [zeroField_torusZ, Finset.sum_congr rfl fun S _ ↦ zeroField_cyc_exp_expand L K S,
    ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hS]
  rw [zeroField_W, Finset.sum_filter, zeroField_cyc_card_edges L hL, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs <;> ring

/-! ### Winding sectors -/

/-- A subspace of dimension `k` of a finite `F₂`-vector space has `2^k` elements. -/
theorem zeroField_cyc_card_submodule {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Fintype M] (D : Submodule (ZMod 2) M) :
    (Finset.univ.filter (· ∈ D)).card = 2 ^ Module.finrank (ZMod 2) D := by
  rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- `|C| = 2^{2N+1}` and `|C_triv| = 2^{2N-2}` for the torus of side `L ≥ 4`. -/
theorem zeroField_cyc_card_cycles (L : ℕ) [NeZero L] (hL : 4 ≤ L) :
    (Finset.univ.filter (· ∈ zeroField_cycles L)).card = 2 ^ (2 * L ^ 3 + 1) ∧
      (Finset.univ.filter (· ∈ zeroField_trivCycles L)).card = 2 ^ (2 * L ^ 3 - 2) := by
  obtain ⟨-, hC, hT⟩ := zeroField_cycle_dims L hL
  rw [zeroField_cyc_card_submodule, zeroField_cyc_card_submodule, hC, hT]
  exact ⟨rfl, rfl⟩

/-- **(ZF4)** `W₀ ≤ W ≤ 8 W₀` on `[0, 1]`. -/
theorem zeroField_sector_bounds (L : ℕ) [NeZero L] (hL : 4 ≤ L) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    zeroField_W0 L t ≤ zeroField_W L t ∧ zeroField_W L t ≤ 8 * zeroField_W0 L t := by
  obtain ⟨hle, -, -⟩ := zeroField_cycle_dims L hL
  obtain ⟨hAc, hBc⟩ := zeroField_cyc_card_cycles L hL
  constructor
  · unfold zeroField_W0 zeroField_W
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc ↦ ?_) fun c _ _ ↦ pow_nonneg ht0 _
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hle hc.2⟩
  · have h1 : ∑ j ∈ Finset.univ.filter (· ∈ zeroField_cycles L),
        ∑ d ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L), t ^ zeroField_wt (d + j) ≤
        (2 : ℝ) ^ (2 * L ^ 3 + 1) * zeroField_W0 L t := by
      have h := Finset.sum_le_sum fun (j : zeroField_EdgeVec L)
        (_ : j ∈ Finset.univ.filter (· ∈ zeroField_cycles L)) ↦
        zeroField_cyc_shift_le (zeroField_trivCycles L)
          (Finset.univ.filter (· ∈ zeroField_trivCycles L)) (fun d ↦ by simp) j ht0 ht1
      rw [Finset.sum_const, hAc, nsmul_eq_mul] at h
      exact_mod_cast h
    have h2 : ∑ j ∈ Finset.univ.filter (· ∈ zeroField_cycles L),
        ∑ d ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L), t ^ zeroField_wt (d + j) =
        (2 : ℝ) ^ (2 * L ^ 3 - 2) * zeroField_W L t := by
      have h : ∀ d ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L),
          ∑ j ∈ Finset.univ.filter (· ∈ zeroField_cycles L), t ^ zeroField_wt (d + j) =
            zeroField_W L t := by
        intro d hd
        rw [Finset.mem_filter] at hd
        refine Finset.sum_equiv (Equiv.addLeft d) (fun j ↦ ?_) fun _ _ ↦ rfl
        rw [Finset.mem_filter, Finset.mem_filter, Equiv.coe_addLeft]
        simp only [Finset.mem_univ, true_and]
        exact ((zeroField_cycles L).add_mem_iff_right (hle hd.2)).symm
      rw [Finset.sum_comm, Finset.sum_congr rfl h, Finset.sum_const, hBc, nsmul_eq_mul]
      norm_cast
    have h3 : 2 * L ^ 3 + 1 = 2 * L ^ 3 - 2 + 3 := by
      have : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    rw [h2, h3, pow_add] at h1
    have hpos : (0 : ℝ) < 2 ^ (2 * L ^ 3 - 2) := by positivity
    refine le_of_mul_le_mul_left ?_ hpos
    linarith

/-- `W₀(t) > 0` for `t ≥ 0` (the zero vector contributes `1`). -/
theorem zeroField_cyc_W0_pos (L : ℕ) [NeZero L] {t : ℝ} (ht0 : 0 ≤ t) :
    0 < zeroField_W0 L t := by
  have h0 : (0 : zeroField_EdgeVec L) ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L) := by
    simp
  have h := Finset.single_le_sum (f := fun c : zeroField_EdgeVec L ↦ t ^ zeroField_wt c)
    (fun c _ ↦ pow_nonneg ht0 _) h0
  have hw : zeroField_wt (0 : zeroField_EdgeVec L) = 0 := by simp [zeroField_wt]
  simp only [hw, pow_zero] at h
  exact lt_of_lt_of_le one_pos h

/-- `0 ≤ tanh K` for `K ≥ 0`. -/
theorem zeroField_cyc_tanh_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ Real.tanh K := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hK) (Real.cosh_pos K).le

/-- **(ZF5)** winding sectors are irrelevant for the bulk pressure:
`0 ≤ p_L - p_{0,L} ≤ 3 log 2 / N`. -/
theorem zeroField_sector_pressure (L : ℕ) [NeZero L] (hL : 4 ≤ L) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ Real.log (zeroField_W L (Real.tanh K)) / (L : ℝ) ^ 3 -
        Real.log (zeroField_W0 L (Real.tanh K)) / (L : ℝ) ^ 3 ∧
      Real.log (zeroField_W L (Real.tanh K)) / (L : ℝ) ^ 3 -
        Real.log (zeroField_W0 L (Real.tanh K)) / (L : ℝ) ^ 3 ≤ 3 * Real.log 2 / (L : ℝ) ^ 3 := by
  have ht0 := zeroField_cyc_tanh_nonneg hK
  obtain ⟨h1, h2⟩ := zeroField_sector_bounds L hL ht0 (Real.tanh_lt_one K).le
  have hW0 := zeroField_cyc_W0_pos L ht0
  have hN : (0 : ℝ) < (L : ℝ) ^ 3 := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have h3 : Real.log (zeroField_W0 L (Real.tanh K)) ≤ Real.log (zeroField_W L (Real.tanh K)) :=
    Real.log_le_log hW0 h1
  have h4 : Real.log (zeroField_W L (Real.tanh K)) ≤
      3 * Real.log 2 + Real.log (zeroField_W0 L (Real.tanh K)) := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    rw [← h8, ← Real.log_mul (by norm_num) hW0.ne']
    exact Real.log_le_log (lt_of_lt_of_le hW0 h1) h2
  rw [← sub_div]
  exact ⟨div_nonneg (by linarith) hN.le, div_le_div_of_nonneg_right (by linarith) hN.le⟩

/-! ### The plaquette gauge model -/

/-- The plaquette boundary map `∂₂ : F₂^{plaquettes} → C₁`, `a ↦ Σ_p a_p ∂₂ p`. -/
def zeroField_cyc_bdry2 (L : ℕ) [NeZero L] :
    (zeroField_Plaq L → ZMod 2) →ₗ[ZMod 2] zeroField_EdgeVec L :=
  Fintype.linearCombination (ZMod 2) (zeroField_plaqVec L)

/-- `Σ_e (-1)^{c_e} = |E| - 2 |c|`. -/
theorem zeroField_cyc_sum_sign {ι : Type*} [Fintype ι] (c : ι → ZMod 2) :
    ∑ e : ι, (if c e = 0 then (1 : ℝ) else -1) = Fintype.card ι - 2 * zeroField_wt c := by
  have h : ∀ e : ι, (if c e = 0 then (1 : ℝ) else -1) =
      1 - 2 * (if c e ≠ 0 then (1 : ℝ) else 0) := by
    intro e
    by_cases h : c e = 0
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
      ring
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      ring
  rw [Finset.sum_congr rfl fun e _ ↦ h e, Finset.sum_sub_distrib, ← Finset.mul_sum,
    zeroField_wt, Finset.card_filter]
  simp

/-- The gauge Boltzmann weight: with `K* = -(log t)/2`,
`exp(K* Σ_e (-1)^{c_e}) = e^{|E| K*} t^{|c|}`. -/
theorem zeroField_cyc_gauge_weight {ι : Type*} [Fintype ι] (c : ι → ZMod 2) {t : ℝ}
    (ht0 : 0 < t) :
    Real.exp (-(Real.log t) / 2 * ∑ e : ι, (if c e = 0 then (1 : ℝ) else -1)) =
      Real.exp (Fintype.card ι * (-(Real.log t) / 2)) * t ^ zeroField_wt c := by
  have h : -(Real.log t) / 2 * (Fintype.card ι - 2 * zeroField_wt c) =
      Fintype.card ι * (-(Real.log t) / 2) + zeroField_wt c * Real.log t := by ring
  rw [zeroField_cyc_sum_sign, h, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul,
    Real.exp_log ht0]

/-- The range of `∂₂` is the space `C_triv` of null-homologous cycles. -/
theorem zeroField_cyc_bdry2_range (L : ℕ) [NeZero L] :
    LinearMap.range (zeroField_cyc_bdry2 L) = zeroField_trivCycles L :=
  Fintype.range_linearCombination _ _

/-- `∂₂ a` is a null-homologous cycle. -/
theorem zeroField_cyc_bdry2_mem (L : ℕ) [NeZero L] (a : zeroField_Plaq L → ZMod 2) :
    zeroField_cyc_bdry2 L a ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L) := by
  rw [Finset.mem_filter, ← zeroField_cyc_bdry2_range]
  exact ⟨Finset.mem_univ _, LinearMap.mem_range_self _ a⟩

/-- There are `3 L³` plaquettes. -/
theorem zeroField_cyc_card_plaq (L : ℕ) [NeZero L] :
    Fintype.card (zeroField_Plaq L) = 3 * L ^ 3 := by
  have h : Fintype.card {p : Fin 3 × Fin 3 // p.1 < p.2} = 3 := by decide
  rw [Fintype.card_prod, h]
  simp [InfraSite, mul_comm]

/-- Every fibre of `∂₂` over a null-homologous cycle has `2^{N+2}` elements, `L ≥ 4`. -/
theorem zeroField_cyc_card_fiber (L : ℕ) [NeZero L] (hL : 4 ≤ L) (c : zeroField_EdgeVec L)
    (hc : c ∈ zeroField_trivCycles L) :
    (Finset.univ.filter fun a : zeroField_Plaq L → ZMod 2 ↦
      zeroField_cyc_bdry2 L a = c).card = 2 ^ (L ^ 3 + 2) := by
  have hr := zeroField_cyc_bdry2_range L
  have hfib : ∀ c' ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L),
      (Finset.univ.filter fun a : zeroField_Plaq L → ZMod 2 ↦
        zeroField_cyc_bdry2 L a = c').card =
      (Finset.univ.filter fun a : zeroField_Plaq L → ZMod 2 ↦
        zeroField_cyc_bdry2 L a = c).card := by
    intro c' hc'
    rw [Finset.mem_filter, ← hr] at hc'
    rw [← hr] at hc
    exact AddMonoidHom.card_fiber_eq_of_mem_range (zeroField_cyc_bdry2 L) hc'.2 hc
  have hmaps : ((Finset.univ : Finset (zeroField_Plaq L → ZMod 2)) : Set _).MapsTo
      (zeroField_cyc_bdry2 L) (Finset.univ.filter (· ∈ zeroField_trivCycles L)) := by
    intro a _
    exact Finset.mem_coe.2 (zeroField_cyc_bdry2_mem L a)
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, (zeroField_cyc_card_cycles L hL).2,
    smul_eq_mul, Finset.card_univ, Fintype.card_fun, zeroField_cyc_card_plaq, ZMod.card] at hcard
  have h3 : 3 * L ^ 3 = 2 * L ^ 3 - 2 + (L ^ 3 + 2) := by
    have : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  rw [h3, pow_add] at hcard
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) hcard).symm

/-- **(G2, h = 0), all `t > 0`.** `Z_g⁰(K*) = 2^{N+2} e^{3NK*} W₀(t)` for `K* = -(log t)/2`,
`L ≥ 4` and every `t > 0` (the dual coupling `K*` is nonnegative exactly when `t ≤ 1`, but the
identity does not need this). -/
theorem zeroField_cyc_gauge_eq_W0 (L : ℕ) [NeZero L] (hL : 4 ≤ L) {t : ℝ} (ht0 : 0 < t) :
    zeroField_gaugeZ L (-(Real.log t) / 2) =
      2 ^ (L ^ 3 + 2) * Real.exp (3 * (L : ℝ) ^ 3 * (-(Real.log t) / 2)) * zeroField_W0 L t := by
  have hE : (Fintype.card ↥(infraEdges L) : ℝ) = 3 * (L : ℝ) ^ 3 := by
    rw [Fintype.card_coe, zeroField_cyc_card_edges L (by omega)]
    push_cast
    ring
  have h1 : zeroField_gaugeZ L (-(Real.log t) / 2) =
      ∑ a : zeroField_Plaq L → ZMod 2, Real.exp (3 * (L : ℝ) ^ 3 * (-(Real.log t) / 2)) *
        t ^ zeroField_wt (zeroField_cyc_bdry2 L a) := by
    unfold zeroField_gaugeZ
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hE]
    exact zeroField_cyc_gauge_weight (zeroField_cyc_bdry2 L a) ht0
  have hmaps : ∀ a ∈ (Finset.univ : Finset (zeroField_Plaq L → ZMod 2)),
      zeroField_cyc_bdry2 L a ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L) :=
    fun a _ ↦ zeroField_cyc_bdry2_mem L a
  have h3 := Finset.sum_fiberwise_of_maps_to' hmaps fun c ↦ t ^ zeroField_wt c
  rw [h1, ← Finset.mul_sum, ← h3, zeroField_W0]
  have h2 : ∀ c ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L),
      ∑ a ∈ Finset.univ.filter (fun a : zeroField_Plaq L → ZMod 2 ↦
        zeroField_cyc_bdry2 L a = c), t ^ zeroField_wt c =
      2 ^ (L ^ 3 + 2) * t ^ zeroField_wt c := by
    intro c hc
    rw [Finset.sum_const, zeroField_cyc_card_fiber L hL c (Finset.mem_filter.1 hc).2,
      nsmul_eq_mul]
    norm_cast
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  ring

/-- **(G2, h = 0)** `Z_g⁰(K*) = 2^{N+2} e^{3NK*} W₀(t)`, `e^{-2K*} = t`. -/
theorem zeroField_gauge_eq_W0 (L : ℕ) [NeZero L] (hL : 4 ≤ L) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    zeroField_gaugeZ L (-(Real.log t) / 2) =
      2 ^ (L ^ 3 + 2) * Real.exp (3 * (L : ℝ) ^ 3 * (-(Real.log t) / 2)) * zeroField_W0 L t := by
  have _ := ht1
  exact zeroField_cyc_gauge_eq_W0 L hL ht0

/-! ### Duality of the bulk pressure -/

/-- Finite-volume form of the Ising–gauge duality: for `L ≥ 4` and `K > 0`,
`log Z_g(K*)/N = log Z_L(K)/N + 2 log 2/N - (log W/N - log W₀/N) - (3/2) log(sinh(2K)/2)`. -/
theorem zeroField_cyc_gauge_log (L : ℕ) [NeZero L] (hL : 4 ≤ L) {K : ℝ} (hK : 0 < K) :
    Real.log (zeroField_gaugeZ L (-(Real.log (Real.tanh K)) / 2)) / (L : ℝ) ^ 3 =
      Real.log (zeroField_torusZ L K) / (L : ℝ) ^ 3 + 2 * Real.log 2 / (L : ℝ) ^ 3 -
        (Real.log (zeroField_W L (Real.tanh K)) / (L : ℝ) ^ 3 -
          Real.log (zeroField_W0 L (Real.tanh K)) / (L : ℝ) ^ 3) -
        3 / 2 * Real.log (Real.sinh (2 * K) / 2) := by
  have hs : 0 < Real.sinh K := Real.sinh_pos_iff.2 hK
  have hc : 0 < Real.cosh K := Real.cosh_pos K
  have ht0 : 0 < Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hs hc
  have ht1 : Real.tanh K ≤ 1 := (Real.tanh_lt_one K).le
  have hW0 := zeroField_cyc_W0_pos L ht0.le
  have hW : 0 < zeroField_W L (Real.tanh K) :=
    lt_of_lt_of_le hW0 (zeroField_sector_bounds L hL ht0.le ht1).1
  have hN : (0 : ℝ) < (L : ℝ) ^ 3 := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have hlt : Real.log (Real.tanh K) = Real.log (Real.sinh K) - Real.log (Real.cosh K) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.log_div hs.ne' hc.ne']
  have hl2 : Real.log (Real.sinh (2 * K) / 2) =
      Real.log (Real.sinh K) + Real.log (Real.cosh K) := by
    rw [Real.sinh_two_mul, ← Real.log_mul hs.ne' hc.ne']
    congr 1
    ring
  have hg : Real.log (zeroField_gaugeZ L (-(Real.log (Real.tanh K)) / 2)) =
      (L ^ 3 + 2 : ℕ) * Real.log 2 + 3 * (L : ℝ) ^ 3 * (-(Real.log (Real.tanh K)) / 2) +
        Real.log (zeroField_W0 L (Real.tanh K)) := by
    rw [zeroField_gauge_eq_W0 L hL ht0 ht1, Real.log_mul (by positivity) hW0.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
  have hz : Real.log (zeroField_torusZ L K) =
      (L ^ 3 : ℕ) * Real.log 2 + (3 * L ^ 3 : ℕ) * Real.log (Real.cosh K) +
        Real.log (zeroField_W L (Real.tanh K)) := by
    rw [zeroField_torusZ_eq_W L (by omega) K, Real.log_mul (by positivity) hW.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rw [hg, hz, hl2, hlt]
  push_cast
  field_simp
  ring

/-- The volumes `(2m + 4)³` of the even tori tend to infinity. -/
theorem zeroField_cyc_volume_tendsto :
    Tendsto (fun m : ℕ ↦ ((2 * m + 4 : ℕ) : ℝ) ^ 3) atTop atTop := by
  have h1 : Tendsto (fun m : ℕ ↦ 2 * m + 4) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by change m ≤ 2 * m + 4; omega) tendsto_id
  exact (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp h1)

/-- **(G5)** Ising–gauge duality of the bulk pressure: for `K > 0`, `K* = -½ log tanh K`,
`ψ(K) = (3/2) log(sinh(2K)/2) + ψ_g(K*)`, the gauge pressure existing along even tori. -/
theorem zeroField_gauge_duality {K : ℝ} (hK : 0 < K) :
    Tendsto (fun m : ℕ ↦
        Real.log (zeroField_gaugeZ (2 * m + 4) (-(Real.log (Real.tanh K)) / 2)) /
          ((2 * m + 4 : ℕ) : ℝ) ^ 3) atTop
      (𝓝 (isoPressure K - 3 / 2 * Real.log (Real.sinh (2 * K) / 2))) := by
  have hN := zeroField_cyc_volume_tendsto
  have ha := zeroField_torus_pressure_tendsto hK.le
  have hb : Tendsto (fun m : ℕ ↦ 2 * Real.log 2 / ((2 * m + 4 : ℕ) : ℝ) ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hb3 : Tendsto (fun m : ℕ ↦ 3 * Real.log 2 / ((2 * m + 4 : ℕ) : ℝ) ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hd : Tendsto (fun m : ℕ ↦
      Real.log (zeroField_W (2 * m + 4) (Real.tanh K)) / ((2 * m + 4 : ℕ) : ℝ) ^ 3 -
        Real.log (zeroField_W0 (2 * m + 4) (Real.tanh K)) / ((2 * m + 4 : ℕ) : ℝ) ^ 3)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb3
      (fun m ↦ (zeroField_sector_pressure (2 * m + 4) (by omega) hK.le).1)
      (fun m ↦ (zeroField_sector_pressure (2 * m + 4) (by omega) hK.le).2)
  have h := (((ha.add hb).sub hd).sub
    (tendsto_const_nhds (x := 3 / 2 * Real.log (Real.sinh (2 * K) / 2))))
  rw [add_zero, sub_zero] at h
  refine h.congr fun m ↦ ?_
  exact (zeroField_cyc_gauge_log (2 * m + 4) (by omega) hK).symm

end

end Ising3D
