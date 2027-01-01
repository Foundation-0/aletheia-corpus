import Ising.Shared.Lattice.Currents.CurrentDefs

/-!
# The finite-graph identities SB1 of upstream claim SB-v4

Upstream claim SB-v4, section 1 ("Finite graphs and the two exact polynomials"). A finite graph
`G` has a finite set `V` of variable spins, pinned plus spins, and finitely many labelled
undirected edges `E` (parallel edges allowed), with couplings `K_e` and fields `H_i`, arbitrary
real numbers. With `Z_G = Σ_σ exp(Σ_e K_e σ_i σ_j + Σ_{i ∈ V} H_i σ_i)` (pinned spins `+1`),

`P_G(x, z) = Σ_{A ⊆ V} ∏_{i ∈ A} z_i ∏_{e ∈ δA} x_e`,
`R_G(v, m) = Σ_{F ⊆ E} ∏_{e ∈ F} v_e ∏_{i ∈ ∂_V F} m_i`,

where `δA` is the set of edges with exactly one end in `A` and `∂_V F` the set of variable
vertices of odd `F`-degree, SB1 states

(1) `Z_G = e^{Σ_e K_e + Σ_i H_i} P_G(x, z) = 2^N ∏_e cosh K_e ∏_i cosh H_i R_G(v, m)` with
    `x_e = e^{-2K_e}`, `z_i = e^{-2H_i}`, `v_e = tanh K_e`, `m_i = tanh H_i`, `N = |V|`;
(2) `P_G(x, z) = 2^{-|E|} ∏_e (1 + x_e) ∏_i (1 + z_i) R_G((1 - x)/(1 + x), (1 - z)/(1 + z))`,
    and the cleared-denominator form is a polynomial identity, unconditional in the variables;
(3) `∏_{i ∈ A} z_i ∏_{e ∈ δA} x_e = ∏_{i ∈ A} (z_i ∏_{e ∋ i} x_e) ∏_{e ⊆ A} x_e^{-2}` when all
    `x_e` are invertible;

together with the remarks that `P_G` has `z`-constant term `1` and `Q_G(v) = R_G(v, 0)` has
constant term `1`.

Encoding. Vertices form a type `W`, the variable vertices a finite set `Vs`; edges are labels in
a finite set `E` with ends `ends e : Sym2 W`. A spin configuration is the set `A ⊆ Vs` of minus
spins (`spin A`, as in the library), so every vertex outside `Vs` (a pinned vertex) carries spin
`+1`. Degrees count the ends of an edge, so a loop counts twice (`quickSb_inc`). The identities
hold for every such graph: the upstream restrictions (no loops, no edge between two pinned
vertices) are not needed.

Main statements:
* `quickSb_cleared` (2), cleared form, in every commutative ring:
  `2^{|E|} P_G(x, z) = Σ_F ∏_{e ∈ F} (1 - x_e) ∏_{e ∈ E \ F} (1 + x_e) ∏_{i ∈ ∂F} (1 - z_i)
  ∏_{i ∈ V \ ∂F} (1 + z_i)`;
* `quickSb_P_eq_rational` (2) in a field of characteristic `≠ 2` with `1 + x_e, 1 + z_i ≠ 0`;
* `quickSb_Z_eq_P`, `quickSb_Z_eq_R`, `quickSb_identities` (1);
* `quickSb_laurent` (3);
* `quickSb_P_zero_field`, `quickSb_Q_zero`, `quickSb_R_zero_field` (constant terms).
-/

open Finset

namespace Ising3D

variable {W ι : Type*} [DecidableEq W]

/-! ### Definitions -/

/-- Whether exactly one end of the edge `e` lies in `A`. -/
def quickSb_isCut (A : Finset W) (e : Sym2 W) : Bool :=
  Sym2.lift ⟨fun a b ↦ xor (decide (a ∈ A)) (decide (b ∈ A)), fun _ _ ↦ Bool.xor_comm _ _⟩ e

/-- Whether both ends of the edge `e` lie in `A`. -/
def quickSb_isInner (A : Finset W) (e : Sym2 W) : Bool :=
  Sym2.lift ⟨fun a b ↦ decide (a ∈ A) && decide (b ∈ A), fun _ _ ↦ Bool.and_comm _ _⟩ e

/-- The number of ends of the edge `e` at the vertex `i` (`2` for a loop at `i`). -/
def quickSb_inc (i : W) (e : Sym2 W) : ℕ :=
  Sym2.lift ⟨fun a b ↦ (if a = i then 1 else 0) + (if b = i then 1 else 0),
    fun _ _ ↦ add_comm _ _⟩ e

/-- The cut `δA`: the edges of `E` with exactly one end in `A`. -/
def quickSb_cut (E : Finset ι) (ends : ι → Sym2 W) (A : Finset W) : Finset ι :=
  E.filter fun e ↦ quickSb_isCut A (ends e) = true

/-- The boundary `∂_V F`: the variable vertices of odd `F`-degree. -/
def quickSb_bdry (Vs : Finset W) (ends : ι → Sym2 W) (F : Finset ι) : Finset W :=
  Vs.filter fun i ↦ Odd (∑ e ∈ F, quickSb_inc i (ends e))

/-- The field polynomial `P_G(x, z) = Σ_{A ⊆ V} ∏_{i ∈ A} z_i ∏_{e ∈ δA} x_e`. -/
def quickSb_P {R : Type*} [CommRing R] (Vs : Finset W) (E : Finset ι) (ends : ι → Sym2 W)
    (x : ι → R) (z : W → R) : R :=
  ∑ A ∈ Vs.powerset, (∏ i ∈ A, z i) * ∏ e ∈ quickSb_cut E ends A, x e

/-- The high-temperature polynomial `R_G(v, m) = Σ_{F ⊆ E} ∏_{e ∈ F} v_e ∏_{i ∈ ∂_V F} m_i`. -/
def quickSb_R {R : Type*} [CommRing R] (Vs : Finset W) (E : Finset ι) (ends : ι → Sym2 W)
    (v : ι → R) (m : W → R) : R :=
  ∑ F ∈ E.powerset, (∏ e ∈ F, v e) * ∏ i ∈ quickSb_bdry Vs ends F, m i

/-- The zero-field even-subgraph polynomial `Q_G(v) = Σ_{F ⊆ E, ∂_V F = ∅} ∏_{e ∈ F} v_e`. -/
def quickSb_Q {R : Type*} [CommRing R] (Vs : Finset W) (E : Finset ι) (ends : ι → Sym2 W)
    (v : ι → R) : R :=
  ∑ F ∈ E.powerset.filter (fun F ↦ quickSb_bdry Vs ends F = ∅), ∏ e ∈ F, v e

/-- The partition function `Z_G(K, H) = Σ_{A ⊆ V} exp(Σ_e K_e σ_a σ_b + Σ_{i ∈ V} H_i σ_i)`,
with `σ = spin A` (minus spins on `A`, plus spins elsewhere, in particular on pinned vertices). -/
noncomputable def quickSb_Z (Vs : Finset W) (E : Finset ι) (ends : ι → Sym2 W) (K : ι → ℝ)
    (H : W → ℝ) : ℝ :=
  ∑ A ∈ Vs.powerset, Real.exp (∑ e ∈ E, K e * pairSpin A (ends e) + ∑ i ∈ Vs, H i * spin A i)

/-! ### Sign lemmas -/

/-- The parity of the number of ends of `e` in `C` detects the cut:
`(-1)^{Σ_{i ∈ C} inc_i(e)} = -1` if exactly one end of `e` lies in `C`, and `1` otherwise. -/
theorem quickSb_neg_one_pow_sum_inc {R : Type*} [CommRing R] (C : Finset W) (e : Sym2 W) :
    (-1 : R) ^ (∑ i ∈ C, quickSb_inc i e) = if quickSb_isCut C e then -1 else 1 := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [quickSb_inc, quickSb_isCut, Sym2.lift_mk, Finset.sum_add_distrib,
      Finset.sum_ite_eq]
    by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> simp [ha, hb]

/-- `(-1)^d` is `-1` for odd `d` and `1` for even `d`. -/
theorem quickSb_neg_one_pow_eq_ite {R : Type*} [CommRing R] (d : ℕ) :
    (-1 : R) ^ d = if Odd d then -1 else 1 := by
  rcases Nat.even_or_odd d with h | h
  · simp only [h.neg_one_pow, Nat.not_odd_iff_even.mpr h, ↓reduceIte]
  · simp only [h.neg_one_pow, h, ↓reduceIte]

/-- **Sign lemma.** For `C ⊆ V` and any set of edges `F`, the character of `C` evaluated on the
boundary of `F` equals the character of `F` evaluated on the cut of `C`:
`∏_{i ∈ C} (±1)_{i ∈ ∂F} = ∏_{e ∈ F} (±1)_{e ∈ δC}`. -/
theorem quickSb_prod_bdry_sign {R : Type*} [CommRing R] {Vs C : Finset W} (hC : C ⊆ Vs)
    (ends : ι → Sym2 W) (F : Finset ι) :
    ∏ i ∈ C, (if i ∈ quickSb_bdry Vs ends F then (-1 : R) else 1) =
      ∏ e ∈ F, (if quickSb_isCut C (ends e) then (-1 : R) else 1) := by
  have h1 : ∀ i ∈ C, (if i ∈ quickSb_bdry Vs ends F then (-1 : R) else 1) =
      (-1 : R) ^ (∑ e ∈ F, quickSb_inc i (ends e)) := by
    intro i hi
    rw [quickSb_neg_one_pow_eq_ite]
    simp only [quickSb_bdry, Finset.mem_filter, hC hi, true_and]
  rw [Finset.prod_congr rfl h1, Finset.prod_pow_eq_pow_sum, Finset.sum_comm,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun e _ ↦ quickSb_neg_one_pow_sum_inc C (ends e)

/-- The characters of two edge sets are symmetric:
`∏_{e ∈ D} (±1)_{e ∈ F} = ∏_{e ∈ F} (±1)_{e ∈ D}`. -/
theorem quickSb_prod_mem_sign_comm [DecidableEq ι] {R : Type*} [CommRing R] (D F : Finset ι) :
    ∏ e ∈ D, (if e ∈ F then (-1 : R) else 1) = ∏ e ∈ F, (if e ∈ D then (-1 : R) else 1) := by
  rw [Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.inter_comm]

/-- **Orthogonality.** For `D ⊆ E` and a vertex set `C`,
`Σ_{F ⊆ E} ∏_{e ∈ D} (±1)_{e ∈ F} ∏_{e ∈ F} (±1)_{e ∈ δC}` is `2^{|E|}` if `D = δC` and `0`
otherwise. -/
theorem quickSb_sum_sign_eq [DecidableEq ι] {R : Type*} [CommRing R] (E : Finset ι)
    (ends : ι → Sym2 W) {D : Finset ι} (hD : D ⊆ E) (C : Finset W) :
    ∑ F ∈ E.powerset, (∏ e ∈ D, (if e ∈ F then (-1 : R) else 1)) *
        ∏ e ∈ F, (if quickSb_isCut C (ends e) then (-1 : R) else 1) =
      if D = quickSb_cut E ends C then 2 ^ E.card else 0 := by
  have h1 : ∀ F ∈ E.powerset, (∏ e ∈ D, (if e ∈ F then (-1 : R) else 1)) *
      ∏ e ∈ F, (if quickSb_isCut C (ends e) then (-1 : R) else 1) =
      ∏ e ∈ F, ((if e ∈ D then (-1 : R) else 1) *
        (if quickSb_isCut C (ends e) then (-1 : R) else 1)) := by
    intro F _
    rw [quickSb_prod_mem_sign_comm, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl h1, ← Finset.prod_one_add]
  split_ifs with hDC
  · have h2 : ∀ e ∈ E, 1 + (if e ∈ D then (-1 : R) else 1) *
        (if quickSb_isCut C (ends e) then (-1 : R) else 1) = 2 := by
      intro e he
      have hiff : e ∈ D ↔ quickSb_isCut C (ends e) = true := by
        rw [hDC, quickSb_cut, Finset.mem_filter]
        simp [he]
      by_cases hc : quickSb_isCut C (ends e) = true
      · simp only [hiff.mpr hc, hc, ↓reduceIte]
        norm_num
      · have hc' : e ∉ D := fun h ↦ hc (hiff.mp h)
        simp only [hc', hc, ↓reduceIte]
        norm_num
    rw [Finset.prod_congr rfl h2, Finset.prod_const]
  · obtain ⟨e, he⟩ : ∃ e, ¬(e ∈ D ↔ e ∈ quickSb_cut E ends C) := by
      by_contra h
      exact hDC (Finset.ext fun e ↦ not_not.mp fun h' ↦ h ⟨e, h'⟩)
    have hcut : e ∈ quickSb_cut E ends C ↔ e ∈ E ∧ quickSb_isCut C (ends e) = true := by
      rw [quickSb_cut, Finset.mem_filter]
    by_cases heD : e ∈ D
    · have hc : quickSb_isCut C (ends e) = false := by
        have h' : ¬ e ∈ quickSb_cut E ends C := fun h ↦ he ⟨fun _ ↦ h, fun _ ↦ heD⟩
        rw [hcut] at h'
        simpa [hD heD] using h'
      refine Finset.prod_eq_zero (hD heD) ?_
      simp [heD, hc]
    · have h' : e ∈ quickSb_cut E ends C := by
        by_contra h
        exact he ⟨fun h'' ↦ absurd h'' heD, fun h'' ↦ absurd h'' h⟩
      rw [hcut] at h'
      refine Finset.prod_eq_zero h'.1 ?_
      simp [heD, h'.2]

/-- For `t ⊆ s`: `(∏_{a ∈ t} c_a v_a) ∏_{a ∈ s \ t} c_a = (∏_{a ∈ s} c_a) ∏_{a ∈ t} v_a`. -/
theorem quickSb_prod_split {α R : Type*} [DecidableEq α] [CommRing R] {s t : Finset α}
    (h : t ⊆ s) (c v : α → R) :
    (∏ a ∈ t, c a * v a) * ∏ a ∈ s \ t, c a = (∏ a ∈ s, c a) * ∏ a ∈ t, v a := by
  rw [Finset.prod_mul_distrib, ← Finset.prod_sdiff h (f := c)]
  ring

/-- For `t ⊆ s`: `(∏_{a ∈ t} (1 - y_a)) ∏_{a ∈ s \ t} (1 + y_a) = ∏_{a ∈ s} (1 + (±1)_{a ∈ t} y_a)`.
-/
theorem quickSb_prod_sign_eq {α R : Type*} [DecidableEq α] [CommRing R] {s t : Finset α}
    (h : t ⊆ s) (y : α → R) :
    (∏ a ∈ t, (1 - y a)) * ∏ a ∈ s \ t, (1 + y a) =
      ∏ a ∈ s, (1 + (if a ∈ t then (-1 : R) else 1) * y a) := by
  have h1 : ∀ a ∈ s, 1 + (if a ∈ t then (-1 : R) else 1) * y a =
      if a ∈ t then 1 - y a else 1 + y a := by
    intro a _
    split_ifs <;> ring
  rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr h, Finset.filter_notMem_eq_sdiff]

/-- Expansion of a product of `1 + (±1) y`: `∏_{a ∈ s} (1 + σ_a y_a) =
Σ_{D ⊆ s} (∏_{a ∈ D} σ_a) ∏_{a ∈ D} y_a`. -/
theorem quickSb_prod_one_add_mul {α R : Type*} [CommRing R] (s : Finset α) (σ y : α → R) :
    ∏ a ∈ s, (1 + σ a * y a) = ∑ D ∈ s.powerset, (∏ a ∈ D, σ a) * ∏ a ∈ D, y a := by
  rw [Finset.prod_one_add]
  exact Finset.sum_congr rfl fun D _ ↦ Finset.prod_mul_distrib

/-! ### SB1 (2): the cleared-denominator identity -/

/-- **SB1 (2), cleared-denominator form.** In every commutative ring,
`2^{|E|} P_G(x, z) = Σ_{F ⊆ E} ∏_{e ∈ F} (1 - x_e) ∏_{e ∈ E \ F} (1 + x_e)
∏_{i ∈ ∂_V F} (1 - z_i) ∏_{i ∈ V \ ∂_V F} (1 + z_i)`. -/
theorem quickSb_cleared [DecidableEq ι] {R : Type*} [CommRing R] (Vs : Finset W) (E : Finset ι)
    (ends : ι → Sym2 W) (x : ι → R) (z : W → R) :
    2 ^ E.card * quickSb_P Vs E ends x z =
      ∑ F ∈ E.powerset, (∏ e ∈ F, (1 - x e)) * (∏ e ∈ E \ F, (1 + x e)) *
        (∏ i ∈ quickSb_bdry Vs ends F, (1 - z i)) *
          ∏ i ∈ Vs \ quickSb_bdry Vs ends F, (1 + z i) := by
  set sE : Finset ι → ι → R := fun F e ↦ if e ∈ F then (-1 : R) else 1 with hsE
  set sV : Finset ι → W → R := fun F i ↦
    if i ∈ quickSb_bdry Vs ends F then (-1 : R) else 1 with hsV
  have step1 : ∀ F ∈ E.powerset, (∏ e ∈ F, (1 - x e)) * (∏ e ∈ E \ F, (1 + x e)) *
      (∏ i ∈ quickSb_bdry Vs ends F, (1 - z i)) *
        ∏ i ∈ Vs \ quickSb_bdry Vs ends F, (1 + z i) =
      ∑ D ∈ E.powerset, ∑ C ∈ Vs.powerset,
        ((∏ e ∈ D, sE F e) * ∏ i ∈ C, sV F i) * ((∏ e ∈ D, x e) * ∏ i ∈ C, z i) := by
    intro F hF
    rw [mul_assoc, quickSb_prod_sign_eq (Finset.mem_powerset.mp hF),
      quickSb_prod_sign_eq (show quickSb_bdry Vs ends F ⊆ Vs from Finset.filter_subset _ _),
      quickSb_prod_one_add_mul,
      quickSb_prod_one_add_mul, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun D _ ↦ Finset.sum_congr rfl fun C _ ↦ ?_
    ring
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  have step2 : ∀ D ∈ E.powerset, ∑ F ∈ E.powerset, ∑ C ∈ Vs.powerset,
      ((∏ e ∈ D, sE F e) * ∏ i ∈ C, sV F i) * ((∏ e ∈ D, x e) * ∏ i ∈ C, z i) =
      ∑ C ∈ Vs.powerset, (if D = quickSb_cut E ends C then (2 : R) ^ E.card else 0) *
        ((∏ e ∈ D, x e) * ∏ i ∈ C, z i) := by
    intro D hD
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    rw [← Finset.sum_mul, ← quickSb_sum_sign_eq E ends (Finset.mem_powerset.mp hD) C]
    congr 1
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [hsV, quickSb_prod_bdry_sign (Finset.mem_powerset.mp hC)]
  rw [Finset.sum_congr rfl step2, Finset.sum_comm, quickSb_P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  simp_rw [ite_mul, zero_mul]
  have hmem : quickSb_cut E ends C ∈ E.powerset :=
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  rw [Finset.sum_ite_eq']
  simp only [hmem, ↓reduceIte]
  ring

/-- **SB1 (2), rational form.** In a field in which `2 ≠ 0`, if `1 + x_e ≠ 0` for every edge and
`1 + z_i ≠ 0` for every variable vertex, then
`P_G(x, z) = 2^{-|E|} ∏_e (1 + x_e) ∏_i (1 + z_i) R_G((1 - x)/(1 + x), (1 - z)/(1 + z))`. -/
theorem quickSb_P_eq_rational [DecidableEq ι] {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0)
    (Vs : Finset W) (E : Finset ι) (ends : ι → Sym2 W) (x : ι → 𝕜) (z : W → 𝕜)
    (hx : ∀ e ∈ E, 1 + x e ≠ 0) (hz : ∀ i ∈ Vs, 1 + z i ≠ 0) :
    quickSb_P Vs E ends x z =
      (2 ^ E.card)⁻¹ * (∏ e ∈ E, (1 + x e)) * (∏ i ∈ Vs, (1 + z i)) *
        quickSb_R Vs E ends (fun e ↦ (1 - x e) / (1 + x e)) (fun i ↦ (1 - z i) / (1 + z i)) := by
  have h := quickSb_cleared Vs E ends x z
  have hsplit : ∀ F ∈ E.powerset, (∏ e ∈ F, (1 - x e)) * (∏ e ∈ E \ F, (1 + x e)) *
      (∏ i ∈ quickSb_bdry Vs ends F, (1 - z i)) *
        ∏ i ∈ Vs \ quickSb_bdry Vs ends F, (1 + z i) =
      (∏ e ∈ E, (1 + x e)) * (∏ i ∈ Vs, (1 + z i)) *
        ((∏ e ∈ F, (1 - x e) / (1 + x e)) *
          ∏ i ∈ quickSb_bdry Vs ends F, (1 - z i) / (1 + z i)) := by
    intro F hF
    have hFE := Finset.mem_powerset.mp hF
    have hB : quickSb_bdry Vs ends F ⊆ Vs := Finset.filter_subset _ _
    have e1 : ∏ e ∈ F, (1 - x e) = ∏ e ∈ F, ((1 + x e) * ((1 - x e) / (1 + x e))) :=
      Finset.prod_congr rfl fun e he ↦ (mul_div_cancel₀ _ (hx e (hFE he))).symm
    have e2 : ∏ i ∈ quickSb_bdry Vs ends F, (1 - z i) =
        ∏ i ∈ quickSb_bdry Vs ends F, ((1 + z i) * ((1 - z i) / (1 + z i))) :=
      Finset.prod_congr rfl fun i hi ↦ (mul_div_cancel₀ _ (hz i (hB hi))).symm
    rw [e1, e2, mul_assoc, quickSb_prod_split hFE, quickSb_prod_split hB]
    ring
  rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum] at h
  have h2E : (2 : 𝕜) ^ E.card ≠ 0 := pow_ne_zero _ h2
  rw [quickSb_R, mul_assoc, mul_assoc, ← mul_assoc (∏ e ∈ E, (1 + x e)), ← h, ← mul_assoc,
    inv_mul_cancel₀ h2E, one_mul]

/-! ### SB1 (1): the exponential identities -/

/-- `σ_a σ_b` on the edge `e` is `-1` exactly when `e` is cut by the minus set `A`. -/
theorem quickSb_pairSpin_eq (A : Finset W) (e : Sym2 W) :
    pairSpin A e = if quickSb_isCut A e then -1 else 1 := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [pairSpin, quickSb_isCut, Sym2.lift_mk, spin]
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb]

/-- **SB1 (1), first identity.** `Z_G = e^{Σ_e K_e + Σ_{i ∈ V} H_i} P_G(e^{-2K}, e^{-2H})`. -/
theorem quickSb_Z_eq_P (Vs : Finset W) (E : Finset ι) (ends : ι → Sym2 W) (K : ι → ℝ)
    (H : W → ℝ) :
    quickSb_Z Vs E ends K H = Real.exp (∑ e ∈ E, K e + ∑ i ∈ Vs, H i) *
      quickSb_P Vs E ends (fun e ↦ Real.exp (-2 * K e)) (fun i ↦ Real.exp (-2 * H i)) := by
  rw [quickSb_Z, quickSb_P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAV := Finset.mem_powerset.mp hA
  have hE : ∑ e ∈ E, K e * pairSpin A (ends e) =
      ∑ e ∈ E, K e + ∑ e ∈ quickSb_cut E ends A, -2 * K e := by
    rw [quickSb_cut, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [quickSb_pairSpin_eq]
    split_ifs <;> ring
  have hV : ∑ i ∈ Vs, H i * spin A i = ∑ i ∈ Vs, H i + ∑ i ∈ A, -2 * H i := by
    have hA' : ∑ i ∈ A, -2 * H i = ∑ i ∈ Vs, if i ∈ A then -2 * H i else 0 := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAV]
    rw [hA', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [spin]
    split_ifs <;> ring
  rw [hE, hV, show ∑ e ∈ E, K e + ∑ e ∈ quickSb_cut E ends A, -2 * K e +
      (∑ i ∈ Vs, H i + ∑ i ∈ A, -2 * H i) = (∑ e ∈ E, K e + ∑ i ∈ Vs, H i) +
        (∑ i ∈ A, -2 * H i + ∑ e ∈ quickSb_cut E ends A, -2 * K e) by ring,
    Real.exp_add (∑ e ∈ E, K e + ∑ i ∈ Vs, H i),
    Real.exp_add (∑ i ∈ A, -2 * H i), Real.exp_sum A, Real.exp_sum (quickSb_cut E ends A)]

/-- `1 + e^{-2t} = 2 e^{-t} cosh t`. -/
theorem quickSb_one_add_exp (t : ℝ) :
    1 + Real.exp (-2 * t) = 2 * Real.exp (-t) * Real.cosh t := by
  rw [Real.cosh_eq, show -2 * t = -t + -t by ring, Real.exp_add]
  have : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  linear_combination -this

/-- `1 - e^{-2t} = 2 e^{-t} cosh t · tanh t`. -/
theorem quickSb_one_sub_exp (t : ℝ) :
    1 - Real.exp (-2 * t) = 2 * Real.exp (-t) * Real.cosh t * Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh, mul_assoc (2 * Real.exp (-t)),
    mul_div_cancel₀ _ (Real.cosh_pos t).ne', Real.sinh_eq, show -2 * t = -t + -t by ring,
    Real.exp_add]
  have : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  linear_combination -this

/-- `∏_{a ∈ s} 2 e^{-t_a} cosh t_a = 2^{|s|} e^{-Σ t_a} ∏ cosh t_a`. -/
theorem quickSb_prod_two_exp_cosh {α : Type*} (s : Finset α) (t : α → ℝ) :
    ∏ a ∈ s, (2 * Real.exp (-t a) * Real.cosh (t a)) =
      2 ^ s.card * Real.exp (-∑ a ∈ s, t a) * ∏ a ∈ s, Real.cosh (t a) := by
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, ← Finset.sum_neg_distrib,
    Real.exp_sum]

/-- **SB1 (1), second identity.**
`Z_G = 2^N ∏_e cosh K_e ∏_{i ∈ V} cosh H_i R_G(tanh K, tanh H)` with `N = |V|`. -/
theorem quickSb_Z_eq_R [DecidableEq ι] (Vs : Finset W) (E : Finset ι) (ends : ι → Sym2 W)
    (K : ι → ℝ) (H : W → ℝ) :
    quickSb_Z Vs E ends K H = 2 ^ Vs.card * (∏ e ∈ E, Real.cosh (K e)) *
      (∏ i ∈ Vs, Real.cosh (H i)) *
        quickSb_R Vs E ends (fun e ↦ Real.tanh (K e)) (fun i ↦ Real.tanh (H i)) := by
  have h := quickSb_cleared Vs E ends (fun e ↦ Real.exp (-2 * K e))
    (fun i ↦ Real.exp (-2 * H i))
  set cE : ι → ℝ := fun e ↦ 2 * Real.exp (-K e) * Real.cosh (K e) with hcE
  set cV : W → ℝ := fun i ↦ 2 * Real.exp (-H i) * Real.cosh (H i) with hcV
  have hsplit : ∀ F ∈ E.powerset, (∏ e ∈ F, (1 - Real.exp (-2 * K e))) *
      (∏ e ∈ E \ F, (1 + Real.exp (-2 * K e))) *
      (∏ i ∈ quickSb_bdry Vs ends F, (1 - Real.exp (-2 * H i))) *
        ∏ i ∈ Vs \ quickSb_bdry Vs ends F, (1 + Real.exp (-2 * H i)) =
      (∏ e ∈ E, cE e) * (∏ i ∈ Vs, cV i) *
        ((∏ e ∈ F, Real.tanh (K e)) * ∏ i ∈ quickSb_bdry Vs ends F, Real.tanh (H i)) := by
    intro F hF
    have hFE := Finset.mem_powerset.mp hF
    have hB : quickSb_bdry Vs ends F ⊆ Vs := Finset.filter_subset _ _
    simp only [quickSb_one_sub_exp, quickSb_one_add_exp]
    rw [mul_assoc, quickSb_prod_split hFE cE (fun e ↦ Real.tanh (K e)),
      quickSb_prod_split hB cV (fun i ↦ Real.tanh (H i))]
    ring
  rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, ← quickSb_R, hcE, hcV,
    quickSb_prod_two_exp_cosh, quickSb_prod_two_exp_cosh] at h
  rw [quickSb_Z_eq_P]
  have h2E : (2 : ℝ) ^ E.card ≠ 0 := pow_ne_zero _ two_ne_zero
  have hP : quickSb_P Vs E ends (fun e ↦ Real.exp (-2 * K e)) (fun i ↦ Real.exp (-2 * H i)) =
      Real.exp (-∑ e ∈ E, K e) * Real.exp (-∑ i ∈ Vs, H i) * (2 ^ Vs.card *
        (∏ e ∈ E, Real.cosh (K e)) * (∏ i ∈ Vs, Real.cosh (H i)) *
          quickSb_R Vs E ends (fun e ↦ Real.tanh (K e)) (fun i ↦ Real.tanh (H i))) := by
    refine mul_left_cancel₀ h2E ?_
    rw [h]
    ring
  rw [hP, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
    show ∑ e ∈ E, K e + ∑ i ∈ Vs, H i + (-∑ e ∈ E, K e + -∑ i ∈ Vs, H i) = 0 by ring,
    Real.exp_zero, one_mul]

/-- **SB1 (1).** For arbitrary real couplings and fields,
`Z_G = e^{Σ_e K_e + Σ_i H_i} P_G(x, z) = 2^N ∏_e cosh K_e ∏_i cosh H_i R_G(v, m)` with
`x_e = e^{-2K_e}`, `z_i = e^{-2H_i}`, `v_e = tanh K_e`, `m_i = tanh H_i`. -/
theorem quickSb_identities [DecidableEq ι] (Vs : Finset W) (E : Finset ι) (ends : ι → Sym2 W)
    (K : ι → ℝ) (H : W → ℝ) :
    quickSb_Z Vs E ends K H = Real.exp (∑ e ∈ E, K e + ∑ i ∈ Vs, H i) *
        quickSb_P Vs E ends (fun e ↦ Real.exp (-2 * K e)) (fun i ↦ Real.exp (-2 * H i)) ∧
      quickSb_Z Vs E ends K H = 2 ^ Vs.card * (∏ e ∈ E, Real.cosh (K e)) *
        (∏ i ∈ Vs, Real.cosh (H i)) *
          quickSb_R Vs E ends (fun e ↦ Real.tanh (K e)) (fun i ↦ Real.tanh (H i)) :=
  ⟨quickSb_Z_eq_P Vs E ends K H, quickSb_Z_eq_R Vs E ends K H⟩

/-! ### SB1 (3) and the constant terms -/

/-- One edge of the Laurent rewriting: for `y ≠ 0`,
`y^{#(ends of e in A)} (y^{-2})^{[e ⊆ A]} = y^{[e ∈ δA]}`. -/
theorem quickSb_laurent_edge {𝕜 : Type*} [Field 𝕜] {y : 𝕜} (hy : y ≠ 0) (A : Finset W)
    (e : Sym2 W) :
    y ^ (∑ i ∈ A, quickSb_inc i e) * (if quickSb_isInner A e then y ^ (-2 : ℤ) else 1) =
      if quickSb_isCut A e then y else 1 := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [quickSb_inc, quickSb_isCut, quickSb_isInner, Sym2.lift_mk,
      Finset.sum_add_distrib, Finset.sum_ite_eq]
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb]
    exact mul_inv_cancel₀ (pow_ne_zero 2 hy)

/-- **SB1 (3), lattice-gas rewriting.** If every `x_e` is nonzero, then
`∏_{i ∈ A} z_i ∏_{e ∈ δA} x_e = ∏_{i ∈ A} (z_i ∏_{e ∋ i} x_e) ∏_{e ⊆ A} x_e^{-2}`, where
`∏_{e ∋ i} x_e = ∏_{e ∈ E} x_e^{inc_i(e)}` takes every end of an edge at `i` (for a loopless
graph: the product over the edges at `i`), and `e ⊆ A` means that both ends of `e` lie in `A`. -/
theorem quickSb_laurent {𝕜 : Type*} [Field 𝕜] (E : Finset ι) (ends : ι → Sym2 W)
    (x : ι → 𝕜) (z : W → 𝕜) (hx : ∀ e ∈ E, x e ≠ 0) (A : Finset W) :
    (∏ i ∈ A, z i) * ∏ e ∈ quickSb_cut E ends A, x e =
      (∏ i ∈ A, (z i * ∏ e ∈ E, x e ^ quickSb_inc i (ends e))) *
        ∏ e ∈ E.filter (fun e ↦ quickSb_isInner A (ends e) = true), x e ^ (-2 : ℤ) := by
  rw [Finset.prod_mul_distrib, Finset.prod_comm, mul_assoc]
  congr 1
  simp_rw [Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib, quickSb_cut, Finset.prod_filter]
  exact Finset.prod_congr rfl fun e he ↦ by
    simpa using (quickSb_laurent_edge (hx e he) A (ends e)).symm

/-- No edge is cut by the empty set. -/
theorem quickSb_isCut_empty (e : Sym2 W) : quickSb_isCut ∅ e = false := by
  induction e using Sym2.ind with
  | _ a b => simp [quickSb_isCut]

/-- `P_G` has `z`-constant term `1`: `P_G(x, 0) = 1`. -/
theorem quickSb_P_zero_field {R : Type*} [CommRing R] (Vs : Finset W) (E : Finset ι)
    (ends : ι → Sym2 W) (x : ι → R) : quickSb_P Vs E ends x (fun _ ↦ 0) = 1 := by
  rw [quickSb_P, Finset.sum_eq_single (∅ : Finset W)]
  · simp [quickSb_cut, quickSb_isCut_empty]
  · intro A _ hA
    obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hA
    rw [Finset.prod_eq_zero ha rfl, zero_mul]
  · exact fun h ↦ absurd (Finset.empty_mem_powerset Vs) h

/-- `Q_G` has constant term `1`: `Q_G(0) = 1`. -/
theorem quickSb_Q_zero {R : Type*} [CommRing R] (Vs : Finset W) (E : Finset ι)
    (ends : ι → Sym2 W) : quickSb_Q Vs E ends (fun _ ↦ (0 : R)) = 1 := by
  rw [quickSb_Q, Finset.sum_eq_single (∅ : Finset ι)]
  · simp
  · intro F _ hF
    obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hF
    exact Finset.prod_eq_zero he rfl
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset E, by simp [quickSb_bdry]⟩) h

/-- At zero field `R_G` is the even-subgraph polynomial: `R_G(v, 0) = Q_G(v)`. -/
theorem quickSb_R_zero_field {R : Type*} [CommRing R] (Vs : Finset W) (E : Finset ι)
    (ends : ι → Sym2 W) (v : ι → R) :
    quickSb_R Vs E ends v (fun _ ↦ 0) = quickSb_Q Vs E ends v := by
  rw [quickSb_R, quickSb_Q, Finset.sum_filter]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  split_ifs with h
  · rw [h, Finset.prod_empty, mul_one]
  · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp h
    rw [Finset.prod_eq_zero hi rfl, mul_zero]

end Ising3D
