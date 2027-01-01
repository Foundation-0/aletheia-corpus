import Ising.PaperII.Pressure.TreeExpansion.ZeroFree
import Ising.PaperII.Moments.Recovery.Cauchy
import Ising.Shared.Theta.Products.BulkModTwoTorus
import Ising.PaperII.Arithmetic.CyclotomicNorms.Log
import Ising.PaperII.Pressure.LeeYang.Definitions

/-!
# Paper II, stage P2K: the lattice gas of the torus and the bound on the Newton sums

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix B.2
(`appendices/B-integer-reconstruction.tex`): the first proof of Lemma `lem:ratioheight`
(l.119-160, audit B.15, B.18), the lattice-gas form of `Q_V` (l.162-171, audit B.19) and the
relation `-G_m(y) = y^{3m} H_m^occ(1/y)` (l.247-248, audit B.26).

* `p2K_Qocc E = Σ_S z^{|S|} q^{e(S)} ∈ ℤ[q][z]`, the grand canonical partition function
  `Q^occ(z, q)` of the lattice gas on a finite graph `(V, E)`; the torus is
  `E = infraEdges L`, `L ≥ 3`;
* `p2K_Hocc E m = |V|⁻¹ H_m[Q^occ] ∈ ℚ[q]`, which is `|V|⁻¹ m [z^m] log Q^occ(z, q)`
  (`p2K_Hocc_eq_log`);
* `p2K_Hocc_norm_le`: on a graph of maximum degree `Δ`, if `|q| ≤ κ` and
  `a ((1 + κR)/(1 - R))^Δ ≤ R`, then `|H_m^occ(q)| ≤ (R/(1 - R)) a^{-m}` (zero-free disk and
  Cauchy's estimate; general constants);
* `p2K_torus_lattice_gas`, `p2K_H_lattice_gas`, `p2K_G_eq_Hocc`: `Q_V(t, y) = Q_V^occ(t y³, y⁻¹)`
  and its consequences for the logarithmic coefficients;
* `p2K_torus_density`: `|V⁻¹ DQ_V/Q_V| ≤ 1/15` for `|y| = 3/2`, `|t| ≤ 1/108`, on every periodic
  cube of side `L ≥ 3`; `p2K_qL_norm_le`: hence `|V⁻¹ H_m[Q_V](y)| ≤ 108^m/15` for every `m` and
  every such cube; `p2K_ratioheight`: `|G_m(y)| ≤ 108^m/15` (Lemma `lem:ratioheight`).

The hypothesis `L ≥ 3` is needed because the paper's torus is a simple graph of degree six.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

section graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The grand canonical partition function `Q^occ(z, q) = Σ_{S ⊆ V} z^{|S|} q^{e(S)}` of the
lattice gas on the finite graph `(V, E)` (App. B l.165-169), a polynomial in `z` with
coefficients in `ℤ[q]`. -/
def p2K_Qocc (E : Finset (Sym2 V)) : (ℤ[X])[X] :=
  ∑ S : Finset V, monomial S.card ((X : ℤ[X]) ^ exAF_edgesIn E S)

/-- `H_m^occ(q) = |V|⁻¹ m [z^m] log Q^occ(z, q)` (Lemma `lem:tree`), a polynomial in `q` with
rational coefficients: `|V|⁻¹` times the coefficient `H_m` of (eq:Hdef) of the polynomial `Q^occ`.
The form with the logarithm is `p2K_Hocc_eq_log`. -/
def p2K_Hocc (E : Finset (Sym2 V)) (m : ℕ) : ℚ[X] :=
  ((Fintype.card V : ℚ))⁻¹ • (p2B_H (p2K_Qocc E) m).map (Int.castRingHom ℚ)

/-- `Q^occ(·, q)` at a point `q` of a commutative ring `F`, a polynomial in `z`. -/
def p2K_QoccF {F : Type*} [CommRing F] (E : Finset (Sym2 V)) (q : F) : F[X] :=
  (p2K_Qocc E).map (eval₂RingHom (Int.castRingHom F) q)

/-- `Q^occ(·, q) = Σ_S q^{e(S)} z^{|S|}` as a polynomial over `F`. -/
theorem p2K_QoccF_eq {F : Type*} [CommRing F] (E : Finset (Sym2 V)) (q : F) :
    p2K_QoccF E q = ∑ S : Finset V, monomial S.card (q ^ exAF_edgesIn E S) := by
  rw [p2K_QoccF, p2K_Qocc, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_monomial, coe_eval₂RingHom, eval₂_X_pow]

/-- The value `Q^occ(z, q) = Σ_S z^{|S|} q^{e(S)}` (App. B l.165-169). -/
theorem p2K_QoccF_eval {F : Type*} [CommRing F] (E : Finset (Sym2 V)) (q z : F) :
    (p2K_QoccF E q).eval z = ∑ S : Finset V, z ^ S.card * q ^ exAF_edgesIn E S := by
  rw [p2K_QoccF_eq, eval_finsetSum]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [eval_monomial, mul_comm]

/-- `Q^occ(0, q) = 1`. -/
theorem p2K_Qocc_coeff_zero (E : Finset (Sym2 V)) : (p2K_Qocc E).coeff 0 = 1 := by
  rw [p2K_Qocc, finsetSum_coeff, Finset.sum_eq_single ∅]
  · simp [exAF_zf_edgesIn_empty]
  · intro S _ hS
    exact coeff_monomial_of_ne _ fun h ↦ hS (Finset.card_eq_zero.mp h.symm)
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- `Q^occ(0, q) = 1` at every point `q`. -/
theorem p2K_QoccF_coeff_zero {F : Type*} [CommRing F] (E : Finset (Sym2 V)) (q : F) :
    (p2K_QoccF E q).coeff 0 = 1 := by
  rw [p2K_QoccF, coeff_map, p2K_Qocc_coeff_zero, map_one]

/-- `H_m^occ = |V|⁻¹ m [z^m] log Q^occ(z, q)`, with the formal logarithm of the polynomial `Q^occ`
in `z` over `ℚ[q]` (the definition in Lemma `lem:tree`, App. B l.208). -/
theorem p2K_Hocc_eq_log (E : Finset (Sym2 V)) (m : ℕ) :
    p2K_Hocc E m = ((m : ℚ) / (Fintype.card V : ℚ)) • PowerSeries.coeff m
      (PowerSeries.logOf
        (((p2K_Qocc E).map (mapRingHom (Int.castRingHom ℚ)) : (ℚ[X])[X]) : PowerSeries ℚ[X])) := by
  have hQ := p2K_Qocc_coeff_zero E
  have hQ' : ((p2K_Qocc E).map (mapRingHom (Int.castRingHom ℚ))).coeff 0 = 1 := by
    rw [coeff_map, hQ, map_one]
  have h := p2B_coeff_log _ hQ' m
  rw [p2B_H_map _ _ hQ] at h
  rw [div_eq_inv_mul, ← smul_smul, h]
  rfl

/-- The value of `H_m^occ` at a point `q` of a field of characteristic zero:
`|V|⁻¹ H_m[Q^occ(·, q)]`. -/
theorem p2K_Hocc_aeval {F : Type*} [Field F] [CharZero F] (E : Finset (Sym2 V)) (m : ℕ) (q : F) :
    aeval q (p2K_Hocc E m) = ((Fintype.card V : F))⁻¹ * p2B_H (p2K_QoccF E q) m := by
  rw [p2K_QoccF, p2B_H_map _ _ (p2K_Qocc_coeff_zero E), p2K_Hocc, map_smul, coe_eval₂RingHom,
    ← algebraMap_int_eq, aeval_map_algebraMap, Algebra.smul_def, map_inv₀, map_natCast,
    aeval_def, ← algebraMap_int_eq F]

/-- The lattice gas of the zero-free estimate at equal activities `z` is `Q^occ(z, q)`,
`q = y⁻¹`. -/
theorem p2K_gas_eq_QoccF (E : Finset (Sym2 V)) (y z : ℂ) :
    exAF_gas E y (fun _ ↦ z) = (p2K_QoccF E y⁻¹).eval z := by
  rw [p2K_QoccF_eval]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [exAF_gasW, Finset.prod_const]

/-- `z ∂_z Q^occ(z, q) = Σ_S |S| z^{|S|} q^{e(S)}`. -/
theorem p2K_QoccF_euler_eval (E : Finset (Sym2 V)) (y z : ℂ) :
    z * (derivative (p2K_QoccF E y⁻¹)).eval z =
      ∑ S : Finset V, (S.card : ℂ) * exAF_gasW E y (fun _ ↦ z) S := by
  rw [p2K_QoccF_eq, derivative_sum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [derivative_monomial, eval_monomial, exAF_gasW, Finset.prod_const]
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0]
    simp
  · obtain ⟨j, hj⟩ : ∃ j, S.card = j + 1 := ⟨S.card - 1, by omega⟩
    rw [hj, Nat.add_sub_cancel]
    push_cast
    ring

/-- **Zero-free disk and Cauchy's estimate, general constants** (App. B l.134-160). Let `(V, E)`
be a finite simple graph of maximum degree at most `Δ`, `0 ≤ κ ≤ 1`, `0 ≤ R < 1`, `a > 0` with
`a ((1 + κR)/(1 - R))^Δ ≤ R`. For every complex `q` with `|q| ≤ κ` and every `m`,
`|H_m^occ(q)| ≤ (R/(1 - R)) a^{-m}`. -/
theorem p2K_Hocc_norm_le (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (Δ : ℕ)
    (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ Δ) (a κ R : ℝ) (ha : 0 < a) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (hR0 : 0 ≤ R) (hR1 : R < 1) (hclose : a * ((1 + κ * R) / (1 - R)) ^ Δ ≤ R)
    (q : ℂ) (hq : ‖q‖ ≤ κ) (m : ℕ) :
    ‖aeval q (p2K_Hocc E m)‖ ≤ R / (1 - R) / a ^ m := by
  set P : ℂ[X] := p2K_QoccF E q with hP
  have hPq : P = p2K_QoccF E (q⁻¹)⁻¹ := by rw [inv_inv]
  have hP0 : P.coeff 0 = 1 := p2K_QoccF_coeff_zero E q
  have hφ : p2B_logDer P * (P : PowerSeries ℂ) = ((X * derivative P : ℂ[X]) : PowerSeries ℂ) := by
    rw [mul_comm]
    exact p2B_logDer_spec P hP0
  have hq' : ‖(q⁻¹)⁻¹‖ ≤ κ := by rwa [inv_inv]
  have hRR : 0 ≤ R / (1 - R) := div_nonneg hR0 (by linarith)
  have hcau := exAF_cauchy_quot P (X * derivative P) _ hφ a ((Fintype.card V : ℝ) * (R / (1 - R)))
    ha (fun z hz ↦ by
      have h := (p2K_gas_zero_free E hE Δ hdeg a κ R hκ hκ1 hR0 hR1 hclose q⁻¹ hq' (fun _ ↦ z)
        fun _ ↦ hz).1
      rwa [p2K_gas_eq_QoccF, ← hPq] at h)
    (fun z hz ↦ by
      have h := p2K_gas_density E hE Δ hdeg a κ R hκ hκ1 hR0 hR1 hclose q⁻¹ hq' (fun _ ↦ z)
        fun _ ↦ hz.le
      rw [p2K_gas_eq_QoccF, ← p2K_QoccF_euler_eval, ← hPq] at h
      rw [eval_mul, eval_X]
      exact h) m
  rw [p2K_Hocc_aeval, norm_mul, norm_inv, Complex.norm_natCast]
  change _ * ‖PowerSeries.coeff m (p2B_logDer P)‖ ≤ _
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · rw [h0, Nat.cast_zero, inv_zero, zero_mul]
    positivity
  · have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast hpos
    rw [inv_mul_le_iff₀ hN]
    calc _ ≤ (Fintype.card V : ℝ) * (R / (1 - R)) / a ^ m := hcau
      _ = _ := by ring

end graph

/-! ### The torus as a lattice gas -/

section torus

variable (L : ℕ) [NeZero L]

/-- For `L ≥ 3` the torus is a simple graph: no bond is a loop. -/
theorem p2K_torus_loopless (hL : 3 ≤ L) : ∀ e ∈ infraEdges L, ¬ e.IsDiag :=
  bulkModTwo_edges_not_isDiag L (by omega)

/-- Every vertex of the torus meets at most six bonds. -/
theorem p2K_torus_deg (v : InfraSite L) : ((infraEdges L).filter fun e ↦ v ∈ e).card ≤ 6 := by
  rw [bulkModTwo_star_eq]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]

/-- For `L ≥ 3` the number `e(S)` of edges of the torus inside `S` is the library's count of the
pairs `(x, i)` with `x, x + e_i ∈ S`. -/
theorem p2K_torus_edgesIn (hL : 3 ≤ L) (S : Finset (InfraSite L)) :
    exAF_edgesIn (infraEdges L) S = (exAH_torusBonds L S).card := by
  have h : (infraEdges L).filter (fun e ↦ ∀ a ∈ e, a ∈ S) =
      (exAH_torusBonds L S).image fun p ↦ s(p.1, p.1 + infraUnit L p.2) := by
    ext e
    rw [infraEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, -, rfl⟩, h⟩
      refine ⟨p, ?_, rfl⟩
      rw [exAH_torusBonds, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨h _ (Sym2.mem_mk_left _ _), Finset.mem_univ _⟩, h _ (Sym2.mem_mk_right _ _)⟩
    · rintro ⟨p, hp, rfl⟩
      rw [exAH_torusBonds, Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨⟨p, Finset.mem_univ _, rfl⟩, fun a ha ↦ ?_⟩
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      · exact hp.1.1
      · exact hp.2
  rw [exAF_edgesIn, h, Finset.card_image_of_injective _ (infra_bond_injective L hL)]

/-- **`Q_V(t, y) = Q_V^occ(t y³, y⁻¹)`** as polynomials in `t` over a field, `y ≠ 0`, `L ≥ 3`
(App. B l.163-171, audit B.19). -/
theorem p2K_torus_lattice_gas_poly (hL : 3 ≤ L) {F : Type*} [Field F] (y : F) (hy : y ≠ 0) :
    p2E_QF L y = (p2K_QoccF (infraEdges L) y⁻¹).comp (C (y ^ 3) * X) := by
  rw [p2E_QF, exAH_Q, Polynomial.map_sum, p2K_QoccF_eq, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_monomial, coe_eval₂RingHom, eval₂_X_pow, monomial_comp, p2K_torus_edgesIn L hL,
    mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial]
  congr 1
  rw [pow_sub₀ y hy (exAH_torusBonds_card_le L S), inv_pow, ← pow_mul, mul_comm]

/-- **The Ising model as a lattice gas** (App. B l.163-171, audit B.19). On the torus of side
`L ≥ 3`, with the activity `z = t y³` and the Boltzmann factor `q = y⁻¹` (`y ≠ 0`) for every
occupied nearest-neighbour pair,
`Q_V^occ(z, q) = Σ_{S ⊆ Λ_L} z^{|S|} q^{e_G(S)} = Q_V(t, y)`, in every field. -/
theorem p2K_torus_lattice_gas (hL : 3 ≤ L) {F : Type*} [Field F] (y t : F) (hy : y ≠ 0) :
    (p2K_QoccF (infraEdges L) y⁻¹).eval (t * y ^ 3) =
        ∑ S : Finset (InfraSite L), (t * y ^ 3) ^ S.card * y⁻¹ ^ (exAH_torusBonds L S).card ∧
      (p2K_QoccF (infraEdges L) y⁻¹).eval (t * y ^ 3) = (p2E_QF L y).eval t := by
  constructor
  · rw [p2K_QoccF_eval]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [p2K_torus_edgesIn L hL]
  · rw [p2K_torus_lattice_gas_poly L hL y hy, eval_comp, eval_mul, eval_C, eval_X, mul_comm t]

/-- The value at `y` of the coefficient `H_m[Q_V]` is the coefficient `H_m` of the polynomial
`Q_V(·, y)`. -/
theorem p2K_H_eval {F : Type*} [Field F] (y : F) (m : ℕ) :
    p2B_H (p2E_QF L y) m = aeval y (p2B_H (exAH_Q L) m) := by
  rw [p2E_QF, p2B_H_map _ _ (exAH_Q_coeff_zero L), coe_eval₂RingHom, aeval_def, algebraMap_int_eq]

/-- `V⁻¹ H_m[Q_V](y) = y^{3m} H_m^occ(y⁻¹)` on every torus of side `L ≥ 3` and for every `m`
(App. B l.247-248, at finite volume). -/
theorem p2K_H_lattice_gas (hL : 3 ≤ L) {F : Type*} [Field F] [CharZero F] (y : F) (hy : y ≠ 0)
    (m : ℕ) : ((L : F) ^ 3)⁻¹ * aeval y (p2B_H (exAH_Q L) m) =
      y ^ (3 * m) * aeval y⁻¹ (p2K_Hocc (infraEdges L) m) := by
  have hcard : (Fintype.card (InfraSite L) : F) = (L : F) ^ 3 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  rw [← p2K_H_eval, p2K_torus_lattice_gas_poly L hL y hy,
    p2B_H_comp_C_mul_X _ (p2K_QoccF_coeff_zero _ _), p2K_Hocc_aeval, hcard, ← pow_mul]
  ring

/-- The normalised power sums of the library: `q_{L,m}(y) = -V⁻¹ H_m[Q_V](y)` at a point `y` of a
field of characteristic zero. -/
theorem p2K_qL_aeval {F : Type*} [Field F] [CharZero F] (y : F) (m : ℕ) :
    aeval y (exAH_qL L m) = -(((L : F) ^ 3)⁻¹ * aeval y (p2B_H (exAH_Q L) m)) := by
  rw [p2B_qL_eq, map_neg, map_smul, ← algebraMap_int_eq, aeval_map_algebraMap, Algebra.smul_def,
    map_inv₀, map_pow, map_natCast]

/-- **The logarithmic derivative per spin on every periodic cube** (App. B l.153-157, audit
B.18). For `L ≥ 3`, `|y| = 3/2` and `|t| ≤ 1/108`: `Q_V(t, y) ≠ 0` and
`|V⁻¹ DQ_V(t, y)/Q_V(t, y)| ≤ (1/16)/(1 - 1/16) = 1/15`, `D = t ∂_t`. -/
theorem p2K_torus_density (hL : 3 ≤ L) (y t : ℂ) (hy : ‖y‖ = 3 / 2) (ht : ‖t‖ ≤ 1 / 108) :
    (p2E_QF L y).eval t ≠ 0 ∧
      ‖((L : ℂ) ^ 3)⁻¹ * (t * (derivative (p2E_QF L y)).eval t / (p2E_QF L y).eval t)‖ ≤
        1 / 16 / (1 - 1 / 16) ∧ (1 / 16 / (1 - 1 / 16) : ℝ) = 1 / 15 := by
  have hy0 : y ≠ 0 := fun h ↦ by norm_num [h] at hy
  have hq : ‖y⁻¹‖ ≤ 2 / 3 := by rw [norm_inv, hy]; norm_num
  have hz : ‖t * y ^ 3‖ ≤ 1 / 32 := by
    simpa using (p2K_shifted_activity y t hy ht 0).2.2
  have hcard : (Fintype.card (InfraSite L) : ℝ) = (L : ℝ) ^ 3 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  have hval := (p2K_torus_lattice_gas L hL y t hy0).2
  have hder : t * (derivative (p2E_QF L y)).eval t =
      t * y ^ 3 * (derivative (p2K_QoccF (infraEdges L) y⁻¹)).eval (t * y ^ 3) := by
    rw [p2K_torus_lattice_gas_poly L hL y hy0, derivative_comp, eval_mul, eval_comp]
    simp only [derivative_C_mul, derivative_X, mul_one, eval_C, eval_mul, eval_X]
    rw [mul_comm (y ^ 3) t]
    ring
  have hne := (p2K_gas_zero_free (infraEdges L) (p2K_torus_loopless L hL) 6 (p2K_torus_deg L)
    (1 / 32) (2 / 3) (1 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) y hq (fun _ ↦ t * y ^ 3) fun _ ↦ hz).1
  have hden := p2K_gas_density (infraEdges L) (p2K_torus_loopless L hL) 6 (p2K_torus_deg L)
    (1 / 32) (2 / 3) (1 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) y hq (fun _ ↦ t * y ^ 3) fun _ ↦ hz
  rw [p2K_gas_eq_QoccF, hval] at hne
  rw [p2K_gas_eq_QoccF, ← p2K_QoccF_euler_eval, hval, ← hder, hcard] at hden
  refine ⟨hne, ?_, by norm_num⟩
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hL3, norm_div,
    div_le_iff₀ (norm_pos_iff.mpr hne)]
  exact hden

/-- **The finite-volume form of (eq:ratioheight)** (App. B l.157-159 and App. C l.24-27): on every
periodic cube of side `L ≥ 3`, for `|y| = 3/2` and every `m`,
`|V⁻¹ H_m[Q_V](y)| ≤ 108^m/15`; in the library's notation `q_{L,m} = -V⁻¹ H_m[Q_V]`. -/
theorem p2K_qL_norm_le (hL : 3 ≤ L) (m : ℕ) (y : ℂ) (hy : ‖y‖ = 3 / 2) :
    ‖((L : ℂ) ^ 3)⁻¹ * aeval y (p2B_H (exAH_Q L) m)‖ ≤ 108 ^ m / 15 ∧
      ‖aeval y (exAH_qL L m)‖ ≤ 108 ^ m / 15 := by
  have hy0 : y ≠ 0 := fun h ↦ by norm_num [h] at hy
  have hq : ‖y⁻¹‖ ≤ 2 / 3 := by rw [norm_inv, hy]; norm_num
  have h1 : ‖((L : ℂ) ^ 3)⁻¹ * aeval y (p2B_H (exAH_Q L) m)‖ ≤ 108 ^ m / 15 := by
    rw [p2K_H_lattice_gas L hL y hy0 m, norm_mul, norm_pow, hy]
    have h := p2K_Hocc_norm_le (infraEdges L) (p2K_torus_loopless L hL) 6 (p2K_torus_deg L)
      (1 / 32) (2 / 3) (1 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) y⁻¹ hq m
    calc (3 / 2 : ℝ) ^ (3 * m) * ‖aeval y⁻¹ (p2K_Hocc (infraEdges L) m)‖
        ≤ (3 / 2 : ℝ) ^ (3 * m) * (1 / 16 / (1 - 1 / 16) / (1 / 32) ^ m) := by gcongr
      _ = ((3 / 2 : ℝ) ^ 3 * 32) ^ m / 15 := by
          rw [pow_mul, mul_pow, one_div_pow, div_div_eq_mul_div, div_one]
          ring
      _ = 108 ^ m / 15 := by norm_num
  refine ⟨h1, ?_⟩
  rwa [p2K_qL_aeval, norm_neg]

end torus

/-! ### The normalized Newton sums -/

/-- **`-G_m(y) = y^{3m} H_m^occ(y⁻¹)` for `L > 2m`** (App. B l.247-248, audit B.26), in every field
of characteristic zero and for `y ≠ 0`; `G_m = exAE_q m`, `H_m^occ` is the one of the torus of
side `L`. The range `2m ≤ L` of the library contains the paper's. -/
theorem p2K_G_eq_Hocc (L : ℕ) [NeZero L] (hL : 3 ≤ L) (m : ℕ) (hm : 1 ≤ m) (hLm : 2 * m ≤ L)
    {F : Type*} [Field F] [CharZero F] (y : F) (hy : y ≠ 0) :
    -aeval y (exAE_q m) = y ^ (3 * m) * aeval y⁻¹ (p2K_Hocc (infraEdges L) m) := by
  rw [← p2K_H_lattice_gas L hL y hy m, p2B_H_torus L m hm hLm, map_neg, map_mul, map_pow,
    map_natCast, mul_neg, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne L))), one_mul]

/-- **Lemma `lem:ratioheight`, (eq:ratioheight)** (App. B l.119-125, audit B.15; first proof,
l.127-160): for every `m ≥ 1`, `max_{|y| = 3/2} |G_m(y)| ≤ 108^m/15`. -/
theorem p2K_ratioheight (m : ℕ) (hm : 1 ≤ m) (y : ℂ) (hy : ‖y‖ = 3 / 2) :
    ‖aeval y (exAE_q m)‖ ≤ 108 ^ m / 15 := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have h := (p2K_qL_norm_le (2 * m + 1) (by omega) m y hy).2
  rwa [exAH_torus_stab m (2 * m + 1) hm (by omega), ← algebraMap_int_eq, aeval_map_algebraMap] at h

end

end Ising3D
