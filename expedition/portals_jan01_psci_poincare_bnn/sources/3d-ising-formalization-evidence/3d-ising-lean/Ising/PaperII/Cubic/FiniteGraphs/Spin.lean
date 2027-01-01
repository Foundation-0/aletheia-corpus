import Ising.PaperII.Cubic.FiniteGraphs.Definitions

/-!
# Spin averages, the partition function and the edge-addition bound (stage AA)

`manuscript/cubic_ising_ams.tex`, eq. (1.1) (tex 149-168), Lemma 3.1 (`bulk:spin-average`,
tex 429-485) and Lemma 3.2 (`bulk:edge-addition`, tex 487-507), for a finite graph with vertex
set `Vs` and loopless edge set `E` whose edges join vertices of `Vs`. Spin configurations are
encoded by their sets `T ⊆ Vs` of minus spins (`spin`, `pairSpin`, as in `graphGibbs`).

* `cubAA_sum_spin_prod`: `Σ_σ σ^S σ^A = 2^{|Vs|} [∂A = S]`;
* `cubAA_N_eq_spin_sum`, `cubAA_aeval_N_eq_spin_sum`: the spin-average formula for `N_G(S; x)`;
* `cubAA_N_div_P_mem_Icc`: `0 ≤ N_G(S; x) / P_G(x) ≤ 1` on `[0, 1]^E`;
* `cubAA_Z_eq`, `cubAA_graphGibbs_eq`: `Z_G(K) = 2^{|V|} ∏ cosh K_e · P_G(tanh K)` and
  `⟨σ^S⟩ = N_G(S; tanh K) / P_G(tanh K)`;
* `cubAA_P_insert`, `cubAA_P_insert_div_mem_Icc`: `P_{G+e} = P_G + x_e N_G({u, v})` and
  `1 ≤ P_{G+e} / P_G ≤ 1 + x_e` on `[0, 1]^{E ∪ {e}}`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

variable {V : Type*} [DecidableEq V]

/-- A product of bond spins over non-loop edges inside `Vs` is a product of vertex spins raised to
the degrees: `∏_{e ∈ A} σ_e = ∏_{v ∈ Vs} σ_v^{deg_A v}`. -/
theorem cubAA_sp_prod_pairSpin (Vs : Finset V) (A : Finset (Sym2 V))
    (hA : ∀ e ∈ A, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (T : Finset V) :
    ∏ e ∈ A, pairSpin T e = ∏ v ∈ Vs, spin T v ^ cubAA_deg A v := by
  have h : ∀ e ∈ A, pairSpin T e = ∏ v ∈ Vs, spin T v ^ (if v ∈ e then 1 else 0) := by
    intro e he
    rw [← pairSpin_pow_eq_prod Vs T e (hA e he).1 (hA e he).2 1, pow_one]
  rw [Finset.prod_congr rfl h, Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum, cubAA_deg, Finset.card_filter]

/-- A product of vertex spins over `S ⊆ Vs` as a product over `Vs`:
`∏_{v ∈ S} σ_v = ∏_{v ∈ Vs} σ_v^{[v ∈ S]}`. -/
theorem cubAA_sp_prod_spin_eq (Vs S T : Finset V) (hS : S ⊆ Vs) :
    ∏ v ∈ S, spin T v = ∏ v ∈ Vs, spin T v ^ (if v ∈ S then 1 else 0) := by
  simp only [pow_ite, pow_one, pow_zero]
  rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hS]

/-- For edges inside `Vs` and `S ⊆ Vs`: the boundary `∂A` equals `S` iff `deg_A v + [v ∈ S]` is
even at every vertex `v` of `Vs`. -/
theorem cubAA_sp_bdry_eq_iff (Vs : Finset V) (A : Finset (Sym2 V))
    (hA : ∀ e ∈ A, ∀ v ∈ e, v ∈ Vs) (S : Finset V) (hS : S ⊆ Vs) :
    (∀ v ∈ Vs, Even (cubAA_deg A v + if v ∈ S then 1 else 0)) ↔ cubAA_bdry A = S := by
  constructor
  · intro h
    ext w
    rw [cubAA_mem_bdry]
    by_cases hw : w ∈ Vs
    · have hev := h w hw
      split_ifs at hev with hwS
      · exact iff_of_true (Nat.not_even_iff_odd.1 (Nat.even_add_one.1 hev)) hwS
      · rw [add_zero] at hev
        exact iff_of_false (Nat.not_odd_iff_even.2 hev) hwS
    · have h0 : cubAA_deg A w = 0 := by
        by_contra hne
        obtain ⟨e, he, hwe⟩ :=
          cubAA_mem_verts.1 (cubAA_deg_pos_iff.1 (Nat.pos_of_ne_zero hne))
        exact hw (hA e he w hwe)
      rw [h0]
      exact iff_of_false (by simp) fun h' ↦ hw (hS h')
  · rintro rfl v _
    split_ifs with hv
    · exact (cubAA_mem_bdry.1 hv).add_one
    · rw [add_zero]
      exact Nat.not_odd_iff_even.1 fun h' ↦ hv (cubAA_mem_bdry.2 h')

/-- The basic spin average: for an edge set `A` of non-loop edges inside `Vs` and `S ⊆ Vs`,
`Σ_{σ} (∏_{v ∈ S} σ_v) (∏_{{u,v} ∈ A} σ_u σ_v) = 2^{|Vs|}` if `∂A = S` and `0` otherwise. -/
theorem cubAA_sum_spin_prod (Vs : Finset V) (A : Finset (Sym2 V))
    (hA : ∀ e ∈ A, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (S : Finset V) (hS : S ⊆ Vs) :
    ∑ T ∈ Vs.powerset, (∏ v ∈ S, spin T v) * ∏ e ∈ A, pairSpin T e =
      if cubAA_bdry A = S then (2 : ℝ) ^ Vs.card else 0 := by
  have hterm : ∀ T : Finset V, (∏ v ∈ S, spin T v) * ∏ e ∈ A, pairSpin T e =
      ∏ v ∈ Vs, spin T v ^ (cubAA_deg A v + if v ∈ S then 1 else 0) := by
    intro T
    rw [cubAA_sp_prod_pairSpin Vs A hA T, cubAA_sp_prod_spin_eq Vs S T hS,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [pow_add, mul_comm]
  rw [Finset.sum_congr rfl fun T _ ↦ hterm T, sum_powerset_prod_spin_pow_aux]
  simp only [cubAA_sp_bdry_eq_iff Vs A (fun e he ↦ (hA e he).2) S hS]

/-- The spin-average formula (Lemma 3.1, eq. `bulk:spin-average-eq`, tex 429-438), as an
identity of polynomials with real coefficients:
`N_G(S; x) = 2^{-|V|} Σ_σ (∏_{v ∈ S} σ_v) ∏_{{u,v} ∈ E} (1 + x_{uv} σ_u σ_v)`. -/
theorem cubAA_N_eq_spin_sum (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (S : Finset V) (hS : S ⊆ Vs) :
    MvPolynomial.map (Int.castRingHom ℝ) (cubAA_N E S) =
      ((2 : ℝ) ^ Vs.card)⁻¹ • ∑ T ∈ Vs.powerset, MvPolynomial.C (∏ v ∈ S, spin T v) *
        ∏ e ∈ E, (1 + MvPolynomial.C (pairSpin T e) * MvPolynomial.X e) := by
  have hT : ∀ T : Finset V, MvPolynomial.C (∏ v ∈ S, spin T v) *
      ∏ e ∈ E, (1 + MvPolynomial.C (pairSpin T e) * MvPolynomial.X e) =
      ∑ A ∈ E.powerset, MvPolynomial.C ((∏ v ∈ S, spin T v) * ∏ e ∈ A, pairSpin T e) *
        ∏ e ∈ A, (MvPolynomial.X e : MvPolynomial (Sym2 V) ℝ) := by
    intro T
    rw [Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← map_prod, map_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun T _ ↦ hT T, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum]
  rw [Finset.smul_sum, cubAA_N, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hA' : ∀ e ∈ A, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs :=
    fun e he ↦ hE e (Finset.mem_powerset.1 hA he)
  rw [cubAA_sum_spin_prod Vs A hA' S hS]
  split_ifs
  · rw [map_prod, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), map_one, one_mul]
    simp only [MvPolynomial.map_X]
  · simp

/-- The spin-average formula evaluated at real edge weights `x`. -/
theorem cubAA_aeval_N_eq_spin_sum (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (S : Finset V) (hS : S ⊆ Vs)
    (x : Sym2 V → ℝ) :
    MvPolynomial.aeval x (cubAA_N E S) =
      ((2 : ℝ) ^ Vs.card)⁻¹ * ∑ T ∈ Vs.powerset, (∏ v ∈ S, spin T v) *
        ∏ e ∈ E, (1 + x e * pairSpin T e) := by
  have h := congrArg (MvPolynomial.aeval x) (cubAA_N_eq_spin_sum Vs E hE S hS)
  rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap] at h
  rw [h, map_smul, smul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [map_add, map_one, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, mul_comm]

/-- `P_G(x) ≥ 1` when all edge weights are nonnegative: the empty edge set contributes `1`. -/
theorem cubAA_one_le_aeval_P (E : Finset (Sym2 V)) (x : Sym2 V → ℝ)
    (hx : ∀ e ∈ E, 0 ≤ x e) : 1 ≤ MvPolynomial.aeval x (cubAA_P E) := by
  rw [cubAA_P, map_sum]
  have hmem : ∅ ∈ E.powerset.filter (fun A ↦ cubAA_bdry A = ∅) :=
    Finset.mem_filter.2 ⟨Finset.empty_mem_powerset E, cubAA_bdry_empty⟩
  have h := Finset.single_le_sum
    (f := fun A ↦ MvPolynomial.aeval x (∏ e ∈ A, (MvPolynomial.X e : MvPolynomial _ ℤ)))
    (fun A hA ↦ ?_) hmem
  · simpa using h
  · rw [map_prod]
    exact Finset.prod_nonneg fun e he ↦ by
      rw [MvPolynomial.aeval_X]
      exact hx e (Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1 he)

/-- `N_G(S; x) ≥ 0` when all edge weights are nonnegative (a sum of monomials `x^A`). -/
theorem cubAA_sp_aeval_N_nonneg (E : Finset (Sym2 V)) (S : Finset V) (x : Sym2 V → ℝ)
    (hx : ∀ e ∈ E, 0 ≤ x e) : 0 ≤ MvPolynomial.aeval x (cubAA_N E S) := by
  rw [cubAA_N, map_sum]
  refine Finset.sum_nonneg fun A hA ↦ ?_
  rw [map_prod]
  exact Finset.prod_nonneg fun e he ↦ by
    rw [MvPolynomial.aeval_X]
    exact hx e (Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1 he)

/-- The source ratio bound (Lemma 3.1, eq. `bulk:source-ratio`, tex 439-442): for a loopless
finite graph, every `S` and edge weights `0 ≤ x_e ≤ 1` (endpoints included),
`0 ≤ N_G(S; x) / P_G(x) ≤ 1`. -/
theorem cubAA_N_div_P_mem_Icc (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (S : Finset V)
    (x : Sym2 V → ℝ) (hx : ∀ e ∈ E, 0 ≤ x e ∧ x e ≤ 1) :
    0 ≤ MvPolynomial.aeval x (cubAA_N E S) / MvPolynomial.aeval x (cubAA_P E) ∧
      MvPolynomial.aeval x (cubAA_N E S) / MvPolynomial.aeval x (cubAA_P E) ≤ 1 := by
  set Vs := cubAA_verts E ∪ S
  have hE' : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs := fun e he ↦
    ⟨hE e he, fun v hv ↦ Finset.mem_union_left _ (cubAA_mem_verts.2 ⟨e, he, hv⟩)⟩
  have hP := cubAA_one_le_aeval_P E x fun e he ↦ (hx e he).1
  have hPpos : 0 < MvPolynomial.aeval x (cubAA_P E) := one_pos.trans_le hP
  have hN0 := cubAA_sp_aeval_N_nonneg E S x fun e he ↦ (hx e he).1
  refine ⟨div_nonneg hN0 hPpos.le, (div_le_one hPpos).2 ?_⟩
  rw [cubAA_aeval_N_eq_spin_sum Vs E hE' S Finset.subset_union_right x, ← cubAA_N_empty,
    cubAA_aeval_N_eq_spin_sum Vs E hE' ∅ (Finset.empty_subset _) x]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ ↦ ?_) (by positivity)
  rw [Finset.prod_empty, one_mul]
  have hW : 0 ≤ ∏ e ∈ E, (1 + x e * pairSpin T e) := Finset.prod_nonneg fun e he ↦ by
    have h1 := neg_abs_le (x e * pairSpin T e)
    rw [abs_mul, abs_pairSpin, mul_one, abs_of_nonneg (hx e he).1] at h1
    linarith [(hx e he).2]
  have hs : ∏ v ∈ S, spin T v ≤ 1 := by
    have h := le_abs_self (∏ v ∈ S, spin T v)
    rwa [Finset.abs_prod, Finset.prod_congr rfl fun v _ ↦ abs_spin T v,
      Finset.prod_const_one] at h
  exact mul_le_of_le_one_left hW hs

/-- For a bond spin `s = σ_e = ±1`: `exp (K s) = cosh K · (1 + tanh K · s)`. -/
theorem cubAA_sp_exp_mul_pairSpin (K : ℝ) (T : Finset V) (e : Sym2 V) :
    Real.exp (K * pairSpin T e) = Real.cosh K * (1 + Real.tanh K * pairSpin T e) := by
  have hc : Real.cosh K ≠ 0 := (Real.cosh_pos K).ne'
  rcases (abs_eq zero_le_one).1 (abs_pairSpin T e) with h | h <;>
    rw [h, Real.tanh_eq_sinh_div_cosh]
  · rw [mul_one, mul_one, mul_add, mul_one, mul_div_cancel₀ _ hc, Real.cosh_add_sinh]
  · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, mul_sub, mul_one, mul_div_cancel₀ _ hc,
      Real.cosh_sub_sinh]

/-- The Boltzmann weight of a configuration as a product over the edges:
`exp (Σ_e K_e σ_e) = (∏_e cosh K_e) ∏_e (1 + tanh K_e · σ_e)`. -/
theorem cubAA_sp_exp_sum_eq (E : Finset (Sym2 V)) (K : Sym2 V → ℝ) (T : Finset V) :
    Real.exp (∑ e ∈ E, K e * pairSpin T e) =
      (∏ e ∈ E, Real.cosh (K e)) * ∏ e ∈ E, (1 + Real.tanh (K e) * pairSpin T e) := by
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ ↦ cubAA_sp_exp_mul_pairSpin (K e) T e

/-- The partition-function normalisation (eq. `partition-normalization`, tex 156-161):
`Z_G(K) = 2^{|V|} (∏_{e ∈ E} cosh K_e) P_G((tanh K_e)_e)` for all real couplings. -/
theorem cubAA_Z_eq (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (K : Sym2 V → ℝ) :
    cubAA_Z Vs E K = 2 ^ Vs.card * (∏ e ∈ E, Real.cosh (K e)) *
      MvPolynomial.aeval (fun e ↦ Real.tanh (K e)) (cubAA_P E) := by
  have h2 : (2 : ℝ) ^ Vs.card ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [cubAA_Z, Finset.sum_congr rfl fun T _ ↦ cubAA_sp_exp_sum_eq E K T, ← Finset.mul_sum,
    ← cubAA_N_empty, cubAA_aeval_N_eq_spin_sum Vs E hE ∅ (Finset.empty_subset _)]
  simp only [Finset.prod_empty, one_mul]
  rw [mul_comm ((2 : ℝ) ^ Vs.card), mul_assoc, mul_inv_cancel_left₀ h2]

/-- The source correlation is the spin expectation (tex 162-166): for all real couplings `K`,
`⟨∏_{v ∈ S} σ_v⟩_{G,K} = N_G(S; tanh K) / P_G(tanh K)`. -/
theorem cubAA_graphGibbs_eq (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (S : Finset V) (hS : S ⊆ Vs)
    (K : Sym2 V → ℝ) :
    graphGibbs Vs E K (fun T ↦ ∏ v ∈ S, spin T v) =
      MvPolynomial.aeval (fun e ↦ Real.tanh (K e)) (cubAA_N E S) /
        MvPolynomial.aeval (fun e ↦ Real.tanh (K e)) (cubAA_P E) := by
  have h2 : (2 : ℝ) ^ Vs.card ≠ 0 := pow_ne_zero _ two_ne_zero
  have hc : (2 : ℝ) ^ Vs.card * ∏ e ∈ E, Real.cosh (K e) ≠ 0 :=
    mul_ne_zero h2 (Finset.prod_ne_zero_iff.2 fun e _ ↦ (Real.cosh_pos (K e)).ne')
  have hnum : ∑ T ∈ Vs.powerset, (∏ v ∈ S, spin T v) * Real.exp (∑ e ∈ E, K e * pairSpin T e) =
      ((2 : ℝ) ^ Vs.card * ∏ e ∈ E, Real.cosh (K e)) *
        MvPolynomial.aeval (fun e ↦ Real.tanh (K e)) (cubAA_N E S) := by
    rw [cubAA_aeval_N_eq_spin_sum Vs E hE S hS, mul_comm ((2 : ℝ) ^ Vs.card), mul_assoc,
      mul_inv_cancel_left₀ h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [cubAA_sp_exp_sum_eq E K T]
    ring
  rw [graphGibbs, hnum]
  change _ / cubAA_Z Vs E K = _
  rw [cubAA_Z_eq Vs E hE K, mul_div_mul_left _ _ hc]

/-- Adding a new edge `e` raises the degree of each of its endpoints by one:
`deg_{A + e}(w) = deg_A(w) + [w ∈ e]`. -/
theorem cubAA_sp_deg_insert {A : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ A) (w : V) :
    cubAA_deg (insert e A) w = cubAA_deg A w + if w ∈ e then 1 else 0 := by
  rw [cubAA_deg, cubAA_deg, Finset.filter_insert]
  split_ifs with hw
  · rw [Finset.card_insert_of_notMem fun h ↦ he (Finset.mem_filter.1 h).1]
  · rw [add_zero]

/-- For a new edge `e = {u, v}`: the boundary `∂(A + e)` is empty iff `∂A = {u, v}`. -/
theorem cubAA_sp_bdry_insert_eq_empty_iff {A : Finset (Sym2 V)} {u v : V}
    (he : s(u, v) ∉ A) : cubAA_bdry (insert s(u, v) A) = ∅ ↔ cubAA_bdry A = {u, v} := by
  rw [Finset.eq_empty_iff_forall_notMem, Finset.ext_iff]
  refine forall_congr' fun w ↦ ?_
  rw [cubAA_mem_bdry, cubAA_mem_bdry, cubAA_sp_deg_insert he w]
  have hmem : w ∈ s(u, v) ↔ w ∈ ({u, v} : Finset V) := by simp [Sym2.mem_iff]
  by_cases hw : w ∈ s(u, v)
  · simp [hw, hmem.1 hw, Nat.odd_add_one]
  · simp [hw, (not_congr hmem).1 hw]

/-- Addition of an edge (Lemma 3.2, proof, tex 497-505): for a new edge `e = {u, v}`,
`P_{G+e} = P_G + x_e N_G({u, v})`. The paper's edge has `u ≠ v`; the identity needs no such
hypothesis (a loop counts once in a degree, and `{u, u} = {u}`). -/
theorem cubAA_P_insert (E : Finset (Sym2 V)) {u v : V} (he : s(u, v) ∉ E) :
    cubAA_P (insert s(u, v) E) = cubAA_P E + MvPolynomial.X s(u, v) * cubAA_N E {u, v} := by
  simp only [cubAA_P, cubAA_N, Finset.sum_filter]
  rw [Finset.sum_powerset_insert he, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hA' : s(u, v) ∉ A := fun h ↦ he (Finset.mem_powerset.1 hA h)
  simp only [cubAA_sp_bdry_insert_eq_empty_iff hA']
  rw [Finset.prod_insert hA', mul_ite, mul_zero]

/-- The edge-addition bound (Lemma 3.2, eq. `bulk:edge-addition-eq`, tex 487-495): for a loopless
graph, a new edge `e = {u, v}` and weights `0 ≤ x_f ≤ 1` on the edges of `G + e`,
`1 ≤ P_{G+e}(x) / P_G(x) ≤ 1 + x_e`. The paper's hypothesis `u ≠ v` is not needed. -/
theorem cubAA_P_insert_div_mem_Icc (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) {u v : V}
    (he : s(u, v) ∉ E) (x : Sym2 V → ℝ)
    (hx : ∀ f ∈ insert s(u, v) E, 0 ≤ x f ∧ x f ≤ 1) :
    1 ≤ MvPolynomial.aeval x (cubAA_P (insert s(u, v) E)) / MvPolynomial.aeval x (cubAA_P E) ∧
      MvPolynomial.aeval x (cubAA_P (insert s(u, v) E)) / MvPolynomial.aeval x (cubAA_P E) ≤
        1 + x s(u, v) := by
  have hxE : ∀ f ∈ E, 0 ≤ x f ∧ x f ≤ 1 := fun f hf ↦ hx f (Finset.mem_insert_of_mem hf)
  have hP := cubAA_one_le_aeval_P E x fun f hf ↦ (hxE f hf).1
  have hPpos : 0 < MvPolynomial.aeval x (cubAA_P E) := one_pos.trans_le hP
  obtain ⟨h0, h1⟩ := cubAA_N_div_P_mem_Icc E hE {u, v} x hxE
  have hxe := hx s(u, v) (Finset.mem_insert_self _ _)
  have heq : MvPolynomial.aeval x (cubAA_P (insert s(u, v) E)) /
      MvPolynomial.aeval x (cubAA_P E) = 1 + x s(u, v) *
        (MvPolynomial.aeval x (cubAA_N E {u, v}) / MvPolynomial.aeval x (cubAA_P E)) := by
    rw [cubAA_P_insert E he, map_add, map_mul, MvPolynomial.aeval_X, add_div,
      div_self hPpos.ne', mul_div_assoc]
  rw [heq]
  have h2 := mul_nonneg hxe.1 h0
  have h3 := mul_le_mul_of_nonneg_left h1 hxe.1
  constructor <;> linarith

end

end Ising3D
