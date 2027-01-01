import Ising.PaperII.MagneticField.AnalyticDomain.Polymer
import Ising.PaperII.MagneticField.AnalyticDomain.Count
import Ising.PaperII.Cubic.AnalyticPressure.ZeroFree
import Ising.PaperII.MagneticField.Transforms.PhiStab

/-!
# The zero-free estimate in a field and the holomorphic logarithm (stage ExAK, tex l.4007-4012)

Paper: `cubic_ising_onsager.tex`, appendix `field:app-locality`, l.4007-4012. For a finite
loop-free graph `G` of maximum degree at most six, `P_G(v, q) = Σ_A v^{|A|} q^{|∂A|/2}`
(`exAK_ev E v q`) and complex `v`, `q` with `|q| ≤ 2`:

* `exAK_zeroFree`: for `|v| ≤ 1/432`, `P_G(v, q) ≠ 0`, and for every vertex `u` the deletion
  ratio satisfies `|P_G / P_{G-u} - 1| ≤ Σ_{m ≥ 1} (144|v|)^m = 144|v| / (1 - 144|v|)` and
  `|P_{G-u} / P_G| ≤ 2`;
* `exAK_zf_err_le_half`, `exAK_zf_err_lt_half`, `exAK_zf_err_le`: the error is `≤ 1/2` for
  `|v| ≤ 1/432`, `< 1/2` for `|v| < 1/432` and `≤ 9/23` for `|v| ≤ 1/512`;
* `exAK_glog_zero_left`, `exAK_exp_glog`, `exAK_norm_glog_le`, `exAK_glog_analyticAt`: the
  telescoped logarithm `exAK_glog E` vanishes at `v = 0`, is a logarithm of `P_G` and is
  analytic at every point with `|v| ≤ 1/432`, `|q| ≤ 2`, and `|log P_G| ≤ |V(G)| log(23/14)` for
  `|v| ≤ 1/512`, `|q| ≤ 2`.

## Proof

Strong induction on `|V(G)|` (`exAK_zf_induct`). For `u ∈ V(G)` the vertex recurrence
`exAK_ev_recurrence` gives `P_G / P_{G-u} - 1 = Σ_{γ ∋ u} w(γ) P_{G-V(γ)} / P_{G-u}`. A polymer
with `m` edges has `|w(γ)| = |v|^m |q|^{|∂γ|/2} ≤ (2|v|)^m` (`|∂γ| ≤ 2m`, `|q| ≤ 2`); deleting
its at most `m` other vertices one at a time costs at most `2^m` by the induction hypothesis
(`exAK_zf_del_ratio_le`, `exAK_ct_card_verts_le`); there are at most `36^m` such polymers
(`exAK_ct_card_polymersAt_le`). Hence the error is at most
`Σ_{m ≥ 1} 36^m (2|v|)^m 2^m = Σ_{m ≥ 1} (144|v|)^m` (`exAK_zf_sum_le`), which is `≤ 1/2` for
`|v| ≤ 1/432`; this closes the induction. Each summand of the telescoped logarithm is the
principal logarithm of a ratio `r` with `|r - 1| ≤ 9/23`, bounded by `-log(1 - 9/23) =
log(23/14)`.
-/

set_option autoImplicit false

namespace Ising3D

open Finset

/-! ### The geometric error term -/

/-- The error term `Σ_{m ≥ 1} (144 t)^m = 144 t / (1 - 144 t)` is at most `1/2` for
`0 ≤ t ≤ 1/432`. -/
theorem exAK_zf_err_le_half {t : ℝ} (ht : t ≤ 1 / 432) :
    144 * t / (1 - 144 * t) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The error term `144 t / (1 - 144 t)` is less than `1/2` for `t < 1/432` (tex l.4012). -/
theorem exAK_zf_err_lt_half {t : ℝ} (ht : t < 1 / 432) :
    144 * t / (1 - 144 * t) < 1 / 2 := by
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- The error term `144 t / (1 - 144 t)` is at most `9/23` for `t ≤ 1/512` (tex l.4012). -/
theorem exAK_zf_err_le {t : ℝ} (ht : t ≤ 1 / 512) :
    144 * t / (1 - 144 * t) ≤ 9 / 23 := by
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The geometric series of the error term (tex l.4010): for `0 ≤ t < 1/144`,
`Σ_{m ≥ 1} (144 t)^m = 144 t / (1 - 144 t)`. -/
theorem exAK_zf_hasSum_err {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / 144) :
    HasSum (fun m : ℕ ↦ (144 * t) ^ (m + 1)) (144 * t / (1 - 144 * t)) := by
  have h := (hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 144 * t)
    (by linarith)).mul_left (144 * t)
  simpa [pow_succ', div_eq_mul_inv] using h

/-- The counting estimate (tex l.4010): if a finite set `s` of finite sets has at most `36^k`
members of cardinality `k` for every `k`, all members nonempty and of cardinality at most `N`,
and `0 ≤ c`, `36 c < 1`, then `Σ_{γ ∈ s} c^{|γ|} ≤ Σ_{k ≥ 1} (36 c)^k = 36 c / (1 - 36 c)`. -/
theorem exAK_zf_sum_le {α : Type*} (s : Finset (Finset α)) (N : ℕ)
    (hcount : ∀ k, (s.filter fun γ ↦ γ.card = k).card ≤ 36 ^ k)
    (hpos : ∀ γ ∈ s, 1 ≤ γ.card) (hN : ∀ γ ∈ s, γ.card ≤ N) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : 36 * c < 1) :
    ∑ γ ∈ s, c ^ γ.card ≤ 36 * c / (1 - 36 * c) := by
  have ha0 : (0 : ℝ) ≤ 36 * c := by positivity
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (N + 1))
    (fun γ hγ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (hN γ hγ)))]
  have h1 : ∀ k ∈ range (N + 1), ∑ γ ∈ s with γ.card = k, c ^ γ.card =
      ((s.filter fun γ ↦ γ.card = k).card : ℝ) * c ^ k := by
    intro k _
    rw [Finset.sum_congr rfl (fun γ hγ ↦ by rw [(Finset.mem_filter.1 hγ).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_range_succ']
  have h0 : (s.filter fun γ ↦ γ.card = 0) = ∅ :=
    Finset.filter_false_of_mem fun γ hγ h ↦ by have := hpos γ hγ; omega
  rw [h0, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
  calc ∑ k ∈ range N, ((s.filter fun γ ↦ γ.card = k + 1).card : ℝ) * c ^ (k + 1)
        ≤ ∑ k ∈ range N, 36 * c * (36 * c) ^ k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have h2 : ((s.filter fun γ ↦ γ.card = k + 1).card : ℝ) ≤ 36 ^ (k + 1) := by
          exact_mod_cast hcount (k + 1)
        calc ((s.filter fun γ ↦ γ.card = k + 1).card : ℝ) * c ^ (k + 1)
            ≤ (36 : ℝ) ^ (k + 1) * c ^ (k + 1) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 36 * c * (36 * c) ^ k := by rw [← mul_pow, pow_succ']
    _ = 36 * c * ∑ k ∈ range N, (36 * c) ^ k := by rw [Finset.mul_sum]
    _ ≤ 36 * c * (1 - 36 * c)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun k _ ↦ pow_nonneg ha0 k)
          (hasSum_geometric_of_lt_one ha0 hc1)) ha0
    _ = 36 * c / (1 - 36 * c) := (div_eq_mul_inv _ _).symm

variable {V : Type*} [DecidableEq V]

/-! ### The deletion ratios -/

/-- Iterated inverse deletion ratios (tex l.4009-4011): if every graph `H - U` has
`P_{H-U}(v, q) ≠ 0` and inverse deletion ratios `|P_{(H-U)-w} / P_{H-U}| ≤ 2`, then
`|P_{H-U} / P_H| ≤ 2^{|U|}` for every finite vertex set `U` (delete the vertices of `U` one at a
time). -/
theorem exAK_zf_del_ratio_le (v q : ℂ) (H : Finset (Sym2 V))
    (hQ : ∀ U : Finset V, exAK_ev (cubAF_del H U) v q ≠ 0 ∧ ∀ w : V,
      ‖exAK_ev (cubAF_del (cubAF_del H U) {w}) v q / exAK_ev (cubAF_del H U) v q‖ ≤ 2)
    (U : Finset V) :
    ‖exAK_ev (cubAF_del H U) v q / exAK_ev H v q‖ ≤ 2 ^ U.card := by
  have hH : exAK_ev H v q ≠ 0 := by
    have := (hQ ∅).1
    rwa [cubAF_zf_del_empty] at this
  induction U using Finset.induction_on with
  | empty => rw [cubAF_zf_del_empty, div_self hH]; simp
  | insert u U hu ih =>
    rw [Finset.card_insert_of_notMem hu, Finset.insert_eq, Finset.union_comm,
      ← cubAF_zf_del_del, ← div_mul_div_cancel₀ (hQ U).1, norm_mul, pow_succ']
    exact mul_le_mul ((hQ U).2 u) ih (norm_nonneg _) (by norm_num)

/-- Unpacking membership in `exAK_polymersAt E u`: `γ` is nonempty, contained in `E`,
connected, and `u ∈ V(γ)`. -/
theorem exAK_zf_mem_polymersAt {E γ : Finset (Sym2 V)} {u : V}
    (hγ : γ ∈ exAK_polymersAt E u) :
    γ.Nonempty ∧ γ ⊆ E ∧ cubAA_IsConn γ ∧ u ∈ cubAA_verts γ := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := exAK_pm_mem_polymersAt.1 hγ
  exact ⟨h1, h2, h3, h4⟩

/-- The weight of a polymer with `m` edges times the cost `2^{|V(γ)| - 1}` of deleting its
other vertices is at most `(4|v|)^m` for `|q| ≤ 2` (tex l.4007, l.4011):
`|v|^m |q|^{|∂γ|/2} 2^{|V(γ)|-1} ≤ |v|^m 2^m 2^m`. -/
theorem exAK_zf_weight_le {γ : Finset (Sym2 V)} (hne : γ.Nonempty) (hconn : cubAA_IsConn γ)
    {v q : ℂ} (hq : ‖q‖ ≤ 2) :
    ‖v ^ γ.card * q ^ ((cubAA_bdry γ).card / 2)‖ * 2 ^ ((cubAA_verts γ).card - 1) ≤
      (4 * ‖v‖) ^ γ.card := by
  have hb : (cubAA_bdry γ).card / 2 ≤ γ.card := by
    have := exAI_card_bdry_le γ
    omega
  have hV : (cubAA_verts γ).card - 1 ≤ γ.card := by
    have := exAK_ct_card_verts_le γ hne hconn
    omega
  have h1 : ‖q‖ ^ ((cubAA_bdry γ).card / 2) ≤ 2 ^ γ.card :=
    (pow_le_pow_left₀ (norm_nonneg _) hq _).trans (pow_le_pow_right₀ (by norm_num) hb)
  have h2 : (2 : ℝ) ^ ((cubAA_verts γ).card - 1) ≤ 2 ^ γ.card :=
    pow_le_pow_right₀ (by norm_num) hV
  rw [norm_mul, norm_pow, norm_pow]
  calc ‖v‖ ^ γ.card * ‖q‖ ^ ((cubAA_bdry γ).card / 2) * 2 ^ ((cubAA_verts γ).card - 1)
      ≤ ‖v‖ ^ γ.card * 2 ^ γ.card * 2 ^ γ.card :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity)
          (by positivity)
    _ = (4 * ‖v‖) ^ γ.card := by
        rw [mul_assoc, ← mul_pow, ← mul_pow]
        norm_num
        ring_nf

/-- The deletion-ratio estimate for one graph (tex l.4009-4011): assuming the conclusions for
every graph `(G - u) - U`, the vertex recurrence gives
`|P_G / P_{G-u} - 1| ≤ Σ_{γ ∋ u} (4|v|)^{|γ|} ≤ 144|v| / (1 - 144|v|)`. -/
theorem exAK_zf_ratio_step {v q : ℂ} (hv : ‖v‖ ≤ 1 / 432) (hq : ‖q‖ ≤ 2)
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (hdeg : ∀ w : V, cubAA_deg E w ≤ 6)
    (u : V)
    (hQ : ∀ U : Finset V, exAK_ev (cubAF_del (cubAF_del E {u}) U) v q ≠ 0 ∧ ∀ w : V,
      ‖exAK_ev (cubAF_del (cubAF_del (cubAF_del E {u}) U) {w}) v q /
        exAK_ev (cubAF_del (cubAF_del E {u}) U) v q‖ ≤ 2) :
    ‖exAK_ev E v q / exAK_ev (cubAF_del E {u}) v q - 1‖ ≤
      144 * ‖v‖ / (1 - 144 * ‖v‖) := by
  set H := cubAF_del E {u} with hHdef
  have hH : exAK_ev H v q ≠ 0 := by
    have := (hQ ∅).1
    rwa [cubAF_zf_del_empty] at this
  have key : exAK_ev E v q / exAK_ev H v q - 1 =
      ∑ γ ∈ exAK_polymersAt E u, v ^ γ.card * q ^ ((cubAA_bdry γ).card / 2) *
        (exAK_ev (cubAF_del H ((cubAA_verts γ).erase u)) v q / exAK_ev H v q) := by
    rw [exAK_ev_recurrence E hE u v q, add_div, div_self hH, add_sub_cancel_left,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hu := (exAK_zf_mem_polymersAt hγ).2.2.2
    rw [mul_div_assoc, hHdef, ← cubAF_zf_del_insert, Finset.insert_erase hu]
  rw [key]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ γ ∈ exAK_polymersAt E u, ‖v ^ γ.card * q ^ ((cubAA_bdry γ).card / 2) *
        (exAK_ev (cubAF_del H ((cubAA_verts γ).erase u)) v q / exAK_ev H v q)‖
      ≤ ∑ γ ∈ exAK_polymersAt E u, (4 * ‖v‖) ^ γ.card := by
        refine Finset.sum_le_sum fun γ hγ ↦ ?_
        obtain ⟨hne, -, hconn, hu⟩ := exAK_zf_mem_polymersAt hγ
        rw [norm_mul]
        have h2 := exAK_zf_del_ratio_le v q H hQ ((cubAA_verts γ).erase u)
        rw [Finset.card_erase_of_mem hu] at h2
        exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans
          (exAK_zf_weight_le hne hconn hq)
    _ ≤ 36 * (4 * ‖v‖) / (1 - 36 * (4 * ‖v‖)) := by
        refine exAK_zf_sum_le _ E.card (fun k ↦ ?_) (fun γ hγ ↦ ?_) (fun γ hγ ↦ ?_)
          (by positivity) (by linarith)
        · have h := exAK_ct_card_polymersAt_le E 6 hdeg u k
          norm_num at h
          exact h
        · exact Finset.card_pos.2 (exAK_zf_mem_polymersAt hγ).1
        · exact Finset.card_le_card (exAK_zf_mem_polymersAt hγ).2.1
    _ = 144 * ‖v‖ / (1 - 144 * ‖v‖) := by ring_nf

/-- The induction (tex l.4009-4012) on the number `n = |V(G)|` of vertices: for every loop-free
graph of maximum degree at most six and `|v| ≤ 1/432`, `|q| ≤ 2`, `P_G(v, q) ≠ 0`,
`|P_G / P_{G-u} - 1| ≤ 144|v| / (1 - 144|v|)` and `|P_{G-u} / P_G| ≤ 2` for every `u`. -/
theorem exAK_zf_induct {v q : ℂ} (hv : ‖v‖ ≤ 1 / 432) (hq : ‖q‖ ≤ 2) (n : ℕ) :
    ∀ E : Finset (Sym2 V), (cubAA_verts E).card = n → (∀ e ∈ E, ¬ e.IsDiag) →
      (∀ w : V, cubAA_deg E w ≤ 6) →
      exAK_ev E v q ≠ 0 ∧ ∀ u : V,
        ‖exAK_ev E v q / exAK_ev (cubAF_del E {u}) v q - 1‖ ≤
            144 * ‖v‖ / (1 - 144 * ‖v‖) ∧
          ‖exAK_ev (cubAF_del E {u}) v q / exAK_ev E v q‖ ≤ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E hn hE hdeg
  have herr := exAK_zf_err_le_half hv
  have hratio : ∀ u ∈ cubAA_verts E, exAK_ev (cubAF_del E {u}) v q ≠ 0 ∧
      ‖exAK_ev E v q / exAK_ev (cubAF_del E {u}) v q - 1‖ ≤
        144 * ‖v‖ / (1 - 144 * ‖v‖) := by
    intro u hu
    have hQ : ∀ U : Finset V, exAK_ev (cubAF_del (cubAF_del E {u}) U) v q ≠ 0 ∧ ∀ w : V,
        ‖exAK_ev (cubAF_del (cubAF_del (cubAF_del E {u}) U) {w}) v q /
          exAK_ev (cubAF_del (cubAF_del E {u}) U) v q‖ ≤ 2 := by
      intro U
      have hF : cubAF_del (cubAF_del E {u}) U ⊆ E :=
        (cubAF_zf_del_subset _ U).trans (cubAF_zf_del_subset E {u})
      have hlt : (cubAA_verts (cubAF_del (cubAF_del E {u}) U)).card < n := by
        rw [← hn]
        exact lt_of_le_of_lt (Finset.card_le_card (cubAA_verts_mono (cubAF_zf_del_subset _ U)))
          (cubAF_zf_card_verts_del_lt E hu)
      have h := ih _ hlt _ rfl (fun e he ↦ hE e (hF he))
        (fun w ↦ (cubAF_zf_deg_le E _ hF w).trans (hdeg w))
      exact ⟨h.1, fun w ↦ (h.2 w).2⟩
    refine ⟨?_, exAK_zf_ratio_step hv hq E hE hdeg u hQ⟩
    have := (hQ ∅).1
    rwa [cubAF_zf_del_empty] at this
  have hne : exAK_ev E v q ≠ 0 := by
    by_cases h : cubAA_verts E = ∅
    · rw [cubAF_zf_eq_empty_of_verts E h, exAK_ev_empty]
      exact one_ne_zero
    · obtain ⟨u, hu⟩ := Finset.ne_empty_iff_nonempty.1 h
      exact (cubAF_zf_inv_ratio ((hratio u hu).2.trans herr)).1
  refine ⟨hne, fun u ↦ ?_⟩
  by_cases hu : u ∈ cubAA_verts E
  · exact ⟨(hratio u hu).2, (cubAF_zf_inv_ratio ((hratio u hu).2.trans herr)).2⟩
  · rw [cubAF_zf_del_eq_self E hu, div_self hne, sub_self, norm_zero, norm_one]
    have h144 : 0 ≤ 144 * ‖v‖ / (1 - 144 * ‖v‖) :=
      div_nonneg (by positivity) (by linarith)
    exact ⟨h144, by norm_num⟩

/-- **The zero-free estimate in a field** (tex l.4007-4012). For a finite loop-free graph of
maximum degree at most six, `|v| ≤ 1/432` and `|q| ≤ 2`: `P_G(v, q) ≠ 0` and, for every vertex
`u`, `|P_G / P_{G-u} - 1| ≤ Σ_{m ≥ 1} (144|v|)^m = 144|v| / (1 - 144|v|)` and
`|P_{G-u} / P_G| ≤ 2`. -/
theorem exAK_zeroFree (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ w : V, cubAA_deg E w ≤ 6) {v q : ℂ} (hv : ‖v‖ ≤ 1 / 432) (hq : ‖q‖ ≤ 2) :
    exAK_ev E v q ≠ 0 ∧ ∀ u : V,
      ‖exAK_ev E v q / exAK_ev (cubAF_del E {u}) v q - 1‖ ≤ 144 * ‖v‖ / (1 - 144 * ‖v‖) ∧
        ‖exAK_ev (cubAF_del E {u}) v q / exAK_ev E v q‖ ≤ 2 :=
  exAK_zf_induct hv hq _ E rfl hE hdeg

/-! ### The telescoped logarithm -/

/-- On the disc `|r - 1| ≤ 9/23` the principal logarithm is bounded by
`-log (1 - 9/23) = log (23/14)` (tex l.4012). -/
theorem exAK_zf_norm_log_le {r : ℂ} (h : ‖r - 1‖ ≤ 9 / 23) :
    ‖Complex.log r‖ ≤ Real.log (23 / 14) := by
  have h1 := cubAF_zf_norm_log_one_add_le (u := r - 1) (by linarith)
  rw [add_sub_cancel] at h1
  have h2 : Real.log (14 / 23) ≤ Real.log (1 - ‖r - 1‖) :=
    Real.log_le_log (by norm_num) (by linarith)
  have h3 : Real.log (14 / 23) = -Real.log (23 / 14) := by
    rw [← Real.log_inv]
    norm_num
  linarith

/-- The telescoped logarithm along a list `l` (tex l.4012): for a subgraph `F ⊆ E` of a
loop-free graph of maximum degree at most six, `|v| ≤ 1/432` and `|q| ≤ 2`,
`exp (exAK_logChain v q l F) = P_F(v, q) / P_{F - set(l)}(v, q)`. -/
theorem exAK_zf_exp_logChain (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ w : V, cubAA_deg E w ≤ 6) {v q : ℂ} (hv : ‖v‖ ≤ 1 / 432) (hq : ‖q‖ ≤ 2)
    (l : List V) : ∀ F ⊆ E,
      Complex.exp (exAK_logChain v q l F) =
        exAK_ev F v q / exAK_ev (cubAF_del F l.toFinset) v q := by
  induction l with
  | nil =>
    intro F hF
    have hne := (exAK_zeroFree F (fun e he ↦ hE e (hF he))
      (fun w ↦ (cubAF_zf_deg_le E F hF w).trans (hdeg w)) hv hq).1
    simp [exAK_logChain, cubAF_zf_del_empty, div_self hne]
  | cons u l ih =>
    intro F hF
    have hF2 : cubAF_del F {u} ⊆ E := (cubAF_zf_del_subset F {u}).trans hF
    have hZ := exAK_zeroFree F (fun e he ↦ hE e (hF he))
      (fun w ↦ (cubAF_zf_deg_le E F hF w).trans (hdeg w)) hv hq
    have hne2 := (exAK_zeroFree _ (fun e he ↦ hE e (hF2 he))
      (fun w ↦ (cubAF_zf_deg_le E _ hF2 w).trans (hdeg w)) hv hq).1
    rw [exAK_logChain, Complex.exp_add, Complex.exp_log (div_ne_zero hZ.1 hne2), ih _ hF2,
      List.toFinset_cons, cubAF_zf_del_insert, div_mul_div_cancel₀ hne2]

/-- The telescoped logarithm along a list `l` is bounded by `|l| log(23/14)` for
`|v| ≤ 1/512`, `|q| ≤ 2` (tex l.4012): every deletion ratio lies in the disc
`|r - 1| ≤ 9/23`. -/
theorem exAK_zf_norm_logChain_le (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ w : V, cubAA_deg E w ≤ 6) {v q : ℂ} (hv : ‖v‖ ≤ 1 / 512) (hq : ‖q‖ ≤ 2)
    (l : List V) : ∀ F ⊆ E,
      ‖exAK_logChain v q l F‖ ≤ l.length * Real.log (23 / 14) := by
  have hv2 : ‖v‖ ≤ 1 / 432 := hv.trans (by norm_num)
  induction l with
  | nil =>
    intro F _
    simp [exAK_logChain]
  | cons u l ih =>
    intro F hF
    have hF2 : cubAF_del F {u} ⊆ E := (cubAF_zf_del_subset F {u}).trans hF
    have hZ := exAK_zeroFree F (fun e he ↦ hE e (hF he))
      (fun w ↦ (cubAF_zf_deg_le E F hF w).trans (hdeg w)) hv2 hq
    have hr := ((hZ.2 u).1).trans (exAK_zf_err_le hv)
    rw [exAK_logChain, List.length_cons, Nat.cast_succ]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ Real.log (23 / 14) + l.length * Real.log (23 / 14) :=
          add_le_add (exAK_zf_norm_log_le hr) (ih _ hF2)
      _ = (l.length + 1) * Real.log (23 / 14) := by ring

/-- At `v = 0` every deletion ratio is `1 / 1`, so the telescoped logarithm vanishes along
every list, for every `q`. -/
theorem exAK_zf_logChain_zero_left (q : ℂ) (l : List V) :
    ∀ F : Finset (Sym2 V), exAK_logChain 0 q l F = 0 := by
  induction l with
  | nil => intro F; rfl
  | cons u l ih =>
    intro F
    rw [exAK_logChain, ih, exAK_ev_zero_left, exAK_ev_zero_left]
    simp

/-- **Normalisation at `v = 0`** (tex l.4012): the telescoped logarithm vanishes at `v = 0`,
for every `q`. -/
theorem exAK_glog_zero_left (E : Finset (Sym2 V)) (q : ℂ) : exAK_glog E (0, q) = 0 :=
  exAK_zf_logChain_zero_left q _ E

/-- **The logarithm** (tex l.4012): `exp (exAK_glog E (v, q)) = P_G(v, q)` for `|v| ≤ 1/432`,
`|q| ≤ 2` (the exponential telescopes to `P_G / P_∅ = P_G`). -/
theorem exAK_exp_glog (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ w : V, cubAA_deg E w ≤ 6) {p : ℂ × ℂ} (hv : ‖p.1‖ ≤ 1 / 432)
    (hq : ‖p.2‖ ≤ 2) : Complex.exp (exAK_glog E p) = exAK_ev E p.1 p.2 := by
  have h := exAK_zf_exp_logChain E hE hdeg hv hq (cubAA_verts E).toList E subset_rfl
  rw [Finset.toList_toFinset, cubAF_zf_del_verts, exAK_ev_empty, div_one] at h
  exact h

/-- **The logarithmic bound** (tex l.4012): `|log P_G(v, q)| ≤ |V(G)| log(23/14)` for
`|v| ≤ 1/512`, `|q| ≤ 2` (each of the `|V(G)|` summands is bounded by `log(23/14)`). -/
theorem exAK_norm_glog_le (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ w : V, cubAA_deg E w ≤ 6) {p : ℂ × ℂ} (hv : ‖p.1‖ ≤ 1 / 512)
    (hq : ‖p.2‖ ≤ 2) : ‖exAK_glog E p‖ ≤ (cubAA_verts E).card * Real.log (23 / 14) := by
  have h := exAK_zf_norm_logChain_le E hE hdeg hv hq (cubAA_verts E).toList E subset_rfl
  rw [Finset.length_toList] at h
  exact h

/-! ### Holomorphy and uniqueness -/

/-- The value `P_G(v, q)` is an analytic function of `(v, q) ∈ ℂ²`. -/
theorem exAK_zf_analyticAt_ev (E : Finset (Sym2 V)) (p₀ : ℂ × ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ exAK_ev E p.1 p.2) p₀ := by
  refine AnalyticAt.aeval_mvPolynomial (f := fun p : ℂ × ℂ ↦ ![p.1, p.2]) (fun i ↦ ?_) _
  fin_cases i
  · exact analyticAt_fst
  · exact analyticAt_snd

/-- The telescoped logarithm along any list is analytic at every point with `|v| ≤ 1/432`,
`|q| ≤ 2`: each summand is the principal logarithm of a quotient of polynomials with
non-vanishing denominator, with values in the disc `|r - 1| ≤ 1/2` inside the slit plane. -/
theorem exAK_zf_analyticAt_logChain (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ w : V, cubAA_deg E w ≤ 6) {p₀ : ℂ × ℂ} (hv : ‖p₀.1‖ ≤ 1 / 432)
    (hq : ‖p₀.2‖ ≤ 2) (l : List V) : ∀ F ⊆ E,
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ exAK_logChain p.1 p.2 l F) p₀ := by
  induction l with
  | nil =>
    intro F _
    simp only [exAK_logChain]
    exact analyticAt_const
  | cons u l ih =>
    intro F hF
    have hF2 : cubAF_del F {u} ⊆ E := (cubAF_zf_del_subset F {u}).trans hF
    have hZ := exAK_zeroFree F (fun e he ↦ hE e (hF he))
      (fun w ↦ (cubAF_zf_deg_le E F hF w).trans (hdeg w)) hv hq
    have hne2 := (exAK_zeroFree _ (fun e he ↦ hE e (hF2 he))
      (fun w ↦ (cubAF_zf_deg_le E _ hF2 w).trans (hdeg w)) hv hq).1
    simp only [exAK_logChain]
    refine AnalyticAt.add ?_ (ih _ hF2)
    refine AnalyticAt.clog ((exAK_zf_analyticAt_ev F p₀).fun_div
      (exAK_zf_analyticAt_ev _ p₀) hne2) ?_
    have h := Complex.mem_slitPlane_of_norm_lt_one
      (z := exAK_ev F p₀.1 p₀.2 / exAK_ev (cubAF_del F {u}) p₀.1 p₀.2 - 1)
      (by linarith [(hZ.2 u).1, exAK_zf_err_le_half hv])
    rwa [add_sub_cancel] at h

/-- **Holomorphy** (tex l.4012): the telescoped logarithm `exAK_glog E` is analytic at every
point `(v, q)` with `|v| ≤ 1/432`, `|q| ≤ 2`. -/
theorem exAK_glog_analyticAt (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ w : V, cubAA_deg E w ≤ 6) {p₀ : ℂ × ℂ} (hv : ‖p₀.1‖ ≤ 1 / 432)
    (hq : ‖p₀.2‖ ≤ 2) : AnalyticAt ℂ (exAK_glog E) p₀ :=
  exAK_zf_analyticAt_logChain E hE hdeg hv hq _ E subset_rfl

/-- The polydisc `exAK_D` is the product of two discs, hence convex and preconnected. -/
theorem exAK_zf_isPreconnected_D : IsPreconnected exAK_D := by
  have h : exAK_D = Metric.ball (0 : ℂ) (1 / 512) ×ˢ Metric.ball (0 : ℂ) 2 := by
    ext p
    simp [exAK_D]
  rw [h]
  exact ((convex_ball (0 : ℂ) (1 / 512)).prod (convex_ball (0 : ℂ) 2)).isPreconnected

/-- **Uniqueness** (tex l.4012, "the branch normalized at `v = 0`"): every continuous logarithm
of `P_G` on the polydisc `|v| < 1/512`, `|q| < 2` that vanishes at the origin equals the
telescoped logarithm `exAK_glog E` there. -/
theorem exAK_glog_unique (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ w : V, cubAA_deg E w ≤ 6) {M : ℂ × ℂ → ℂ} (hM : ContinuousOn M exAK_D)
    (hM0 : M (0, 0) = 0) (hMexp : ∀ p ∈ exAK_D, Complex.exp (M p) = exAK_ev E p.1 p.2) :
    Set.EqOn M (exAK_glog E) exAK_D := by
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ exAK_D := by simp [exAK_D]
  have hcont : ContinuousOn (exAK_glog E) exAK_D := fun p hp ↦
    (exAK_glog_analyticAt E hE hdeg (hp.1.le.trans (by norm_num))
      hp.2.le).continuousAt.continuousWithinAt
  refine cubAF_eqOn_of_exp_eq exAK_zf_isPreconnected_D hM hcont (fun p hp ↦ ?_) h0
    (by rw [hM0, exAK_glog_zero_left])
  rw [hMexp p hp, exAK_exp_glog E hE hdeg (hp.1.le.trans (by norm_num)) hp.2.le]

end Ising3D
