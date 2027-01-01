import Ising.PaperII.Cubic.AnalyticPressure.Polymer
import Ising.PaperII.Cubic.AnalyticPressure.Euler

/-!
# The uniform zero-free estimate and the holomorphic logarithm (stage AF, I35)

Paper: Lemma 6.3 (`bulk:zero-free`, tex 1150-1241) of `manuscript/cubic_ising_ams.tex`: for a
finite
loopless graph `G` of maximum degree at most six and edge activities `|x_e| ≤ 1/24`,

* `cubAF_zeroFree`: `P_G(x) ≠ 0`, `|P_G / P_{G-v} - 1| ≤ 1/2` and `|P_{G-v} / P_G| ≤ 2` for
  every vertex `v` (`G - v` is `cubAF_del E {v}`);
* `cubAF_logP_zero`, `cubAF_exp_logP`, `cubAF_norm_logP_le`: the telescoped logarithm
  `𝓛_G = cubAF_logP E` vanishes at `0`, satisfies `exp 𝓛_G = P_G` and `|𝓛_G| ≤ |V(G)| log 2`
  on the closed polydisc;
* `cubAF_logP_analyticOnNhd`: `𝓛_G` is holomorphic on the open polydisc `|x_e| < 1/24`;
* `cubAF_eqOn_of_exp_eq`, `cubAF_logP_unique`: two continuous logarithms of the same function
  on a preconnected set that agree at one point agree everywhere; hence `𝓛_G` is the unique
  continuous logarithm of `P_G` on the open polydisc vanishing at `0`.

## Proof

The zero-free estimate is proved by strong induction on `|V(G)|` (`cubAF_zf_induct`); every
graph `G - U` inherits looplessness, the degree bound and the activity bound. For `v ∉ V(G)`,
`G - v = G`. For `v ∈ V(G)` the vertex recurrence `cubAF_vertex_recurrence` gives
`P_G / P_{G-v} - 1 = Σ_{γ ∋ v} w(γ) P_{G-V(γ)} / P_{G-v}`; deleting the `|V(γ)| - 1` other
vertices of `γ` one at a time bounds the quotient by `2^{|V(γ)|-1}` (induction hypothesis,
`cubAF_zf_del_ratio_le`); `|w(γ)| ≤ 24^{-|γ|}`, `|V(γ)| ≤ |γ|` (`cubAF_card_verts_le`) and the
count `6^k` of rooted polymers with `k` edges (`cubAF_card_polymersAt_le`) give the bound
`Σ_{k ≥ 1} 6^k 24^{-k} 2^{k-1} ≤ 1/2` (`cubAF_zf_ratio_step`, `cubAF_zf_sum_le`).

The logarithm telescopes along the list of vertices (`cubAF_zf_logChain`): each summand is the
principal logarithm of a quotient in the disc `|r - 1| ≤ 1/2`, bounded by `log 2`
(`cubAF_zf_norm_log_le`), and after deleting all vertices no edge is left, so the exponential
is `P_G / P_∅ = P_G`. Holomorphy follows summand by summand (polynomial evaluation, quotient
with non-vanishing denominator, principal logarithm on the slit plane). Uniqueness: the
difference of two continuous logarithms takes values in the discrete set `2πiℤ`, hence is
constant on the (convex, hence preconnected) polydisc.
-/

set_option autoImplicit false

namespace Ising3D

open Finset

/-- The zero set `{z | exp z = 1} = 2πiℤ` of `exp - 1` is discrete: the open unit ball around
any of its points meets it only in that point, since distinct points are `2π` apart. -/
theorem cubAF_zf_isDiscrete_exp_eq_one : IsDiscrete {z : ℂ | Complex.exp z = 1} := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro y hy
  refine ⟨Metric.ball y 1, Metric.isOpen_ball, ?_⟩
  ext w
  simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hw, hexp⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hy
    have hnm : n = m := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |((n - m : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
      have h2 : dist w y = |((n - m : ℤ) : ℝ)| * (2 * Real.pi) := by
        rw [hn, hm, dist_eq_norm, ← sub_mul, norm_mul, ← Int.cast_sub, Complex.norm_intCast,
          norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      have := Real.pi_gt_three
      nlinarith
    rw [hn, hm, hnm]
  · rintro rfl
    exact ⟨by simp, hy⟩

/-- **Uniqueness of continuous logarithms** (proof of Lemma 6.3, tex 1237-1241): two functions
continuous on a preconnected set with the same exponential agree everywhere once they agree at
one point (their difference takes values in the discrete set `2πiℤ`). -/
theorem cubAF_eqOn_of_exp_eq {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsPreconnected U) {f g : X → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hexp : ∀ x ∈ U, Complex.exp (f x) = Complex.exp (g x)) {x₀ : X} (hx₀ : x₀ ∈ U)
    (h₀ : f x₀ = g x₀) : Set.EqOn f g U := by
  intro x hx
  have hmaps : Set.MapsTo (fun y ↦ f y - g y) U {z : ℂ | Complex.exp z = 1} := by
    intro y hy
    show Complex.exp (f y - g y) = 1
    rw [Complex.exp_sub, hexp y hy, div_self (Complex.exp_ne_zero _)]
  have h : f x - g x = f x₀ - g x₀ :=
    hU.constant_of_mapsTo cubAF_zf_isDiscrete_exp_eq_one (hf.sub hg) hmaps hx hx₀
  rw [h₀, sub_self] at h
  exact sub_eq_zero.1 h

/-- The counting estimate of Lemma 6.3 (tex 1196-1208): if a finite set `s` of finite sets has at
most `6^k` members of cardinality `k` for every `k`, all members nonempty and of cardinality at
most `N`, then `Σ_{γ ∈ s} 12^{-|γ|} ≤ Σ_{k ≥ 1} 6^k 12^{-k} = Σ_{k ≥ 1} 2^{-k} ≤ 1`. -/
theorem cubAF_zf_sum_le {α : Type*} (s : Finset (Finset α)) (N : ℕ)
    (hcount : ∀ k, (s.filter fun γ ↦ γ.card = k).card ≤ 6 ^ k)
    (hpos : ∀ γ ∈ s, 1 ≤ γ.card) (hN : ∀ γ ∈ s, γ.card ≤ N) :
    ∑ γ ∈ s, ((1 : ℝ) / 12) ^ γ.card ≤ 1 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (N + 1))
    (fun γ hγ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (hN γ hγ)))]
  have h1 : ∀ k ∈ range (N + 1), ∑ γ ∈ s with γ.card = k, ((1 : ℝ) / 12) ^ γ.card =
      ((s.filter fun γ ↦ γ.card = k).card : ℝ) * (1 / 12) ^ k := by
    intro k _
    rw [Finset.sum_congr rfl (fun γ hγ ↦ by rw [(Finset.mem_filter.1 hγ).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_range_succ']
  have h0 : (s.filter fun γ ↦ γ.card = 0) = ∅ :=
    Finset.filter_false_of_mem fun γ hγ h ↦ by have := hpos γ hγ; omega
  rw [h0, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
  calc ∑ k ∈ range N, ((s.filter fun γ ↦ γ.card = k + 1).card : ℝ) * (1 / 12) ^ (k + 1)
        ≤ ∑ k ∈ range N, (1 / 2) * ((1 : ℝ) / 2) ^ k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have h2 : ((s.filter fun γ ↦ γ.card = k + 1).card : ℝ) ≤ 6 ^ (k + 1) := by
          exact_mod_cast hcount (k + 1)
        calc ((s.filter fun γ ↦ γ.card = k + 1).card : ℝ) * (1 / 12) ^ (k + 1)
            ≤ (6 : ℝ) ^ (k + 1) * (1 / 12) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (1 / 2) * ((1 : ℝ) / 2) ^ k := by
              rw [← mul_pow, pow_succ']
              norm_num
    _ = (1 / 2) * ∑ k ∈ range N, ((1 : ℝ) / 2) ^ k := by rw [Finset.mul_sum]
    _ ≤ (1 / 2) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by norm_num)
    _ = 1 := by norm_num

variable {V : Type*} [DecidableEq V]

/-- Deleting vertices only removes edges: `E(G - U) ⊆ E(G)`. -/
theorem cubAF_zf_del_subset (E : Finset (Sym2 V)) (U : Finset V) : cubAF_del E U ⊆ E :=
  Finset.filter_subset _ _

/-- Iterated deletion: `(G - U) - W = G - (U ∪ W)`. -/
theorem cubAF_zf_del_del (E : Finset (Sym2 V)) (U W : Finset V) :
    cubAF_del (cubAF_del E U) W = cubAF_del E (U ∪ W) := by
  ext e
  simp only [cubAF_del, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨⟨he, h1⟩, h2⟩
    exact ⟨he, fun u hu ↦ hu.elim (h1 u) (h2 u)⟩
  · rintro ⟨he, h⟩
    exact ⟨⟨he, fun u hu ↦ h u (Or.inl hu)⟩, fun u hu ↦ h u (Or.inr hu)⟩

/-- Deleting no vertex leaves the graph unchanged: `G - ∅ = G`. -/
theorem cubAF_zf_del_empty (E : Finset (Sym2 V)) : cubAF_del E ∅ = E := by
  simp [cubAF_del]

/-- Deleting `insert v U` is deleting `v` first and then `U`:
`G - (U ∪ {v}) = (G - v) - U`. -/
theorem cubAF_zf_del_insert (E : Finset (Sym2 V)) (v : V) (U : Finset V) :
    cubAF_del E (insert v U) = cubAF_del (cubAF_del E {v}) U := by
  rw [cubAF_zf_del_del, Finset.insert_eq]

/-- A deleted vertex is not a vertex of `G - U`. -/
theorem cubAF_zf_not_mem_verts_del (E : Finset (Sym2 V)) {U : Finset V} {u : V} (hu : u ∈ U) :
    u ∉ cubAA_verts (cubAF_del E U) := by
  rw [cubAA_mem_verts]
  rintro ⟨e, he, hue⟩
  exact (Finset.mem_filter.1 he).2 u hu hue

/-- Deleting a vertex `v ∈ V(G)` lowers the number of vertices:
`|V(G - v)| < |V(G)|`. -/
theorem cubAF_zf_card_verts_del_lt (E : Finset (Sym2 V)) {v : V} (hv : v ∈ cubAA_verts E) :
    (cubAA_verts (cubAF_del E {v})).card < (cubAA_verts E).card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset
    (cubAA_verts_mono (cubAF_zf_del_subset E {v}))).2
      ⟨v, hv, cubAF_zf_not_mem_verts_del E (Finset.mem_singleton_self v)⟩)

/-- Deleting a vertex that lies on no edge changes nothing: `G - v = G` for
`v ∉ V(G)`. -/
theorem cubAF_zf_del_eq_self (E : Finset (Sym2 V)) {v : V} (hv : v ∉ cubAA_verts E) :
    cubAF_del E {v} = E := by
  refine Finset.filter_true_of_mem fun e he u hu ↦ ?_
  rw [Finset.mem_singleton] at hu
  subst hu
  exact fun h ↦ hv (cubAA_mem_verts.2 ⟨e, he, h⟩)

/-- Deleting all vertices of `G` removes all edges: `G - V(G)` has no edge. -/
theorem cubAF_zf_del_verts (E : Finset (Sym2 V)) : cubAF_del E (cubAA_verts E) = ∅ := by
  refine Finset.filter_false_of_mem fun e he h ↦ ?_
  exact h e.out.1 (cubAA_mem_verts.2 ⟨e, he, Sym2.out_fst_mem e⟩) (Sym2.out_fst_mem e)

/-- The even-subgraph polynomial of the edgeless graph is `1`. -/
theorem cubAF_zf_P_empty : cubAA_P (∅ : Finset (Sym2 V)) = 1 := by
  simp [cubAA_P, Finset.filter_singleton, cubAA_bdry_empty]

/-- Degrees are monotone in the edge set: `deg_F(u) ≤ deg_E(u)` for `F ⊆ E`. -/
theorem cubAF_zf_deg_le (E F : Finset (Sym2 V)) (h : F ⊆ E) (u : V) :
    cubAA_deg F u ≤ cubAA_deg E u :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- A graph without vertices has no edge. -/
theorem cubAF_zf_eq_empty_of_verts (E : Finset (Sym2 V)) (h : cubAA_verts E = ∅) : E = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
  have : e.out.1 ∈ cubAA_verts E := cubAA_mem_verts.2 ⟨e, he, Sym2.out_fst_mem e⟩
  rw [h] at this
  exact Finset.notMem_empty _ this


/-- The inverse-ratio step of Lemma 6.3: if `‖a / b - 1‖ ≤ 1/2` then
`‖a / b‖ ≥ 1/2`, hence `a ≠ 0` and `‖b / a‖ ≤ 2`. -/
theorem cubAF_zf_inv_ratio {a b : ℂ} (h : ‖a / b - 1‖ ≤ 1 / 2) :
    a ≠ 0 ∧ ‖b / a‖ ≤ 2 := by
  have h1 : 1 / 2 ≤ ‖a / b‖ := by
    have := norm_sub_norm_le (1 : ℂ) (a / b)
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hab : a / b ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1
    norm_num at h1
  have ha : a ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hab
    exact hab rfl
  refine ⟨ha, ?_⟩
  rw [← inv_div, norm_inv]
  calc ‖a / b‖⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h1
    _ = 2 := by norm_num

/-- Iterated inverse deletion ratios (proof of Lemma 6.3, tex 1188-1196):
if every graph `H - U` has `P_{H-U}(x) ≠ 0` and inverse deletion ratios
`‖P_{(H-U)-u}(x) / P_{H-U}(x)‖ ≤ 2`, then `‖P_{H-U}(x) / P_H(x)‖ ≤ 2^{|U|}` for every finite
vertex set `U` (delete the vertices of `U` one at a time). -/
theorem cubAF_zf_del_ratio_le (x : Sym2 V → ℂ) (H : Finset (Sym2 V))
    (hQ : ∀ U : Finset V, MvPolynomial.aeval x (cubAA_P (cubAF_del H U)) ≠ 0 ∧ ∀ u : V,
      ‖MvPolynomial.aeval x (cubAA_P (cubAF_del (cubAF_del H U) {u})) /
        MvPolynomial.aeval x (cubAA_P (cubAF_del H U))‖ ≤ 2) (U : Finset V) :
    ‖MvPolynomial.aeval x (cubAA_P (cubAF_del H U)) / MvPolynomial.aeval x (cubAA_P H)‖ ≤
      2 ^ U.card := by
  have hH : MvPolynomial.aeval x (cubAA_P H) ≠ 0 := by
    have := (hQ ∅).1
    rwa [cubAF_zf_del_empty] at this
  induction U using Finset.induction_on with
  | empty => rw [cubAF_zf_del_empty, div_self hH]; simp
  | insert u U hu ih =>
    rw [Finset.card_insert_of_notMem hu, Finset.insert_eq, Finset.union_comm,
      ← cubAF_zf_del_del, ← div_mul_div_cancel₀ (hQ U).1, norm_mul, pow_succ']
    exact mul_le_mul ((hQ U).2 u) ih (norm_nonneg _) (by norm_num)

/-- The per-polymer weight bound: for `1 ≤ k` and `m ≤ k`,
`24^{-k} 2^{m-1} ≤ 12^{-k} / 2`. -/
theorem cubAF_zf_pow_bound {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k) :
    ((1 : ℝ) / 24) ^ k * 2 ^ (m - 1) ≤ (1 / 12) ^ k / 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  calc ((1 : ℝ) / 24) ^ (j + 1) * 2 ^ (m - 1) ≤ ((1 : ℝ) / 24) ^ (j + 1) * 2 ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ = (1 / 12) ^ (j + 1) / 2 := by
        rw [pow_succ, pow_succ, mul_right_comm, ← mul_pow]
        norm_num
        ring

omit [DecidableEq V] in
/-- `|w(γ)(x)| = Π_{e ∈ γ} |x_e| ≤ 24^{-|γ|}` when `γ ⊆ E` and `|x_e| ≤ 1/24` on `E`. -/
theorem cubAF_zf_norm_w_le (x : Sym2 V → ℂ) {E γ : Finset (Sym2 V)} (hγ : γ ⊆ E)
    (hx : ∀ e ∈ E, ‖x e‖ ≤ 1 / 24) :
    ‖MvPolynomial.aeval x (cubAF_w γ)‖ ≤ (1 / 24) ^ γ.card := by
  rw [cubAF_w, map_prod, norm_prod]
  simp only [MvPolynomial.aeval_X]
  calc ∏ e ∈ γ, ‖x e‖ ≤ ∏ _e ∈ γ, ((1 : ℝ) / 24) :=
        Finset.prod_le_prod₀ (fun e _ ↦ norm_nonneg _) (fun e he ↦ hx e (hγ he))
    _ = (1 / 24) ^ γ.card := Finset.prod_const _


/-- Unpacking membership in `cubAF_polymersAt E v`: `γ` is a polymer of `E`,
nonempty, contained in `E`, and `v ∈ V(γ)`. -/
theorem cubAF_zf_mem_polymersAt {E γ : Finset (Sym2 V)} {v : V}
    (hγ : γ ∈ cubAF_polymersAt E v) :
    γ ∈ cubAF_polymers E ∧ γ.Nonempty ∧ γ ⊆ E ∧ v ∈ cubAA_verts γ := by
  have h1 := Finset.mem_filter.1 hγ
  have h2 := h1.1
  simp only [cubAF_polymers, Finset.mem_filter] at h2
  exact ⟨h1.1, h2.2.1, h2.2.2.1, h1.2⟩

/-- The deletion-ratio estimate of Lemma 6.3 (tex 1177-1214) for one graph:
assuming the conclusions of the lemma for every graph `(G - v) - U`, the vertex recurrence
`P_G = P_{G-v} + Σ_{γ ∋ v} w(γ) P_{G-V(γ)}` gives
`|P_G / P_{G-v} - 1| ≤ Σ_{γ ∋ v} 24^{-|γ|} 2^{|V(γ)|-1} ≤ 1/2`. -/
theorem cubAF_zf_ratio_step (x : Sym2 V → ℂ) (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ u : V, cubAA_deg E u ≤ 6) (hx : ∀ e ∈ E, ‖x e‖ ≤ 1 / 24) (v : V)
    (hQ : ∀ U : Finset V,
      MvPolynomial.aeval x (cubAA_P (cubAF_del (cubAF_del E {v}) U)) ≠ 0 ∧ ∀ u : V,
        ‖MvPolynomial.aeval x (cubAA_P (cubAF_del (cubAF_del (cubAF_del E {v}) U) {u})) /
          MvPolynomial.aeval x (cubAA_P (cubAF_del (cubAF_del E {v}) U))‖ ≤ 2) :
    ‖MvPolynomial.aeval x (cubAA_P E) / MvPolynomial.aeval x (cubAA_P (cubAF_del E {v})) - 1‖
      ≤ 1 / 2 := by
  set H := cubAF_del E {v} with hHdef
  have hH : MvPolynomial.aeval x (cubAA_P H) ≠ 0 := by
    have := (hQ ∅).1
    rwa [cubAF_zf_del_empty] at this
  have hrec := congrArg (MvPolynomial.aeval x) (cubAF_vertex_recurrence E v)
  rw [map_add, map_sum] at hrec
  have key : MvPolynomial.aeval x (cubAA_P E) / MvPolynomial.aeval x (cubAA_P H) - 1 =
      ∑ γ ∈ cubAF_polymersAt E v, MvPolynomial.aeval x (cubAF_w γ) *
        (MvPolynomial.aeval x (cubAA_P (cubAF_del H ((cubAA_verts γ).erase v))) /
          MvPolynomial.aeval x (cubAA_P H)) := by
    rw [hrec, add_div, div_self hH, add_sub_cancel_left, Finset.sum_div]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hv := (cubAF_zf_mem_polymersAt hγ).2.2.2
    rw [map_mul, mul_div_assoc, hHdef, ← cubAF_zf_del_insert, Finset.insert_erase hv]
  rw [key]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ γ ∈ cubAF_polymersAt E v, ‖MvPolynomial.aeval x (cubAF_w γ) *
        (MvPolynomial.aeval x (cubAA_P (cubAF_del H ((cubAA_verts γ).erase v))) /
          MvPolynomial.aeval x (cubAA_P H))‖
        ≤ ∑ γ ∈ cubAF_polymersAt E v, (1 / 2) * ((1 : ℝ) / 12) ^ γ.card := by
        refine Finset.sum_le_sum fun γ hγ ↦ ?_
        obtain ⟨hpol, hne, hsub, hv⟩ := cubAF_zf_mem_polymersAt hγ
        rw [norm_mul]
        have h1 := cubAF_zf_norm_w_le x hsub hx
        have h2 := cubAF_zf_del_ratio_le x H hQ ((cubAA_verts γ).erase v)
        rw [Finset.card_erase_of_mem hv] at h2
        have h3 := cubAF_zf_pow_bound (Finset.card_pos.2 hne) (cubAF_card_verts_le E hE hpol)
        calc ‖MvPolynomial.aeval x (cubAF_w γ)‖ *
              ‖MvPolynomial.aeval x (cubAA_P (cubAF_del H ((cubAA_verts γ).erase v))) /
                MvPolynomial.aeval x (cubAA_P H)‖
            ≤ ((1 : ℝ) / 24) ^ γ.card * 2 ^ ((cubAA_verts γ).card - 1) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ ≤ (1 / 12) ^ γ.card / 2 := h3
          _ = (1 / 2) * ((1 : ℝ) / 12) ^ γ.card := by ring
    _ = (1 / 2) * ∑ γ ∈ cubAF_polymersAt E v, ((1 : ℝ) / 12) ^ γ.card := by
        rw [Finset.mul_sum]
    _ ≤ (1 / 2) * 1 := by
        refine mul_le_mul_of_nonneg_left (cubAF_zf_sum_le _ E.card
          (cubAF_card_polymersAt_le E hE 6 hdeg v) (fun γ hγ ↦ ?_) (fun γ hγ ↦ ?_))
          (by norm_num)
        · exact Finset.card_pos.2 (cubAF_zf_mem_polymersAt hγ).2.1
        · exact Finset.card_le_card (cubAF_zf_mem_polymersAt hγ).2.2.1
    _ = 1 / 2 := by norm_num

/-- The induction of Lemma 6.3 (tex 1167-1214) on the number `n = |V(G)|` of
vertices: for every loopless graph of maximum degree at most six with `|x_e| ≤ 1/24` on its
edges, `P_G(x) ≠ 0`, `|P_G / P_{G-v} - 1| ≤ 1/2` and `|P_{G-v} / P_G| ≤ 2` for every `v`. -/
theorem cubAF_zf_induct (x : Sym2 V → ℂ) (n : ℕ) :
    ∀ E : Finset (Sym2 V), (cubAA_verts E).card = n → (∀ e ∈ E, ¬ e.IsDiag) →
      (∀ u : V, cubAA_deg E u ≤ 6) → (∀ e ∈ E, ‖x e‖ ≤ 1 / 24) →
      MvPolynomial.aeval x (cubAA_P E) ≠ 0 ∧ ∀ v : V,
        ‖MvPolynomial.aeval x (cubAA_P E) /
            MvPolynomial.aeval x (cubAA_P (cubAF_del E {v})) - 1‖ ≤ 1 / 2 ∧
          ‖MvPolynomial.aeval x (cubAA_P (cubAF_del E {v})) /
            MvPolynomial.aeval x (cubAA_P E)‖ ≤ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E hn hE hdeg hx
  have hratio : ∀ v ∈ cubAA_verts E,
      MvPolynomial.aeval x (cubAA_P (cubAF_del E {v})) ≠ 0 ∧
        ‖MvPolynomial.aeval x (cubAA_P E) /
          MvPolynomial.aeval x (cubAA_P (cubAF_del E {v})) - 1‖ ≤ 1 / 2 := by
    intro v hv
    have hQ : ∀ U : Finset V,
        MvPolynomial.aeval x (cubAA_P (cubAF_del (cubAF_del E {v}) U)) ≠ 0 ∧ ∀ u : V,
          ‖MvPolynomial.aeval x (cubAA_P (cubAF_del (cubAF_del (cubAF_del E {v}) U) {u})) /
            MvPolynomial.aeval x (cubAA_P (cubAF_del (cubAF_del E {v}) U))‖ ≤ 2 := by
      intro U
      have hF : cubAF_del (cubAF_del E {v}) U ⊆ E :=
        (cubAF_zf_del_subset _ U).trans (cubAF_zf_del_subset E {v})
      have hlt : (cubAA_verts (cubAF_del (cubAF_del E {v}) U)).card < n := by
        rw [← hn]
        exact lt_of_le_of_lt (Finset.card_le_card (cubAA_verts_mono (cubAF_zf_del_subset _ U)))
          (cubAF_zf_card_verts_del_lt E hv)
      have h := ih _ hlt _ rfl (fun e he ↦ hE e (hF he))
        (fun u ↦ (cubAF_zf_deg_le E _ hF u).trans (hdeg u)) (fun e he ↦ hx e (hF he))
      exact ⟨h.1, fun u ↦ (h.2 u).2⟩
    refine ⟨?_, cubAF_zf_ratio_step x E hE hdeg hx v hQ⟩
    have := (hQ ∅).1
    rwa [cubAF_zf_del_empty] at this
  have hne : MvPolynomial.aeval x (cubAA_P E) ≠ 0 := by
    by_cases h : cubAA_verts E = ∅
    · rw [cubAF_zf_eq_empty_of_verts E h, cubAF_zf_P_empty, map_one]
      exact one_ne_zero
    · obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.1 h
      exact (cubAF_zf_inv_ratio (hratio v hv).2).1
  refine ⟨hne, fun v ↦ ?_⟩
  by_cases hv : v ∈ cubAA_verts E
  · exact ⟨(hratio v hv).2, (cubAF_zf_inv_ratio (hratio v hv).2).2⟩
  · rw [cubAF_zf_del_eq_self E hv, div_self hne]
    norm_num

/-- **Lemma 6.3, zero-free estimate** (tex 1150-1161, eq. `bulk:deletion-ratio`): for a simple
graph of maximum degree at most six and `|x_e| ≤ 1/24` on its edges, `P_G(x) ≠ 0` and, for
every vertex `v`, `|P_G/P_{G-v} - 1| ≤ 1/2` and `|P_{G-v}/P_G| ≤ 2`. -/
theorem cubAF_zeroFree (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ u : V, cubAA_deg E u ≤ 6) (x : Sym2 V → ℂ) (hx : ∀ e ∈ E, ‖x e‖ ≤ 1 / 24) :
    MvPolynomial.aeval x (cubAA_P E) ≠ 0 ∧ ∀ v : V,
      ‖MvPolynomial.aeval x (cubAA_P E) / MvPolynomial.aeval x (cubAA_P (cubAF_del E {v})) - 1‖
          ≤ 1 / 2 ∧
        ‖MvPolynomial.aeval x (cubAA_P (cubAF_del E {v})) / MvPolynomial.aeval x (cubAA_P E)‖
          ≤ 2 :=
  cubAF_zf_induct x _ E rfl hE hdeg hx


/-- `‖Log (1 + u)‖ ≤ Σ_{r ≥ 1} |u|^r / r = -log (1 - ‖u‖)` for `‖u‖ < 1`
(term-wise comparison of the Taylor series of the principal logarithm). -/
theorem cubAF_zf_norm_log_one_add_le {u : ℂ} (hu : ‖u‖ < 1) :
    ‖Complex.log (1 + u)‖ ≤ -Real.log (1 - ‖u‖) := by
  have h1 := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_log hu)
  have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (x := ‖u‖) (by rwa [abs_norm])
  have h0 : Complex.log (1 + u) - ∑ i ∈ Finset.range 1, (-1) ^ (i + 1) * u ^ i / (i : ℂ) =
      Complex.log (1 + u) := by simp
  rw [h0] at h1
  refine h1.norm_le_of_bounded h2 fun n ↦ le_of_eq ?_
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, Nat.cast_succ]

/-- On the disc `|r - 1| ≤ 1/2` the principal logarithm is bounded by
`-log (1 - 1/2) = log 2` (tex 1228-1233). -/
theorem cubAF_zf_norm_log_le {r : ℂ} (h : ‖r - 1‖ ≤ 1 / 2) : ‖Complex.log r‖ ≤ Real.log 2 := by
  have h1 := cubAF_zf_norm_log_one_add_le (u := r - 1) (by linarith)
  rw [add_sub_cancel] at h1
  have h2 : Real.log (1 / 2) ≤ Real.log (1 - ‖r - 1‖) :=
    Real.log_le_log (by norm_num) (by linarith)
  rw [one_div, Real.log_inv] at h2
  linarith

/-- The telescoped logarithm along a list `l` (tex 1216-1236): for a subgraph
`F ⊆ E` of a loopless graph of maximum degree at most six and `|x_e| ≤ 1/24` on `E`,
`exp (cubAF_logChain x l F) = P_F(x) / P_{F - set(l)}(x)` and
`‖cubAF_logChain x l F‖ ≤ |l| log 2`. -/
theorem cubAF_zf_logChain (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ u : V, cubAA_deg E u ≤ 6) (x : Sym2 V → ℂ) (hx : ∀ e ∈ E, ‖x e‖ ≤ 1 / 24)
    (l : List V) : ∀ F ⊆ E,
      Complex.exp (cubAF_logChain x l F) = MvPolynomial.aeval x (cubAA_P F) /
          MvPolynomial.aeval x (cubAA_P (cubAF_del F l.toFinset)) ∧
        ‖cubAF_logChain x l F‖ ≤ l.length * Real.log 2 := by
  induction l with
  | nil =>
    intro F hF
    have hne := (cubAF_zeroFree F (fun e he ↦ hE e (hF he))
      (fun u ↦ (cubAF_zf_deg_le E F hF u).trans (hdeg u)) x (fun e he ↦ hx e (hF he))).1
    simp [cubAF_logChain, cubAF_zf_del_empty, div_self hne]
  | cons v l ih =>
    intro F hF
    have hF' : cubAF_del F {v} ⊆ E := (cubAF_zf_del_subset F {v}).trans hF
    obtain ⟨h1, h2⟩ := ih _ hF'
    have hZ := cubAF_zeroFree F (fun e he ↦ hE e (hF he))
      (fun u ↦ (cubAF_zf_deg_le E F hF u).trans (hdeg u)) x (fun e he ↦ hx e (hF he))
    have hne' := (cubAF_zeroFree _ (fun e he ↦ hE e (hF' he))
      (fun u ↦ (cubAF_zf_deg_le E _ hF' u).trans (hdeg u)) x (fun e he ↦ hx e (hF' he))).1
    have hr := (hZ.2 v).1
    have hrne := div_ne_zero hZ.1 hne'
    rw [cubAF_logChain]
    refine ⟨?_, ?_⟩
    · rw [Complex.exp_add, Complex.exp_log hrne, h1, List.toFinset_cons, cubAF_zf_del_insert,
        div_mul_div_cancel₀ hne']
    · rw [List.length_cons, Nat.cast_succ]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ Real.log 2 + l.length * Real.log 2 := add_le_add (cubAF_zf_norm_log_le hr) h2
        _ = (l.length + 1) * Real.log 2 := by ring

/-- The extension by zero of the zero activity is zero. -/
theorem cubAF_zf_ext_zero (E : Finset (Sym2 V)) : cubAF_ext E 0 = 0 := by
  funext e
  simp [cubAF_ext]

/-- At `x = 0` every deletion ratio is `1 / 1`, so the telescoped logarithm
vanishes along every list. -/
theorem cubAF_zf_logChain_zero (l : List V) : ∀ F : Finset (Sym2 V), cubAF_logChain 0 l F = 0 := by
  induction l with
  | nil => intro F; rfl
  | cons v l ih =>
    intro F
    rw [cubAF_logChain, ih, MvPolynomial.aeval_zero, MvPolynomial.aeval_zero,
      cubAA_constantCoeff_P, cubAA_constantCoeff_P]
    simp

/-- The telescoped logarithm vanishes at the origin: `𝓛_G(0) = 0` (every ratio is `1`). -/
theorem cubAF_logP_zero (E : Finset (Sym2 V)) : cubAF_logP E 0 = 0 := by
  rw [cubAF_logP, cubAF_zf_ext_zero, cubAF_zf_logChain_zero]

/-- The extension by zero inherits a bound `‖x_e‖ ≤ r` on the edges of `E`. -/
theorem cubAF_zf_ext_le (E : Finset (Sym2 V)) {x : E → ℂ} {r : ℝ} (hx : ∀ e, ‖x e‖ ≤ r) :
    ∀ e ∈ E, ‖cubAF_ext E x e‖ ≤ r := by
  intro e he
  simp only [cubAF_ext, he, ↓reduceDIte]
  exact hx _

/-- **Lemma 6.3, logarithm** (tex 1219-1236): `exp 𝓛_G = P_G` on the closed polydisc
`|x_e| ≤ 1/24` (the exponential telescopes to `P_G / P_∅ = P_G`). -/
theorem cubAF_exp_logP (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ u : V, cubAA_deg E u ≤ 6) {x : E → ℂ} (hx : ∀ e, ‖x e‖ ≤ 1 / 24) :
    Complex.exp (cubAF_logP E x) = cubAF_evalP E x := by
  have h := (cubAF_zf_logChain E hE hdeg (cubAF_ext E x) (cubAF_zf_ext_le E hx)
    (cubAA_verts E).toList E subset_rfl).1
  rw [Finset.toList_toFinset, cubAF_zf_del_verts, cubAF_zf_P_empty, map_one, div_one] at h
  rw [cubAF_logP, cubAF_evalP]
  exact h

/-- **Lemma 6.3, eq. `bulk:log-bound`** (tex 1230-1236): `|𝓛_G| ≤ |V(G)| log 2` on the closed
polydisc `|x_e| ≤ 1/24` (each of the `|V(G)|` summands is bounded by `log 2`). -/
theorem cubAF_norm_logP_le (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ u : V, cubAA_deg E u ≤ 6) {x : E → ℂ} (hx : ∀ e, ‖x e‖ ≤ 1 / 24) :
    ‖cubAF_logP E x‖ ≤ (cubAA_verts E).card * Real.log 2 := by
  have h := (cubAF_zf_logChain E hE hdeg (cubAF_ext E x) (cubAF_zf_ext_le E hx)
    (cubAA_verts E).toList E subset_rfl).2
  rw [Finset.length_toList] at h
  rw [cubAF_logP]
  exact h

/-- Each coordinate `y ↦ (cubAF_ext E y)_e` is analytic: a coordinate
projection for `e ∈ E`, the constant `0` otherwise. -/
theorem cubAF_zf_analyticAt_ext (E : Finset (Sym2 V)) (x₀ : E → ℂ) (i : Sym2 V) :
    AnalyticAt ℂ (fun y : E → ℂ ↦ cubAF_ext E y i) x₀ := by
  by_cases h : i ∈ E
  · simp only [cubAF_ext, h, ↓reduceDIte]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E ↦ ℂ) ⟨i, h⟩).analyticAt x₀
  · simp only [cubAF_ext, h, ↓reduceDIte]
    exact analyticAt_const

/-- Evaluating an integer polynomial at the extended activity is an
analytic function of `y ∈ ℂ^E`. -/
theorem cubAF_zf_analyticAt_aeval (E : Finset (Sym2 V)) (x₀ : E → ℂ)
    (p : MvPolynomial (Sym2 V) ℤ) :
    AnalyticAt ℂ (fun y : E → ℂ ↦ MvPolynomial.aeval (cubAF_ext E y) p) x₀ :=
  AnalyticAt.aeval_mvPolynomial (fun i ↦ cubAF_zf_analyticAt_ext E x₀ i) p

/-- The telescoped logarithm along any list is analytic at every point of
the closed polydisc `|x_e| ≤ 1/24`: each summand is the principal logarithm of a quotient of
polynomials with non-vanishing denominator, with values in the disc `|r - 1| ≤ 1/2` inside the
slit plane (tex 1222-1229). -/
theorem cubAF_zf_analyticAt_logChain (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ u : V, cubAA_deg E u ≤ 6) {x₀ : E → ℂ} (hx₀ : ∀ e, ‖x₀ e‖ ≤ 1 / 24)
    (l : List V) : ∀ F ⊆ E,
      AnalyticAt ℂ (fun y : E → ℂ ↦ cubAF_logChain (cubAF_ext E y) l F) x₀ := by
  induction l with
  | nil =>
    intro F _
    simp only [cubAF_logChain]
    exact analyticAt_const
  | cons v l ih =>
    intro F hF
    have hF' : cubAF_del F {v} ⊆ E := (cubAF_zf_del_subset F {v}).trans hF
    have hx := cubAF_zf_ext_le E hx₀
    have hZ := cubAF_zeroFree F (fun e he ↦ hE e (hF he))
      (fun u ↦ (cubAF_zf_deg_le E F hF u).trans (hdeg u)) _ (fun e he ↦ hx e (hF he))
    have hne' := (cubAF_zeroFree _ (fun e he ↦ hE e (hF' he))
      (fun u ↦ (cubAF_zf_deg_le E _ hF' u).trans (hdeg u)) _ (fun e he ↦ hx e (hF' he))).1
    simp only [cubAF_logChain]
    refine AnalyticAt.add ?_ (ih _ hF')
    refine AnalyticAt.clog ((cubAF_zf_analyticAt_aeval E x₀ _).fun_div
      (cubAF_zf_analyticAt_aeval E x₀ _) hne') ?_
    have h := Complex.mem_slitPlane_of_norm_lt_one
      (z := MvPolynomial.aeval (cubAF_ext E x₀) (cubAA_P F) /
        MvPolynomial.aeval (cubAF_ext E x₀) (cubAA_P (cubAF_del F {v})) - 1)
      (by linarith [(hZ.2 v).1])
    rwa [add_sub_cancel] at h

/-- **Lemma 6.3, holomorphy** (tex 1222-1224): `𝓛_G` is holomorphic (analytic) on the open
edge-activity polydisc `|x_e| < 1/24`. -/
theorem cubAF_logP_analyticOnNhd (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ u : V, cubAA_deg E u ≤ 6) :
    AnalyticOnNhd ℂ (cubAF_logP E) (cubAF_polydisc E (1 / 24)) := by
  intro x₀ hx₀
  exact cubAF_zf_analyticAt_logChain E hE hdeg (fun e ↦ (hx₀ e).le) _ E subset_rfl

omit [DecidableEq V] in
/-- For `r > 0` the polydisc `{x : |x_e| < r for all e}` is the ball of
radius `r` around `0` for the sup norm; in particular it is convex. -/
theorem cubAF_zf_polydisc_eq_ball (E : Finset (Sym2 V)) {r : ℝ} (hr : 0 < r) :
    cubAF_polydisc E r = Metric.ball 0 r := by
  ext y
  simp [cubAF_polydisc, ball_pi _ hr]

/-- **Lemma 6.3, uniqueness** (tex 1237-1241): every continuous logarithm of `P_G` on the open
polydisc `|x_e| < 1/24` vanishing at `0` equals `𝓛_G` there. -/
theorem cubAF_logP_unique (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ u : V, cubAA_deg E u ≤ 6) {M : (E → ℂ) → ℂ}
    (hM : ContinuousOn M (cubAF_polydisc E (1 / 24))) (hM0 : M 0 = 0)
    (hMexp : ∀ x ∈ cubAF_polydisc E (1 / 24), Complex.exp (M x) = cubAF_evalP E x) :
    Set.EqOn M (cubAF_logP E) (cubAF_polydisc E (1 / 24)) := by
  have hpre : IsPreconnected (cubAF_polydisc E (1 / 24)) := by
    rw [cubAF_zf_polydisc_eq_ball E (by norm_num)]
    exact (convex_ball 0 _).isPreconnected
  have h0 : (0 : E → ℂ) ∈ cubAF_polydisc E (1 / 24) := fun e ↦ by simp
  refine cubAF_eqOn_of_exp_eq hpre hM (cubAF_logP_analyticOnNhd E hE hdeg).continuousOn
    (fun y hy ↦ ?_) h0 (by rw [hM0, cubAF_logP_zero])
  rw [hMexp y hy, cubAF_exp_logP E hE hdeg (fun e ↦ (hy e).le)]

end Ising3D
