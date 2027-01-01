import Ising.PaperII.Cubic.FiniteGraphs.Graph
import Ising.Shared.Analysis.PowerSeries.LogSubstMul

/-!
# Connected coefficients `λ(ν)` of the logarithm of `P_G` (stage AA)

`manuscript/cubic_ising_ams.tex`, the definition of `λ(ν)` (tex 173-194) and Lemma 2.2
(`lem:connected-log`, tex 196-215), for a general finite graph.

* `cubAA_trunc_subst`, `cubAA_trunc_logP`: setting the variables outside `F` to zero commutes
  with substitution into a one-variable series, and maps `log P_E` to `log P_{E ∩ F}`;
* `cubAA_coeff_logP_eq_lam`: `[x^ν] log P_G` is the same for every finite graph `G` containing
  the support of `ν`;
* `cubAA_logP_union`: `log P` is additive on vertex-disjoint unions;
* `cubAA_isEvenMult_of_coeff_logP_ne_zero`: only even multiplicities occur in `log P_G`;
* `cubAA_isConn_and_isEvenMult_of_lam_ne_zero` (Lemma 2.2): `λ(ν) ≠ 0` forces a connected
  support and an even multiplicity.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-! ### Truncation and substitution -/

section TruncSubst

variable {σ R : Type*} [DecidableEq σ] [CommRing R]

/-- Truncation preserves the constant coefficient. -/
theorem cubAA_constantCoeff_trunc (F : Finset σ) (f : MvPowerSeries σ R) :
    MvPowerSeries.constantCoeff (cubAA_trunc F f) = MvPowerSeries.constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, cubAA_coeff_trunc,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

/-- Setting the variables outside `F` to zero commutes with the substitution of a series
`U ∈ 𝔪` into a one-variable series `g`. -/
theorem cubAA_trunc_subst (F : Finset σ) (g : PowerSeries R) {U : MvPowerSeries σ R}
    (hU : MvPowerSeries.constantCoeff U = 0) :
    cubAA_trunc F (g.subst U) = g.subst (cubAA_trunc F U) := by
  have hU' : MvPowerSeries.constantCoeff (cubAA_trunc F U) = 0 := by
    rw [cubAA_constantCoeff_trunc, hU]
  ext m
  rw [cubAA_coeff_trunc, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hU),
    PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hU')]
  simp_rw [← map_pow, cubAA_coeff_trunc]
  by_cases h : m.support ⊆ F
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, smul_zero, finsum_zero]

end TruncSubst

variable {V : Type*} [DecidableEq V]

/-- The even-subgraph polynomial over `ℚ`, viewed in `ℚ[[x]]`, under truncation:
`P_E ↦ P_{E ∩ F}`. -/
theorem cubAA_trunc_coe_map_P (F E : Finset (Sym2 V)) :
    cubAA_trunc F ((MvPolynomial.map (Int.castRingHom ℚ) (cubAA_P E) :
        MvPolynomial (Sym2 V) ℚ) : MvPowerSeries (Sym2 V) ℚ) =
      ((MvPolynomial.map (Int.castRingHom ℚ) (cubAA_P (E.filter (· ∈ F))) :
        MvPolynomial (Sym2 V) ℚ) : MvPowerSeries (Sym2 V) ℚ) :=
  cubAA_trunc_coe_map_N F E ∅

/-- Setting the variables outside `F` to zero maps `log P_E` to `log P_{E ∩ F}` (tex 187-189). -/
theorem cubAA_trunc_logP (F E : Finset (Sym2 V)) :
    cubAA_trunc F (cubAA_logP E) = cubAA_logP (E.filter (· ∈ F)) := by
  rw [cubAA_logP, cubAA_trunc_subst F _
    (by rw [map_sub, map_one, cubAA_constantCoeff_coe_map_P, sub_self]),
    map_sub, map_one, cubAA_trunc_coe_map_P, cubAA_logP]

/-- Independence of the containing graph (tex 187-189): for every finite graph `E` containing
the support of `ν`, `[x^ν] log P_E = λ(ν)`. -/
theorem cubAA_coeff_logP_eq_lam {E : Finset (Sym2 V)} {ν : Sym2 V →₀ ℕ}
    (hν : ν.support ⊆ E) : MvPowerSeries.coeff ν (cubAA_logP E) = cubAA_lam ν := by
  have h := congrArg (MvPowerSeries.coeff ν) (cubAA_trunc_logP ν.support E)
  rw [cubAA_coeff_trunc] at h
  simp only [subset_refl, ↓reduceIte] at h
  rw [h, cubAA_lam]
  congr 2
  ext e
  simp only [Finset.mem_filter]
  exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hν h', h'⟩⟩

/-- `log P_G` involves only the variables of the edges of `G`. -/
theorem cubAA_support_subset_of_coeff_logP_ne_zero {E : Finset (Sym2 V)} {m : Sym2 V →₀ ℕ}
    (hm : MvPowerSeries.coeff m (cubAA_logP E) ≠ 0) : m.support ⊆ E := by
  have h : cubAA_trunc E (cubAA_logP E) = cubAA_logP E := by
    rw [cubAA_trunc_logP, Finset.filter_true_of_mem fun _ h ↦ h]
  rw [← h, cubAA_coeff_trunc] at hm
  by_contra h'
  exact hm (by simp only [h', ↓reduceIte])

/-- `log P` is additive on vertex-disjoint unions (tex 205-208). -/
theorem cubAA_logP_union {F₁ F₂ : Finset (Sym2 V)}
    (h : Disjoint (cubAA_verts F₁) (cubAA_verts F₂)) :
    cubAA_logP (F₁ ∪ F₂) = cubAA_logP F₁ + cubAA_logP F₂ := by
  unfold cubAA_logP
  rw [cubAA_P_union h, map_mul, MvPolynomial.coe_mul]
  exact log_subst_mul _ _ (cubAA_constantCoeff_coe_map_P F₁) (cubAA_constantCoeff_coe_map_P F₂)

/-! ### Evenness -/

/-- The incident multiplicity as a sum over the whole support. -/
theorem cubAA_multDeg_eq_sum (ν : Sym2 V →₀ ℕ) (v : V) :
    cubAA_multDeg ν v = ν.sum fun e k ↦ if v ∈ e then k else 0 := by
  rw [cubAA_multDeg, Finset.sum_filter, Finsupp.sum]

/-- The incident multiplicity is additive. -/
theorem cubAA_multDeg_add (μ ν : Sym2 V →₀ ℕ) (v : V) :
    cubAA_multDeg (μ + ν) v = cubAA_multDeg μ v + cubAA_multDeg ν v := by
  simp only [cubAA_multDeg_eq_sum]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by split_ifs <;> simp

/-- The incident multiplicity of a single edge. -/
theorem cubAA_multDeg_single (e : Sym2 V) (v : V) :
    cubAA_multDeg (Finsupp.single e 1) v = if v ∈ e then 1 else 0 := by
  rw [cubAA_multDeg_eq_sum, Finsupp.sum_single_index (by simp)]

/-- The zero multiplicity is even. -/
theorem cubAA_isEvenMult_zero : cubAA_IsEvenMult (0 : Sym2 V →₀ ℕ) :=
  fun v ↦ ⟨0, by simp [cubAA_multDeg]⟩

/-- Sums of even multiplicities are even. -/
theorem cubAA_isEvenMult_add {μ ν : Sym2 V →₀ ℕ} (hμ : cubAA_IsEvenMult μ)
    (hν : cubAA_IsEvenMult ν) : cubAA_IsEvenMult (μ + ν) :=
  fun v ↦ by rw [cubAA_multDeg_add]; exact (hμ v).add (hν v)

/-- The indicator multiplicity `Σ_{e ∈ A} δ_e` has incident multiplicity `deg_A(v)`. -/
theorem cubAA_multDeg_indicator (A : Finset (Sym2 V)) (v : V) :
    cubAA_multDeg (∑ e ∈ A, Finsupp.single e 1) v = cubAA_deg A v := by
  induction A using Finset.induction_on with
  | empty => simp [cubAA_multDeg, cubAA_deg]
  | insert a A ha ih =>
    rw [Finset.sum_insert ha, cubAA_multDeg_add, ih, cubAA_multDeg_single, cubAA_deg,
      cubAA_deg, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem fun h' ↦ ha (Finset.mem_filter.1 h').1, add_comm]
    · rw [zero_add]

/-- The monomials of `P_G` (over `ℚ`) are indicator multiplicities of even edge sets, hence
even. -/
theorem cubAA_isEvenMult_of_mem_support_P (E : Finset (Sym2 V)) {m : Sym2 V →₀ ℕ}
    (hm : m ∈ (MvPolynomial.map (Int.castRingHom ℚ) (cubAA_P E)).support) :
    cubAA_IsEvenMult m := by
  rw [← cubAA_N_empty, cubAA_map_N, MvPolynomial.mem_support_iff,
    MvPolynomial.coeff_sum] at hm
  obtain ⟨A, hA, hcoeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hprod : (∏ e ∈ A, MvPolynomial.X e : MvPolynomial (Sym2 V) ℚ) =
      MvPolynomial.monomial (∑ e ∈ A, Finsupp.single e 1) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    rfl
  rw [hprod, MvPolynomial.coeff_monomial] at hcoeff
  split_ifs at hcoeff with h
  · intro v
    rw [← h, cubAA_multDeg_indicator]
    have hb := (Finset.mem_filter.1 hA).2
    by_contra hodd
    have hv : v ∈ cubAA_bdry A := cubAA_mem_bdry.2 (Nat.not_even_iff_odd.1 hodd)
    rw [hb] at hv
    exact Finset.notMem_empty v hv
  · exact absurd rfl hcoeff

/-- Products of polynomials whose monomials are even have even monomials. -/
theorem cubAA_isEvenMult_of_mem_support_mul {p q : MvPolynomial (Sym2 V) ℚ}
    (hp : ∀ m ∈ p.support, cubAA_IsEvenMult m) (hq : ∀ m ∈ q.support, cubAA_IsEvenMult m)
    {m : Sym2 V →₀ ℕ} (hm : m ∈ (p * q).support) : cubAA_IsEvenMult m := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx]
  exact cubAA_isEvenMult_add (hp _ (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hne)))
    (hq _ (MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hne)))

/-- Powers of a polynomial whose monomials are even have even monomials. -/
theorem cubAA_isEvenMult_of_mem_support_pow {p : MvPolynomial (Sym2 V) ℚ}
    (hp : ∀ m ∈ p.support, cubAA_IsEvenMult m) (d : ℕ) {m : Sym2 V →₀ ℕ}
    (hm : m ∈ (p ^ d).support) : cubAA_IsEvenMult m := by
  induction d generalizing m with
  | zero =>
    rw [pow_zero, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
    split_ifs at hm with h
    · rw [← h]
      exact cubAA_isEvenMult_zero
    · exact absurd rfl hm
  | succ d ih =>
    rw [pow_succ] at hm
    exact cubAA_isEvenMult_of_mem_support_mul (fun _ h ↦ ih h) hp hm

/-- Evenness (Lemma 2.2, second part, tex 210-214): a monomial with nonzero coefficient in
`log P_G` is an even multiplicity. -/
theorem cubAA_isEvenMult_of_coeff_logP_ne_zero {E : Finset (Sym2 V)} {m : Sym2 V →₀ ℕ}
    (hm : MvPowerSeries.coeff m (cubAA_logP E) ≠ 0) : cubAA_IsEvenMult m := by
  set p : MvPolynomial (Sym2 V) ℚ := MvPolynomial.map (Int.castRingHom ℚ) (cubAA_P E) - 1
  have hU : ((MvPolynomial.map (Int.castRingHom ℚ) (cubAA_P E) : MvPolynomial (Sym2 V) ℚ) :
      MvPowerSeries (Sym2 V) ℚ) - 1 = (p : MvPowerSeries (Sym2 V) ℚ) := by
    simp only [p, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one]
  have hU0 : MvPowerSeries.constantCoeff (p : MvPowerSeries (Sym2 V) ℚ) = 0 := by
    rw [← hU, map_sub, map_one, cubAA_constantCoeff_coe_map_P, sub_self]
  have hp : ∀ m ∈ p.support, cubAA_IsEvenMult m := by
    intro m hm'
    rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ hm') with h | h
    · exact cubAA_isEvenMult_of_mem_support_P E h
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at h
      split_ifs at h with h0
      · rw [← h0]
        exact cubAA_isEvenMult_zero
      · exact absurd rfl h
  rw [cubAA_logP, hU, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hU0)]
    at hm
  by_contra hne
  refine hm (finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_)
  rw [← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]
  by_cases hd : (p ^ d).coeff m = 0
  · rw [hd, smul_zero]
  · exact absurd (cubAA_isEvenMult_of_mem_support_pow hp d (MvPolynomial.mem_support_iff.2 hd))
      hne

/-! ### Connectedness -/

/-- Two vertices of one edge of `F` are joined in the graph with edge set `F`. -/
theorem cubAA_reachable_of_mem_edge {F : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ F) {w x : V}
    (hw : w ∈ e) (hx : x ∈ e) : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable w x := by
  by_cases hwx : w = x
  · rw [hwx]
  · have h : e = s(w, x) := (Sym2.mem_and_mem_iff hwx).1 ⟨hw, hx⟩
    refine SimpleGraph.Adj.reachable ?_
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨by rw [← h]; exact_mod_cast he, hwx⟩

open Classical in
/-- Splitting an edge set at a vertex `u`: the edges meeting the component of `u` and the rest
have disjoint vertex sets. -/
theorem cubAA_disjoint_verts_split (F : Finset (Sym2 V)) (u : V) :
    Disjoint
      (cubAA_verts (F.filter fun e ↦
        ∃ w ∈ e, (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable u w))
      (cubAA_verts (F.filter fun e ↦
        ¬ ∃ w ∈ e, (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable u w)) := by
  rw [Finset.disjoint_left]
  intro x h₁ h₂
  obtain ⟨e₁, he₁, hx₁⟩ := cubAA_mem_verts.1 h₁
  obtain ⟨e₂, he₂, hx₂⟩ := cubAA_mem_verts.1 h₂
  obtain ⟨he₁F, w, hw, hreach⟩ := Finset.mem_filter.1 he₁
  obtain ⟨_, hnot⟩ := Finset.mem_filter.1 he₂
  exact hnot ⟨x, hx₂, hreach.trans (cubAA_reachable_of_mem_edge he₁F hw hx₁)⟩

open Classical in
/-- Connected support (Lemma 2.2, first part, tex 201-209): if `[x^ν] log P_G ≠ 0` for a graph
`G` equal to the support of `ν`, the support graph is connected. -/
theorem cubAA_isConn_of_coeff_logP_support_ne_zero {ν : Sym2 V →₀ ℕ}
    (h : MvPowerSeries.coeff ν (cubAA_logP ν.support) ≠ 0) : cubAA_IsConn ν.support := by
  intro u hu v hv
  by_contra hnot
  set G := SimpleGraph.fromEdgeSet (ν.support : Set (Sym2 V))
  set F₁ := ν.support.filter fun e ↦ ∃ w ∈ e, G.Reachable u w
  set F₂ := ν.support.filter fun e ↦ ¬ ∃ w ∈ e, G.Reachable u w
  have hdisj := cubAA_disjoint_verts_split ν.support u
  have hunion : F₁ ∪ F₂ = ν.support := Finset.filter_union_filter_not_eq _ _
  obtain ⟨e₁, he₁, hue₁⟩ := cubAA_mem_verts.1 hu
  obtain ⟨e₂, he₂, hve₂⟩ := cubAA_mem_verts.1 hv
  have he₁F : e₁ ∈ F₁ := Finset.mem_filter.2 ⟨he₁, u, hue₁, SimpleGraph.Reachable.refl u⟩
  have he₂F : e₂ ∈ F₂ := by
    refine Finset.mem_filter.2 ⟨he₂, ?_⟩
    rintro ⟨w, hw, hreach⟩
    exact hnot (hreach.trans (cubAA_reachable_of_mem_edge he₂ hw hve₂))
  rw [← hunion, cubAA_logP_union hdisj, map_add] at h
  refine h ?_
  have h1 : MvPowerSeries.coeff ν (cubAA_logP F₁) = 0 := by
    by_contra h1
    have := cubAA_support_subset_of_coeff_logP_ne_zero h1 he₂
    exact (Finset.mem_filter.1 he₂F).2 (Finset.mem_filter.1 this).2
  have h2 : MvPowerSeries.coeff ν (cubAA_logP F₂) = 0 := by
    by_contra h2
    have := cubAA_support_subset_of_coeff_logP_ne_zero h2 he₁
    exact (Finset.mem_filter.1 this).2 (Finset.mem_filter.1 he₁F).2
  rw [h1, h2, add_zero]

/-- Lemma 2.2 (`lem:connected-log`, tex 196-215): if `λ(ν) ≠ 0`, then the support graph of `ν`
is connected and `ν` is even. -/
theorem cubAA_isConn_and_isEvenMult_of_lam_ne_zero {ν : Sym2 V →₀ ℕ}
    (h : cubAA_lam ν ≠ 0) : cubAA_IsConn ν.support ∧ cubAA_IsEvenMult ν :=
  ⟨cubAA_isConn_of_coeff_logP_support_ne_zero h, cubAA_isEvenMult_of_coeff_logP_ne_zero h⟩

end

end Ising3D
