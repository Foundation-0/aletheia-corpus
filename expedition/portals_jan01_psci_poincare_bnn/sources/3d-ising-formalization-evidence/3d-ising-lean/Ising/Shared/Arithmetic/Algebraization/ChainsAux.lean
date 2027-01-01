import Ising.Shared.Arithmetic.Algebraization.Definitions

/-!
# Proposition 9.3, Stage C: auxiliary lemmas for the chains of root discs

Lemmas used by `ArtAlgChains.lean` that do not depend on Stage S.

* Topology of the good set: a set without accumulation points in `ℂ` is countable
  (`artAlgC_countable_of_discrete`), so its complement is preconnected
  (`artAlgC_isPreconnected_compl`).
* Products of linear factors: the coefficients of `Π_{j ∈ s} (Y - f_j(z))` are analytic in `z`
  when the `f_j` are (`artAlgC_analyticAt_coeff_prod`), and they obey the scaled bound
  `‖t^{#s} c_i‖ ≤ (1 + M)^{#s}` when `‖t‖ ≤ 1` and `‖t w‖ ≤ M` at every root `w`
  (`artAlgC_norm_coeff_prod_le`).
* Removable singularities: a function analytic on a punctured neighbourhood of `σ` with
  `(z - σ)^N f(z)` bounded there is meromorphic at `σ` (`artAlgC_meromorphicAt_of_bound`).
* A monic polynomial of degree `k` is `artAlgPoly` of its lower coefficients
  (`artAlgC_poly_eq`).
* Reachable roots: they are roots of `P_z` (`artAlgC_reach_isRoot`), hence form a finite set
  `artAlgC_reachFinset`; `artAlgC_reachCoeff i z` is the `i`-th coefficient of the product of
  `Y - w` over the reachable roots `w` at `z`.
-/

noncomputable section

open Filter Topology
open scoped Polynomial

namespace Ising3D

/-! ## The good set is connected -/

/-- A set without accumulation points in `ℂ` is countable (`ℂ` is hereditarily Lindelöf). -/
theorem artAlgC_countable_of_discrete {S : Set ℂ} (hS : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ S) :
    S.Countable :=
  (HereditarilyLindelofSpace.isLindelof S).countable_of_isDiscrete
    (isDiscrete_iff_nhdsNE.2 fun x _ ↦ Filter.inf_principal_eq_bot.2 (hS x))

/-- The complement of a set without accumulation points in `ℂ` is preconnected (it is the
complement of a countable set in a real vector space of dimension `2`). -/
theorem artAlgC_isPreconnected_compl {S : Set ℂ} (hS : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ S) :
    IsPreconnected Sᶜ :=
  ((artAlgC_countable_of_discrete hS).isPathConnected_compl_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isConnected.isPreconnected

/-! ## Products of linear factors -/

/-- The coefficients of `(Y - c) p`: `[Yⁱ] ((Y - c) p) = [Yⁱ⁻¹] p - c [Yⁱ] p` (the first term
read as `0` for `i = 0`). -/
theorem artAlgC_coeff_X_sub_C_mul (c : ℂ) (p : ℂ[X]) (i : ℕ) :
    ((Polynomial.X - Polynomial.C c) * p).coeff i =
      (if i = 0 then 0 else p.coeff (i - 1)) - c * p.coeff i := by
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rcases i with _ | i
  · simp
  · simp [Polynomial.coeff_X_mul]

/-- The coefficients of `Π_{j ∈ s} (Y - f_j(z))` are analytic at `x` when every `f_j` is. -/
theorem artAlgC_analyticAt_coeff_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {x : ℂ}
    (hf : ∀ j ∈ s, AnalyticAt ℂ (f j) x) (i : ℕ) :
    AnalyticAt ℂ (fun z ↦ (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j z))).coeff i) x := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    exact analyticAt_const
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj, artAlgC_coeff_X_sub_C_mul]
    have ih' : ∀ l, AnalyticAt ℂ
        (fun z ↦ (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j z))).coeff l) x :=
      fun l ↦ ih (fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)) l
    refine AnalyticAt.sub ?_ ((hf j (Finset.mem_insert_self j s)).mul (ih' i))
    rcases i with _ | i
    · simp only [↓reduceIte]
      exact analyticAt_const
    · simpa using ih' i

/-- **Scaled coefficient bound.** If `‖t‖ ≤ 1` and `‖t w‖ ≤ M` for every `w ∈ s`, then every
coefficient `c_i` of `Π_{w ∈ s} (Y - w)` satisfies `‖t^{#s} c_i‖ ≤ (1 + M)^{#s}`. -/
theorem artAlgC_norm_coeff_prod_le (s : Finset ℂ) {t : ℂ} {M : ℝ} (ht : ‖t‖ ≤ 1)
    (hM : ∀ w ∈ s, ‖t * w‖ ≤ M) (i : ℕ) :
    ‖t ^ s.card * (∏ w ∈ s, (Polynomial.X - Polynomial.C w)).coeff i‖ ≤ (1 + M) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert c s hc ih =>
    have hM' : ∀ w ∈ s, ‖t * w‖ ≤ M := fun w hw ↦ hM w (Finset.mem_insert_of_mem hw)
    have hcM : ‖t * c‖ ≤ M := hM c (Finset.mem_insert_self c s)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hcM
    have hpow : 0 ≤ (1 + M) ^ s.card := pow_nonneg (by linarith) _
    set p := ∏ w ∈ s, (Polynomial.X - Polynomial.C w)
    have hprev : ‖t ^ s.card * (if i = 0 then 0 else p.coeff (i - 1))‖ ≤ (1 + M) ^ s.card := by
      split_ifs
      · simpa using hpow
      · exact ih hM' (i - 1)
    rw [Finset.prod_insert hc, artAlgC_coeff_X_sub_C_mul, Finset.card_insert_of_notMem hc]
    have hid : t ^ (s.card + 1) * ((if i = 0 then 0 else p.coeff (i - 1)) - c * p.coeff i) =
        t * (t ^ s.card * (if i = 0 then 0 else p.coeff (i - 1))) -
          (t * c) * (t ^ s.card * p.coeff i) := by ring
    rw [hid]
    calc _ ≤ ‖t * (t ^ s.card * (if i = 0 then 0 else p.coeff (i - 1)))‖ +
          ‖(t * c) * (t ^ s.card * p.coeff i)‖ := norm_sub_le _ _
      _ ≤ 1 * (1 + M) ^ s.card + M * (1 + M) ^ s.card := by
        rw [norm_mul t, norm_mul (t * c)]
        exact add_le_add (mul_le_mul ht hprev (norm_nonneg _) zero_le_one)
          (mul_le_mul hcM (ih hM' i) (norm_nonneg _) hM0)
      _ = (1 + M) ^ (s.card + 1) := by ring

/-! ## Removable singularities -/

/-- **Meromorphy from a bound.** If `f` is analytic on a punctured neighbourhood of `σ` and
`‖(z - σ)^N f(z)‖ ≤ C` there, then `f` is meromorphic at `σ`: `(z - σ)^N f` is bounded and
holomorphic near `σ`, so it extends holomorphically across `σ` (by Riemann's removable
singularity theorem), and `(z - σ)^{N+1} f(z) = (z - σ) g(z)` for this extension `g`. -/
theorem artAlgC_meromorphicAt_of_bound {f : ℂ → ℂ} {σ : ℂ} {N : ℕ} {C : ℝ}
    (hf : ∀ᶠ z in 𝓝[≠] σ, AnalyticAt ℂ f z)
    (hC : ∀ᶠ z in 𝓝[≠] σ, ‖(z - σ) ^ N * f z‖ ≤ C) : MeromorphicAt f σ := by
  set g : ℂ → ℂ := fun z ↦ (z - σ) ^ N * f z with hg
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hf.and hC))
  have hs : Metric.ball σ ε ∈ 𝓝 σ := Metric.ball_mem_nhds σ hε
  have hd : DifferentiableOn ℂ g (Metric.ball σ ε \ {σ}) := fun z hz ↦
    (((analyticAt_id.sub analyticAt_const).pow N).mul
      (hball hz.1 hz.2).1).differentiableAt.differentiableWithinAt
  have hb : BddAbove (norm ∘ g '' (Metric.ball σ ε \ {σ})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hball hz.1 hz.2).2
  have hu := (Complex.differentiableOn_update_limUnder_of_bddAbove hs hd hb).analyticAt hs
  refine ⟨N + 1, ?_⟩
  have heq : (fun z ↦ (z - σ) ^ (N + 1) • f z) =
      fun z ↦ (z - σ) * Function.update g σ (limUnder (𝓝[≠] σ) g) z := by
    funext z
    by_cases hz : z = σ
    · subst hz
      simp
    · rw [Function.update_of_ne hz, hg, smul_eq_mul, pow_succ]
      ring
  rw [heq]
  exact (analyticAt_id.sub analyticAt_const).mul hu

/-! ## Monic polynomials as `artAlgPoly` -/

/-- A monic polynomial `p` of degree `k` equals `artAlgPoly e z` when `e_i(z)` is its `i`-th
coefficient for `i < k`. -/
theorem artAlgC_poly_eq {k : ℕ} (e : Fin k → ℂ → ℂ) (z : ℂ) {p : ℂ[X]} (hp : p.Monic)
    (hk : p.natDegree = k) (he : ∀ i : Fin k, e i z = p.coeff i) : artAlgPoly e z = p := by
  conv_rhs => rw [hp.as_sum, hk]
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.C (p.coeff i) * Polynomial.X ^ i) k]
  simp only [artAlgPoly, artAlgCoeffPoly, he]

/-- `Π_{w ∈ s} (Y - w)` is monic of degree `#s`. -/
theorem artAlgC_prod_monic (s : Finset ℂ) :
    (∏ w ∈ s, (Polynomial.X - Polynomial.C w)).Monic ∧
      (∏ w ∈ s, (Polynomial.X - Polynomial.C w)).natDegree = s.card := by
  refine ⟨Polynomial.monic_prod_of_monic _ _ fun w _ ↦ Polynomial.monic_X_sub_C w, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ fun w _ ↦ Polynomial.monic_X_sub_C w]
  simp

/-! ## Good points and reachable roots -/

/-- A point is good iff all coefficients are analytic there and `P_z` has simple roots. -/
theorem artAlgC_good_iff {n : ℕ} (a : Fin n → ℂ → ℂ) {z : ℂ} :
    z ∉ artAlgBad a ↔ (∀ j, AnalyticAt ℂ (a j) z) ∧ (artAlgPoly a z).roots.Nodup := by
  simp only [artAlgBad, Set.mem_ofPred_eq, not_not]

/-- A reachable value is a root: if `w` is reachable from `s₀` at `z`, then `P_z(w) = 0`. -/
theorem artAlgC_reach_isRoot {n : ℕ} (a : Fin n → ℂ → ℂ) (s₀ : ℂ × ℝ × (ℂ → ℂ)) {z w : ℂ}
    (hw : w ∈ artAlgReach a s₀ z) : (artAlgPoly a z).IsRoot w := by
  obtain ⟨r, y, hs, rfl, -⟩ := hw
  exact hs.2.2.2 z (Metric.mem_closedBall_self hs.1.le)

/-- The roots reachable from `s₀` at `z` form a finite set (they are roots of `P_z ≠ 0`). -/
theorem artAlgC_reach_finite {n : ℕ} (a : Fin n → ℂ → ℂ) (s₀ : ℂ × ℝ × (ℂ → ℂ)) (z : ℂ) :
    (artAlgReach a s₀ z).Finite := by
  classical
  refine (artAlgPoly a z).roots.toFinset.finite_toSet.subset fun w hw ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset,
    Polynomial.mem_roots (artAlgPoly_monic a z).ne_zero]
  exact artAlgC_reach_isRoot a s₀ hw

/-- The finite set of the roots of `P_z` reachable from `s₀`. -/
def artAlgC_reachFinset {n : ℕ} (a : Fin n → ℂ → ℂ) (s₀ : ℂ × ℝ × (ℂ → ℂ)) (z : ℂ) :
    Finset ℂ :=
  (artAlgC_reach_finite a s₀ z).toFinset

/-- Membership in `artAlgC_reachFinset` is reachability. -/
theorem artAlgC_mem_reachFinset {n : ℕ} (a : Fin n → ℂ → ℂ) (s₀ : ℂ × ℝ × (ℂ → ℂ)) {z w : ℂ} :
    w ∈ artAlgC_reachFinset a s₀ z ↔ w ∈ artAlgReach a s₀ z :=
  Set.Finite.mem_toFinset _

/-- `e_i(z)`: the `i`-th coefficient of `Π (Y - w)` over the roots `w` reachable at `z`. -/
def artAlgC_reachCoeff {n : ℕ} (a : Fin n → ℂ → ℂ) (s₀ : ℂ × ℝ × (ℂ → ℂ)) (i : ℕ) (z : ℂ) :
    ℂ :=
  (∏ w ∈ artAlgC_reachFinset a s₀ z, (Polynomial.X - Polynomial.C w)).coeff i

end Ising3D
