import Ising.Shared.LowTemperature.PolymerExpansion.KP
import Ising.Shared.LowTemperature.PolymerExpansion.MayerCore
import Ising.Shared.LowTemperature.PolymerExpansion.KPClusterPinned
import Ising.Shared.LowTemperature.PolymerExpansion.KPClusterFormal

/-!
# The cluster-expansion theorem cited in the low-temperature section (audit entry KP, cited part)

Lines 1246-1255 of `manuscript/ising_obstructions_combined.tex` cite the cluster-expansion result
of Ueltschi (Theorem 1, Eqs. (3)-(4) of the reference `ueltschi`) in its hard-core specialisation:
if nonnegative sizes `a(γ)` obey `lt:eq:kp`, `Σ_{γ' ≁ γ} |w(γ')| e^{a(γ')} ≤ a(γ)`, then the
connected expansion of the logarithm converges absolutely and exponentiates to the partition
function, and its pinned-cluster bound gives `lt:eq:logbound`,
`|log Ξ| ≤ Σ_γ |w(γ)| e^{a(γ)}`.

It is stated here for the instance the paper uses: a finite set `Λ` of polymers (for every
finite box the polymer set is finite), a symmetric incompatibility relation that includes each
polymer with itself (pair factor `1 + η ∈ {0, 1}`), complex activities.

* `combQL_clusterTerm inc w Λ n = (1/n!) Σ_{γ ∈ Λⁿ} φ(γ_1, …, γ_n) ∏_i w(γ_i)`: the `n`-th term
  of the connected expansion; `combQL_clusterAbs` the same with `|φ|` and moduli;
  `combQL_pinnedAbs inc x Λ γ₁ n = (1/n!) Σ_{γ ∈ Λⁿ} |φ(γ₁, γ_1, …, γ_n)| ∏_i x(γ_i)`: the
  pinned sums (Eq. (4) of the reference reads `Σ_n pinnedAbs ≤ e^{a(γ₁)}`).
* `combQL_kp_cluster`: absolute convergence, exponentiation, the pinned bound and
  `lt:eq:logbound` for the sum of the expansion. Clauses 1, 3 and 4 are proved from first
  principles; clause 2 uses the formal Mayer identity `combQL_mayer_exp`
  (`CombQLMayerCore.lean`).

What the paper uses of this theorem (zero-freeness, a logarithm with the bound
`lt:eq:logbound`) is proved without the expansion in `CombQLKP.lean` (`combQL_kp_logbound`) and
applied to the contour gas in `CombQLCount.lean` (`combQL_contour_logbound`).

**Proof** (finite hard-core case; no tree-graph inequality, no sign alternation). Write
`x_γ = |w(γ)|`. First everything is transported to the finite type `{γ // γ ∈ Λ}`, on which the
relation is symmetric and reflexive (`combQL_kpc_sum_piFinset`, `combQL_kpc_ursell_subtype`,
`combQL_kpc_gasXi_subtype`, `combQL_kpc_kp_subtype`); there `combQL_kpc_cluster_univ_abs`
gives clauses 1, 3, 4 and `combQL_kpc_cluster_univ_exp` gives clause 2. Clauses 1, 3, 4 for `Λ`
form `combQL_kpc_cluster_abs`, which needs neither reflexivity nor `combQL_mayer_exp`.
1. *Pinned bound* (clause 3; Faris's inductive argument, `CombQLKPClusterPinned.lean`). With
   `p_n(γ₀) = Σ_{γ ∈ Λⁿ} |φ(γ₀, γ)| Π_i x(γ_i)`, removing `γ₀` and classifying by the component
   of the first other label (`combQL_kpc_conn_root`, `CombQLKPClusterRoot.lean`) gives
   `p_{m+1}(γ₀) ≤ Σ_{k ≤ m} C(m, k) (k + 1) c_k p_{m-k}(γ₀)`,
   `c_k = Σ_{γ' ≁ γ₀} x(γ') p_k(γ')` (`combQL_kpc_pin_rec`); a discrete Grönwall inequality
   (`combQL_kpc_gronwall`, `CombQLKPClusterGronwall.lean`) and induction on the truncation
   with the criterion give `Σ_{n ≤ N} p_n(γ₀)/n! ≤ e^{a(γ₀)}` (`combQL_kpc_pin_bound`).
2. *Absolute convergence and `lt:eq:logbound`* (clauses 1 and 4). Splitting off the first
   polymer, `clusterAbs (m + 1) = (1/(m+1)) Σ_p x(p) pinnedAbs(p, m)`
   (`combQL_kpc_clusterAbs_succ`), so the partial sums of the expansion with absolute values are
   at most `Σ_γ x_γ e^{a(γ)}`, and `‖clusterTerm n‖ ≤ clusterAbs n`.
3. *Exponentiation* (clause 2, `CombQLKPClusterFormal.lean`). On the line `z = t w` the formal
   identity `combQL_mayer_exp` says that the terms of the expansion are the coefficients of the
   formal logarithm of the polynomial `t ↦ Ξ(t w)`; by `combQL_kp_logbound` for the activities
   `t w`, `|t| ≤ 1`, all roots of this polynomial have modulus `> 1`, and
   `combD_hasSum_log_poly` (`CombAnisoDomainRoots.lean`) sums the formal logarithm at `t = 1`
   to a logarithm of `Ξ(w)`.
Checked numerically on small systems (`scratch_ql/check_kp.py`).
-/

set_option autoImplicit false

namespace Ising3D

variable {P : Type*}

/-- The `n`-th term of the connected (cluster) expansion of `log Ξ(Λ)`:
`(1/n!) Σ_{γ ∈ Λⁿ} φ(γ_1, …, γ_n) ∏_i w(γ_i)`. -/
noncomputable def combQL_clusterTerm (inc : P → P → Prop) (w : P → ℂ) (Λ : Finset P) (n : ℕ) :
    ℂ :=
  (1 / (n.factorial : ℂ)) * ∑ γ ∈ Fintype.piFinset (fun _ : Fin n ↦ Λ),
    (combQL_ursell inc γ : ℂ) * ∏ i, w (γ i)

/-- The `n`-th term of the cluster expansion with absolute values:
`(1/n!) Σ_{γ ∈ Λⁿ} |φ(γ_1, …, γ_n)| ∏_i x(γ_i)`. -/
noncomputable def combQL_clusterAbs (inc : P → P → Prop) (x : P → ℝ) (Λ : Finset P) (n : ℕ) :
    ℝ :=
  (1 / (n.factorial : ℝ)) * ∑ γ ∈ Fintype.piFinset (fun _ : Fin n ↦ Λ),
    |(combQL_ursell inc γ : ℝ)| * ∏ i, x (γ i)

/-- The pinned sums: `(1/n!) Σ_{γ ∈ Λⁿ} |φ(γ₁, γ_1, …, γ_n)| ∏_i x(γ_i)`, the first polymer
`γ₁` of the cluster being fixed and carrying no activity. -/
noncomputable def combQL_pinnedAbs (inc : P → P → Prop) (x : P → ℝ) (Λ : Finset P) (γ₁ : P)
    (n : ℕ) : ℝ :=
  (1 / (n.factorial : ℝ)) * ∑ γ ∈ Fintype.piFinset (fun _ : Fin n ↦ Λ),
    |(combQL_ursell inc (Fin.cons γ₁ γ : Fin (n + 1) → P) : ℝ)| * ∏ i, x (γ i)


/-! ### The case of a finite type of polymers -/

/-- The connected expansion with absolute values has no term `n = 0` (the Ursell function of
the empty tuple vanishes). -/
theorem combQL_kpc_clusterAbs_zero [Fintype P] (inc : P → P → Prop) (x : P → ℝ) :
    combQL_clusterAbs inc x Finset.univ 0 = 0 := by
  simp [combQL_clusterAbs, combQL_ursell_empty]

/-- Splitting off the first polymer of a cluster: the `(m+1)`-st term of the expansion with
absolute values is `(1/(m+1)) Σ_p x(p) · pinnedAbs(p, m)`. -/
theorem combQL_kpc_clusterAbs_succ [Fintype P] (inc : P → P → Prop) (x : P → ℝ) (m : ℕ) :
    combQL_clusterAbs inc x Finset.univ (m + 1) =
      (1 / ((m : ℝ) + 1)) * ∑ p, x p * combQL_pinnedAbs inc x Finset.univ p m := by
  unfold combQL_clusterAbs combQL_pinnedAbs
  simp only [Fintype.piFinset_univ]
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) ↦ P).sum_comp, Fintype.sum_prod_type,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hc : ∀ γ : Fin m → P, (Fin.consEquiv fun _ : Fin (m + 1) ↦ P) (p, γ) = Fin.cons p γ :=
    fun γ ↦ rfl
  simp only [hc, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

/-- For a symmetric incompatibility relation the pinned sums are the sums `p_n / n!` of
`CombQLKPClusterPinned.lean`. -/
theorem combQL_kpc_pinnedAbs_eq [Fintype P] {inc : P → P → Prop}
    (hs : ∀ p q, inc p q → inc q p) (x : P → ℝ) (γ₀ : P) (n : ℕ) :
    combQL_pinnedAbs inc x Finset.univ γ₀ n = combQL_kpc_pin inc x γ₀ n / n.factorial := by
  unfold combQL_pinnedAbs combQL_kpc_pin
  simp only [Fintype.piFinset_univ, combQL_kpc_ursell_eq hs]
  ring

/-- Each term of the connected expansion is bounded by the term with absolute values. -/
theorem combQL_kpc_norm_clusterTerm_le [Fintype P] (inc : P → P → Prop) (w : P → ℂ) (n : ℕ) :
    ‖combQL_clusterTerm inc w Finset.univ n‖ ≤
      combQL_clusterAbs inc (fun γ ↦ ‖w γ‖) Finset.univ n := by
  unfold combQL_clusterTerm combQL_clusterAbs
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (by positivity)
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [norm_mul, norm_prod, Complex.norm_intCast]

open Classical in
/-- **Absolute convergence, pinned bound and `lt:eq:logbound` for a finite type of polymers**
(all polymers form the polymer set; symmetric incompatibility relation, reflexivity is not
needed): clauses 1, 3 and 4 of `combQL_kp_cluster`. -/
theorem combQL_kpc_cluster_univ_abs [Fintype P] {inc : P → P → Prop} (w : P → ℂ) (a : P → ℝ)
    (hs : ∀ p q, inc p q → inc q p)
    (hkp : ∀ γ, ∑ γ' ∈ Finset.univ.filter (fun γ' ↦ inc γ γ'), ‖w γ'‖ * Real.exp (a γ') ≤
      a γ) :
    Summable (combQL_clusterAbs inc (fun γ ↦ ‖w γ‖) Finset.univ) ∧
      (∀ γ₁, Summable (combQL_pinnedAbs inc (fun γ ↦ ‖w γ‖) Finset.univ γ₁) ∧
        ∑' n : ℕ, combQL_pinnedAbs inc (fun γ ↦ ‖w γ‖) Finset.univ γ₁ n ≤ Real.exp (a γ₁)) ∧
      ‖∑' n : ℕ, combQL_clusterTerm inc w Finset.univ n‖ ≤ ∑ γ, ‖w γ‖ * Real.exp (a γ) := by
  have hx : ∀ p, 0 ≤ ‖w p‖ := fun p ↦ norm_nonneg _
  have hpin_nn : ∀ γ₁ n, 0 ≤ combQL_pinnedAbs inc (fun γ ↦ ‖w γ‖) Finset.univ γ₁ n := by
    intro γ₁ n
    rw [combQL_kpc_pinnedAbs_eq hs]
    exact div_nonneg (combQL_kpc_pin_nonneg inc hx γ₁ n) (Nat.cast_nonneg _)
  have hpin_le : ∀ γ₁ N, ∑ n ∈ Finset.range N,
      combQL_pinnedAbs inc (fun γ ↦ ‖w γ‖) Finset.univ γ₁ n ≤ Real.exp (a γ₁) := by
    intro γ₁ N
    calc ∑ n ∈ Finset.range N, combQL_pinnedAbs inc (fun γ ↦ ‖w γ‖) Finset.univ γ₁ n ≤
          ∑ n ∈ Finset.range (N + 1),
            combQL_pinnedAbs inc (fun γ ↦ ‖w γ‖) Finset.univ γ₁ n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
            fun n _ _ ↦ hpin_nn γ₁ n
      _ = ∑ n ∈ Finset.range (N + 1),
            combQL_kpc_pin inc (fun γ ↦ ‖w γ‖) γ₁ n / n.factorial :=
          Finset.sum_congr rfl fun n _ ↦ combQL_kpc_pinnedAbs_eq hs _ γ₁ n
      _ ≤ Real.exp (a γ₁) := combQL_kpc_pin_bound inc hx a hkp N γ₁
  have habs_nn : ∀ n, 0 ≤ combQL_clusterAbs inc (fun γ ↦ ‖w γ‖) Finset.univ n := fun n ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun γ _ ↦
      mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ ↦ hx _))
  have habs_le : ∀ N, ∑ n ∈ Finset.range N, combQL_clusterAbs inc (fun γ ↦ ‖w γ‖)
      Finset.univ n ≤ ∑ γ, ‖w γ‖ * Real.exp (a γ) := by
    intro N
    rcases N with _ | N
    · rw [Finset.sum_range_zero]
      exact Finset.sum_nonneg fun γ _ ↦ mul_nonneg (hx γ) (Real.exp_pos _).le
    rw [Finset.sum_range_succ', combQL_kpc_clusterAbs_zero, add_zero]
    calc ∑ m ∈ Finset.range N, combQL_clusterAbs inc (fun γ ↦ ‖w γ‖) Finset.univ (m + 1) =
          ∑ m ∈ Finset.range N, (1 / ((m : ℝ) + 1)) *
            ∑ p, ‖w p‖ * combQL_pinnedAbs inc (fun γ ↦ ‖w γ‖) Finset.univ p m :=
          Finset.sum_congr rfl fun m _ ↦ combQL_kpc_clusterAbs_succ inc _ m
      _ ≤ ∑ m ∈ Finset.range N,
            ∑ p, ‖w p‖ * combQL_pinnedAbs inc (fun γ ↦ ‖w γ‖) Finset.univ p m := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hS : 0 ≤ ∑ p, ‖w p‖ * combQL_pinnedAbs inc (fun γ ↦ ‖w γ‖) Finset.univ p m :=
            Finset.sum_nonneg fun p _ ↦ mul_nonneg (hx p) (hpin_nn p m)
          have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
          exact mul_le_of_le_one_left hS h1
      _ = ∑ p, ‖w p‖ * ∑ m ∈ Finset.range N,
            combQL_pinnedAbs inc (fun γ ↦ ‖w γ‖) Finset.univ p m := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ γ, ‖w γ‖ * Real.exp (a γ) :=
          Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hpin_le p N) (hx p)
  have habs_sum := summable_of_sum_range_le habs_nn habs_le
  have hnorm_sum : Summable fun n ↦ ‖combQL_clusterTerm inc w Finset.univ n‖ :=
    habs_sum.of_nonneg_of_le (fun n ↦ norm_nonneg _) (combQL_kpc_norm_clusterTerm_le inc w)
  refine ⟨habs_sum, fun γ₁ ↦ ⟨summable_of_sum_range_le (hpin_nn γ₁) (hpin_le γ₁),
    Real.tsum_le_of_sum_range_le (hpin_nn γ₁) (hpin_le γ₁)⟩, ?_⟩
  calc ‖∑' n : ℕ, combQL_clusterTerm inc w Finset.univ n‖ ≤
        ∑' n : ℕ, ‖combQL_clusterTerm inc w Finset.univ n‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, combQL_clusterAbs inc (fun γ ↦ ‖w γ‖) Finset.univ n :=
        hnorm_sum.tsum_le_tsum (combQL_kpc_norm_clusterTerm_le inc w) habs_sum
    _ ≤ _ := Real.tsum_le_of_sum_range_le habs_nn habs_le

open Classical in
/-- **Exponentiation of the connected expansion for a finite type of polymers** (clause 2 of
`combQL_kp_cluster`; symmetric, reflexive incompatibility relation). Rests on the formal Mayer
identity `combQL_mayer_exp`. -/
theorem combQL_kpc_cluster_univ_exp [Fintype P] {inc : P → P → Prop} (w : P → ℂ) (a : P → ℝ)
    (hs : ∀ p q, inc p q → inc q p) (hr : ∀ p, inc p p)
    (hkp : ∀ γ, ∑ γ' ∈ Finset.univ.filter (fun γ' ↦ inc γ γ'), ‖w γ'‖ * Real.exp (a γ') ≤
      a γ) :
    Complex.exp (∑' n : ℕ, combQL_clusterTerm inc w Finset.univ n) =
      combQL_gasXi inc w Finset.univ := by
  have hzf : ∀ t : ℂ, ‖t‖ ≤ 1 → combQL_gasXi inc (fun γ ↦ t * w γ) Finset.univ ≠ 0 := by
    intro t ht
    refine (combQL_kp_logbound (fun γ ↦ t * w γ) a Finset.univ (fun γ _ γ' _ h ↦ hs γ γ' h)
      (fun γ _ ↦ hr γ) fun γ _ ↦ le_trans (Finset.sum_le_sum fun γ' _ ↦ ?_) (hkp γ)).1
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) ht)
      (Real.exp_pos _).le
  obtain ⟨ℓ, hℓ, hexp⟩ := combQL_kpc_exp_hasSum hs hr w hzf
  have htsum : ∑' n : ℕ, combQL_clusterTerm inc w Finset.univ n = ℓ := hℓ.tsum_eq
  rw [htsum]
  exact hexp

/-! ### Reduction of a finite polymer set to the type of its members -/

/-- A sum over the `n`-tuples of members of `Λ` is a sum over the `n`-tuples of the subtype. -/
theorem combQL_kpc_sum_piFinset {M : Type*} [AddCommMonoid M] (Λ : Finset P) (n : ℕ)
    (F : (Fin n → P) → M) :
    ∑ γ ∈ Fintype.piFinset (fun _ : Fin n ↦ Λ), F γ =
      ∑ γ ∈ Fintype.piFinset (fun _ : Fin n ↦ (Finset.univ : Finset Λ)),
        F (fun i ↦ (γ i : P)) := by
  rw [Fintype.piFinset_univ]
  symm
  refine Finset.sum_bij (fun γ _ ↦ fun i ↦ (γ i : P)) ?_ ?_ ?_ ?_
  · intro γ _
    exact Fintype.mem_piFinset.mpr fun i ↦ (γ i).2
  · intro γ _ γ' _ h
    funext i
    exact Subtype.ext (congrFun h i)
  · intro γ hγ
    exact ⟨fun i ↦ ⟨γ i, Fintype.mem_piFinset.mp hγ i⟩, Finset.mem_univ _, rfl⟩
  · intro γ _
    rfl

/-- The Ursell function of a tuple of members of `Λ` is that of the tuple in the subtype. -/
theorem combQL_kpc_ursell_subtype (inc : P → P → Prop) {Λ : Finset P} {n : ℕ}
    (γ : Fin n → Λ) :
    combQL_ursell inc (fun i ↦ (γ i : P)) = combQL_ursell (fun p q : Λ ↦ inc p q) γ := by
  unfold combQL_ursell
  rfl

/-- The partition function of `Λ` is that of the type of its members. -/
theorem combQL_kpc_gasXi_subtype {R : Type*} [CommSemiring R] (inc : P → P → Prop) (w : P → R)
    (Λ : Finset P) :
    combQL_gasXi inc w Λ =
      combQL_gasXi (fun p q : Λ ↦ inc p q) (fun p ↦ w p) Finset.univ := by
  classical
  unfold combQL_gasXi
  symm
  refine Finset.sum_nbij' (fun F ↦ F.map (Function.Embedding.subtype _))
    (fun F ↦ F.subtype (· ∈ Λ)) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    obtain ⟨-, h2⟩ := combQL_mem_gasFam.mp hF
    refine combQL_mem_gasFam.mpr ⟨fun γ hγ ↦ ?_, fun γ hγ γ' hγ' hne ↦ ?_⟩
    · obtain ⟨γ, -, rfl⟩ := Finset.mem_map.mp hγ
      exact γ.2
    · obtain ⟨δ, hδ, rfl⟩ := Finset.mem_map.mp hγ
      obtain ⟨δ', hδ', rfl⟩ := Finset.mem_map.mp hγ'
      exact h2 δ hδ δ' hδ' fun h ↦ hne (h ▸ rfl)
  · intro F hF
    obtain ⟨-, h2⟩ := combQL_mem_gasFam.mp hF
    exact combQL_mem_gasFam.mpr ⟨Finset.subset_univ _, fun γ hγ γ' hγ' hne ↦
      h2 γ (Finset.mem_subtype.mp hγ) γ' (Finset.mem_subtype.mp hγ')
        fun h ↦ hne (Subtype.ext h)⟩
  · intro F _
    ext γ
    simp
  · intro F hF
    exact Finset.subtype_map_of_mem fun γ hγ ↦ (combQL_mem_gasFam.mp hF).1 hγ
  · intro F _
    rw [Finset.prod_map]
    rfl

/-- The terms of the connected expansion of `Λ` are those of the type of its members. -/
theorem combQL_kpc_clusterTerm_subtype (inc : P → P → Prop) (w : P → ℂ) (Λ : Finset P) :
    combQL_clusterTerm inc w Λ =
      combQL_clusterTerm (fun p q : Λ ↦ inc p q) (fun γ ↦ w γ) Finset.univ := by
  funext n
  unfold combQL_clusterTerm
  rw [combQL_kpc_sum_piFinset]
  simp only [combQL_kpc_ursell_subtype]

/-- The terms with absolute values of `Λ` are those of the type of its members. -/
theorem combQL_kpc_clusterAbs_subtype (inc : P → P → Prop) (x : P → ℝ) (Λ : Finset P) :
    combQL_clusterAbs inc x Λ =
      combQL_clusterAbs (fun p q : Λ ↦ inc p q) (fun γ ↦ x γ) Finset.univ := by
  funext n
  unfold combQL_clusterAbs
  rw [combQL_kpc_sum_piFinset]
  simp only [combQL_kpc_ursell_subtype]

/-- The pinned sums of `Λ` at a member `γ₁` are those of the type of its members. -/
theorem combQL_kpc_pinnedAbs_subtype (inc : P → P → Prop) (x : P → ℝ) (Λ : Finset P) {γ₁ : P}
    (h : γ₁ ∈ Λ) :
    combQL_pinnedAbs inc x Λ γ₁ =
      combQL_pinnedAbs (fun p q : Λ ↦ inc p q) (fun γ ↦ x γ) Finset.univ ⟨γ₁, h⟩ := by
  funext n
  unfold combQL_pinnedAbs
  rw [combQL_kpc_sum_piFinset]
  have hcons : ∀ γ : Fin n → Λ, (Fin.cons γ₁ (fun i ↦ (γ i : P)) : Fin (n + 1) → P) =
      fun i ↦ ((Fin.cons ⟨γ₁, h⟩ γ : Fin (n + 1) → Λ) i : P) := by
    intro γ
    funext i
    exact Fin.cases rfl (fun j ↦ rfl) i
  simp only [hcons, combQL_kpc_ursell_subtype]

open Classical in
/-- The criterion `lt:eq:kp` on `Λ` is the criterion on the type of its members. -/
theorem combQL_kpc_kp_subtype {inc : P → P → Prop} (w : P → ℂ) (a : P → ℝ) (Λ : Finset P)
    (hkp : ∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (fun γ' ↦ inc γ γ'), ‖w γ'‖ * Real.exp (a γ') ≤ a γ)
    (γ : Λ) :
    ∑ γ' ∈ Finset.univ.filter (fun γ' : Λ ↦ inc γ γ'), ‖w γ'‖ * Real.exp (a γ') ≤ a γ := by
  have hmap : (Finset.univ.filter (fun γ' : Λ ↦ inc γ γ')).map (Function.Embedding.subtype _) =
      Λ.filter (fun γ' ↦ inc γ γ') := by
    ext γ'
    simp [and_comm]
  refine le_of_eq_of_le ?_ (hkp γ γ.2)
  rw [← hmap, Finset.sum_map]
  rfl

open Classical in
/-- **Clauses 1, 3 and 4 of the cluster-expansion theorem** (absolute convergence, the
pinned-cluster bound and `lt:eq:logbound` for the sum of the expansion), for a finite polymer
set with a symmetric incompatibility relation; reflexivity is not needed. -/
theorem combQL_kpc_cluster_abs {inc : P → P → Prop} (w : P → ℂ) (a : P → ℝ) (Λ : Finset P)
    (hs : ∀ γ ∈ Λ, ∀ γ' ∈ Λ, inc γ γ' → inc γ' γ)
    (hkp : ∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (fun γ' ↦ inc γ γ'), ‖w γ'‖ * Real.exp (a γ') ≤ a γ) :
    Summable (combQL_clusterAbs inc (fun γ ↦ ‖w γ‖) Λ) ∧
      (∀ γ₁ ∈ Λ, Summable (combQL_pinnedAbs inc (fun γ ↦ ‖w γ‖) Λ γ₁) ∧
        ∑' n : ℕ, combQL_pinnedAbs inc (fun γ ↦ ‖w γ‖) Λ γ₁ n ≤ Real.exp (a γ₁)) ∧
      ‖∑' n : ℕ, combQL_clusterTerm inc w Λ n‖ ≤ ∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ) := by
  obtain ⟨h1, h3, h4⟩ := combQL_kpc_cluster_univ_abs (P := Λ) (inc := fun p q : Λ ↦ inc p q)
    (fun γ ↦ w γ) (fun γ ↦ a γ) (fun p q h ↦ hs p p.2 q q.2 h) (combQL_kpc_kp_subtype w a Λ hkp)
  refine ⟨?_, fun γ₁ hγ₁ ↦ ?_, ?_⟩
  · rw [combQL_kpc_clusterAbs_subtype]
    exact h1
  · rw [combQL_kpc_pinnedAbs_subtype inc _ Λ hγ₁]
    exact h3 ⟨γ₁, hγ₁⟩
  · rw [combQL_kpc_clusterTerm_subtype, ← Finset.sum_coe_sort Λ]
    exact h4

open Classical in
/-- **The cluster-expansion theorem, hard-core case, finite polymer set** (Ueltschi, Theorem 1,
as cited at l.1246-1255). Under the criterion `lt:eq:kp` on `Λ`:
1. the connected expansion of the logarithm converges absolutely;
2. it exponentiates to the partition function `Ξ(Λ)`;
3. the pinned-cluster bound `Σ_n (1/n!) Σ_{γ ∈ Λⁿ} |φ(γ₁, γ)| ∏_i |w(γ_i)| ≤ e^{a(γ₁)}` holds
   for every `γ₁ ∈ Λ`;
4. the sum of the expansion satisfies `lt:eq:logbound`. -/
theorem combQL_kp_cluster {inc : P → P → Prop} (w : P → ℂ) (a : P → ℝ) (Λ : Finset P)
    (hs : ∀ γ ∈ Λ, ∀ γ' ∈ Λ, inc γ γ' → inc γ' γ) (hr : ∀ γ ∈ Λ, inc γ γ)
    (hkp : ∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (fun γ' ↦ inc γ γ'), ‖w γ'‖ * Real.exp (a γ') ≤ a γ) :
    Summable (combQL_clusterAbs inc (fun γ ↦ ‖w γ‖) Λ) ∧
      Complex.exp (∑' n : ℕ, combQL_clusterTerm inc w Λ n) = combQL_gasXi inc w Λ ∧
      (∀ γ₁ ∈ Λ, Summable (combQL_pinnedAbs inc (fun γ ↦ ‖w γ‖) Λ γ₁) ∧
        ∑' n : ℕ, combQL_pinnedAbs inc (fun γ ↦ ‖w γ‖) Λ γ₁ n ≤ Real.exp (a γ₁)) ∧
      ‖∑' n : ℕ, combQL_clusterTerm inc w Λ n‖ ≤ ∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ) := by
  obtain ⟨h1, h3, h4⟩ := combQL_kpc_cluster_abs w a Λ hs hkp
  refine ⟨h1, ?_, h3, h4⟩
  rw [combQL_kpc_clusterTerm_subtype, combQL_kpc_gasXi_subtype inc w Λ]
  exact combQL_kpc_cluster_univ_exp (P := Λ) (inc := fun p q : Λ ↦ inc p q) (fun γ ↦ w γ)
    (fun γ ↦ a γ) (fun p q h ↦ hs p p.2 q q.2 h) (fun p ↦ hr p p.2)
    (combQL_kpc_kp_subtype w a Λ hkp)

end Ising3D
