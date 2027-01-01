import Ising.Shared.Pressure.Curvature.Orient

/-!
# θ-curvature: the high-temperature identity and the activity coordinates

* `curvTheta_ht`: for a region `Λ` of a lattice with unit steps `e d`, the zero-field partition
  function is `Z_Λ(K) = 2^{|Λ|} ∏_b cosh K_{d(b)} · Σ_{E even} ∏_{b ∈ E} tanh K_{d(b)}` (the
  argument of `partitionFn_zero_eq_htPolynomial`, for a general lattice; it is used for the
  tori `(ℤ/L)³`).
* `curvTheta_tanh_K`: `tanh K_d(θ) = e^{θ_d / 2}` for `θ_d < 0`, so that
  `∏_{b ∈ E} tanh K_{d(b)}(θ) = exp ℓ_u(E)` with `u_b = θ_{d(b)} / 2` (`curvTheta_prod_tanh`).
* `curvTheta_line`: along the line `θ + t a` the edge weights are `u + t v`.
* Calculus along lines: `curvTheta_iteratedDeriv_line`, `curvTheta_line_convex`.
-/

open Filter Topology

namespace Ising3D

noncomputable section

section HT

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {e : Fin 3 → G}

/-- Regrouping the bond product of spins by sites, on a lattice without loops. -/
theorem curvTheta_prod_bond_spins (he0 : ∀ a, e a ≠ 0) (Λ : Finset G)
    (E : Finset (G × Fin 3)) (hE : E ⊆ curvTheta_bonds e Λ) (S : Finset G) :
    ∏ b ∈ E, (spin S b.1 * spin S (b.1 + e b.2)) = ∏ x ∈ Λ, spin S x ^ curvTheta_deg e E x := by
  have key : ∀ x : G, spin S x ^ curvTheta_deg e E x =
      ∏ b ∈ E, ((if b.1 = x then spin S x else 1) *
        (if b.1 + e b.2 = x then spin S x else 1)) := by
    intro x
    rw [curvTheta_deg, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    by_cases h1 : b.1 = x
    · subst h1
      simp [curvTheta_add_ne he0]
    · by_cases h2 : b.1 + e b.2 = x <;> simp [h1, h2]
  simp_rw [key]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun b hb ↦ ?_
  have hb' := curvTheta_mem_bonds.1 (hE hb)
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.prod_ite_eq]
  simp [hb'.1, hb'.2]

omit [AddCommGroup G] in
/-- Summing a product of spin powers over all configurations of `Λ`. -/
theorem curvTheta_sum_spin_pow (Λ : Finset G) (n : G → ℕ) :
    ∑ S ∈ Λ.powerset, ∏ x ∈ Λ, spin S x ^ n x =
      if ∀ x ∈ Λ, Even (n x) then 2 ^ Λ.card else 0 := by
  have h1 : ∑ S ∈ Λ.powerset, ∏ x ∈ Λ, spin S x ^ n x = ∏ x ∈ Λ, ((-1 : ℝ) ^ n x + 1) := by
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
  · have h2 : ∀ x ∈ Λ, (-1 : ℝ) ^ n x + 1 = 2 := fun x hx ↦ by
      rw [(h x hx).neg_one_pow]
      norm_num
    rw [Finset.prod_congr rfl h2, Finset.prod_const]
  · push Not at h
    obtain ⟨x, hx, hodd⟩ := h
    exact Finset.prod_eq_zero hx (by rw [hodd.neg_one_pow]; norm_num)

/-- **High-temperature identity** on a lattice region:
`Σ_σ exp(Σ_b K_{d(b)} σ_x σ_y) = 2^{|Λ|} ∏_b cosh K_{d(b)} · Σ_{E even} ∏_{b ∈ E} tanh K_{d(b)}`. -/
theorem curvTheta_ht (he0 : ∀ a, e a ≠ 0) (Λ : Finset G) (K : Fin 3 → ℝ) :
    ∑ S ∈ Λ.powerset, Real.exp (∑ b ∈ curvTheta_bonds e Λ,
        K b.2 * spin S b.1 * spin S (b.1 + e b.2)) =
      2 ^ Λ.card * (∏ b ∈ curvTheta_bonds e Λ, Real.cosh (K b.2)) *
        ∑ E ∈ curvTheta_even e Λ, ∏ b ∈ E, Real.tanh (K b.2) := by
  have hB : ∀ S : Finset G, Real.exp (∑ b ∈ curvTheta_bonds e Λ,
      K b.2 * spin S b.1 * spin S (b.1 + e b.2)) =
      (∏ b ∈ curvTheta_bonds e Λ, Real.cosh (K b.2)) *
        ∑ E ∈ (curvTheta_bonds e Λ).powerset,
          ∏ b ∈ E, (Real.tanh (K b.2) * (spin S b.1 * spin S (b.1 + e b.2))) := by
    intro S
    rw [Real.exp_sum, ← Finset.prod_one_add, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [mul_assoc, exp_mul_sign]
    rcases spin_eq_one_or_neg_one S b.1 with h1 | h1 <;>
      rcases spin_eq_one_or_neg_one S (b.1 + e b.2) with h2 | h2 <;> simp [h1, h2]
  have hE : ∀ E ∈ (curvTheta_bonds e Λ).powerset, ∑ S ∈ Λ.powerset,
      ∏ b ∈ E, (Real.tanh (K b.2) * (spin S b.1 * spin S (b.1 + e b.2))) =
        if ∀ x ∈ Λ, Even (curvTheta_deg e E x) then 2 ^ Λ.card * ∏ b ∈ E, Real.tanh (K b.2)
        else 0 := by
    intro E hE
    rw [Finset.mem_powerset] at hE
    have hS : ∀ S : Finset G,
        ∏ b ∈ E, (Real.tanh (K b.2) * (spin S b.1 * spin S (b.1 + e b.2))) =
          (∏ b ∈ E, Real.tanh (K b.2)) * ∏ x ∈ Λ, spin S x ^ curvTheta_deg e E x := fun S ↦ by
      rw [Finset.prod_mul_distrib, curvTheta_prod_bond_spins he0 Λ E hE]
    simp_rw [hS, ← Finset.mul_sum, curvTheta_sum_spin_pow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun S _ ↦ hB S, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_congr rfl hE, ← Finset.sum_filter, ← Finset.mul_sum, curvTheta_even]
  ring

end HT

/-! ### Activity coordinates -/

/-- `tanh K_d(θ) = e^{θ_d / 2}` on the orthant `θ_d < 0`. -/
theorem curvTheta_tanh_K {θ : Fin 3 → ℝ} {d : Fin 3} (hθ : θ d < 0) :
    Real.tanh (curvTheta_K θ d) = Real.exp (θ d / 2) := by
  unfold curvTheta_K
  refine Real.tanh_artanh ⟨by linarith [Real.exp_pos (θ d / 2)], ?_⟩
  exact Real.exp_lt_one_iff.2 (by linarith)

/-- `cosh K_d(θ) > 0`. -/
theorem curvTheta_cosh_K_pos (θ : Fin 3 → ℝ) (d : Fin 3) : 0 < Real.cosh (curvTheta_K θ d) :=
  Real.cosh_pos _

/-- On the orthant, the high-temperature weight of an edge set is `exp ℓ_u` with
`u_b = θ_{d(b)} / 2`. -/
theorem curvTheta_prod_tanh {α : Type*} {θ : Fin 3 → ℝ} (hθ : ∀ d, θ d < 0)
    (E : Finset (α × Fin 3)) :
    ∏ b ∈ E, Real.tanh (curvTheta_K θ b.2) = Real.exp (curvTheta_ell (fun b ↦ θ b.2 / 2) E) := by
  rw [curvTheta_ell, Real.exp_sum]
  exact Finset.prod_congr rfl fun b _ ↦ curvTheta_tanh_K (hθ b.2)

/-- Along the line `θ + t a` the edge weights are `u + t v`. -/
theorem curvTheta_line {α : Type*} (θ a : Fin 3 → ℝ) (t : ℝ) :
    (fun b : α × Fin 3 ↦ (θ + t • a) b.2 / 2) =
      (fun b : α × Fin 3 ↦ θ b.2 / 2) + t • (fun b : α × Fin 3 ↦ a b.2 / 2) := by
  funext b
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The open orthant contains a neighbourhood of each point of a line through it. -/
theorem curvTheta_eventually_neg {θ : Fin 3 → ℝ} (hθ : ∀ d, θ d < 0) (a : Fin 3 → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ d, (θ + t • a) d < 0 := by
  rw [Filter.eventually_all]
  intro d
  have hc : Tendsto (fun t : ℝ ↦ θ d + t * a d) (𝓝 0) (𝓝 (θ d + 0 * a d)) :=
    (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
  rw [zero_mul, add_zero] at hc
  filter_upwards [hc.eventually_lt_const (hθ d)] with t ht
  simpa using ht

/-! ### Calculus along lines -/

section Line

variable {α : Type*}

/-- The second derivative of `s ↦ c⁻¹ log Z(u + s v)` is `Var(ℓ_v) / c`. -/
theorem curvTheta_iteratedDeriv_line {𝒜 : Finset (Finset α)} (h : 𝒜.Nonempty) (u v : α → ℝ)
    (c s : ℝ) :
    iteratedDeriv 2 (fun y ↦ Real.log (curvTheta_Z 𝒜 (u + y • v)) / c) s =
      curvTheta_var 𝒜 (u + s • v) v / c := by
  have h1 : deriv (fun y ↦ Real.log (curvTheta_Z 𝒜 (u + y • v)) / c) =
      fun y ↦ curvTheta_avg 𝒜 (u + y • v) (curvTheta_ell v) / c :=
    funext fun y ↦ ((curvTheta_hasDerivAt_logZ h u v y).div_const c).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  exact ((curvTheta_hasDerivAt_avg h u v s).div_const c).deriv

/-- **Finite-volume convexity along a segment.** If `Var_{u + t v}(ℓ_v) / c + g''(t) ≥ 0` on
`(0, T)`, then `t ↦ c⁻¹ log Z(u + t v) + g(t)` is convex on `[0, T]`. -/
theorem curvTheta_line_convex {𝒜 : Finset (Finset α)} (h : 𝒜.Nonempty) (u v : α → ℝ)
    {c T : ℝ} {g g' g'' : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T))
    (hg' : ∀ t ∈ Set.Ioo 0 T, HasDerivAt g (g' t) t)
    (hg'' : ∀ t ∈ Set.Ioo 0 T, HasDerivAt g' (g'' t) t)
    (hb : ∀ t ∈ Set.Ioo 0 T, 0 ≤ curvTheta_var 𝒜 (u + t • v) v / c + g'' t) :
    ConvexOn ℝ (Set.Icc 0 T) fun t ↦ Real.log (curvTheta_Z 𝒜 (u + t • v)) / c + g t := by
  have hd1 : ∀ t : ℝ, HasDerivAt (fun y ↦ Real.log (curvTheta_Z 𝒜 (u + y • v)) / c)
      (curvTheta_avg 𝒜 (u + t • v) (curvTheta_ell v) / c) t := fun t ↦
    (curvTheta_hasDerivAt_logZ h u v t).div_const c
  have hd2 : ∀ t : ℝ, HasDerivAt (fun y ↦ curvTheta_avg 𝒜 (u + y • v) (curvTheta_ell v) / c)
      (curvTheta_var 𝒜 (u + t • v) v / c) t := fun t ↦
    (curvTheta_hasDerivAt_avg h u v t).div_const c
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 T)
    (f' := fun t ↦ curvTheta_avg 𝒜 (u + t • v) (curvTheta_ell v) / c + g' t)
    (f'' := fun t ↦ curvTheta_var 𝒜 (u + t • v) v / c + g'' t)
    (((continuous_iff_continuousAt.2 fun t ↦ (hd1 t).continuousAt).continuousOn).add hg)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Icc] at ht
    exact ((hd1 t).add (hg' t ht)).hasDerivWithinAt
  · rw [interior_Icc] at ht
    exact ((hd2 t).add (hg'' t ht)).hasDerivWithinAt
  · rw [interior_Icc] at ht
    exact hb t ht

end Line

/-- A pointwise limit, along a nontrivial filter, of functions that are eventually convex on a
convex set is convex there. -/
theorem curvTheta_convexOn_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {s : Set ℝ}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (hs : Convex ℝ s) (hF : ∀ᶠ i in l, ConvexOn ℝ s (F i))
    (h : ∀ x ∈ s, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) : ConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  exact le_of_tendsto_of_tendsto (h _ (hs hx hy ha hb hab))
    (((h x hx).const_smul a).add ((h y hy).const_smul b))
    (hF.mono fun i hi ↦ hi.2 hx hy ha hb hab)

end

end Ising3D
