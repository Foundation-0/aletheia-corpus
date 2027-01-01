import Ising.Shared.Criticality.InfraredBounds.Gaussian

/-!
# Infrared bound, stage IR-F: the infrared bound in flow form

* `infra_sym2_bound` (generic graph): if `Z(f) ≤ Z(0)` for every edge field `f` (Gaussian
  domination), then for every edge field `f`
  `β ⟨(Σ_{xy ∈ E} (σ_x - σ_y) f'_{xy})²⟩ ≤ Σ_{xy ∈ E} f'_{xy}²`
  (second order expansion of Gaussian domination at `f = 0`).
* `infra_flow_bound` (torus, `L` even, `L ≥ 3`): for every flow `g`,
  `β ⟨(Σ_x σ_x (div g)(x))²⟩ ≤ Σ_{x,i} g(x,i)²` — the infrared bound in Thomson (flow) form:
  no inverse Laplacian and no Fourier analysis are needed.
-/

open Filter Topology

namespace Ising3D

noncomputable section

/-- `cosh r ≥ 1 + r²/2`. -/
theorem infra_one_add_sq_le_cosh (r : ℝ) : 1 + r ^ 2 / 2 ≤ Real.cosh r := by
  have h := Real.hasSum_cosh r
  have := sum_le_hasSum (Finset.range 2)
    (fun i _ ↦ div_nonneg ((even_two_mul i).pow_nonneg r) (by positivity)) h
  simpa [Finset.sum_range_succ] using this

/-- `e^u - 1 ≤ u e^u` for every real `u`. -/
theorem infra_exp_sub_one_le (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h := Real.add_one_le_exp (-u)
  have h2 : (-u + 1) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
    mul_le_mul_of_nonneg_right h (Real.exp_pos u).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

/-- **Gaussian domination ⇒ infrared bound for edge fields** (generic graph). If
`Z(f) ≤ Z(0)` for every edge field `f`, then for `β > 0` and every edge field `f`,
`β ⟨X_f²⟩ ≤ Q(f)` with `X_f(σ) = Σ_{xy ∈ E} (σ_x - σ_y) f'_{xy}`, `Q(f) = Σ_{xy ∈ E} f'_{xy}²`.

Proof: `Z(tf)/Z(0) = e^{-(β/2) t² Q} ⟨e^{-β t X}⟩`, so `⟨cosh (β t X)⟩ ≤ e^{β t² Q / 2}`; with
`cosh y ≥ 1 + y²/2` and `e^u - 1 ≤ u e^u`, `β ⟨X²⟩ ≤ Q e^{β t² Q / 2}` for `t > 0`; let
`t → 0`. -/
theorem infra_sym2_bound {V : Type*} [DecidableEq V] (Vs : Finset V) (E : Finset (Sym2 V))
    {β : ℝ} (hβ : 0 < β) (hGD : ∀ f : V → V → ℝ, infraZ Vs E β f ≤ infraZ Vs E β 0)
    (f : V → V → ℝ) :
    β * graphGibbs Vs E (fun _ ↦ β) (fun S ↦ (∑ e ∈ E, infraLin f S e) ^ 2) ≤
      ∑ e ∈ E, infraQuad f e := by
  set W : Finset V → ℝ := fun S ↦ Real.exp (∑ e ∈ E, β * pairSpin S e) with hW
  set X : Finset V → ℝ := fun S ↦ ∑ e ∈ E, infraLin f S e with hX
  set Q : ℝ := ∑ e ∈ E, infraQuad f e with hQ
  set Z₀ : ℝ := ∑ S ∈ Vs.powerset, W S with hZ₀
  have hZ₀pos : 0 < Z₀ :=
    Finset.sum_pos (fun S _ ↦ Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset Vs⟩
  -- the partition function of the field `t f`
  have hZ : ∀ t : ℝ, infraZ Vs E β (fun x y ↦ t * f x y) =
      Real.exp (-β * E.card) * Real.exp (-(β / 2) * t ^ 2 * Q) *
        ∑ S ∈ Vs.powerset, W S * Real.exp (-β * t * X S) := by
    intro t
    rw [infraZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hsum : ∑ e ∈ E, infraTerm (fun x y ↦ t * f x y) S e =
        2 * E.card - 2 * ∑ e ∈ E, pairSpin S e + 2 * t * X S + t ^ 2 * Q := by
      calc ∑ e ∈ E, infraTerm (fun x y ↦ t * f x y) S e
          = ∑ e ∈ E, (2 - 2 * pairSpin S e + 2 * (t * infraLin f S e) +
              t ^ 2 * infraQuad f e) :=
            Finset.sum_congr rfl fun e _ ↦ by
              rw [infraTerm_eq, infraLin_smul, infraQuad_smul]
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum]
          ring
    have hWS : W S = Real.exp (∑ e ∈ E, β * pairSpin S e) := rfl
    rw [hsum, hWS, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [← Finset.mul_sum]
    ring
  -- the zero field
  have hZ0 : infraZ Vs E β 0 = Real.exp (-β * E.card) * Z₀ := by
    have h0 : (0 : V → V → ℝ) = fun x y ↦ (0 : ℝ) * f x y := by
      funext x y
      simp
    rw [h0, hZ 0]
    simp [hZ₀]
  -- Gaussian domination for `t f`
  have h1 : ∀ t : ℝ, ∑ S ∈ Vs.powerset, W S * Real.exp (-β * t * X S) ≤
      Real.exp (β / 2 * t ^ 2 * Q) * Z₀ := by
    intro t
    have h := hGD fun x y ↦ t * f x y
    rw [hZ t, hZ0, mul_assoc] at h
    have h' := le_of_mul_le_mul_left h (Real.exp_pos _)
    have h'' := mul_le_mul_of_nonneg_left h' (Real.exp_pos (β / 2 * t ^ 2 * Q)).le
    rw [← mul_assoc, ← Real.exp_add] at h''
    have e0 : β / 2 * t ^ 2 * Q + -(β / 2) * t ^ 2 * Q = 0 := by ring
    rwa [e0, Real.exp_zero, one_mul] at h''
  -- the second moment
  set N : ℝ := ∑ S ∈ Vs.powerset, W S * X S ^ 2 with hN
  have hG : graphGibbs Vs E (fun _ ↦ β) (fun S ↦ (∑ e ∈ E, infraLin f S e) ^ 2) = N / Z₀ := by
    rw [graphGibbs, hN, hZ₀]
    congr 1
    exact Finset.sum_congr rfl fun S _ ↦ mul_comm _ _
  have h2 : ∀ t : ℝ, β ^ 2 * t ^ 2 * N ≤ 2 * (Real.exp (β / 2 * t ^ 2 * Q) - 1) * Z₀ := by
    intro t
    have ha := h1 t
    have hb := h1 (-t)
    have hc : ∑ S ∈ Vs.powerset, W S * (2 + (β * t * X S) ^ 2) ≤
        ∑ S ∈ Vs.powerset, W S * Real.exp (-β * t * X S) +
          ∑ S ∈ Vs.powerset, W S * Real.exp (-β * -t * X S) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hcosh := infra_one_add_sq_le_cosh (β * t * X S)
      rw [Real.cosh_eq] at hcosh
      have e1 : -β * t * X S = -(β * t * X S) := by ring
      have e2 : -β * -t * X S = β * t * X S := by ring
      rw [e1, e2]
      linarith
    have hd : ∑ S ∈ Vs.powerset, W S * (2 + (β * t * X S) ^ 2) = 2 * Z₀ + β ^ 2 * t ^ 2 * N := by
      rw [hZ₀, hN, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ ↦ by ring
    have he : (-t) ^ 2 = t ^ 2 := by ring
    rw [he] at hb
    linarith
  have h3 : ∀ t : ℝ, 0 < t → β * (N / Z₀) ≤ Q * Real.exp (β / 2 * t ^ 2 * Q) := by
    intro t ht
    have h := h2 t
    have hu := infra_exp_sub_one_le (β / 2 * t ^ 2 * Q)
    have h' : β ^ 2 * t ^ 2 * N ≤ β * t ^ 2 * (Q * Real.exp (β / 2 * t ^ 2 * Q)) * Z₀ := by
      refine h.trans ?_
      have : 2 * (Real.exp (β / 2 * t ^ 2 * Q) - 1) ≤
          β * t ^ 2 * (Q * Real.exp (β / 2 * t ^ 2 * Q)) := by linarith
      exact mul_le_mul_of_nonneg_right this hZ₀pos.le
    have hpos : 0 < β * t ^ 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hZ₀pos]
    have h'' : β * t ^ 2 * (β * N) ≤ β * t ^ 2 * (Q * Real.exp (β / 2 * t ^ 2 * Q) * Z₀) := by
      calc β * t ^ 2 * (β * N) = β ^ 2 * t ^ 2 * N := by ring
        _ ≤ β * t ^ 2 * (Q * Real.exp (β / 2 * t ^ 2 * Q)) * Z₀ := h'
        _ = _ := by ring
    exact le_of_mul_le_mul_left h'' hpos
  -- let `t → 0`
  rw [hG]
  have hcont : Continuous fun t : ℝ ↦ Q * Real.exp (β / 2 * t ^ 2 * Q) := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ Q * Real.exp (β / 2 * t ^ 2 * Q)) (𝓝[>] 0) (𝓝 Q) := by
    have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h3 t ht

/-! ### Oriented bonds on the torus -/

/-- The edge field of a flow is antisymmetric. -/
theorem infraFieldOf_antisymm {L : ℕ} (g : InfraSite L → Fin 3 → ℝ) (x y : InfraSite L) :
    infraFieldOf g y x = -infraFieldOf g x y := by
  unfold infraFieldOf
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The edge field of a flow `g` on the oriented bond `(x, x + e_i)` is `g x i`, for
`L ≥ 3`. -/
theorem infraFieldOf_bond {L : ℕ} (hL : 3 ≤ L) (g : InfraSite L → Fin 3 → ℝ) (x : InfraSite L)
    (i : Fin 3) : infraFieldOf g x (x + infraUnit L i) = g x i := by
  unfold infraFieldOf
  have h1 : ∀ j : Fin 3, (x + infraUnit L i = x + infraUnit L j) ↔ i = j := by
    intro j
    constructor
    · intro h
      have h' := infra_bond_injective L hL (a₁ := (x, i)) (a₂ := (x, j)) (by simp only [h])
      exact (Prod.mk.inj h').2
    · rintro rfl
      rfl
  have h2 : ∀ j : Fin 3, ¬ (x = x + infraUnit L i + infraUnit L j) := by
    intro j h
    have h' := infra_bond_injective L hL (a₁ := (x + infraUnit L i, j)) (a₂ := (x, i))
      (by
        simp only
        rw [← h, Sym2.eq_swap])
    have h'' := (Prod.mk.inj h').1
    exact infraUnit_ne_zero (by omega) i (add_eq_left.mp h'')
  simp only [h1, h2, ↓reduceIte, sub_zero, Finset.sum_ite_eq, Finset.mem_univ]

/-- The linear part of the edge field of a flow on an oriented bond. -/
theorem infraLin_infraFieldOf {L : ℕ} (hL : 3 ≤ L) (g : InfraSite L → Fin 3 → ℝ)
    (S : Finset (InfraSite L)) (x : InfraSite L) (i : Fin 3) :
    infraLin (infraFieldOf g) S s(x, x + infraUnit L i) =
      (spin S x - spin S (x + infraUnit L i)) * g x i := by
  rw [infraLin_mk, infraFieldOf_antisymm g x, infraFieldOf_bond hL]
  ring

/-- The quadratic part of the edge field of a flow on an oriented bond. -/
theorem infraQuad_infraFieldOf {L : ℕ} (hL : 3 ≤ L) (g : InfraSite L → Fin 3 → ℝ)
    (x : InfraSite L) (i : Fin 3) :
    infraQuad (infraFieldOf g) s(x, x + infraUnit L i) = g x i ^ 2 := by
  rw [infraQuad_mk, infraFieldOf_antisymm g x, infraFieldOf_bond hL]
  ring

/-- **Discrete integration by parts on the torus**: the linear functional of the edge field of
a flow `g` is `Σ_x σ_x (div g)(x)`. -/
theorem infraLin_infraFieldOf_sum (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (g : InfraSite L → Fin 3 → ℝ) (S : Finset (InfraSite L)) :
    ∑ e ∈ infraEdges L, infraLin (infraFieldOf g) S e = ∑ x, spin S x * infraDiv g x := by
  rw [infraEdges_sum L hL]
  have h1 : ∑ x : InfraSite L, ∑ i, infraLin (infraFieldOf g) S s(x, x + infraUnit L i) =
      ∑ x : InfraSite L, ∑ i, spin S x * g x i -
        ∑ i, ∑ x : InfraSite L, spin S (x + infraUnit L i) * g x i := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [infraLin_infraFieldOf hL]; ring
  have h2 : ∀ i : Fin 3, ∑ x : InfraSite L, spin S (x + infraUnit L i) * g x i =
      ∑ x : InfraSite L, spin S x * g (x - infraUnit L i) i := by
    intro i
    rw [← Equiv.sum_comp (Equiv.addRight (infraUnit L i))
      fun x ↦ spin S x * g (x - infraUnit L i) i]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [h1, Finset.sum_congr rfl fun i _ ↦ h2 i,
    Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [infraDiv, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The quadratic form of the edge field of a flow is the energy of the flow. -/
theorem infraQuad_infraFieldOf_sum (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (g : InfraSite L → Fin 3 → ℝ) :
    ∑ e ∈ infraEdges L, infraQuad (infraFieldOf g) e = infraEnergy g := by
  rw [infraEdges_sum L hL, infraEnergy]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦
    infraQuad_infraFieldOf hL g x i

/-- **The infrared bound in flow form** (IR-F). On the torus `(ℤ/L)³`, `L` even, `L ≥ 3`, with
coupling `β > 0`, for every flow `g` on the oriented bonds,
`β ⟨(Σ_x σ_x (div g)(x))²⟩ ≤ Σ_{x,i} g(x,i)²`. -/
theorem infra_flow_bound (L : ℕ) [NeZero L] (hL : 2 ∣ L) (h3 : 3 ≤ L) {β : ℝ} (hβ : 0 < β)
    (g : InfraSite L → Fin 3 → ℝ) :
    β * infraGibbs L β (fun S ↦ (∑ x, spin S x * infraDiv g x) ^ 2) ≤ infraEnergy g := by
  have h := infra_sym2_bound Finset.univ (infraEdges L) hβ
    (fun f ↦ infra_gaussDom L hL hβ.le f) (infraFieldOf g)
  rw [infraQuad_infraFieldOf_sum L h3] at h
  have e : (fun S : Finset (InfraSite L) ↦
      (∑ e ∈ infraEdges L, infraLin (infraFieldOf g) S e) ^ 2) =
      fun S ↦ (∑ x, spin S x * infraDiv g x) ^ 2 := by
    funext S
    rw [infraLin_infraFieldOf_sum L h3]
  rw [e] at h
  exact h

end

end Ising3D
