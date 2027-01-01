import Ising.Shared.Pressure.Curvature.HT

/-!
# θ-curvature: free boxes of `ℤ³`

The free box `B = [L₀] × [L₁] × [L₂]` (`N = L₀ L₁ L₂` sites) is a lattice region of `ℤ³` with
unit steps `unitVec d` and parity character `x ↦ Σ_d x_d mod 2` (`curvTheta_parityZ`); the
library's even subgraphs are those of the generic lattice (`curvTheta_evenSubgraphs_eq`). The
unit cubes with lower corners in the box `[L₀ - 1] × [L₁ - 1] × [L₂ - 1]` lie in `B`, and
`2 ∏_d (L_d - 1) ≥ N` when every side is at least `5`.

* `curvTheta_boxF_eq`: on the orthant `θ < 0`, `F_B(θ) = N⁻¹ log Σ_{A even} e^{θ · n(A)}`;
* `curvTheta_box_hessian`: **the finite Hessian floor** `∂²_t F_B(θ + t a)|₀ ≥ Q³ |a|² / 384`
  for every box with all sides at least `5`; `curvTheta_box_contDiffOn`: `F_B` is `C²` there;
* `curvTheta_box_convex`: `t ↦ F_B(θ₀ + t a) + g(t)` is convex on a segment of the orthant
  whenever `g'' ≥ -Q³ |a|² / 384`;
* `curvTheta_tendsto_boxF`: `F_B(θ) → f(θ)` as all sides tend to infinity.
-/

open Filter Topology

namespace Ising3D

noncomputable section

/-! ### The lattice `ℤ³` -/

/-- Two distinct unit vectors of `ℤ³` do not cancel. -/
theorem curvTheta_unitVec_add_ne {a b : Fin 3} (hab : a ≠ b) : unitVec a + unitVec b ≠ 0 := by
  intro h
  have h1 := congrFun h a
  simp [unitVec, hab] at h1

/-- The unit vectors of `ℤ³` are distinct. -/
theorem curvTheta_unitVec_injective : Function.Injective unitVec := by
  intro a b h
  by_contra hab
  have h1 := congrFun h a
  simp [unitVec, hab] at h1

/-- The parity character `x ↦ Σ_d x_d mod 2` of `ℤ³`. -/
def curvTheta_parityZ : Site →+ ZMod 2 where
  toFun x := ∑ d, ((x d : ℤ) : ZMod 2)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

/-- The parity character takes the value `1` on unit vectors. -/
theorem curvTheta_parityZ_unitVec (d : Fin 3) : curvTheta_parityZ (unitVec d) = 1 := by
  simp [curvTheta_parityZ, unitVec, Pi.single_apply]

/-- The library's even subgraphs are those of the lattice `ℤ³` with unit steps `unitVec`. -/
theorem curvTheta_evenSubgraphs_eq (Λ : Finset Site) :
    evenSubgraphs Λ = curvTheta_even unitVec Λ := rfl

/-- Membership in a box. -/
theorem curvTheta_mem_box {L : Fin 3 → ℕ} {x : Site} :
    x ∈ box L ↔ ∀ d, 0 ≤ x d ∧ x d < L d := by
  simp [box, Fintype.mem_piFinset, Finset.mem_Ico]

/-- The unit cube with lower corner in `[L₀ - 1] × [L₁ - 1] × [L₂ - 1]` lies in the box. -/
theorem curvTheta_box_corners (L : Fin 3 → ℕ) {x : Site} (hx : x ∈ box fun d ↦ L d - 1)
    (S : Finset (Fin 3)) : x + ∑ d ∈ S, unitVec d ∈ box L := by
  rw [curvTheta_mem_box] at hx ⊢
  intro c
  have hc := hx c
  have h1 : (∑ d ∈ S, unitVec d) c = if c ∈ S then 1 else 0 := by
    rw [Finset.sum_apply]
    simp [unitVec, Pi.single_apply]
  simp only [Pi.add_apply, h1]
  split_ifs <;> omega

/-- `N ≤ 2 ∏_d (L_d - 1)` when every side is at least `5`. -/
theorem curvTheta_box_card_le (L : Fin 3 → ℕ) (hL : ∀ d, 5 ≤ L d) :
    ((box L).card : ℝ) ≤ 2 * ((box fun d ↦ L d - 1).card : ℝ) := by
  rw [card_box_eq_prod, card_box_eq_prod, Fin.prod_univ_three, Fin.prod_univ_three]
  obtain ⟨a, ha⟩ : ∃ a, L 0 = a + 5 := ⟨L 0 - 5, by have := hL 0; omega⟩
  obtain ⟨b, hb⟩ : ∃ b, L 1 = b + 5 := ⟨L 1 - 5, by have := hL 1; omega⟩
  obtain ⟨c, hc⟩ : ∃ c, L 2 = c + 5 := ⟨L 2 - 5, by have := hL 2; omega⟩
  rw [ha, hb, hc, show a + 5 - 1 = a + 4 by omega, show b + 5 - 1 = b + 4 by omega,
    show c + 5 - 1 = c + 4 by omega]
  have h : (a + 5) * (b + 5) * (c + 5) ≤ 2 * ((a + 4) * (b + 4) * (c + 4)) := by
    nlinarith [Nat.zero_le (a * b * c), Nat.zero_le (a * b), Nat.zero_le (b * c),
      Nat.zero_le (a * c)]
  have h' : (((a + 5) * (b + 5) * (c + 5) : ℕ) : ℝ) ≤
      ((2 * ((a + 4) * (b + 4) * (c + 4)) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h' ⊢
  convert h' using 2

/-- The even subgraphs of a region of `ℤ³` contain the empty set. -/
theorem curvTheta_evenSubgraphs_nonempty (Λ : Finset Site) : (evenSubgraphs Λ).Nonempty :=
  ⟨∅, curvTheta_empty_mem (e := unitVec) Λ⟩

/-! ### The reduced box pressure -/

/-- On the orthant, the reduced box pressure is the normalised logarithm of the even-subgraph
generating function: `F_B(θ) = N⁻¹ log Σ_{A even} exp(Σ_{b ∈ A} θ_{d(b)} / 2)`. -/
theorem curvTheta_boxF_eq (L : Fin 3 → ℕ) {θ : Fin 3 → ℝ} (hθ : ∀ d, θ d < 0) :
    curvTheta_boxF L θ =
      Real.log (curvTheta_Z (evenSubgraphs (box L)) (fun b ↦ θ b.2 / 2)) / (box L).card := by
  have hZ := partitionFn_zero_eq_htPolynomial (box L) (curvTheta_K θ)
  have hA : MvPolynomial.aeval (fun d ↦ Real.tanh (curvTheta_K θ d)) (htPolynomial (box L)) =
      curvTheta_Z (evenSubgraphs (box L)) (fun b ↦ θ b.2 / 2) := by
    simp only [htPolynomial, map_sum, map_prod, MvPolynomial.aeval_X, curvTheta_Z]
    exact Finset.sum_congr rfl fun E _ ↦ curvTheta_prod_tanh hθ E
  rw [hA] at hZ
  have hpos := curvTheta_Z_pos (curvTheta_evenSubgraphs_nonempty (box L))
    (fun b : Site × Fin 3 ↦ θ b.2 / 2)
  have hcosh : ∀ b ∈ bonds (box L), Real.cosh (curvTheta_K θ b.2) ≠ 0 := fun b _ ↦
    (Real.cosh_pos _).ne'
  unfold curvTheta_boxF
  rw [hZ, Real.log_mul (by positivity) hpos.ne', Real.log_mul (by positivity)
    (Finset.prod_ne_zero_iff.2 hcosh), Real.log_pow, Real.log_prod hcosh]
  ring_nf

/-- The reduced box pressure is `C²` on the open orthant. -/
theorem curvTheta_box_contDiffOn (L : Fin 3 → ℕ) :
    ContDiffOn ℝ 2 (curvTheta_boxF L) {θ | ∀ d, θ d < 0} := by
  have hne := curvTheta_evenSubgraphs_nonempty (box L)
  have h1 : ContDiff ℝ 2 fun θ : Fin 3 → ℝ ↦
      curvTheta_Z (evenSubgraphs (box L)) (fun b ↦ θ b.2 / 2) := by
    unfold curvTheta_Z curvTheta_ell
    fun_prop
  have h2 := (h1.log fun θ ↦ (curvTheta_Z_pos hne _).ne').div_const ((box L).card : ℝ)
  exact h2.contDiffOn.congr fun θ hθ ↦ curvTheta_boxF_eq L hθ

/-- The variance floor of the box ensemble: `Var(a · n) ≥ N Q³ |a|² / 384`. -/
theorem curvTheta_box_var (L : Fin 3 → ℕ) (hL : ∀ d, 5 ≤ L d) {θ : Fin 3 → ℝ}
    (hθ : ∀ d, θ d < 0) (a : Fin 3 → ℝ) :
    curvTheta_Q θ ^ 3 / 384 * ∑ d, a d ^ 2 ≤
      curvTheta_var (evenSubgraphs (box L)) (fun b ↦ θ b.2 / 2) (fun b ↦ a b.2 / 2) /
        (box L).card := by
  have hv := curvTheta_lattice_var unitVec_ne_zero_site (fun a b hab ↦ curvTheta_unitVec_add_ne hab)
    curvTheta_unitVec_injective curvTheta_parityZ curvTheta_parityZ_unitVec (Λ := box L)
    (I := box fun d ↦ L d - 1) (fun x hx S ↦ curvTheta_box_corners L hx S) θ a hθ
  rw [← curvTheta_evenSubgraphs_eq] at hv
  have hN : (0 : ℝ) < (box L).card := by
    rw [card_box_eq_prod]
    push_cast
    exact Finset.prod_pos fun d _ ↦ by have := hL d; positivity
  have hcard := curvTheta_box_card_le L hL
  have hQ : 0 ≤ curvTheta_Q θ ^ 3 * ∑ d, a d ^ 2 :=
    mul_nonneg (pow_nonneg (Finset.prod_nonneg fun d _ ↦ (Real.exp_pos _).le) 3)
      (Finset.sum_nonneg fun d _ ↦ sq_nonneg _)
  rw [le_div_iff₀ hN]
  have h := mul_le_mul_of_nonneg_right hcard hQ
  nlinarith

/-- **Finite Hessian floor, free boxes.** For every box with all sides at least `5` and every
`θ` in the open orthant, `aᵀ ∇²_θ F_B(θ) a ≥ Q³ |a|² / 384`, the Hessian being taken along the
line `θ + t a`. -/
theorem curvTheta_box_hessian (L : Fin 3 → ℕ) (hL : ∀ d, 5 ≤ L d) {θ : Fin 3 → ℝ}
    (hθ : ∀ d, θ d < 0) (a : Fin 3 → ℝ) :
    curvTheta_Q θ ^ 3 / 384 * ∑ d, a d ^ 2 ≤
      iteratedDeriv 2 (fun t : ℝ ↦ curvTheta_boxF L (θ + t • a)) 0 := by
  have heq : (fun t : ℝ ↦ curvTheta_boxF L (θ + t • a)) =ᶠ[𝓝 0] fun t ↦
      Real.log (curvTheta_Z (evenSubgraphs (box L))
        ((fun b ↦ θ b.2 / 2) + t • (fun b ↦ a b.2 / 2))) / (box L).card := by
    filter_upwards [curvTheta_eventually_neg hθ a] with t ht
    rw [curvTheta_boxF_eq L ht, curvTheta_line]
  rw [heq.iteratedDeriv_eq, curvTheta_iteratedDeriv_line (curvTheta_evenSubgraphs_nonempty _),
    zero_smul, add_zero]
  exact curvTheta_box_var L hL hθ a

/-- **Finite-volume segment convexity, free boxes.** If `θ₀ + t a` stays in the open orthant for
`t ∈ [0, T]` and `g'' ≥ -Q(θ₀ + t a)³ |a|² / 384` on `(0, T)`, then
`t ↦ F_B(θ₀ + t a) + g(t)` is convex on `[0, T]`, for every box with all sides at least `5`. -/
theorem curvTheta_box_convex (L : Fin 3 → ℕ) (hL : ∀ d, 5 ≤ L d) (θ₀ a : Fin 3 → ℝ) {T : ℝ}
    (hseg : ∀ t ∈ Set.Icc 0 T, ∀ d, (θ₀ + t • a) d < 0) {g g' g'' : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) (hg' : ∀ t ∈ Set.Ioo 0 T, HasDerivAt g (g' t) t)
    (hg'' : ∀ t ∈ Set.Ioo 0 T, HasDerivAt g' (g'' t) t)
    (hb : ∀ t ∈ Set.Ioo 0 T, -(curvTheta_Q (θ₀ + t • a) ^ 3 / 384 * ∑ d, a d ^ 2) ≤ g'' t) :
    ConvexOn ℝ (Set.Icc 0 T) fun t ↦ curvTheta_boxF L (θ₀ + t • a) + g t := by
  have hc := curvTheta_line_convex (curvTheta_evenSubgraphs_nonempty (box L))
    (fun b ↦ θ₀ b.2 / 2) (fun b ↦ a b.2 / 2) (c := ((box L).card : ℝ)) hg hg' hg''
    (fun t ht ↦ by
      have h1 := curvTheta_box_var L hL (hseg t (Set.Ioo_subset_Icc_self ht)) a
      rw [curvTheta_line] at h1
      linarith [hb t ht])
  refine hc.congr fun t ht ↦ ?_
  simp only
  rw [curvTheta_boxF_eq L (hseg t ht), curvTheta_line]

/-- The reduced box pressure converges to the thermodynamic reduced pressure as all sides tend
to infinity. -/
theorem curvTheta_tendsto_boxF {θ : Fin 3 → ℝ} :
    Tendsto (fun L ↦ curvTheta_boxF L θ) atTop (𝓝 (curvTheta_f θ)) := by
  set K := curvTheta_K θ
  have hsum : ∀ L : Fin 3 → ℕ, ∑ b ∈ bonds (box L), Real.log (Real.cosh (K b.2)) =
      ∑ d, (((bonds (box L)).filter (fun b ↦ b.2 = d)).card : ℝ) * Real.log (Real.cosh (K d)) := by
    intro L
    rw [← Finset.sum_fiberwise (bonds (box L)) Prod.snd]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.1 hb).2], Finset.sum_const,
      nsmul_eq_mul]
  have hlim : Tendsto (fun L : Fin 3 → ℕ ↦
      Real.log (partitionFn (box L) K 0) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) - Real.log 2 -
        ∑ d, (((bonds (box L)).filter (fun b ↦ b.2 = d)).card : ℝ) /
          ((L 0 * L 1 * L 2 : ℕ) : ℝ) * Real.log (Real.cosh (K d))) atTop
      (𝓝 (curvTheta_f θ)) := by
    have h1 := tendsto_pressure K 0
    have h2 := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun d _ ↦
      (coerc_tendsto_card_dir_div d).mul_const (Real.log (Real.cosh (K d)))
    simp only [one_mul] at h2
    exact (h1.sub_const (Real.log 2)).sub h2
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (fun _ : Fin 3 ↦ 1)] with L hL
  have hN : ((L 0 * L 1 * L 2 : ℕ) : ℝ) ≠ 0 := by
    have h0 : 1 ≤ L 0 := hL 0
    have h1 : 1 ≤ L 1 := hL 1
    have h2 : 1 ≤ L 2 := hL 2
    positivity
  unfold curvTheta_boxF
  rw [hsum, card_box, sub_div, sub_div, Finset.sum_div, mul_div_cancel_left₀ _ hN]
  congr 1
  exact Finset.sum_congr rfl fun d _ ↦ by ring

end

end Ising3D
