import Ising.Shared.Pressure.Curvature.HT

/-!
# θ-curvature: the periodic tori `(ℤ/L)³`

The torus `V_L = (ℤ/L)³` with one bond in each positive direction at every vertex is the
lattice region `Λ = univ` of `G = (ZMod L)³` with unit steps `Pi.single d 1`
(`curvTheta_tUnit`); for even `L` the parity character is `x ↦ Σ_d x_d mod 2`
(`curvTheta_parityT`). Every vertex is the lower corner of a unit cube, so the variance floor
holds with `|I| = L³`.

* `curvTheta_torusF_eq`: on the orthant, `f_L(θ) = L⁻³ log Σ_{A even} e^{θ · n(A)}` (the
  high-temperature identity `Z_L = 2^M ∏_d cosh^M K_d · E_L`, `M = L³`);
* `curvTheta_torus_hessian_strong`: `∂²_t f_L(θ + t a)|₀ ≥ Q³ |a|² / 192` for every even
  `L ≥ 2`;
* `curvTheta_torus_hessian`: **the finite Hessian floor of the upstream statement**,
  `∇²_θ f_L ⪰ Q³ I₃ / 384` for every even `L ≥ 4`; `curvTheta_torus_contDiffOn`: `f_L` is `C²`
  on the open orthant.
-/

open Filter Topology

namespace Ising3D

noncomputable section

/-- The unit steps `e_d = Pi.single d 1` of the torus `(ℤ/L)³`. -/
def curvTheta_tUnit (L : ℕ) : Fin 3 → (Fin 3 → ZMod L) := fun d ↦ Pi.single d 1

/-- `1 ≠ 0` in `ZMod L` for `L ≥ 2`. -/
theorem curvTheta_zmod_one_ne_zero {L : ℕ} (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  exact one_ne_zero

/-- The unit steps of the torus are nonzero for `L ≥ 2`. -/
theorem curvTheta_tUnit_ne {L : ℕ} (hL : 2 ≤ L) (d : Fin 3) : curvTheta_tUnit L d ≠ 0 := by
  intro h
  have h1 := congrFun h d
  simp only [curvTheta_tUnit, Pi.single_eq_same, Pi.zero_apply] at h1
  exact curvTheta_zmod_one_ne_zero hL h1

/-- Two distinct unit steps of the torus do not cancel for `L ≥ 2`. -/
theorem curvTheta_tUnit_add_ne {L : ℕ} (hL : 2 ≤ L) {a b : Fin 3} (hab : a ≠ b) :
    curvTheta_tUnit L a + curvTheta_tUnit L b ≠ 0 := by
  intro h
  have h1 := congrFun h a
  simp only [curvTheta_tUnit, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab,
    add_zero, Pi.zero_apply] at h1
  exact curvTheta_zmod_one_ne_zero hL h1

/-- The unit steps of the torus are distinct for `L ≥ 2`. -/
theorem curvTheta_tUnit_injective {L : ℕ} (hL : 2 ≤ L) :
    Function.Injective (curvTheta_tUnit L) := by
  intro a b h
  by_contra hab
  have h1 := congrFun h a
  simp only [curvTheta_tUnit, Pi.single_eq_same, Pi.single_eq_of_ne hab] at h1
  exact curvTheta_zmod_one_ne_zero hL h1

/-- The parity character `x ↦ Σ_d x_d mod 2` of the torus `(ℤ/L)³`, `L` even. -/
def curvTheta_parityT (L : ℕ) (h : 2 ∣ L) : (Fin 3 → ZMod L) →+ ZMod 2 where
  toFun x := ∑ d, ZMod.castHom h (ZMod 2) (x d)
  map_zero' := by simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero]
  map_add' x y := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]

/-- The parity character takes the value `1` on the unit steps. -/
theorem curvTheta_parityT_unit {L : ℕ} (h : 2 ∣ L) (d : Fin 3) :
    curvTheta_parityT L h (curvTheta_tUnit L d) = 1 := by
  simp only [curvTheta_parityT, AddMonoidHom.coe_mk, ZeroHom.coe_mk, curvTheta_tUnit,
    Pi.single_apply, apply_ite (ZMod.castHom h (ZMod 2)), map_one, map_zero]
  simp

/-- Every pair `(x, d)` is a bond of the torus. -/
theorem curvTheta_torus_bonds (L : ℕ) [NeZero L] :
    curvTheta_bonds (curvTheta_tUnit L) (Finset.univ : Finset (Fin 3 → ZMod L)) =
      Finset.univ := by
  simp [curvTheta_bonds]

/-- The torus has `L³` vertices. -/
theorem curvTheta_torus_card (L : ℕ) [NeZero L] :
    (Finset.univ : Finset (Fin 3 → ZMod L)).card = L ^ 3 := by
  simp [Finset.card_univ, ZMod.card]

/-- The torus partition function in the form of a lattice region. -/
theorem curvTheta_torusZ_eq (L : ℕ) [NeZero L] (K : Fin 3 → ℝ) :
    curvTheta_torusZ L K = ∑ S ∈ (Finset.univ : Finset (Fin 3 → ZMod L)).powerset,
      Real.exp (∑ b ∈ curvTheta_bonds (curvTheta_tUnit L) Finset.univ,
        K b.2 * spin S b.1 * spin S (b.1 + curvTheta_tUnit L b.2)) := by
  unfold curvTheta_torusZ
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [curvTheta_torus_bonds, Fintype.sum_prod_type, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by simp only [curvTheta_tUnit]; ring

/-- The even subgraphs of the torus contain the empty set. -/
theorem curvTheta_torus_nonempty (L : ℕ) [NeZero L] :
    (curvTheta_even (curvTheta_tUnit L) (Finset.univ : Finset (Fin 3 → ZMod L))).Nonempty :=
  ⟨∅, curvTheta_empty_mem _⟩

/-- On the orthant, the reduced torus pressure is the normalised logarithm of the even-subgraph
generating function: `f_L(θ) = L⁻³ log Σ_{A even} exp(Σ_{b ∈ A} θ_{d(b)} / 2)`. -/
theorem curvTheta_torusF_eq (L : ℕ) [NeZero L] (hL : 2 ≤ L) {θ : Fin 3 → ℝ}
    (hθ : ∀ d, θ d < 0) :
    curvTheta_torusF L θ =
      Real.log (curvTheta_Z (curvTheta_even (curvTheta_tUnit L) Finset.univ)
        (fun b ↦ θ b.2 / 2)) / (L ^ 3 : ℕ) := by
  have hZ := curvTheta_ht (curvTheta_tUnit_ne hL) (Finset.univ : Finset (Fin 3 → ZMod L))
    (curvTheta_K θ)
  rw [← curvTheta_torusZ_eq] at hZ
  have hA : ∑ E ∈ curvTheta_even (curvTheta_tUnit L) Finset.univ,
      ∏ b ∈ E, Real.tanh (curvTheta_K θ b.2) =
        curvTheta_Z (curvTheta_even (curvTheta_tUnit L) Finset.univ) (fun b ↦ θ b.2 / 2) :=
    Finset.sum_congr rfl fun E _ ↦ curvTheta_prod_tanh hθ E
  rw [hA, curvTheta_torus_card] at hZ
  have hpos := curvTheta_Z_pos (curvTheta_torus_nonempty L)
    (fun b : (Fin 3 → ZMod L) × Fin 3 ↦ θ b.2 / 2)
  have hcosh : ∀ b ∈ curvTheta_bonds (curvTheta_tUnit L) (Finset.univ : Finset (Fin 3 → ZMod L)),
      Real.cosh (curvTheta_K θ b.2) ≠ 0 := fun b _ ↦ (Real.cosh_pos _).ne'
  have hsum : ∑ b ∈ curvTheta_bonds (curvTheta_tUnit L) (Finset.univ : Finset (Fin 3 → ZMod L)),
      Real.log (Real.cosh (curvTheta_K θ b.2)) =
        ((L ^ 3 : ℕ) : ℝ) * ∑ d, Real.log (Real.cosh (curvTheta_K θ d)) := by
    rw [curvTheta_torus_bonds, Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, curvTheta_torus_card, nsmul_eq_mul]
  have hM : ((L ^ 3 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < L := by omega
    positivity
  unfold curvTheta_torusF
  rw [hZ, Real.log_mul (by positivity) hpos.ne', Real.log_mul (by positivity)
    (Finset.prod_ne_zero_iff.2 hcosh), Real.log_pow, Real.log_prod hcosh, hsum]
  field_simp
  ring

/-- The reduced torus pressure is `C²` on the open orthant. -/
theorem curvTheta_torus_contDiffOn (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    ContDiffOn ℝ 2 (curvTheta_torusF L) {θ | ∀ d, θ d < 0} := by
  have hne := curvTheta_torus_nonempty L
  have h1 : ContDiff ℝ 2 fun θ : Fin 3 → ℝ ↦
      curvTheta_Z (curvTheta_even (curvTheta_tUnit L) Finset.univ) (fun b ↦ θ b.2 / 2) := by
    unfold curvTheta_Z curvTheta_ell
    fun_prop
  have h2 := (h1.log fun θ ↦ (curvTheta_Z_pos hne _).ne').div_const ((L ^ 3 : ℕ) : ℝ)
  exact h2.contDiffOn.congr fun θ hθ ↦ curvTheta_torusF_eq L hL hθ

/-- The variance floor of the torus ensemble: `Var(a · n) ≥ L³ Q³ |a|² / 192`. -/
theorem curvTheta_torus_var (L : ℕ) [NeZero L] (hL : 2 ≤ L) (hev : Even L)
    {θ : Fin 3 → ℝ} (hθ : ∀ d, θ d < 0) (a : Fin 3 → ℝ) :
    curvTheta_Q θ ^ 3 / 192 * ∑ d, a d ^ 2 ≤
      curvTheta_var (curvTheta_even (curvTheta_tUnit L) Finset.univ) (fun b ↦ θ b.2 / 2)
        (fun b ↦ a b.2 / 2) / (L ^ 3 : ℕ) := by
  have h2 : 2 ∣ L := even_iff_two_dvd.1 hev
  have hv := curvTheta_lattice_var (curvTheta_tUnit_ne hL)
    (fun a b hab ↦ curvTheta_tUnit_add_ne hL hab) (curvTheta_tUnit_injective hL)
    (curvTheta_parityT L h2) (curvTheta_parityT_unit h2) (Λ := Finset.univ)
    (I := Finset.univ) (fun x _ S ↦ Finset.mem_univ _) θ a hθ
  rw [curvTheta_torus_card] at hv
  have hM : (0 : ℝ) < ((L ^ 3 : ℕ) : ℝ) := by
    have : 0 < L := by omega
    positivity
  rw [le_div_iff₀ hM]
  linarith

/-- **Finite Hessian floor on the even tori, strong form.** For every even `L ≥ 2` and every
`θ` in the open orthant, `aᵀ ∇²_θ f_L(θ) a ≥ Q³ |a|² / 192` (the empty and the full plaquette
sectors both have probability at least `Q² / 16`). -/
theorem curvTheta_torus_hessian_strong (L : ℕ) [NeZero L] (hL : 2 ≤ L) (hev : Even L)
    {θ : Fin 3 → ℝ} (hθ : ∀ d, θ d < 0) (a : Fin 3 → ℝ) :
    curvTheta_Q θ ^ 3 / 192 * ∑ d, a d ^ 2 ≤
      iteratedDeriv 2 (fun t : ℝ ↦ curvTheta_torusF L (θ + t • a)) 0 := by
  have heq : (fun t : ℝ ↦ curvTheta_torusF L (θ + t • a)) =ᶠ[𝓝 0] fun t ↦
      Real.log (curvTheta_Z (curvTheta_even (curvTheta_tUnit L) Finset.univ)
        ((fun b ↦ θ b.2 / 2) + t • (fun b ↦ a b.2 / 2))) / (L ^ 3 : ℕ) := by
    filter_upwards [curvTheta_eventually_neg hθ a] with t ht
    rw [curvTheta_torusF_eq L hL ht, curvTheta_line]
  rw [heq.iteratedDeriv_eq, curvTheta_iteratedDeriv_line (curvTheta_torus_nonempty L),
    zero_smul, add_zero]
  exact curvTheta_torus_var L hL hev hθ a

/-- **CURVATURE-LOWER-BOUNDS-v1, θ-part, finite tori.** For every even `L ≥ 4` and every `θ`
in the open orthant `θ_d < 0`, `∇²_θ f_L ⪰ Q³ I₃ / 384`: the second derivative of `f_L` along
every line `θ + t a` is at least `Q³ |a|² / 384` (`f_L` is `C²` there,
`curvTheta_torus_contDiffOn`). -/
theorem curvTheta_torus_hessian (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hev : Even L)
    {θ : Fin 3 → ℝ} (hθ : ∀ d, θ d < 0) (a : Fin 3 → ℝ) :
    curvTheta_Q θ ^ 3 / 384 * ∑ d, a d ^ 2 ≤
      iteratedDeriv 2 (fun t : ℝ ↦ curvTheta_torusF L (θ + t • a)) 0 := by
  have h := curvTheta_torus_hessian_strong L (by omega) hev hθ a
  have hQ : 0 ≤ curvTheta_Q θ ^ 3 * ∑ d, a d ^ 2 :=
    mul_nonneg (pow_nonneg (Finset.prod_nonneg fun d _ ↦ (Real.exp_pos _).le) 3)
      (Finset.sum_nonneg fun d _ ↦ sq_nonneg _)
  linarith

end

end Ising3D
