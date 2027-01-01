import Ising.Shared.Lattice.CurrentResponse.Definitions

/-!
# Random-current responses: edge reinsertion, the square cavity and the quotient algebra

Finite spin-side algebra for the claim P1-CAVITY-v1 of the upstream package.

* `curResp_reinsert`: reinserting a set `F` of bonds multiplies the partition function by
  `Π_f cosh J_f · Σ_{T ⊆ F} (Π_{f ∈ T} tanh J_f) ⟨σ_{∂T}⟩`.
* `curResp_square_cavity`: the square cavity formulas (1.2), (1.3) for the reinsertion of the
  four bonds of a square into an exterior with the square's symmetry.
* `curResp_quotient_algebra`: the action of the perimeter operator on square-symmetric source
  vectors and the expansion of the square reinsertion operator, (2.1)-(2.4).

The helpers carry the prefix `curResp_cav_`.
-/

open Filter Topology

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

/-! ## Elementary spin facts -/

/-- The spin partition function is positive (the empty configuration contributes). -/
theorem curResp_cav_Zspin_pos (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) :
    0 < curResp_Zspin Vs E J :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset Vs⟩

/-- `Z · ⟨σ_A⟩ = Σ_σ σ_A exp(Σ_e J_e σ_e)`. -/
theorem curResp_cav_Zspin_mul_corr (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (A : Finset V) :
    curResp_Zspin Vs E J * curResp_corr Vs E J A =
      ∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) * Real.exp (∑ e ∈ E, J e * pairSpin S e) := by
  unfold curResp_corr graphGibbs
  rw [mul_comm]
  exact div_mul_cancel₀ _ (curResp_cav_Zspin_pos Vs E J).ne'

/-- A spin is `1` or `-1`. -/
theorem curResp_cav_spin_cases (S : Finset V) (x : V) : spin S x = 1 ∨ spin S x = -1 := by
  unfold spin
  split_ifs <;> simp

/-- A product of two spins is `1` or `-1`. -/
theorem curResp_cav_spin_mul_cases (S : Finset V) (x y : V) :
    spin S x * spin S y = 1 ∨ spin S x * spin S y = -1 := by
  rcases curResp_cav_spin_cases S x with h | h <;>
    rcases curResp_cav_spin_cases S y with h' | h' <;> simp [h, h']

/-- A bond spin is `1` or `-1`. -/
theorem curResp_cav_pairSpin_cases (S : Finset V) (e : Sym2 V) :
    pairSpin S e = 1 ∨ pairSpin S e = -1 :=
  (abs_eq zero_le_one).1 (abs_pairSpin S e)

/-- `exp(J σ) = cosh J · (1 + tanh J · σ)` for `σ = ±1`. -/
theorem curResp_cav_exp_pm (J σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Real.exp (J * σ) = Real.cosh J * (1 + Real.tanh J * σ) := by
  have hc : Real.cosh J ≠ 0 := (Real.cosh_pos J).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  rcases hσ with rfl | rfl
  · rw [mul_one, mul_one, ← Real.cosh_add_sinh]
    field_simp
  · rw [mul_neg_one, ← Real.cosh_sub_sinh]
    field_simp
    ring

/-- A power of a spin is the spin itself or `1`, according to the parity of the exponent. -/
theorem curResp_cav_spin_pow (S : Finset V) (x : V) (n : ℕ) :
    spin S x ^ n = if Odd n then spin S x else 1 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [pow_succ, pow_mul, sq, infra_spin_mul_self, one_pow, one_mul]
  · obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.1 h
    rw [← two_mul, pow_mul, sq, infra_spin_mul_self, one_pow]

/-- `Π_{f ∈ T} σ_f = σ_{∂T}` for a set `T` of non-diagonal bonds with ends in `Vs`: every
vertex carries its spin to the power of its degree in `T`. -/
theorem curResp_cav_prod_pairSpin (Vs : Finset V) (T : Finset (Sym2 V))
    (hT : ∀ f ∈ T, ¬ f.IsDiag ∧ ∀ v ∈ f, v ∈ Vs) (S : Finset V) :
    ∏ f ∈ T, pairSpin S f = ∏ x ∈ curResp_bdry Vs T, spin S x := by
  classical
  have h1 : ∀ f ∈ T, pairSpin S f = ∏ v ∈ Vs, spin S v ^ (if v ∈ f then 1 else 0) := by
    intro f hf
    rw [← pairSpin_pow_eq_prod Vs S f (hT f hf).1 (hT f hf).2 1, pow_one]
  rw [Finset.prod_congr rfl h1, Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum, Finset.sum_boole, curResp_cav_spin_pow]
  unfold curResp_bdry
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  congr 1

/-! ## Edge reinsertion -/

/-- **Edge reinsertion.** For a set `F` of new bonds (disjoint from `E`, no loops, ends in `Vs`):
`Z(E ∪ F) = Π_{f ∈ F} cosh J_f · Z(E) · Σ_{T ⊆ F} (Π_{f ∈ T} tanh J_f) ⟨σ_{∂T}⟩_E`. The proof
writes `exp(J_f σ_f) = cosh J_f (1 + tanh J_f σ_f)`, expands the product over `F` and uses
`Π_{f ∈ T} σ_f = σ_{∂T}`. -/
theorem curResp_reinsert (Vs : Finset V) (E F : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hEF : Disjoint E F) (hF : ∀ f ∈ F, ¬ f.IsDiag ∧ ∀ v ∈ f, v ∈ Vs) :
    curResp_Zspin Vs (E ∪ F) J =
      (∏ f ∈ F, Real.cosh (J f)) * curResp_Zspin Vs E J *
        ∑ T ∈ F.powerset, (∏ f ∈ T, Real.tanh (J f)) * curResp_corr Vs E J (curResp_bdry Vs T) := by
  have hexp : ∀ S : Finset V, Real.exp (∑ f ∈ F, J f * pairSpin S f) =
      (∏ f ∈ F, Real.cosh (J f)) *
        ∑ T ∈ F.powerset, (∏ f ∈ T, Real.tanh (J f)) * ∏ x ∈ curResp_bdry Vs T, spin S x := by
    intro S
    rw [Real.exp_sum, Finset.prod_congr rfl fun f _ ↦
      curResp_cav_exp_pm (J f) (pairSpin S f) (curResp_cav_pairSpin_cases S f),
      Finset.prod_mul_distrib, Finset.prod_one_add]
    congr 1
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.prod_mul_distrib, curResp_cav_prod_pairSpin Vs T
      (fun f hf ↦ hF f (Finset.mem_powerset.1 hT hf)) S]
  have hR : curResp_Zspin Vs E J * ∑ T ∈ F.powerset,
      (∏ f ∈ T, Real.tanh (J f)) * curResp_corr Vs E J (curResp_bdry Vs T) =
      ∑ T ∈ F.powerset, (∏ f ∈ T, Real.tanh (J f)) * ∑ S ∈ Vs.powerset,
        (∏ x ∈ curResp_bdry Vs T, spin S x) * Real.exp (∑ e ∈ E, J e * pairSpin S e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [mul_left_comm, curResp_cav_Zspin_mul_corr]
  rw [mul_assoc, hR]
  unfold curResp_Zspin
  simp_rw [Finset.sum_union hEF, Real.exp_add, hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
  ring

/-! ## The square cavity -/

/-- The square polynomial identities, valid when every `x_i = ±1`: with
`s₁ = x₀x₁ + x₁x₂ + x₂x₃ + x₃x₀`, `Π_i (1 + t x_i x_{i+1}) = 1 + t⁴ + (t + t³) s₁ +
2t² (x₀x₂ + x₁x₃ + x₀x₁x₂x₃)` and
`s₁ Π_i (1 + t x_i x_{i+1}) = (1 + 6t² + t⁴) s₁ + 4 (t + t³)(1 + x₀x₂ + x₁x₃ + x₀x₁x₂x₃)`. -/
theorem curResp_cav_square_poly (t x0 x1 x2 x3 : ℝ) (h0 : x0 = 1 ∨ x0 = -1)
    (h1 : x1 = 1 ∨ x1 = -1) (h2 : x2 = 1 ∨ x2 = -1) (h3 : x3 = 1 ∨ x3 = -1) :
    (1 + t * (x0 * x1)) * (1 + t * (x1 * x2)) * (1 + t * (x2 * x3)) * (1 + t * (x3 * x0)) =
        1 + t ^ 4 + (t + t ^ 3) * (x0 * x1 + x1 * x2 + x2 * x3 + x3 * x0) +
          2 * t ^ 2 * (x0 * x2 + x1 * x3 + x0 * x1 * x2 * x3) ∧
      (x0 * x1 + x1 * x2 + x2 * x3 + x3 * x0) * ((1 + t * (x0 * x1)) * (1 + t * (x1 * x2)) *
          (1 + t * (x2 * x3)) * (1 + t * (x3 * x0))) =
        (1 + 6 * t ^ 2 + t ^ 4) * (x0 * x1 + x1 * x2 + x2 * x3 + x3 * x0) +
          4 * (t + t ^ 3) * (1 + x0 * x2 + x1 * x3 + x0 * x1 * x2 * x3) := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> constructor <;> ring

/-- The final algebra of the square cavity: from `Z' = P D` and
`Z' s = P (4 (1 + 6t² + t⁴) a + 4 (t + t³)(1 + 2b + c))` with `P, Z' > 0`, `t ≠ 0`, the mean
`s / 4` equals `t + (1 - t²) N / (t D)`. -/
theorem curResp_cav_final_alg {P Z' s t a b c : ℝ} (hP : 0 < P) (hZ' : 0 < Z') (ht : t ≠ 0)
    (h1 : Z' = P * (1 + t ^ 4 + 4 * a * (t + t ^ 3) + 2 * (2 * b + c) * t ^ 2))
    (h2 : Z' * s = P * (4 * (1 + 6 * t ^ 2 + t ^ 4) * a + 4 * (t + t ^ 3) * (1 + 2 * b + c))) :
    s / 4 = t + (1 - t ^ 2) * (t ^ 4 + a * (t + 3 * t ^ 3) + (2 * b + c) * t ^ 2) /
      (t * (1 + t ^ 4 + 4 * a * (t + t ^ 3) + 2 * (2 * b + c) * t ^ 2)) := by
  set D := 1 + t ^ 4 + 4 * a * (t + t ^ 3) + 2 * (2 * b + c) * t ^ 2 with hD
  have hD0 : D ≠ 0 := by
    rintro h
    rw [h, mul_zero] at h1
    exact hZ'.ne' h1
  have hs : s = (4 * (1 + 6 * t ^ 2 + t ^ 4) * a + 4 * (t + t ^ 3) * (1 + 2 * b + c)) / D := by
    rw [eq_div_iff hD0]
    have := h2
    rw [h1, mul_assoc] at this
    have := mul_left_cancel₀ hP.ne' this
    linarith
  rw [hs]
  field_simp
  rw [hD]
  ring

/-- **The square cavity (P1), (1.2), (1.3).** Reinsert the four bonds of a square with cyclic
corners `v₀..v₃` at coupling `K` into an exterior `E` (coupling `K`) whose correlations have the
square's symmetry: `c(v_i v_{i+1}) = a`, `c(v₀v₂) = c(v₁v₃) = b`, `c(v₀v₁v₂v₃) = c`. With
`t = tanh K`, `h = 2b + c`, `D = 1 + t⁴ + 4a(t + t³) + 2ht²` and `N = t⁴ + a(t + 3t³) + ht²`:
`Z(E ∪ □) = cosh⁴ K · Z(E) · D`, and the mean correlation of the four reinserted bonds is
`t + (1 - t²) N/(t D)` (the per-edge occupation is `N/D`). The proof averages the square
polynomial identities of `curResp_cav_square_poly` against the Gibbs weights of `E`. -/
theorem curResp_square_cavity (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (v : Fin 4 → V) (hv : Function.Injective v)
    (hVs : ∀ i, v i ∈ Vs)
    (hdisj : Disjoint E {s(v 0, v 1), s(v 1, v 2), s(v 2, v 3), s(v 3, v 0)}) {K : ℝ}
    (hK : 0 < K) {a b c : ℝ}
    (ha : ∀ i : Fin 4, curResp_corr Vs E (fun _ ↦ K) {v i, v (i + 1)} = a)
    (hb : curResp_corr Vs E (fun _ ↦ K) {v 0, v 2} = b ∧
      curResp_corr Vs E (fun _ ↦ K) {v 1, v 3} = b)
    (hc : curResp_corr Vs E (fun _ ↦ K) {v 0, v 1, v 2, v 3} = c) :
    curResp_Zspin Vs (E ∪ {s(v 0, v 1), s(v 1, v 2), s(v 2, v 3), s(v 3, v 0)}) (fun _ ↦ K) =
        Real.cosh K ^ 4 * curResp_Zspin Vs E (fun _ ↦ K) *
          (1 + Real.tanh K ^ 4 + 4 * a * (Real.tanh K + Real.tanh K ^ 3) +
            2 * (2 * b + c) * Real.tanh K ^ 2) ∧
      (∑ i : Fin 4, curResp_corr Vs
          (E ∪ {s(v 0, v 1), s(v 1, v 2), s(v 2, v 3), s(v 3, v 0)}) (fun _ ↦ K)
          {v i, v (i + 1)}) / 4 =
        Real.tanh K + (1 - Real.tanh K ^ 2) *
          (Real.tanh K ^ 4 + a * (Real.tanh K + 3 * Real.tanh K ^ 3) +
            (2 * b + c) * Real.tanh K ^ 2) /
          (Real.tanh K * (1 + Real.tanh K ^ 4 + 4 * a * (Real.tanh K + Real.tanh K ^ 3) +
            2 * (2 * b + c) * Real.tanh K ^ 2)) := by
  -- the hypotheses `hE`, `hVs` are part of the setting but not needed for this computation
  have _ := hE
  have _ := hVs
  set F : Finset (Sym2 V) := {s(v 0, v 1), s(v 1, v 2), s(v 2, v 3), s(v 3, v 0)} with hF
  have e01 : (0 : Fin 4) + 1 = 1 := rfl
  have e12 : (1 : Fin 4) + 1 = 2 := rfl
  have e23 : (2 : Fin 4) + 1 = 3 := rfl
  have e30 : (3 : Fin 4) + 1 = 0 := rfl
  have ha0 := ha 0
  have ha1 := ha 1
  have ha2 := ha 2
  have ha3 := ha 3
  rw [e01] at ha0
  rw [e12] at ha1
  rw [e23] at ha2
  rw [e30] at ha3
  rw [Fin.sum_univ_four, e01, e12, e23, e30]
  -- the bond sum over `E ∪ F`
  have hsumF : ∀ S : Finset V, ∑ e ∈ E ∪ F, K * pairSpin S e = ∑ e ∈ E, K * pairSpin S e +
      (K * (spin S (v 0) * spin S (v 1)) + (K * (spin S (v 1) * spin S (v 2)) +
        (K * (spin S (v 2) * spin S (v 3)) + K * (spin S (v 3) * spin S (v 0))))) := by
    intro S
    rw [Finset.sum_union hdisj, hF, Finset.sum_insert (by simp [hv.eq_iff]),
      Finset.sum_insert (by simp [hv.eq_iff]),
      Finset.sum_insert (by simp [hv.eq_iff]), Finset.sum_singleton]
    rfl
  -- the reinserted weight
  have hW : ∀ S : Finset V, Real.exp (∑ e ∈ E ∪ F, K * pairSpin S e) =
      Real.exp (∑ e ∈ E, K * pairSpin S e) * Real.cosh K ^ 4 *
        ((1 + Real.tanh K * (spin S (v 0) * spin S (v 1))) *
          (1 + Real.tanh K * (spin S (v 1) * spin S (v 2))) *
          (1 + Real.tanh K * (spin S (v 2) * spin S (v 3))) *
          (1 + Real.tanh K * (spin S (v 3) * spin S (v 0)))) := by
    intro S
    rw [hsumF, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
      curResp_cav_exp_pm K _ (curResp_cav_spin_mul_cases S _ _),
      curResp_cav_exp_pm K _ (curResp_cav_spin_mul_cases S _ _),
      curResp_cav_exp_pm K _ (curResp_cav_spin_mul_cases S _ _),
      curResp_cav_exp_pm K _ (curResp_cav_spin_mul_cases S _ _)]
    ring
  have hpoly : ∀ S : Finset V, _ := fun S ↦ curResp_cav_square_poly (Real.tanh K)
    (spin S (v 0)) (spin S (v 1)) (spin S (v 2)) (spin S (v 3)) (curResp_cav_spin_cases S _)
    (curResp_cav_spin_cases S _) (curResp_cav_spin_cases S _) (curResp_cav_spin_cases S _)
  -- the linearised weights
  have I1 : ∀ S : Finset V, Real.exp (∑ e ∈ E ∪ F, K * pairSpin S e) =
      Real.cosh K ^ 4 * (1 + Real.tanh K ^ 4) * Real.exp (∑ e ∈ E, K * pairSpin S e) +
      Real.cosh K ^ 4 * (Real.tanh K + Real.tanh K ^ 3) *
        (spin S (v 0) * spin S (v 1) * Real.exp (∑ e ∈ E, K * pairSpin S e) +
          spin S (v 1) * spin S (v 2) * Real.exp (∑ e ∈ E, K * pairSpin S e) +
          spin S (v 2) * spin S (v 3) * Real.exp (∑ e ∈ E, K * pairSpin S e) +
          spin S (v 3) * spin S (v 0) * Real.exp (∑ e ∈ E, K * pairSpin S e)) +
      Real.cosh K ^ 4 * (2 * Real.tanh K ^ 2) *
        (spin S (v 0) * spin S (v 2) * Real.exp (∑ e ∈ E, K * pairSpin S e) +
          spin S (v 1) * spin S (v 3) * Real.exp (∑ e ∈ E, K * pairSpin S e) +
          spin S (v 0) * spin S (v 1) * spin S (v 2) * spin S (v 3) *
            Real.exp (∑ e ∈ E, K * pairSpin S e)) := by
    intro S
    rw [hW, (hpoly S).1]
    ring
  have I2 : ∀ S : Finset V,
      spin S (v 0) * spin S (v 1) * Real.exp (∑ e ∈ E ∪ F, K * pairSpin S e) +
        spin S (v 1) * spin S (v 2) * Real.exp (∑ e ∈ E ∪ F, K * pairSpin S e) +
        spin S (v 2) * spin S (v 3) * Real.exp (∑ e ∈ E ∪ F, K * pairSpin S e) +
        spin S (v 3) * spin S (v 0) * Real.exp (∑ e ∈ E ∪ F, K * pairSpin S e) =
      Real.cosh K ^ 4 * (1 + 6 * Real.tanh K ^ 2 + Real.tanh K ^ 4) *
        (spin S (v 0) * spin S (v 1) * Real.exp (∑ e ∈ E, K * pairSpin S e) +
          spin S (v 1) * spin S (v 2) * Real.exp (∑ e ∈ E, K * pairSpin S e) +
          spin S (v 2) * spin S (v 3) * Real.exp (∑ e ∈ E, K * pairSpin S e) +
          spin S (v 3) * spin S (v 0) * Real.exp (∑ e ∈ E, K * pairSpin S e)) +
      Real.cosh K ^ 4 * (4 * (Real.tanh K + Real.tanh K ^ 3)) *
        (Real.exp (∑ e ∈ E, K * pairSpin S e) +
          spin S (v 0) * spin S (v 2) * Real.exp (∑ e ∈ E, K * pairSpin S e) +
          spin S (v 1) * spin S (v 3) * Real.exp (∑ e ∈ E, K * pairSpin S e) +
          spin S (v 0) * spin S (v 1) * spin S (v 2) * spin S (v 3) *
            Real.exp (∑ e ∈ E, K * pairSpin S e)) := by
    intro S
    rw [hW]
    linear_combination (Real.exp (∑ e ∈ E, K * pairSpin S e) * Real.cosh K ^ 4) * (hpoly S).2
  -- the averages against the Gibbs weights
  have hsE : ∀ (E' : Finset (Sym2 V)) (A : Finset V), ∑ S ∈ Vs.powerset,
      (∏ x ∈ A, spin S x) * Real.exp (∑ e ∈ E', K * pairSpin S e) =
        curResp_Zspin Vs E' (fun _ ↦ K) * curResp_corr Vs E' (fun _ ↦ K) A :=
    fun E' A ↦ (curResp_cav_Zspin_mul_corr Vs E' _ A).symm
  have hpair : ∀ (E' : Finset (Sym2 V)) (i j : Fin 4), i ≠ j → ∑ S ∈ Vs.powerset,
      spin S (v i) * spin S (v j) * Real.exp (∑ e ∈ E', K * pairSpin S e) =
        curResp_Zspin Vs E' (fun _ ↦ K) * curResp_corr Vs E' (fun _ ↦ K) {v i, v j} := by
    intro E' i j hij
    rw [← hsE]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_pair (hv.ne hij)]
  have hquad : ∑ S ∈ Vs.powerset, spin S (v 0) * spin S (v 1) * spin S (v 2) * spin S (v 3) *
      Real.exp (∑ e ∈ E, K * pairSpin S e) = curResp_Zspin Vs E (fun _ ↦ K) * c := by
    rw [← hc, ← hsE]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_insert (by simp [hv.eq_iff]), Finset.prod_insert (by simp [hv.eq_iff]),
      Finset.prod_pair (hv.ne (by decide))]
    ring
  have hZE : ∑ S ∈ Vs.powerset, Real.exp (∑ e ∈ E, K * pairSpin S e) =
      curResp_Zspin Vs E (fun _ ↦ K) := rfl
  have hZEF : ∑ S ∈ Vs.powerset, Real.exp (∑ e ∈ E ∪ F, K * pairSpin S e) =
      curResp_Zspin Vs (E ∪ F) (fun _ ↦ K) := rfl
  have p01 := hpair E 0 1 (by decide)
  have p12 := hpair E 1 2 (by decide)
  have p23 := hpair E 2 3 (by decide)
  have p30 := hpair E 3 0 (by decide)
  have p02 := hpair E 0 2 (by decide)
  have p13 := hpair E 1 3 (by decide)
  rw [ha0] at p01
  rw [ha1] at p12
  rw [ha2] at p23
  rw [ha3] at p30
  rw [hb.1] at p02
  rw [hb.2] at p13
  have part1 : curResp_Zspin Vs (E ∪ F) (fun _ ↦ K) =
      Real.cosh K ^ 4 * curResp_Zspin Vs E (fun _ ↦ K) *
        (1 + Real.tanh K ^ 4 + 4 * a * (Real.tanh K + Real.tanh K ^ 3) +
          2 * (2 * b + c) * Real.tanh K ^ 2) := by
    rw [← hZEF, Finset.sum_congr rfl fun S _ ↦ I1 S]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum Vs.powerset]
    rw [p01, p12, p23, p30, p02, p13, hquad, hZE]
    ring
  refine ⟨part1, ?_⟩
  have hA : ∑ S ∈ Vs.powerset,
      (spin S (v 0) * spin S (v 1) * Real.exp (∑ e ∈ E ∪ F, K * pairSpin S e) +
        spin S (v 1) * spin S (v 2) * Real.exp (∑ e ∈ E ∪ F, K * pairSpin S e) +
        spin S (v 2) * spin S (v 3) * Real.exp (∑ e ∈ E ∪ F, K * pairSpin S e) +
        spin S (v 3) * spin S (v 0) * Real.exp (∑ e ∈ E ∪ F, K * pairSpin S e)) =
      curResp_Zspin Vs (E ∪ F) (fun _ ↦ K) *
        (curResp_corr Vs (E ∪ F) (fun _ ↦ K) {v 0, v 1} +
          curResp_corr Vs (E ∪ F) (fun _ ↦ K) {v 1, v 2} +
          curResp_corr Vs (E ∪ F) (fun _ ↦ K) {v 2, v 3} +
          curResp_corr Vs (E ∪ F) (fun _ ↦ K) {v 3, v 0}) := by
    simp only [Finset.sum_add_distrib]
    rw [hpair _ 0 1 (by decide), hpair _ 1 2 (by decide), hpair _ 2 3 (by decide),
      hpair _ 3 0 (by decide)]
    ring
  have hB : ∑ S ∈ Vs.powerset,
      (spin S (v 0) * spin S (v 1) * Real.exp (∑ e ∈ E ∪ F, K * pairSpin S e) +
        spin S (v 1) * spin S (v 2) * Real.exp (∑ e ∈ E ∪ F, K * pairSpin S e) +
        spin S (v 2) * spin S (v 3) * Real.exp (∑ e ∈ E ∪ F, K * pairSpin S e) +
        spin S (v 3) * spin S (v 0) * Real.exp (∑ e ∈ E ∪ F, K * pairSpin S e)) =
      Real.cosh K ^ 4 * curResp_Zspin Vs E (fun _ ↦ K) *
        (4 * (1 + 6 * Real.tanh K ^ 2 + Real.tanh K ^ 4) * a +
          4 * (Real.tanh K + Real.tanh K ^ 3) * (1 + 2 * b + c)) := by
    rw [Finset.sum_congr rfl fun S _ ↦ I2 S]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum Vs.powerset]
    rw [p01, p12, p23, p30, p02, p13, hquad, hZE]
    ring
  have htpos : 0 < Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hK) (Real.cosh_pos K)
  exact curResp_cav_final_alg
    (mul_pos (pow_pos (Real.cosh_pos K) 4) (curResp_cav_Zspin_pos Vs E _))
    (curResp_cav_Zspin_pos Vs (E ∪ F) _) htpos.ne' part1 (hA.symm.trans hB)

/-! ## The quotient algebra -/

/-- The symmetric differences of the four square bonds `{0,1}, {1,2}, {2,3}, {3,0}` of the
terminals, and of the few composites that occur in the square reinsertion operator, in one
canonical spelling. -/
theorem curResp_cav_symmDiff_table :
    symmDiff ({0, 1} : Finset (Fin 4)) {1, 2} = {0, 2} ∧
    symmDiff ({0, 1} : Finset (Fin 4)) {2, 3} = {0, 1, 2, 3} ∧
    symmDiff ({0, 1} : Finset (Fin 4)) {3, 0} = {1, 3} ∧
    symmDiff ({1, 2} : Finset (Fin 4)) {0, 1} = {0, 2} ∧
    symmDiff ({1, 2} : Finset (Fin 4)) {2, 3} = {1, 3} ∧
    symmDiff ({1, 2} : Finset (Fin 4)) {3, 0} = {0, 1, 2, 3} ∧
    symmDiff ({2, 3} : Finset (Fin 4)) {0, 1} = {0, 1, 2, 3} ∧
    symmDiff ({2, 3} : Finset (Fin 4)) {1, 2} = {1, 3} ∧
    symmDiff ({2, 3} : Finset (Fin 4)) {3, 0} = {0, 2} ∧
    symmDiff ({3, 0} : Finset (Fin 4)) {0, 1} = {1, 3} ∧
    symmDiff ({3, 0} : Finset (Fin 4)) {1, 2} = {0, 1, 2, 3} ∧
    symmDiff ({3, 0} : Finset (Fin 4)) {2, 3} = {0, 2} ∧
    symmDiff ({2, 3} : Finset (Fin 4)) {0, 2} = {3, 0} ∧
    symmDiff ({3, 0} : Finset (Fin 4)) {0, 2} = {2, 3} ∧
    symmDiff ({3, 0} : Finset (Fin 4)) {0, 1, 2, 3} = {1, 2} ∧
    symmDiff ({3, 0} : Finset (Fin 4)) {1, 3} = {0, 1} := by
  decide

/-- **The quotient algebra (2.1)-(2.4).** `C(x, a, b, c) = (4a, x + 2b + c, 4a, 4a)`; so the
projection `(x, a, h = 2b + c)` is closed under `C`, its kernel direction `(0, 0, 1, -2)` is
annihilated by `C`, and the square reinsertion operator is
`Π (I + t J_{ij}) = (1 - t²)² I + (t + t³) C + (t²/2) C²`. -/
theorem curResp_quotient_algebra (x a b c t : ℝ) (W : Finset (Fin 4) → ℝ) :
    curResp_C (curResp_vec x a b c) = curResp_vec (4 * a) (x + 2 * b + c) (4 * a) (4 * a) ∧
      curResp_C (curResp_vec 0 0 1 (-2)) = 0 ∧
      (let B1 := fun (T : Finset (Fin 4)) (U : Finset (Fin 4) → ℝ) (S : Finset (Fin 4)) ↦
          U S + t * curResp_shift T U S
       B1 {3, 0} (B1 {2, 3} (B1 {1, 2} (B1 {0, 1} W))) =
        fun S ↦ (1 - t ^ 2) ^ 2 * W S + (t + t ^ 3) * curResp_C W S +
          t ^ 2 / 2 * curResp_C (curResp_C W) S) := by
  refine ⟨?_, ?_, ?_⟩
  · funext S
    fin_cases S <;>
      simp (config := {decide := true}) only [curResp_C, curResp_shift, curResp_vec,
        ↓reduceIte] <;> ring
  · funext S
    fin_cases S <;>
      simp (config := {decide := true}) only [curResp_C, curResp_shift, curResp_vec,
        ↓reduceIte, Pi.zero_apply] <;> norm_num
  · intro B1
    funext S
    simp only [B1, curResp_C, curResp_shift, symmDiff_assoc, curResp_cav_symmDiff_table,
      symmDiff_self, symmDiff_bot]
    ring

end

end Ising3D
