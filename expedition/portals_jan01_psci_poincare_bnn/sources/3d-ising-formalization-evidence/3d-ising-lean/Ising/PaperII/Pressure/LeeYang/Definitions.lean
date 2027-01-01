import Ising.PaperII.Moments.Tori.FieldPressure
import Ising.Shared.Criticality.MeanField.Derivatives
import Ising.PaperII.MagneticField.Correlations.Definitions

/-!
# Stage P2E: finite-volume torus identities for every `L` (definitions and bridges)

Paper II ("Differential Galois theory and the exact free energy of the three-dimensional Ising
model"), unit U-C of the sections audit: the finite-volume statements of sections 2, 4.5, 5, 6
and 7 for every periodic cube, odd side included, at every real field, zero field included.

The objects are those of stage ExAH: the torus `InfraSite L`, the polynomial `exAH_Q L`, the
partition function `exAH_Z L K h`, the real polynomial `exAH_QR L K = Q_V(·, e^{-4K})`, its
complex zeros `exAH_zeros L K` (the paper's `r_j(y)`), the fold map `exAH_fold`
(`λ_j = exAH_fold r_j`) and the folded empirical measure `exAH_nuL L K` (the paper's
`ν_{V,y}`). Throughout `y = e^{-4K} = exAE_y K`, `ξ₀ = (1 - y)/4 = exAE_d K`, `V = L³`,
`t = e^{-2h}`, `w = sech² h = 1 / cosh h ^ 2`, `u = tanh h`.

Definitions of this stage:

* `p2E_psi L K h = V⁻¹ log Z_V(K, h)`, the finite-volume pressure `ψ_V(y, h)`
  (eq:model-pressure);
* `p2E_weight`, `p2E_gibbs`, `p2E_totalSpin`, `p2E_mag`: Boltzmann weight, thermal average
  `⟨A⟩_{K,h}` on the torus, total spin `Σ_i σ_i`, magnetization per spin `V⁻¹ ⟨Σ_i σ_i⟩`;
* `p2E_QF L y`, `p2E_WF L y`: the polynomials `Q_V(·, y)` and `W_V(y, ·)` (with
  `Q_V = (1 + t)^V W_V(y, t/(1 + t)²)`, i.e. `R_V = W_V(y, s)`) over an arbitrary commutative
  ring; `p2E_RV L K ξ = W_V(y, ξ/(1 - y))`, the invariant ratio `R_V` as a function of `ξ`;
* `p2E_mom L K n = V⁻¹ Σ_j λ_j^n`, the finite-volume moment `m_{V,n}(y)` as an explicit sum
  over the zeros (`p2E_mom_eq_integral`: it is `∫ λ^n dν_{V,y}`; `p2E_mom_bracket`: it is the
  paper's defining expression `4^{-n} [binom(2n,n) - (2/V) Σ_m binom(2n,n+m) H_m[Q_V](y)]`);
* `p2E_res L K w = V⁻¹ Σ_j (1 - w λ_j)⁻¹ = ∫ dν_{V,y}(λ)/(1 - wλ)`, the resolvent of the folded
  zeros (this is `𝒯_V(ξ₀ w, y)`, and it makes sense at `y = 1` too); `p2E_resC`, the same for
  complex `w`;
* `p2E_alpha K r = (2 + r + r⁻¹)/(1 - y)` for a zero `r` on the unit circle (real, written
  `4 λ/(1 - y)`), `p2E_BV L K n = (2V)⁻¹ Σ_j α_j^n` (the paper's `B_{V,n}(y)` of (eq:fold)),
  `p2E_trace L K ξ = V⁻¹ Σ_j (1 - ξ α_j)⁻¹` (the paper's `𝒯_V(ξ, y)`, (eq:response-trace)),
  `p2E_calB L K ξ = (2V)⁻¹ Σ_j ξ α_j/(1 - ξ α_j)` (the paper's `ℬ_V(ξ, y)`, (eq:Bresolvent)).

The truncated zero-field pressure `ψ^{[N]}(y, 0)` of (eq:truncated-pressure) is the library's
`exAP_psiSeries N K 0`.

The file also contains the general lemmas on sums over multisets used by the stage.
-/

open Polynomial MeasureTheory

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The model on the torus -/

/-- The finite-volume pressure `ψ_V(y, h) = V⁻¹ log Z_V(K, h)` of (eq:model-pressure) on the
periodic cube of side `L`, `V = L³`, `y = e^{-4K}`. -/
def p2E_psi (L : ℕ) [NeZero L] (K h : ℝ) : ℝ := Real.log (exAH_Z L K h) / (L : ℝ) ^ 3

/-- The Boltzmann weight `exp(K Σ_{bonds} σ_i σ_j + h Σ_i σ_i)` of the configuration with minus
set `S` on the torus (eq:model-partition). -/
def p2E_weight (L : ℕ) [NeZero L] (K h : ℝ) (S : Finset (InfraSite L)) : ℝ :=
  Real.exp (K * ∑ b : InfraSite L × Fin 3, spin S b.1 * spin S (b.1 + infraUnit L b.2) +
    h * ∑ x : InfraSite L, spin S x)

/-- The thermal average `⟨A⟩_{K,h}` on the torus: `Σ_σ A(σ) e^{-βH(σ)} / Z_V(K, h)`. -/
def p2E_gibbs (L : ℕ) [NeZero L] (K h : ℝ) (A : Finset (InfraSite L) → ℝ) : ℝ :=
  (∑ S : Finset (InfraSite L), A S * p2E_weight L K h S) / exAH_Z L K h

/-- The total spin `Σ_{i ∈ Λ_L} σ_i` of the configuration with minus set `S`
(eq:model-spin-sum). -/
def p2E_totalSpin (L : ℕ) [NeZero L] (S : Finset (InfraSite L)) : ℝ :=
  ∑ x : InfraSite L, spin S x

/-- The magnetization per spin `V⁻¹ ⟨Σ_i σ_i⟩_{K,h}` of the torus. -/
def p2E_mag (L : ℕ) [NeZero L] (K h : ℝ) : ℝ :=
  p2E_gibbs L K h (p2E_totalSpin L) / (L : ℝ) ^ 3

/-! ### The polynomials over a general ring -/

/-- The polynomial `Q_V(·, y)` in `t` at a point `y` of a commutative ring `F`. -/
def p2E_QF {F : Type*} [CommRing F] (L : ℕ) [NeZero L] (y : F) : F[X] :=
  (exAH_Q L).map (eval₂RingHom (Int.castRingHom F) y)

/-- The polynomial `W_V(y, ·)` in `s` at a point `y` of a commutative ring `F`:
`Q_V(t, y) = (1 + t)^V W_V(y, t/(1 + t)²)`, so that `R_V = Q_V/(1 + t)^V = W_V(y, s)`. -/
def p2E_WF {F : Type*} [CommRing F] (L : ℕ) [NeZero L] (y : F) : F[X] :=
  (exAH_W L).map (eval₂RingHom (Int.castRingHom F) y)

/-- The invariant ratio `R_V = Q_V/(1 + t)^V` of (eq:invariant-ratio) as a function of
`ξ = (1 - y) t/(1 + t)²` at `y = e^{-4K}`: the polynomial `W_V(y, ξ/(1 - y))` in `ξ`. -/
def p2E_RV (L : ℕ) [NeZero L] (K ξ : ℝ) : ℝ :=
  (p2E_WF L (exAE_y K)).eval (ξ / (1 - exAE_y K))

/-! ### The folded zeros -/

/-- The finite-volume moment `m_{V,n}(y) = V⁻¹ Σ_j λ_j(y)^n` of (eq:moment-trace), as an
explicit sum over the zeros `r_j` of `Q_V(·, y)`, `λ_j = (2 + r_j + r_j⁻¹)/4`. -/
def p2E_mom (L : ℕ) [NeZero L] (K : ℝ) (n : ℕ) : ℝ :=
  ((exAH_zeros L K).map fun ζ ↦ exAH_fold ζ ^ n).sum / (L : ℝ) ^ 3

/-- The resolvent of the folded zeros, `V⁻¹ Σ_j (1 - w λ_j)⁻¹ = ∫ dν_{V,y}(λ)/(1 - wλ)`, the
left-hand side of (eq:moment-resolvent); it is `𝒯_V(ξ₀ w, y)` for `0 < y < 1`. -/
def p2E_res (L : ℕ) [NeZero L] (K w : ℝ) : ℝ :=
  ((exAH_zeros L K).map fun ζ ↦ (1 - w * exAH_fold ζ)⁻¹).sum / (L : ℝ) ^ 3

/-- The resolvent of the folded zeros at a complex `w`. -/
def p2E_resC (L : ℕ) [NeZero L] (K : ℝ) (w : ℂ) : ℂ :=
  ((exAH_zeros L K).map fun ζ ↦ (1 - w * (exAH_fold ζ : ℂ))⁻¹).sum / (L : ℂ) ^ 3

/-- The paper's `α_j = (2 + r_j + r_j⁻¹)/(1 - y)` at a zero `r_j = ζ` on the unit circle, where
`2 + ζ + ζ⁻¹ = 2 + 2 Re ζ = 4 λ` is real (`p2E_alpha_eq`); `y = e^{-4K}`, to be used for
`K ≠ 0`. -/
def p2E_alpha (K : ℝ) (ζ : ℂ) : ℝ := 4 * exAH_fold ζ / (1 - exAE_y K)

/-- The paper's `B_{V,n}(y) = (2V)⁻¹ Tr(α^n) = (2V)⁻¹ Σ_j α_j^n` of (eq:fold), at
`y = e^{-4K}`, through the zeros. -/
def p2E_BV (L : ℕ) [NeZero L] (K : ℝ) (n : ℕ) : ℝ :=
  ((exAH_zeros L K).map fun ζ ↦ p2E_alpha K ζ ^ n).sum / (2 * (L : ℝ) ^ 3)

/-- The normalized trace `𝒯_V(ξ, y) = V⁻¹ Tr((1 - ξα)⁻¹) = V⁻¹ Σ_j (1 - ξ α_j)⁻¹` of
(eq:response-trace), at `y = e^{-4K}`, through the zeros. -/
def p2E_trace (L : ℕ) [NeZero L] (K ξ : ℝ) : ℝ :=
  ((exAH_zeros L K).map fun ζ ↦ (1 - ξ * p2E_alpha K ζ)⁻¹).sum / (L : ℝ) ^ 3

/-- The resolvent `ℬ_V(ξ, y) = (2V)⁻¹ Tr(ξα/(1 - ξα)) = (2V)⁻¹ Σ_j ξ α_j/(1 - ξ α_j)` of
(eq:Bresolvent), at `y = e^{-4K}`, through the zeros. -/
def p2E_calB (L : ℕ) [NeZero L] (K ξ : ℝ) : ℝ :=
  ((exAH_zeros L K).map fun ζ ↦ ξ * p2E_alpha K ζ / (1 - ξ * p2E_alpha K ζ)).sum /
    (2 * (L : ℝ) ^ 3)

/-! ### Sums over multisets -/

/-- A termwise convergent family of series indexed by a multiset sums to the sum of the
limits. -/
theorem p2E_ms_hasSum {α E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Multiset α) (f : α → ℕ → E) (g : α → E) (h : ∀ a ∈ s, HasSum (f a) (g a)) :
    HasSum (fun n ↦ (s.map fun a ↦ f a n).sum) (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

/-- The derivative of a sum over a multiset is the sum of the derivatives. -/
theorem p2E_ms_hasDerivAt {α 𝕜 : Type*} [NontriviallyNormedField 𝕜] (s : Multiset α)
    (f : α → 𝕜 → 𝕜) (f' : α → 𝕜) (x : 𝕜) (h : ∀ a ∈ s, HasDerivAt (f a) (f' a) x) :
    HasDerivAt (fun x ↦ (s.map fun a ↦ f a x).sum) (s.map f').sum x := by
  induction s using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : 𝕜)
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

/-- A sum over a multiset of terms of norm at most `c` has norm at most `card · c`. -/
theorem p2E_ms_norm_sum_le {α E : Type*} [SeminormedAddCommGroup E] (s : Multiset α)
    (f : α → E) (c : ℝ) (h : ∀ a ∈ s, ‖f a‖ ≤ c) :
    ‖(s.map f).sum‖ ≤ Multiset.card s * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)
    have h3 := norm_add_le (f a) (s.map f).sum
    linarith

/-! ### First bridges -/

/-- The partition function is the sum of the Boltzmann weights. -/
theorem p2E_Z_eq_sum_weight (L : ℕ) [NeZero L] (K h : ℝ) :
    exAH_Z L K h = ∑ S : Finset (InfraSite L), p2E_weight L K h S := rfl

/-- The real polynomial `Q_V(·, e^{-4K})` of the library is `p2E_QF` at `y = e^{-4K}`. -/
theorem p2E_QF_real (L : ℕ) [NeZero L] (K : ℝ) : p2E_QF L (exAE_y K) = exAH_QR L K := rfl

/-- The moment `m_{V,n}(y)` is the `n`-th moment of the folded empirical measure `ν_{V,y}` of
the library: `m_{V,n}(y) = ∫ λ^n dν_{V,y}(λ)` (eq:moment-measure). -/
theorem p2E_mom_eq_integral (L : ℕ) [NeZero L] (K : ℝ) (n : ℕ) :
    p2E_mom L K n = ∫ t, t ^ n ∂(exAH_nuL L K) :=
  (exAH_integral_nuL L K fun t ↦ t ^ n).symm

/-- The moment `m_{V,n}(y)` in the notation `exAB_moment` of the library. -/
theorem p2E_mom_eq_moment (L : ℕ) [NeZero L] (K : ℝ) (n : ℕ) :
    p2E_mom L K n = exAB_moment (exAH_nuL L K) n :=
  p2E_mom_eq_integral L K n

/-- The resolvent of the folded zeros is the integral `∫ dν_{V,y}(λ)/(1 - wλ)` against the
folded empirical measure. -/
theorem p2E_res_eq_integral (L : ℕ) [NeZero L] (K w : ℝ) :
    p2E_res L K w = ∫ t, (1 - w * t)⁻¹ ∂(exAH_nuL L K) :=
  (exAH_integral_nuL L K fun t ↦ (1 - w * t)⁻¹).symm

/-- The complex resolvent at a real point is the real resolvent. -/
theorem p2E_resC_ofReal (L : ℕ) [NeZero L] (K w : ℝ) :
    p2E_resC L K (w : ℂ) = (p2E_res L K w : ℂ) := by
  have h : ((((exAH_zeros L K).map fun ζ ↦ (1 - w * exAH_fold ζ)⁻¹).sum : ℝ) : ℂ) =
      ((exAH_zeros L K).map fun ζ ↦ (1 - (w : ℂ) * (exAH_fold ζ : ℂ))⁻¹).sum := by
    rw [← Complex.ofRealHom_eq_coe, map_multiset_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun ζ _ ↦ ?_)
    simp
  rw [p2E_resC, p2E_res, ← h]
  push_cast
  rfl

/-- `ξ₀ α_j = λ_j` for `K ≠ 0` (i.e. `y ≠ 1`), `ξ₀ = (1 - y)/4`. -/
theorem p2E_d_mul_alpha (K : ℝ) (hK : K ≠ 0) (ζ : ℂ) :
    exAE_d K * p2E_alpha K ζ = exAH_fold ζ := by
  have hy : 1 - exAE_y K ≠ 0 := by
    rw [exAE_y, sub_ne_zero]
    intro h
    have h1 : Real.exp (-4 * K) = Real.exp 0 := by rw [Real.exp_zero]; exact h.symm
    have h2 := Real.exp_injective h1
    apply hK
    linarith
  rw [exAE_d, p2E_alpha]
  field_simp

/-- The paper's `α_j = (2 + r_j + r_j⁻¹)/(1 - y)` at a point `ζ = r_j` of the unit circle. -/
theorem p2E_alpha_eq (K : ℝ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    (p2E_alpha K ζ : ℂ) = (2 + ζ + ζ⁻¹) / (1 - (exAE_y K : ℂ)) := by
  have h1 : ζ⁻¹ = (starRingEnd ℂ) ζ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hζ]
    simp
  have h2 : (2 : ℂ) + ζ + ζ⁻¹ = ((4 * exAH_fold ζ : ℝ) : ℂ) := by
    rw [h1, add_assoc, Complex.add_conj, exAH_fold]
    push_cast
    ring
  rw [h2, p2E_alpha]
  push_cast
  ring

/-- **(eq:finite-fourier-coefficient), (eq:moment-trace).** For `K ≠ 0` (`0 < y < 1` when
`K > 0`), `m_{V,n}(y) = 2 ξ₀^n B_{V,n}(y)` for every `n` and every `L`. -/
theorem p2E_mom_eq_BV (L : ℕ) [NeZero L] (K : ℝ) (hK : K ≠ 0) (n : ℕ) :
    p2E_mom L K n = 2 * exAE_d K ^ n * p2E_BV L K n := by
  have h : ((exAH_zeros L K).map fun ζ ↦ exAH_fold ζ ^ n) =
      (exAH_zeros L K).map fun ζ ↦ exAE_d K ^ n * p2E_alpha K ζ ^ n := by
    refine Multiset.map_congr rfl fun ζ _ ↦ ?_
    rw [← mul_pow, p2E_d_mul_alpha K hK]
  have hL0 : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  rw [p2E_mom, p2E_BV, h, Multiset.sum_map_mul_left]
  field_simp

/-- For `K ≠ 0` the trace `𝒯_V(ξ₀ w, y)` is the resolvent of the folded zeros at `w`. -/
theorem p2E_trace_eq_res (L : ℕ) [NeZero L] (K : ℝ) (hK : K ≠ 0) (w : ℝ) :
    p2E_trace L K (exAE_d K * w) = p2E_res L K w := by
  rw [p2E_trace, p2E_res]
  congr 2
  refine Multiset.map_congr rfl fun ζ _ ↦ ?_
  rw [mul_right_comm, p2E_d_mul_alpha K hK, mul_comm]

end

end Ising3D
