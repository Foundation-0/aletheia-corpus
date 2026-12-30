import PCurvature.Monodromy.ExponentialApproximation
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section
namespace PCurvatureTheory.Monodromy
open Hull Filter Real Polynomial
open Fintype (card)
variable {σ X R : Type} [Fintype σ] [DecidableEq σ] [Fintype X] {W : ℕ}

def cut [CommRing R] (W : ℕ) (y : PowerSeries R) : Fin W → R := fun k => y.coeff k

def tens [CommRing R] (u : σ → Fin W → R) : Jet Unit σ W R := fun k => ∏ s, u s (k.2 s)

theorem tens_smul [CommRing R] (o : σ → R) (u : σ → Fin W → R) : tens (fun s => o s • u s) = (∏ s, o s) • tens u := by
  ext; simp [tens, Finset.prod_mul_distrib]

variable [NormedCommRing R] [NormedAlgebra ℂ R]

variable (σ R W) in
def tensMap : MultilinearMap ℂ (fun _ : σ => Fin W → R) (Jet Unit σ W R) :=
  .pi fun k => (MultilinearMap.mkPiAlgebra ℂ σ R).compLinearMap fun s => LinearMap.proj (k.2 s)

def ev (W : ℕ) (f : X → Polynomial ℂ) (v : X → R) : Fin W → R := fun k => ∑ x, (f x).coeff k • v x

def coord (f : σ → X → Polynomial ℂ) (k : Unit × (σ → Fin W)) (μ : σ → X) : ℂ := ∏ s, (f s (μ s)).coeff (k.2 s)

def pair (W : ℕ) (f : σ → X → Polynomial ℂ) : ((σ → X) → R) →ₗ[ℂ] Jet Unit σ W R where
  toFun v k := ∑ μ, coord f k μ • v μ
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' c _ := by ext; simp [Finset.smul_sum, smul_comm c]

theorem tens_ev (f : σ → X → Polynomial ℂ) (v : σ → X → R) : tens (fun s => ev W (f s) (v s)) = pair W f fun μ => ∏ s, v s (μ s) := by
  ext; simp [tens, ev, pair, coord, Finset.prod_univ_sum, Finset.prod_smul]

theorem norm_tens_sub [Nonempty σ] {u u' : σ → Fin W → R} {N : ℕ} {C L : ℝ} (hN : 1 ≤ N) (hn : card σ ≤ exp (1 * N)) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (h : ∀ s, ‖u s‖ ≤ exp (C * N)) (h' : ∀ s, ‖u s - u' s‖ ≤ exp (-L * N)) : ‖tens u - tens u'‖ ≤ exp ((1 + card σ * (C + 1) - L) * N) := by
  refine (pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 fun k => ?_
  have a s := (norm_le_pi_norm _ (k.2 s)).trans (h s)
  have b s : ‖u s (k.2 s) - u' s (k.2 s)‖ ≤ _ := (norm_le_pi_norm _ (k.2 s)).trans (h' s)
  have := (ContinuousMultilinearMap.mkPiAlgebra ℂ σ R).norm_image_sub_le (fun s => u s (k.2 s)) fun s => u' s (k.2 s)
  refine this.trans (mul_le_exp (mul_le_exp (a := 1) (b := card σ * (C + 1)) ?_ ?_ le_rfl) ((pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 b))
  · exact (mul_le_of_le_one_left (by positivity) ContinuousMultilinearMap.norm_mkPiAlgebra_le).trans hn
  refine le_trans ?_ (pow_le_exp le_rfl _)
  refine (pow_le_pow_left₀ (by positivity) (max_le ?_ ?_) _).trans (pow_le_pow_right₀ (one_le_exp (by positivity)) (Nat.sub_le ..)) <;>
    refine (pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 fun s => ?_
  · exact (a s).trans (exp_le (by linarith))
  · exact (norm_le_norm_add_norm_sub _ _).trans (add_le_exp hN (a s) (b s))

theorem coeff_prod_toMv (f : σ → Polynomial ℂ) (k : σ →₀ ℕ) : (∏ s, toMvPolynomial s (f s)).coeff k = ∏ s, (f s).coeff (k s) := by
  have h s : toMvPolynomial s (f s) = ∑ j ∈ (f s).support, MvPolynomial.monomial (.single s j) ((f s).coeff j) := by
    conv_lhs => rw [(f s).as_sum_support_C_mul_X_pow]
    simp [MvPolynomial.C_mul_X_pow_eq_monomial]
  have e (j : σ → ℕ) : ∑ s, Finsupp.single s (j s) = k ↔ j = k := by simp [Finsupp.ext_iff, funext_iff, Finsupp.single_apply]
  simp only [h, Finset.prod_univ_sum, ← MvPolynomial.monomial_sum_prod, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, e,
    Finset.sum_ite_eq', ite_eq_left_iff]
  simpa [eq_comm (a := (0 : ℂ)), Finset.prod_eq_zero_iff] using fun s h => ⟨s, h⟩

theorem jet_pair (f : σ → X → Polynomial ℂ) (v : (σ → X) → ℂ) :
    jet W (fun _ : Unit => ∑ μ, v μ • ∏ s, toMvPolynomial s (f s (μ s))) = pair W f v := by
  ext k; change MvPolynomial.lcoeff ℂ _ _ = _
  rw [map_sum]; simp [pair, coord, coeff_prod_toMv, mul_comm]

theorem combo_entries {A : Type} [CommMonoid A] {ν : ℕ} (ζ : A →* Matrix (Fin ν) (Fin ν) ℂ) (p : X → A) (t : Finset σ) (i j : Fin ν) :
    Combo {v | ∃ a b : σ → Fin ν, v = fun μ : σ → X => ∏ s ∈ t, ζ (p (μ s)) (a s) (b s)} (ν ^ t.card) fun μ => ζ (∏ s ∈ t, p (μ s)) i j := by
  induction t using Finset.induction generalizing i with
  | empty =>
    obtain rfl | h := eq_or_ne i j
    · exact (Combo.mem (by exact ⟨fun _ => i, fun _ => i, by simp⟩)).mono (by simp)
    · simpa [h] using! Combo.zero.mono zero_le_one
  | insert s t hs ih =>
    have := Combo.sum (S := {v | ∃ a b : σ → Fin ν, v = fun μ : σ → X => ∏ s ∈ insert s t, ζ (p (μ s)) (a s) (b s)}) Finset.univ fun k _ =>
      combo_subset ((ih k).map (.mulLeft ℂ fun μ : σ → X => ζ (p (μ s)) i k)) (by
        rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
        refine ⟨Function.update a s i, Function.update b s k, funext fun μ => ?_⟩
        simp only [Finset.prod_insert hs, LinearMap.mulLeft_apply, Pi.mul_apply, Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun x hx => by simp [ne_of_mem_of_not_mem hx hs]))
    convert this using 1
    · simp [hs, pow_succ']
    · ext; simp [hs, Matrix.mul_apply]

end PCurvatureTheory.Monodromy
