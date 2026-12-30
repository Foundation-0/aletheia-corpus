import Mathlib
import ZilberPink.ModularCurves.AxSchanuel.Statements
import ZilberPink.ModularCurves.AxSchanuel.LieSubalgebra
import ZilberPink.ModularCurves.LocalBranches.UpperHalfPlane

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I.DerivationLieAlgebra

open MvPolynomial Filter Topology
open scoped MatrixGroups

noncomputable section

theorem det_cast (g : SL(2, ℤ)) :
    (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

theorem denom_ne (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have him : ((g 1 0 : ℤ) : ℝ) * z.im = 0 := by
    have h2 := congrArg Complex.im h
    simpa using h2
  have hc : (g 1 0 : ℂ) = 0 := by
    rcases mul_eq_zero.1 him with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  have hd : (g 1 1 : ℂ) = 0 := by
    rw [hc, zero_mul, zero_add] at h
    exact h
  have h3 := det_cast g
  rw [hc, hd] at h3
  simp at h3

theorem diff_eval {n : ℕ} {S0 : Finset (Fin n)} (Q : MvPolynomial S0 ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ => eval (fun k : S0 => z k) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have hfun : (fun z : Fin n → ℂ => eval (fun k : S0 => z k) (p + q)) =
        fun z => eval (fun k : S0 => z k) p + eval (fun k : S0 => z k) q := by
      funext z; simp
    rw [hfun]
    exact hp.add hq
  | mul_X p k hp =>
    have hfun : (fun z : Fin n → ℂ => eval (fun k : S0 => z k) (p * X k)) =
        fun z => eval (fun k : S0 => z k) p * z k := by
      funext z; simp
    rw [hfun]
    exact hp.mul (differentiable_apply (k : Fin n))

theorem good_poly {n : ℕ} {α0 : ZilberPinkModularCurves.Piece n} {α : ℂ → Fin n → ℂ} (hg : ZilberPinkModularCurves.I.Good α0 α)
    {S0 : Finset (Fin n)} (Q : MvPolynomial S0 ℂ) :
    (∀ u ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅, eval (fun k : S0 => α u k) Q = 0) ↔ Q ∈ ZilberPinkModularCurves.I.Iα α0 S0 :=
  hg _ (diff_eval Q).differentiableOn

theorem rat_poly {σ : Type} (Nf Df : σ → Polynomial ℂ) (Q : MvPolynomial σ ℂ) :
    ∃ P E : Polynomial ℂ, ∀ s : ℂ, (∀ k, (Df k).eval s ≠ 0) →
      E.eval s ≠ 0 ∧ eval (fun k => (Nf k).eval s / (Df k).eval s) Q * E.eval s = P.eval s := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, 1, fun s _ => ⟨by simp, by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨P1, E1, h1⟩ := hp
    obtain ⟨P2, E2, h2⟩ := hq
    refine ⟨P1 * E2 + P2 * E1, E1 * E2, fun s hs => ?_⟩
    obtain ⟨e1, f1⟩ := h1 s hs
    obtain ⟨e2, f2⟩ := h2 s hs
    refine ⟨by simp [e1, e2], ?_⟩
    simp only [map_add, Polynomial.eval_add, Polynomial.eval_mul, ← f1, ← f2]
    ring
  | mul_X p k hp =>
    obtain ⟨P, E, h⟩ := hp
    refine ⟨P * Nf k, E * Df k, fun s hs => ?_⟩
    obtain ⟨e, f⟩ := h s hs
    refine ⟨by simp [e, hs k], ?_⟩
    simp only [map_mul, eval_X, Polynomial.eval_mul, ← f]
    field_simp
    rw [mul_div_assoc, div_self (hs k), mul_one]

theorem hasDeriv_eval {σ : Type} (w : σ → MvPolynomial σ ℂ) (x : ℂ → σ → ℂ) (v : σ → ℂ)
    (s0 : ℂ) (hx : ∀ k, HasDerivAt (fun s => x s k) (v k) s0)
    (hw : ∀ k, eval (x s0) (w k) = v k) (Q : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) Q) (eval (x s0) (MvPolynomial.mkDerivation ℂ w Q)) s0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.derivation_C] using hasDerivAt_const s0 a
  | add p q hp hq =>
    have hfun : (fun s => eval (x s) (p + q)) = fun s => eval (x s) p + eval (x s) q := by
      funext s; simp
    rw [hfun]
    exact (hp.add hq).congr_deriv (by simp [map_add])
  | mul_X p k hp =>
    have hfun : (fun s => eval (x s) (p * X k)) = fun s => eval (x s) p * x s k := by
      funext s; simp
    rw [hfun]
    refine (hp.mul (hx k)).congr_deriv ?_
    rw [Derivation.leibniz, MvPolynomial.mkDerivation_X]
    simp only [map_mul, eval_X, smul_eq_mul, map_add, hw k]
    ring

theorem beta_add_nat {n : ℕ} (P : ZilberPinkModularCurves.Piece n) (u : ℂ) (k : Fin n) (m : ℕ) :
    P.β (u + m) k = P.β u k + (m : ℂ) * (P.e k : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ZilberPinkModularCurves.Piece.β_add_one P (u + m) k
    push_cast
    rw [← add_assoc, h, ih]
    ring

end

end ZilberPinkModularCurves.I.DerivationLieAlgebra

namespace ZilberPinkModularCurves.I

open MvPolynomial Filter Topology
open scoped MatrixGroups

theorem arcVectorField_mem_holds : ZilberPinkModularCurves.I.I3c := by
  intro n X γ P _hover hgood Q hQ
  have hQa := (DerivationLieAlgebra.good_poly hgood Q).2 hQ
  apply (DerivationLieAlgebra.good_poly hgood _).1
  intro u hu
  have hzim : ∀ k : Fin n, 0 < (P.β u k).im := fun k => ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc P hu k
  let Nf : X.S0 → Polynomial ℂ := fun k => Polynomial.C ((γ k 0 0 : ℤ) : ℂ) *
    (Polynomial.C (P.β u k) + Polynomial.X * Polynomial.C (P.e k : ℂ)) + Polynomial.C ((γ k 0 1 : ℤ) : ℂ)
  let Df : X.S0 → Polynomial ℂ := fun k => Polynomial.C ((γ k 1 0 : ℤ) : ℂ) *
    (Polynomial.C (P.β u k) + Polynomial.X * Polynomial.C (P.e k : ℂ)) + Polynomial.C ((γ k 1 1 : ℤ) : ℂ)
  have hN : ∀ k s, (Nf k).eval s = (γ k 0 0 : ℂ) * (P.β u k + s * (P.e k : ℂ)) + (γ k 0 1 : ℂ) := by
    intro k s; simp [Nf]
  have hD : ∀ k s, (Df k).eval s = (γ k 1 0 : ℂ) * (P.β u k + s * (P.e k : ℂ)) + (γ k 1 1 : ℂ) := by
    intro k s; simp [Df]
  have hDne : ∀ (m : ℕ) k, (Df k).eval (m : ℂ) ≠ 0 := by
    intro m k
    rw [hD]
    apply DerivationLieAlgebra.denom_ne
    simpa using hzim k
  obtain ⟨Pp, E, hPE⟩ := DerivationLieAlgebra.rat_poly Nf Df Q
  have hPm : ∀ m : ℕ, Pp.eval (m : ℂ) = 0 := by
    intro m
    have hum : u + m ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
      have hu' : 0 < u.im := hu
      show 0 < (u + m).im
      simpa using hu'
    have h0 := hQa (u + m) hum
    obtain ⟨_, h1⟩ := hPE m (hDne m)
    rw [← h1]
    have hfun : (fun k : X.S0 => (Nf k).eval (m : ℂ) / (Df k).eval (m : ℂ)) =
        fun k : X.S0 => ZilberPinkModularCurves.I.arcOf γ P (u + m) k := by
      funext k
      simp only [ZilberPinkModularCurves.I.arcOf, ZilberPinkModularCurves.act, ZilberPinkModularCurves.moebiusActionComplex, DerivationLieAlgebra.beta_add_nat, hN, hD]
    rw [hfun, h0, zero_mul]
  have hP0 : Pp = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ)) Nat.cast_injective
    intro m
    exact hPm m
  have hev : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ k, (Df k).eval s ≠ 0 := by
    rw [Filter.eventually_all]
    intro k
    exact (Polynomial.continuous (Df k)).continuousAt.eventually_ne (by simpa using hDne 0 k)
  let x : ℂ → X.S0 → ℂ := fun s k => (Nf k).eval s / (Df k).eval s
  have hf0 : (fun s => eval (x s) Q) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    filter_upwards [hev] with s hs
    obtain ⟨hE, h1⟩ := hPE s hs
    rw [hP0, Polynomial.eval_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right hE
  let v : X.S0 → ℂ := fun k => (P.e k : ℂ) / ((γ k 1 0 : ℂ) * P.β u k + (γ k 1 1 : ℂ)) ^ 2
  have hx : ∀ k, HasDerivAt (fun s => x s k) (v k) 0 := by
    intro k
    have hD0 := hDne 0 k
    have h := (Polynomial.hasDerivAt (Nf k) 0).div (Polynomial.hasDerivAt (Df k) 0) (by simpa using hD0)
    refine h.congr_deriv ?_
    have hdet := DerivationLieAlgebra.det_cast (γ k)
    rw [hD] at hD0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hD0
    simp only [v, Nf, Df, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero, zero_mul, add_zero, zero_add, one_mul]
    field_simp
    linear_combination (P.e k : ℂ) * hdet
  have hw : ∀ k, eval (x 0) (ZilberPinkModularCurves.I.vecPoly (ZilberPinkModularCurves.I.xiArc γ P X.S0 k) k) = v k := by
    intro k
    have hD0 := hDne 0 k
    have hdet := DerivationLieAlgebra.det_cast (γ k)
    rw [hD] at hD0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hD0
    simp only [x, v, hN, hD, ZilberPinkModularCurves.I.vecPoly, ZilberPinkModularCurves.I.xiArc, ZilberPinkModularCurves.I.sq, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, eval_add, eval_mul, eval_C, eval_X, eval_pow, zero_mul, add_zero]
    push_cast
    field_simp
    linear_combination (P.e k : ℂ) * ((γ k 0 0 : ℂ) * (γ k 1 1 : ℂ) - (γ k 0 1 : ℂ) * (γ k 1 0 : ℂ) + 1) * hdet
  have hder := DerivationLieAlgebra.hasDeriv_eval _ x v 0 hx hw Q
  have h00 : HasDerivAt (fun s => eval (x s) Q) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hf0
  have hval := hder.unique h00
  have hx0 : x 0 = fun k : X.S0 => ZilberPinkModularCurves.I.arcOf γ P u k := by
    funext k
    simp [x, hN, hD, ZilberPinkModularCurves.I.arcOf, ZilberPinkModularCurves.act, ZilberPinkModularCurves.moebiusActionComplex]
  rw [hx0] at hval
  exact hval

end ZilberPinkModularCurves.I
