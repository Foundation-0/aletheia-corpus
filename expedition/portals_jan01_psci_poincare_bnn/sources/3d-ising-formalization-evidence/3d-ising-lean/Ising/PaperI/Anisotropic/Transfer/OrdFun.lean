import Ising.PaperI.Anisotropic.Functions.DifferentialTranscendence
import Ising.PaperI.Anisotropic.Transfer.Euler

/-!
# The anisotropic theorem for the germs as functions, ordinary `u`-derivatives

`manuscript/ising_obstructions_combined.tex`, l.165-184. Theorem `aniso:main` says that the jets
`(u∂_u)^a ∂_q^b h` of each germ `h ∈ {𝓕, 𝒫, 𝒢, 𝒵}` are algebraically independent over
`ℂ(q, u)`, and l.171 says that powers of `δ = u∂_u` and ordinary `u`-derivatives differ by an
invertible triangular change of jet variables, so that the theorem holds equally for the jets
`∂_u^a ∂_q^b h`. The library has the theorem for the germs as holomorphic functions on the
polydisc `|q|, |u| < 121/10000` with Euler jets (`combR_aniso_function_no_ADE`) and for the
formal germs with ordinary jets (`combQA_aniso_main_ord`). This file proves it for the germs as
functions with ordinary jets.

* `combQAOrd_jet G a b = ∂_u^a ∂_q^b G` for a function `G` of `(q, u)` and `combQAOrd_ADE2On`:
  a nonzero polynomial with coefficients in `ℂ[q, u]` in finitely many of these jets vanishes at
  every point of a polydisc. These are `combR_jet` and `combR_ADE2On` with `∂_u`
  (`lowTA_derivU`) in place of `u∂_u` (`lowTA_deltaU`).
* `combQAOrd_DSOn_jet`: the ordinary jets of the sum of a convergent double power series are
  the sums of the formal ordinary jets `combQA_ordJet` (termwise differentiation).
* `combQAOrd_ADE2On_iff_formal`, `combQAOrd_eulerADE2On_iff_formal`: for the sum `G` of a
  convergent double series `S` on a polydisc, an equation on the polydisc is the same as a formal
  equation for `S`, for ordinary jets and for Euler jets: the evaluated polynomial is the sum of
  the formal polynomial in the formal jets, and the coefficients of a convergent double series
  are unique.
* `combQAOrd_ADE2On_iff_euler`: hence, by the triangular change of jets
  `combQA_satisfiesADE₂_iff_ord`, such a function satisfies an equation in the ordinary jets on
  the polydisc iff it satisfies one in the Euler jets there.
* `combQAOrd_aniso_function_no_ADE`: none of the four functions `𝓕, 𝒫, 𝒢, 𝒵` satisfies an
  algebraic partial differential equation in the jets `∂_u^a ∂_q^b h` on any polydisc of radius
  `0 < r ≤ 121/10000`.
-/

set_option autoImplicit false

open Filter Topology

namespace Ising3D

/-- The ordinary mixed jet `∂_u^a ∂_q^b G` of a function of `(q, u)`: `b` partial derivatives
in the first variable followed by `a` partial derivatives in the second one. -/
noncomputable def combQAOrd_jet (G : ℂ × ℂ → ℂ) (a b : ℕ) : ℂ × ℂ → ℂ :=
  lowTA_derivU^[a] (combR_derivQ^[b] G)

/-- `G` satisfies an algebraic partial differential equation in the ordinary jets on the polydisc
of radius `r`: a nonzero polynomial with coefficients in `ℂ[q, u]` in the jets `∂_u^a ∂_q^b G`
vanishes at every point of the polydisc. -/
def combQAOrd_ADE2On (G : ℂ × ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ P : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧ ∀ x ∈ lowTA_polydisc r,
    MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2])
      (fun ab ↦ combQAOrd_jet G ab.1 ab.2 x) P = 0

/-- The jet of order `(0, 0)` is the function itself. -/
theorem combQAOrd_jet_zero_zero (G : ℂ × ℂ → ℂ) : combQAOrd_jet G 0 0 = G := rfl

/-- The jets `∂_q^(b+1) G` are obtained by one more complex derivative in `q` at fixed `u`. -/
theorem combQAOrd_jet_zero_succ (G : ℂ × ℂ → ℂ) (b : ℕ) (x : ℂ × ℂ) :
    combQAOrd_jet G 0 (b + 1) x = deriv (fun q ↦ combQAOrd_jet G 0 b (q, x.2)) x.1 := by
  simp only [combQAOrd_jet, Function.iterate_zero, id, Function.iterate_succ_apply']
  rfl

/-- The jets `∂_u^(a+1) ∂_q^b G` are obtained by one more complex derivative in `u` at fixed
`q`. -/
theorem combQAOrd_jet_succ (G : ℂ × ℂ → ℂ) (a b : ℕ) (x : ℂ × ℂ) :
    combQAOrd_jet G (a + 1) b x = deriv (fun u ↦ combQAOrd_jet G a b (x.1, u)) x.2 := by
  simp only [combQAOrd_jet, Function.iterate_succ_apply']
  rfl

/-- **Ordinary mixed jets.** The jet `∂_u^a ∂_q^b G` of the sum of a convergent double power
series is the sum of the formal ordinary jet `combQA_ordJet φ a b`. -/
theorem combQAOrd_DSOn_jet {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) (a b : ℕ) :
    lowTA_DSOn (combQA_ordJet φ a b) (combQAOrd_jet G a b) r :=
  lowTA_DSOn_jetOrd (combR_anisoFun_DSOn_iterDerivQ hφ b) a

/-- **Euler mixed jets.** The jet `(u∂_u)^a ∂_q^b G` of the sum of a convergent double power
series is the sum of the formal mixed jet `mixedJet φ a b`. -/
theorem combQAOrd_DSOn_eulerJet {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) (a b : ℕ) : lowTA_DSOn (mixedJet φ a b) (combR_jet G a b) r :=
  combR_anisoFun_DSOn_mixedJet hφ a b

/-- The sum of the zero series vanishes on the polydisc. -/
theorem combQAOrd_DSOn_zero_apply {G : ℂ × ℂ → ℂ} {r : ℝ} (h : lowTA_DSOn 0 G r) {x : ℂ × ℂ}
    (hx : x ∈ lowTA_polydisc r) : G x = 0 := by
  have h2 := (h x hx).2
  simp only [map_zero, zero_mul] at h2
  exact h2.unique hasSum_zero

/-- **Vanishing on the polydisc is formal vanishing.** For jets `g_i` that are the sums of
convergent double power series `J_i` on a polydisc of radius `r > 0`, a polynomial `P` with
coefficients in `ℂ[q, u]` vanishes on the `g_i` at every point of the polydisc iff it vanishes on
the formal series `J_i`. -/
theorem combQAOrd_eval_eq_zero_iff {ι : Type*} {J : ι → MvPowerSeries (Fin 2) ℂ}
    {g : ι → ℂ × ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hJ : ∀ i, lowTA_DSOn (J i) (g i) r)
    (P : MvPolynomial ι (MvPolynomial (Fin 2) ℂ)) :
    (∀ x ∈ lowTA_polydisc r,
        MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun i ↦ g i x) P = 0) ↔
      MvPolynomial.aeval J P = 0 := by
  have key := combR_anisoFun_DSOn_aeval hJ P
  constructor
  · intro hzero
    exact lowTA_DSOn_unique hr key (lowTA_DSOn_zero hzero)
  · intro hPx x hx
    rw [hPx] at key
    exact combQAOrd_DSOn_zero_apply key hx

/-- **Analytic and formal equations, ordinary jets.** If `G` is the sum of the convergent double
power series `S` on the polydisc of radius `r > 0`, then `G` satisfies an algebraic partial
differential equation in the jets `∂_u^a ∂_q^b G` on the polydisc iff `S` satisfies one in the
formal ordinary jets (with the same polynomial). -/
theorem combQAOrd_ADE2On_iff_formal {G : ℂ × ℂ → ℂ} {S : MvPowerSeries (Fin 2) ℂ} {r : ℝ}
    (hr : 0 < r) (hS : lowTA_DSOn S G r) :
    combQAOrd_ADE2On G r ↔ combQA_SatisfiesADE₂Ord S := by
  have key := fun P : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) ℂ) ↦
    combQAOrd_eval_eq_zero_iff hr (J := fun ab : ℕ × ℕ ↦ combQA_ordJet S ab.1 ab.2)
      (g := fun ab : ℕ × ℕ ↦ combQAOrd_jet G ab.1 ab.2)
      (fun ab ↦ combQAOrd_DSOn_jet hS ab.1 ab.2) P
  exact ⟨fun ⟨P, hP, h⟩ ↦ ⟨P, hP, (key P).1 h⟩, fun ⟨P, hP, h⟩ ↦ ⟨P, hP, (key P).2 h⟩⟩

/-- **Analytic and formal equations, Euler jets.** If `G` is the sum of the convergent double
power series `S` on the polydisc of radius `r > 0`, then `G` satisfies an algebraic partial
differential equation in the jets `(u∂_u)^a ∂_q^b G` on the polydisc iff `S` satisfies one in
the formal mixed jets. (The forward implication is `combR_SatisfiesADE₂_of_ADE2On`.) -/
theorem combQAOrd_eulerADE2On_iff_formal {G : ℂ × ℂ → ℂ} {S : MvPowerSeries (Fin 2) ℂ} {r : ℝ}
    (hr : 0 < r) (hS : lowTA_DSOn S G r) : combR_ADE2On G r ↔ SatisfiesADE₂ S := by
  have key := fun P : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) ℂ) ↦
    combQAOrd_eval_eq_zero_iff hr (J := fun ab : ℕ × ℕ ↦ mixedJet S ab.1 ab.2)
      (g := fun ab : ℕ × ℕ ↦ combR_jet G ab.1 ab.2)
      (fun ab ↦ combQAOrd_DSOn_eulerJet hS ab.1 ab.2) P
  exact ⟨fun ⟨P, hP, h⟩ ↦ ⟨P, hP, (key P).1 h⟩, fun ⟨P, hP, h⟩ ↦ ⟨P, hP, (key P).2 h⟩⟩

/-- **The bridge for ordinary jets** (the analogue of `combR_SatisfiesADE₂_of_ADE2On`): an
algebraic partial differential equation in the ordinary jets `∂_u^a ∂_q^b` satisfied on a
polydisc by the sum of a convergent two-variable series is satisfied by the formal series. -/
theorem combQAOrd_satisfiesADE₂Ord_of_ADE2On (G : ℂ × ℂ → ℂ) (S : MvPowerSeries (Fin 2) ℂ)
    {r : ℝ} (hr : 0 < r)
    (hS : ∀ x ∈ lowTA_polydisc r, HasSum (fun e : Fin 2 →₀ ℕ ↦
      MvPowerSeries.coeff e S * x.1 ^ e 0 * x.2 ^ e 1) (G x))
    (h : combQAOrd_ADE2On G r) : combQA_SatisfiesADE₂Ord S :=
  (combQAOrd_ADE2On_iff_formal hr (combR_anisoFun_DSOn_of_hasSum hS)).1 h

/-- **The triangular change of jets for functions** (l.171): the sum `G` of a convergent
two-variable power series on the polydisc of radius `r > 0` satisfies a nonzero algebraic partial
differential equation over `ℂ[q, u]` in the ordinary jets `∂_u^a ∂_q^b G` on the polydisc iff it
satisfies one in the Euler jets `(u∂_u)^a ∂_q^b G` there. -/
theorem combQAOrd_ADE2On_iff_euler (G : ℂ × ℂ → ℂ) (S : MvPowerSeries (Fin 2) ℂ) {r : ℝ}
    (hr : 0 < r)
    (hS : ∀ x ∈ lowTA_polydisc r, HasSum (fun e : Fin 2 →₀ ℕ ↦
      MvPowerSeries.coeff e S * x.1 ^ e 0 * x.2 ^ e 1) (G x)) :
    combQAOrd_ADE2On G r ↔ combR_ADE2On G r := by
  have hφ := combR_anisoFun_DSOn_of_hasSum hS
  rw [combQAOrd_ADE2On_iff_formal hr hφ, combQAOrd_eulerADE2On_iff_formal hr hφ,
    combQA_satisfiesADE₂_iff_ord]

/-- **Theorem `aniso:main` for the germs as functions, ordinary `u`-derivatives** (l.165-184
with the sentence at l.171): for `h ∈ {𝓕, 𝒫, 𝒢, 𝒵}` no nonzero polynomial with coefficients in
`ℂ[q, u]` in the jets `∂_u^a ∂_q^b h` vanishes on any polydisc `|q|, |u| < r` with
`0 < r ≤ 121/10000` (polynomial coefficients are equivalent to coefficients in `ℂ(q, u)` after
clearing denominators). -/
theorem combQAOrd_aniso_function_no_ADE {r : ℝ} (hr : 0 < r) (hr' : r ≤ 121 / 10000) :
    ¬ combQAOrd_ADE2On combR_anisoF r ∧ ¬ combQAOrd_ADE2On combR_anisoP r ∧
      ¬ combQAOrd_ADE2On combR_anisoG r ∧ ¬ combQAOrd_ADE2On combR_anisoZ r := by
  have key : ∀ (G : ℂ × ℂ → ℂ) (S : MvPowerSeries (Fin 2) ℂ),
      (∀ x ∈ lowTA_polydisc (121 / 10000), HasSum (fun e : Fin 2 →₀ ℕ ↦
        MvPowerSeries.coeff e S * x.1 ^ e 0 * x.2 ^ e 1) (G x)) →
      ¬ combQA_SatisfiesADE₂Ord S → ¬ combQAOrd_ADE2On G r :=
    fun G S hS hS' h ↦ hS' (combQAOrd_satisfiesADE₂Ord_of_ADE2On G S hr
      (fun x hx ↦ hS x ⟨hx.1.trans_le hr', hx.2.trans_le hr'⟩) h)
  exact ⟨key _ _ (fun x hx ↦ (combR_aniso_taylor x hx).1) combQA_aniso_main_ord.1,
    key _ _ (fun x hx ↦ (combR_aniso_taylor x hx).2.1) combQA_aniso_main_ord.2.1,
    key _ _ (fun x hx ↦ (combR_aniso_taylor x hx).2.2.1) combQA_aniso_main_ord.2.2.1,
    key _ _ (fun x hx ↦ (combR_aniso_taylor x hx).2.2.2) combQA_aniso_main_ord.2.2.2⟩

end Ising3D
