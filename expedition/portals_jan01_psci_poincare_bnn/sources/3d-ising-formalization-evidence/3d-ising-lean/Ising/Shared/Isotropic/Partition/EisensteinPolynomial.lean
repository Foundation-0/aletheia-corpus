import Ising.Shared.Isotropic.Partition.Weierstrass

/-!
# The Eisenstein polynomial `Q` exists in the model `k⟦w⟧ ⊆ k⟦t⟧` (audit LOp1, l.3182-3190)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:local`, l.3182-3190:
"over this subextension the minimal polynomial `Q(T)` of `t` is Eisenstein. Write `w = W(t)`
[…]; division in the complete power-series ring by the monic Eisenstein polynomial `Q(T)`
then yields `W(T) - w = A(T) Q(T) + R(T)` […] `R = 0` by minimality […] `A(T) ≡ ε(T)
(mod w)` is a unit. Therefore `W'(t) = A(t) Q_T(t)`."

The library's `combQX_weierstrass_division` (`CombQXLocWeier.lean`) proves the division in the
model `k⟦w⟧ ⊆ k⟦t⟧` (`k` a field, `w = W(t)`, `W` of order `e ≥ 1`) for a polynomial `Q`
that is *assumed* monic of degree `e` with `Q(t) = 0`. This file removes the assumption.

* `combQ2X_we_exists_Q`: such a `Q` exists. It is the distinguished polynomial of the
  Weierstrass preparation `W(T) - w = Q(T) · h(T)` (`h` a unit of `k⟦w⟧⟦T⟧`, Mathlib's
  `PowerSeries.exists_isWeierstrassFactorization`), since `W(T) - w ≡ W(T)` modulo `w` has
  order `e`; evaluating at `T = t` kills `W(T) - w`, and `h(t)` is a unit.
* `combQ2X_we_minimal`: no nonzero `R ∈ k⟦w⟧[T]` of degree `< e` has `R(t) = 0` (this is the
  minimality of `Q`; `1, t, …, t^{e-1}` are independent over `k⟦w⟧`), hence `Q` is unique
  (`combQ2X_we_Q_unique`): it is *the* minimal polynomial of `t` over `k⟦w⟧`.
* `combQ2X_we_isUnit_A`: the quotient `A` of the division is a unit of `k⟦w⟧⟦T⟧` and `A(t)` a
  unit of `k⟦t⟧` (l.3188, "`A(T) ≡ ε(T) (mod w)` is a unit").
* `combQ2X_we_model_division`: the model statement with `Q` produced rather than assumed.
-/

set_option autoImplicit false

open PowerSeries

namespace Ising3D

noncomputable section

variable {k : Type*} [Field k]

/-- The series `W(T) - w ∈ k⟦w⟧⟦T⟧` that is divided by `Q` (l.3184). -/
def combQ2X_we_g (W : k⟦X⟧) : PowerSeries k⟦X⟧ :=
  PowerSeries.map (C (R := k)) W - C (X : k⟦X⟧)

/-- `k⟦w⟧` is complete for its maximal ideal `(w)`. -/
theorem combQ2X_we_isAdicComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal k⟦X⟧) k⟦X⟧ := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

/-- Modulo `w`, the series `W(T) - w` reduces to `W(T)` (for `W(0) = 0`). -/
theorem combQ2X_we_g_residue (W : k⟦X⟧) (hW0 : constantCoeff W = 0) :
    PowerSeries.map (IsLocalRing.residue k⟦X⟧) (combQ2X_we_g W) =
      PowerSeries.map ((IsLocalRing.residue k⟦X⟧).comp (C (R := k))) W := by
  ext n
  rw [combQ2X_we_g, coeff_map, coeff_map, map_sub, coeff_map, coeff_C, RingHom.comp_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hX : IsLocalRing.residue k⟦X⟧ X = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, PowerSeries.maximalIdeal_eq_span_X]
      exact Ideal.mem_span_singleton_self _
    simp [hX, coeff_zero_eq_constantCoeff_apply, hW0]
  · simp [hn.ne']

/-- A ring homomorphism out of a field preserves the order of a power series. -/
theorem combQ2X_we_order_map {S : Type*} [CommRing S] [Nontrivial S] (f : k →+* S)
    (W : k⟦X⟧) (e : ℕ) (hW : W.order = e) : (PowerSeries.map f W).order = e := by
  rw [order_eq_nat] at hW ⊢
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [coeff_map]
    exact (map_ne_zero f).2 hW.1
  · rw [coeff_map, hW.2 i hi, map_zero]

/-- The reduction of `W(T) - w` modulo `w` has order `e`. -/
theorem combQ2X_we_g_order {W : k⟦X⟧} {e : ℕ} (he : 1 ≤ e) (hW : W.order = e) :
    (PowerSeries.map (IsLocalRing.residue k⟦X⟧) (combQ2X_we_g W)).order = e := by
  rw [combQ2X_we_g_residue W (combQX_lw_constantCoeff he hW)]
  exact combQ2X_we_order_map _ W e hW

/-- For a polynomial `P`, the model evaluation `combQX_lw_ev` gives `P(t)`. -/
theorem combQ2X_we_ev_coe (W : k⟦X⟧) (hW0 : constantCoeff W = 0) (P : Polynomial k⟦X⟧) :
    combQX_lw_ev W hW0 (P : PowerSeries k⟦X⟧) = combQX_weierEval W P := by
  rw [combQX_lw_ev_apply, combQX_lw_evalSeries_coe W hW0, combQX_lw_weierEval_eq W hW0]

/-- `W(T) - w` vanishes at `T = t`. -/
theorem combQ2X_we_ev_g (W : k⟦X⟧) (hW0 : constantCoeff W = 0) :
    combQX_lw_ev W hW0 (combQ2X_we_g W) = 0 := by
  rw [combQ2X_we_g, map_sub, combQX_lw_ev_map_C, combQX_lw_ev_C_X, sub_self]

/-- **Existence of `Q`** (l.3182-3183): for `W ∈ k⟦t⟧` of order `e ≥ 1` there is a monic
`Q ∈ k⟦w⟧[T]` of degree `e` with `Q(t) = 0`; it is the distinguished polynomial of the
Weierstrass preparation of `W(T) - w`. -/
theorem combQ2X_we_exists_Q (W : k⟦X⟧) (e : ℕ) (he : 1 ≤ e) (hW : W.order = e) :
    ∃ Q : Polynomial k⟦X⟧, Q.Monic ∧ Q.natDegree = e ∧ combQX_weierEval W Q = 0 := by
  have := combQ2X_we_isAdicComplete (k := k)
  have hW0 := combQX_lw_constantCoeff he hW
  have hord := combQ2X_we_g_order (k := k) he hW
  have hne : PowerSeries.map (IsLocalRing.residue k⟦X⟧) (combQ2X_we_g W) ≠ 0 := by
    intro h0
    rw [h0, order_zero] at hord
    exact ENat.top_ne_natCast e hord
  obtain ⟨Q, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hne
  refine ⟨Q, H.isDistinguishedAt.monic, ?_, ?_⟩
  · rw [H.natDegree_eq_toNat_order_map, hord, ENat.toNat_natCast]
  · have h1 := congrArg (combQX_lw_ev W hW0) H.eq_mul
    rw [combQ2X_we_ev_g, map_mul, combQ2X_we_ev_coe] at h1
    exact ((H.isUnit.map (combQX_lw_ev W hW0)).mul_left_eq_zero).1 h1.symm

/-- **Minimality** (l.3186, "`R = 0` by minimality"): a polynomial `R ∈ k⟦w⟧[T]` of degree
`< e` with `R(t) = 0` is zero (`1, t, …, t^{e-1}` are independent over `k⟦w⟧`). -/
theorem combQ2X_we_minimal {W : k⟦X⟧} {e : ℕ} (he : 1 ≤ e) (hW : W.order = e)
    (R : Polynomial k⟦X⟧) (hR : R.degree < e) (h0 : combQX_weierEval W R = 0) : R = 0 := by
  have hW0 := combQX_lw_constantCoeff he hW
  rw [combQX_lw_weierEval_eq W hW0] at h0
  by_contra hR0
  have hRn : R.natDegree < e := (Polynomial.natDegree_lt_iff_degree_lt hR0).2 hR
  rw [Polynomial.eval₂_eq_sum_range' _ hRn] at h0
  exact Polynomial.leadingCoeff_ne_zero.2 hR0
    (combQX_lw_indep he hW (fun i ↦ R.coeff i) h0 _ hRn)

/-- **Uniqueness of `Q`**: two monic polynomials of degree `e` over `k⟦w⟧` vanishing at `t`
coincide (so `Q` is the minimal polynomial of `t` over `k⟦w⟧`). -/
theorem combQ2X_we_Q_unique {W : k⟦X⟧} {e : ℕ} (he : 1 ≤ e) (hW : W.order = e)
    {Q Q' : Polynomial k⟦X⟧} (hQm : Q.Monic) (hQd : Q.natDegree = e)
    (hQt : combQX_weierEval W Q = 0) (hQm' : Q'.Monic) (hQd' : Q'.natDegree = e)
    (hQt' : combQX_weierEval W Q' = 0) : Q = Q' := by
  have hW0 := combQX_lw_constantCoeff he hW
  rw [← sub_eq_zero]
  apply combQ2X_we_minimal he hW
  · rw [← hQd]
    have hdeg : Q.degree = Q'.degree := by
      rw [Polynomial.degree_eq_natDegree hQm.ne_zero, Polynomial.degree_eq_natDegree hQm'.ne_zero,
        hQd, hQd']
    rw [← Polynomial.degree_eq_natDegree hQm.ne_zero]
    exact Polynomial.degree_sub_lt_left hdeg hQm.ne_zero (by rw [hQm.leadingCoeff,
      hQm'.leadingCoeff])
  · rw [combQX_lw_weierEval_eq W hW0, Polynomial.eval₂_sub, ← combQX_lw_weierEval_eq W hW0,
      ← combQX_lw_weierEval_eq W hW0, hQt, hQt', sub_self]

/-- **`A` is a unit** (l.3188): if `[w⁰]([Tⁿ] A) = [t^{n+e}] W` for all `n` (i.e.
`A ≡ ε (mod w)`) and `W` has order `e`, then `A` is a unit of `k⟦w⟧⟦T⟧` and `A(t)` is a unit
of `k⟦t⟧`. -/
theorem combQ2X_we_isUnit_A {W : k⟦X⟧} {e : ℕ} (he : 1 ≤ e) (hW : W.order = e)
    (A : PowerSeries k⟦X⟧) (hA : ∀ n, constantCoeff (coeff n A) = coeff (n + e) W) :
    IsUnit A ∧ IsUnit (combQX_weierEvalSeries W A) := by
  have hA0 : IsUnit A := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, isUnit_iff_constantCoeff,
      hA 0, zero_add, isUnit_iff_ne_zero]
    exact (order_eq_nat.1 hW).1
  exact ⟨hA0, hA0.map (combQX_lw_ev W (combQX_lw_constantCoeff he hW))⟩

/-- **The Weierstrass division in the model, with `Q` produced** (LOp1, l.3182-3190). For
`W ∈ k⟦t⟧` of order `e ≥ 1` (`w = W(t)`, `W(T) = T^e ε(T)`) there is a unique monic
`Q ∈ k⟦w⟧[T]` of degree `e` with `Q(t) = 0`; it is minimal (no nonzero polynomial of smaller
degree vanishes at `t`), Eisenstein (`Q ≡ T^e (mod w)`, `Q(0)` of `w`-order one), and
`W(T) - w = A(T) Q(T)` with `A ≡ ε (mod w)` a unit, `A(t)` a unit and
`W'(t) = A(t) Q_T(t)`. -/
theorem combQ2X_we_model_division (W : k⟦X⟧) (e : ℕ) (he : 1 ≤ e) (hW : W.order = e) :
    ∃ Q : Polynomial k⟦X⟧, Q.Monic ∧ Q.natDegree = e ∧ combQX_weierEval W Q = 0 ∧
      (∀ Q' : Polynomial k⟦X⟧, Q'.Monic → Q'.natDegree = e → combQX_weierEval W Q' = 0 →
        Q' = Q) ∧
      (∀ R : Polynomial k⟦X⟧, R.degree < e → combQX_weierEval W R = 0 → R = 0) ∧
      (∀ i < e, constantCoeff (Q.coeff i) = 0) ∧ coeff 1 (Q.coeff 0) ≠ 0 ∧
      ∃ A : PowerSeries k⟦X⟧,
        PowerSeries.map (C (R := k)) W - C (X : k⟦X⟧) = A * (Q : PowerSeries k⟦X⟧) ∧
        (∀ n, constantCoeff (coeff n A) = coeff (n + e) W) ∧
        IsUnit A ∧ IsUnit (combQX_weierEvalSeries W A) ∧
        PowerSeries.derivative W =
          combQX_weierEvalSeries W A * combQX_weierEval W (Polynomial.derivative Q) := by
  obtain ⟨Q, hQm, hQd, hQt⟩ := combQ2X_we_exists_Q W e he hW
  obtain ⟨hE1, hE2, A, hdiv, hAε, hder⟩ := combQX_weierstrass_division W e he hW Q hQm hQd hQt
  obtain ⟨hA, hAt⟩ := combQ2X_we_isUnit_A he hW A hAε
  exact ⟨Q, hQm, hQd, hQt, fun Q' hm hd ht ↦ combQ2X_we_Q_unique he hW hm hd ht hQm hQd hQt,
    fun R hR h0 ↦ combQ2X_we_minimal he hW R hR h0, hE1, hE2, A, hdiv, hAε, hA, hAt, hder⟩

end

end Ising3D
