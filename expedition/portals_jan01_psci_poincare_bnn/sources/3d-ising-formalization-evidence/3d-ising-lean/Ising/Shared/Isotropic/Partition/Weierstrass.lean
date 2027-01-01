import Ising.Shared.Foundations.Prelude

/-!
# The Weierstrass division `W(T) - w = A(T) Q(T)` (audit LOp1, l.3182-3190)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:local`, l.3182-3190:

> … over this subextension the minimal polynomial `Q(T)` of `t` is Eisenstein. Write
> `w = W(t)`, where `W(T) = T^e ε(T)` over the residue field; division in the complete
> power-series ring by the monic Eisenstein polynomial `Q(T)` then yields
> `W(T) - w = A(T) Q(T) + R(T)`, `deg_T R < e`. […] Evaluating at `T = t` gives `R(t) = 0`,
> whence `R = 0` by minimality. Modulo `w`, we have `Q(T) ≡ T^e` and `W(T) = T^e ε(T)`, so
> `A(T) ≡ ε(T) (mod w)` is a unit. Therefore `W'(t) = A(t) Q_T(t)`.

Concrete model. After the unramified extension of the coefficient field the situation is:
`k` a field (the residue field), `k⟦w⟧ ⊆ k⟦t⟧` through `w = W(t)` with `W ∈ k⟦t⟧` of order
`e ≥ 1`. The first power-series variable of `PowerSeries (PowerSeries k)` is `T`, the
coefficient ring `PowerSeries k` is `k⟦w⟧`; `W(T)` is `PowerSeries.map C W`, the constant `w`
is `C X`. A polynomial `Q ∈ k⟦w⟧[T]` is evaluated at `T = t`, `w = W(t)` by
`combQX_weierEval W Q = Σ_i q_i(W(t)) t^i ∈ k⟦t⟧`, and a series `A ∈ k⟦w⟧⟦T⟧` by
`combQX_weierEvalSeries W A = Σ_n a_n(W(t)) t^n` (coefficientwise finite).

Main statement (proved): `combQX_weierstrass_division`. For the monic polynomial `Q`
of degree `e` with `Q(t) = 0` (the minimal polynomial of `t` over `k((w))`):
`Q` is Eisenstein, `W(T) - w = A(T) Q(T)` for some `A` with `A ≡ ε (mod w)`, and
`W'(t) = A(t) Q_T(t)`.

## Proof

1. `s = combQX_lw_sub W : k⟦w⟧ →+* k⟦t⟧`, `f ↦ f.subst W` (`PowerSeries.substAlgHom`), fixes
   constants, sends `X` to `W`, and `ord (s f) = e · ord f` for `f ≠ 0`
   (`combQX_lw_order_sub`, from `f = X^{ord f} · u` with `u(0) ≠ 0`).
2. If a finite sum of power series vanishes, its minimal order is attained twice
   (`combQX_lw_min_twice`). *Independence* (`combQX_lw_indep`): if `Σ_{i<e} s(r_i) t^i = 0`
   then all `r_i = 0`, the nonzero terms having orders `e · ord r_i + i`, distinct modulo `e`.
3. *Eisenstein* (`combQX_lw_eisenstein`): in `t^e + Σ_{i<e} s(q_i) t^i = 0` the minimal order is
   attained twice, which forces `q_i(0) = 0` for `i < e` and `ord q_0 = 1`.
4. *Evaluation* (`combQX_lw_ev`): `combQX_weierEvalSeries W` is a ring homomorphism
   `k⟦w⟧⟦T⟧ → k⟦t⟧`: below `t^N` it is `Polynomial.eval₂ s t` of the truncation below `T^N`
   (`combQX_lw_trunc_evalSeries`, `combQX_lw_trunc_eval`, `PowerSeries.trunc_trunc_mul_trunc`).
   It sends a polynomial `P` to `combQX_weierEval W P`, `V(T) ∈ k⟦T⟧` to `V(t)`, and `w` to
   `W(t)`.
5. *Division.* By step 3, `Q` is distinguished at `(w)`, and `k⟦w⟧` is `(w)`-adically complete
   (a Mathlib instance), so `PowerSeries.IsWeierstrassDivisorAt.isWeierstrassDivisionAt_div_mod`
   gives `W(T) - w = Q A + R` with `deg R < e`. Evaluating, `R(t) = 0`, so `R = 0` by step 2.
6. *`A ≡ ε (mod w)`.* Reducing `W(T) - w = A Q` modulo `w` gives `W = T^e Ā`.
7. *Derivative.* `d/dT` over `k⟦w⟧` (`combQX_lw_deriv_identity`) and evaluation, with
   `Q(t) = 0`.
Checked by hand for `W = t` (`Q = T - w`, `A = 1`) and `W = t² + t³` in characteristic two.
-/

set_option autoImplicit false

open PowerSeries

namespace Ising3D

noncomputable section

variable {k : Type*} [Field k]

/-- Evaluation of `Q ∈ k⟦w⟧[T]` at `T = t`, `w = W(t)`: `Q(t) = Σ_i q_i(W(t)) t^i ∈ k⟦t⟧`. -/
def combQX_weierEval (W : k⟦X⟧) (Q : Polynomial k⟦X⟧) : k⟦X⟧ :=
  Q.sum fun i a ↦ (a.subst W : k⟦X⟧) * X ^ i

/-- Evaluation of `A ∈ k⟦w⟧⟦T⟧` at `T = t`, `w = W(t)`: `A(t) = Σ_n a_n(W(t)) t^n ∈ k⟦t⟧`
(the coefficient of `t^m` only involves `n ≤ m`). -/
def combQX_weierEvalSeries (W : k⟦X⟧) (A : PowerSeries k⟦X⟧) : k⟦X⟧ :=
  PowerSeries.mk fun m ↦
    ∑ n ∈ Finset.range (m + 1), coeff (m - n) ((coeff n A).subst W : k⟦X⟧)

/-- A power series of order `e ≥ 1` has zero constant coefficient. -/
theorem combQX_lw_constantCoeff {W : k⟦X⟧} {e : ℕ} (he : 1 ≤ e) (hW : W.order = e) :
    constantCoeff W = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact coeff_of_lt_order 0 (by rw [hW]; exact_mod_cast he)

/-- The substitution `f ↦ f(W)` as a ring homomorphism `k⟦w⟧ → k⟦t⟧` (for `W(0) = 0`). -/
def combQX_lw_sub (W : k⟦X⟧) (hW : constantCoeff W = 0) : k⟦X⟧ →+* k⟦X⟧ :=
  (substAlgHom (HasSubst.of_constantCoeff_zero' hW) : k⟦X⟧ →ₐ[k] k⟦X⟧).toRingHom

/-- The substitution homomorphism is `f ↦ f.subst W`. -/
theorem combQX_lw_sub_apply (W : k⟦X⟧) (hW : constantCoeff W = 0) (f : k⟦X⟧) :
    combQX_lw_sub W hW f = (f.subst W : k⟦X⟧) := by
  simp [combQX_lw_sub, coe_substAlgHom]

/-- The substitution sends the variable to `W`. -/
theorem combQX_lw_sub_X (W : k⟦X⟧) (hW : constantCoeff W = 0) :
    combQX_lw_sub W hW X = W := by
  rw [combQX_lw_sub_apply, subst_X (HasSubst.of_constantCoeff_zero' hW)]

/-- The substitution fixes constants. -/
theorem combQX_lw_sub_C (W : k⟦X⟧) (hW : constantCoeff W = 0) (c : k) :
    combQX_lw_sub W hW (C c) = C c := by
  rw [combQX_lw_sub_apply, subst_C]
  rfl

/-- `f(W)` has the constant coefficient of `f`. -/
theorem combQX_lw_sub_constantCoeff (W : k⟦X⟧) (hW : constantCoeff W = 0) (f : k⟦X⟧) :
    constantCoeff (combQX_lw_sub W hW f) = constantCoeff f := by
  rw [combQX_lw_sub_apply]
  exact constantCoeff_subst_of_constantCoeff_zero (R := k) (S := k) hW f

/-- `ord f(W) = e · ord f` for `f ≠ 0` when `ord W = e`. -/
theorem combQX_lw_order_sub {W : k⟦X⟧} {e : ℕ} (he : 1 ≤ e) (hW : W.order = e) (f : k⟦X⟧)
    (hf : f ≠ 0) :
    (combQX_lw_sub W (combQX_lw_constantCoeff he hW) f).order = (e * f.order.toNat : ℕ) := by
  set s := combQX_lw_sub W (combQX_lw_constantCoeff he hW)
  have hu : (s f.divXPowOrder).order = 0 := by
    by_contra h
    rw [← ne_eq, order_ne_zero_iff_constCoeff_eq_zero, combQX_lw_sub_constantCoeff,
      constantCoeff_divXPowOrder] at h
    exact coeff_order hf h
  conv_lhs => rw [← X_pow_order_mul_divXPowOrder (f := f)]
  rw [map_mul, map_pow, combQX_lw_sub_X, order_mul, order_pow, hW, hu, add_zero, nsmul_eq_mul]
  push_cast
  ring

/-- Below `t^N`, `A(t)` only depends on the truncation of `A` below `T^N`. -/
theorem combQX_lw_trunc_evalSeries (W : k⟦X⟧) (hW : constantCoeff W = 0) (N : ℕ)
    (B : PowerSeries k⟦X⟧) :
    trunc N (combQX_weierEvalSeries W B) =
      trunc N ((trunc N B).eval₂ (combQX_lw_sub W hW) X) := by
  ext m
  rw [coeff_trunc, coeff_trunc]
  split_ifs with h
  · rw [eval₂_trunc_eq_sum_range, map_sum, combQX_weierEvalSeries, coeff_mk]
    simp_rw [coeff_mul_X_pow', combQX_lw_sub_apply]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    ext n
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  · rfl

/-- Below `t^N`, the value `G(t)` of a polynomial only depends on `G mod T^N`. -/
theorem combQX_lw_trunc_eval (s : k⟦X⟧ →+* k⟦X⟧) (N : ℕ) (G : Polynomial k⟦X⟧) :
    trunc N ((trunc N (G : PowerSeries k⟦X⟧)).eval₂ s X) = trunc N (G.eval₂ s X) := by
  obtain ⟨H, hH⟩ : Polynomial.X ^ N ∣ G - trunc N (G : PowerSeries k⟦X⟧) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    simp [coeff_trunc, hd]
  rw [sub_eq_iff_eq_add'] at hH
  conv_rhs => rw [hH]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, map_add,
    trunc_X_pow_self_mul, add_zero]

/-- For a polynomial `P`, `P(t)` in the series sense is the polynomial evaluation. -/
theorem combQX_lw_evalSeries_coe (W : k⟦X⟧) (hW : constantCoeff W = 0)
    (P : Polynomial k⟦X⟧) :
    combQX_weierEvalSeries W (P : PowerSeries k⟦X⟧) = P.eval₂ (combQX_lw_sub W hW) X := by
  ext m
  rw [← coeff_coe_trunc_of_lt (Nat.lt_succ_self m), combQX_lw_trunc_evalSeries W hW,
    combQX_lw_trunc_eval, coeff_coe_trunc_of_lt (Nat.lt_succ_self m)]

/-- `combQX_weierEval` is polynomial evaluation along the substitution. -/
theorem combQX_lw_weierEval_eq (W : k⟦X⟧) (hW : constantCoeff W = 0) (P : Polynomial k⟦X⟧) :
    combQX_weierEval W P = P.eval₂ (combQX_lw_sub W hW) X := by
  rw [combQX_weierEval, Polynomial.eval₂_eq_sum]
  simp only [combQX_lw_sub_apply]

/-- Evaluation at `T = t` is multiplicative. -/
theorem combQX_lw_evalSeries_mul (W : k⟦X⟧) (hW : constantCoeff W = 0)
    (A B : PowerSeries k⟦X⟧) :
    combQX_weierEvalSeries W (A * B) =
      combQX_weierEvalSeries W A * combQX_weierEvalSeries W B := by
  set s := combQX_lw_sub W hW
  have key : ∀ N, trunc N (combQX_weierEvalSeries W (A * B)) =
      trunc N (combQX_weierEvalSeries W A * combQX_weierEvalSeries W B) := by
    intro N
    calc trunc N (combQX_weierEvalSeries W (A * B))
        = trunc N ((trunc N (A * B)).eval₂ s X) := combQX_lw_trunc_evalSeries W hW N _
      _ = trunc N ((trunc N ((trunc N A * trunc N B : Polynomial k⟦X⟧) :
            PowerSeries k⟦X⟧)).eval₂ s X) := by
          rw [Polynomial.coe_mul, trunc_trunc_mul_trunc]
      _ = trunc N ((trunc N A).eval₂ s X * (trunc N B).eval₂ s X) := by
          rw [combQX_lw_trunc_eval, Polynomial.eval₂_mul]
      _ = trunc N (trunc N ((trunc N A).eval₂ s X) * trunc N ((trunc N B).eval₂ s X) :
            k⟦X⟧) := (trunc_trunc_mul_trunc _ _).symm
      _ = trunc N (combQX_weierEvalSeries W A * combQX_weierEvalSeries W B) := by
          rw [← combQX_lw_trunc_evalSeries W hW, ← combQX_lw_trunc_evalSeries W hW,
            trunc_trunc_mul_trunc]
  ext m
  rw [← coeff_coe_trunc_of_lt (Nat.lt_succ_self m), key,
    coeff_coe_trunc_of_lt (Nat.lt_succ_self m)]

/-- Evaluation at `T = t`, `w = W(t)` as a ring homomorphism `k⟦w⟧⟦T⟧ → k⟦t⟧`. -/
def combQX_lw_ev (W : k⟦X⟧) (hW : constantCoeff W = 0) : PowerSeries k⟦X⟧ →+* k⟦X⟧ where
  toFun := combQX_weierEvalSeries W
  map_one' := by
    rw [← Polynomial.coe_one, combQX_lw_evalSeries_coe W hW, Polynomial.eval₂_one]
  map_mul' := combQX_lw_evalSeries_mul W hW
  map_zero' := by
    rw [← Polynomial.coe_zero, combQX_lw_evalSeries_coe W hW, Polynomial.eval₂_zero]
  map_add' A B := by
    ext m
    simp only [combQX_weierEvalSeries, coeff_mk, map_add, ← combQX_lw_sub_apply W hW,
      Finset.sum_add_distrib]

/-- The homomorphism `combQX_lw_ev` is `combQX_weierEvalSeries`. -/
theorem combQX_lw_ev_apply (W : k⟦X⟧) (hW : constantCoeff W = 0) (A : PowerSeries k⟦X⟧) :
    combQX_lw_ev W hW A = combQX_weierEvalSeries W A := rfl

/-- `V(T) ∈ k⟦T⟧ ⊆ k⟦w⟧⟦T⟧` evaluates to `V(t)`. -/
theorem combQX_lw_ev_map_C (W : k⟦X⟧) (hW : constantCoeff W = 0) (V : k⟦X⟧) :
    combQX_lw_ev W hW (PowerSeries.map (C (R := k)) V) = V := by
  ext m
  rw [combQX_lw_ev_apply, combQX_weierEvalSeries, coeff_mk, Finset.sum_eq_single m]
  · rw [coeff_map, ← combQX_lw_sub_apply W hW, combQX_lw_sub_C, Nat.sub_self,
      coeff_zero_C]
  · intro n hn hne
    rw [coeff_map, ← combQX_lw_sub_apply W hW, combQX_lw_sub_C, coeff_C]
    simp only [Finset.mem_range] at hn
    simp only [show m - n ≠ 0 by omega, ↓reduceIte]
  · intro h
    simp at h

/-- The constant `w ∈ k⟦w⟧⟦T⟧` evaluates to `W(t)`. -/
theorem combQX_lw_ev_C_X (W : k⟦X⟧) (hW : constantCoeff W = 0) :
    combQX_lw_ev W hW (C (X : k⟦X⟧)) = W := by
  rw [combQX_lw_ev_apply, ← Polynomial.coe_C, combQX_lw_evalSeries_coe W hW,
    Polynomial.eval₂_C, combQX_lw_sub_X]

/-- If a finite sum of power series vanishes and the summand `T i₁` is nonzero, then the
minimal order of the summands (at most `ord T i₁`) is attained at two different indices. -/
theorem combQX_lw_min_twice {ι : Type*} (I : Finset ι) (T : ι → k⟦X⟧)
    (hsum : ∑ i ∈ I, T i = 0) {i₁ : ι} (hi₁ : i₁ ∈ I) (hT : T i₁ ≠ 0) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ T i ≠ 0 ∧ T j ≠ 0 ∧ (T i).order = (T j).order ∧
      (T i).order ≤ (T i₁).order := by
  classical
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image I (fun i ↦ (T i).order) ⟨i₁, hi₁⟩
  have hfin : (T i₀).order < ⊤ :=
    lt_of_le_of_lt (hmin i₁ hi₁) (order_finite_iff_ne_zero.2 hT)
  have h0 : T i₀ ≠ 0 := order_finite_iff_ne_zero.1 hfin
  by_contra hne
  have hlt : ∀ j ∈ I, j ≠ i₀ → (T i₀).order < (T j).order := by
    intro j hj hji
    refine lt_of_le_of_ne (hmin j hj) fun heq ↦ hne ⟨i₀, hi₀, j, hj, Ne.symm hji, h0, ?_, heq,
      hmin i₁ hi₁⟩
    exact order_finite_iff_ne_zero.1 (heq ▸ hfin)
  have h1 := congrArg (coeff (T i₀).order.toNat) hsum
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i₀ hi₀] at h1
  · exact coeff_order h0 h1
  · intro j hj hji
    apply coeff_of_lt_order
    rw [coe_toNat_order h0]
    exact hlt j hj hji

/-- `ord (f(W) t^i) = e · ord f + i` for `f ≠ 0`. -/
theorem combQX_lw_order_term {W : k⟦X⟧} {e : ℕ} (he : 1 ≤ e) (hW : W.order = e) (f : k⟦X⟧)
    (hf : f ≠ 0) (i : ℕ) :
    (combQX_lw_sub W (combQX_lw_constantCoeff he hW) f * X ^ i).order =
      ((e * f.order.toNat + i : ℕ) : ℕ∞) := by
  rw [order_mul, combQX_lw_order_sub he hW f hf, order_X_pow]
  push_cast
  rfl

/-- If `e a + i = e b + j` with `i, j < e`, then `i = j`. -/
theorem combQX_lw_eq_of_mod {e a b i j : ℕ} (hi : i < e) (hj : j < e)
    (h : e * a + i = e * b + j) : i = j := by
  have h1 := congrArg (· % e) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
  exact h1

/-- *Independence of `1, t, …, t^{e-1}` over `k⟦w⟧`*: if `Σ_{i<e} r_i(W) t^i = 0` then all
`r_i = 0` (the nonzero terms have orders `e · ord r_i + i`, pairwise distinct modulo `e`). -/
theorem combQX_lw_indep {W : k⟦X⟧} {e : ℕ} (he : 1 ≤ e) (hW : W.order = e) (r : ℕ → k⟦X⟧)
    (h : ∑ i ∈ Finset.range e, combQX_lw_sub W (combQX_lw_constantCoeff he hW) (r i) * X ^ i = 0)
    (i : ℕ) (hi : i < e) : r i = 0 := by
  set s := combQX_lw_sub W (combQX_lw_constantCoeff he hW)
  have hz : ∀ l, s (r l) * X ^ l ≠ 0 → r l ≠ 0 := by
    intro l hl h0
    rw [h0, map_zero, zero_mul] at hl
    exact hl rfl
  by_contra hri
  have hT : s (r i) * X ^ i ≠ 0 := by
    intro h0
    have := combQX_lw_order_term he hW (r i) hri i
    rw [h0, order_zero] at this
    exact ENat.top_ne_natCast _ this
  obtain ⟨a, ha, b, hb, hab, hTa, hTb, hord, -⟩ :=
    combQX_lw_min_twice _ (fun l ↦ s (r l) * X ^ l) h (Finset.mem_range.2 hi) hT
  rw [combQX_lw_order_term he hW _ (hz a hTa), combQX_lw_order_term he hW _ (hz b hTb),
    Nat.cast_inj] at hord
  exact hab (combQX_lw_eq_of_mod (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hord)

/-- *Eisenstein property*: if `Q ∈ k⟦w⟧[T]` is monic of degree `e` with `Q(t) = 0`, then all
lower coefficients of `Q` lie in `(w)` and `Q(0)` has order one in `w`. -/
theorem combQX_lw_eisenstein (W : k⟦X⟧) (e : ℕ) (he : 1 ≤ e) (hW : W.order = e)
    (Q : Polynomial k⟦X⟧) (hQm : Q.Monic) (hQd : Q.natDegree = e)
    (hQt : combQX_weierEval W Q = 0) :
    (∀ i < e, constantCoeff (Q.coeff i) = 0) ∧ coeff 1 (Q.coeff 0) ≠ 0 := by
  set s := combQX_lw_sub W (combQX_lw_constantCoeff he hW)
  set T : ℕ → k⟦X⟧ := fun i ↦ s (Q.coeff i) * X ^ i
  have hsum : ∑ i ∈ Finset.range (e + 1), T i = 0 := by
    rw [← hQt, combQX_lw_weierEval_eq W (combQX_lw_constantCoeff he hW),
      Polynomial.eval₂_eq_sum_range, hQd]
  have hTe : T e = X ^ e := by
    simp only [T, ← hQd, hQm.coeff_natDegree, map_one, one_mul]
  have hTe0 : T e ≠ 0 := by
    rw [hTe]
    exact pow_ne_zero _ X_ne_zero
  have hordTe : (T e).order = e := by rw [hTe, order_X_pow]
  have hz : ∀ l, T l ≠ 0 → Q.coeff l ≠ 0 := by
    intro l hl h0
    exact hl (by simp only [T, h0, map_zero, zero_mul])
  have hord : ∀ l, T l ≠ 0 → (T l).order = ((e * (Q.coeff l).order.toNat + l : ℕ) : ℕ∞) :=
    fun l hl ↦ combQX_lw_order_term he hW _ (hz l hl) l
  have h1 : ∀ i < e, constantCoeff (Q.coeff i) = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i₁, hi₁, hc⟩ := hcon
    have hq : Q.coeff i₁ ≠ 0 := fun h0 ↦ hc (by rw [h0, map_zero])
    have hq0 : (Q.coeff i₁).order = 0 := by
      by_contra h
      exact hc (order_ne_zero_iff_constCoeff_eq_zero.1 h)
    have hordT₁ := combQX_lw_order_term he hW _ hq i₁
    rw [hq0] at hordT₁
    have hT₁ : T i₁ ≠ 0 := by
      intro h0
      change (s (Q.coeff i₁) * X ^ i₁) = 0 at h0
      rw [h0, order_zero] at hordT₁
      exact ENat.top_ne_natCast _ hordT₁
    obtain ⟨a, ha, b, hb, hab, hTa, hTb, habo, hle⟩ :=
      combQX_lw_min_twice _ T hsum (Finset.mem_range.2 (by omega : i₁ < e + 1)) hT₁
    change _ ≤ (s (Q.coeff i₁) * X ^ i₁).order at hle
    rw [hordT₁] at hle
    simp only [Finset.mem_range] at ha hb
    have hae : a ≠ e := by
      intro h
      rw [h, hordTe, Nat.cast_le] at hle
      simp at hle
      omega
    have hbe : b ≠ e := by
      intro h
      rw [habo, h, hordTe, Nat.cast_le] at hle
      simp at hle
      omega
    rw [hord a hTa, hord b hTb, Nat.cast_inj] at habo
    exact hab (combQX_lw_eq_of_mod (by omega) (by omega) habo)
  refine ⟨h1, fun h2 ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hab, hTa, hTb, habo, hle⟩ :=
    combQX_lw_min_twice _ T hsum (Finset.self_mem_range_succ e) hTe0
  rw [hordTe] at hle
  have key : ∀ l ∈ Finset.range (e + 1), T l ≠ 0 → (T l).order ≤ e → l = e := by
    intro l hl hTl hle'
    rw [Finset.mem_range] at hl
    by_contra hle
    have hl' : l < e := by omega
    have hn := coeff_order (hz l hTl)
    have hn0 : (Q.coeff l).order.toNat ≠ 0 := by
      intro h0
      rw [h0, coeff_zero_eq_constantCoeff_apply, h1 l hl'] at hn
      exact hn rfl
    rw [hord l hTl, Nat.cast_le] at hle'
    rcases Nat.eq_zero_or_pos l with h0 | hlpos
    · subst h0
      have hn1 : (Q.coeff 0).order.toNat ≠ 1 := by
        intro h
        rw [h] at hn
        exact hn h2
      have : e * 2 ≤ e * (Q.coeff 0).order.toNat := Nat.mul_le_mul_left e (by omega)
      omega
    · have : e * 1 ≤ e * (Q.coeff l).order.toNat := Nat.mul_le_mul_left e (by omega)
      omega
  exact hab ((key a ha hTa hle).trans (key b hb hTb (habo ▸ hle)).symm)

section

attribute [-instance] PowerSeries.algebraPowerSeries MvPowerSeries.algebraMvPowerSeries

/-- Differentiating `W(T) - w = A(T) Q(T)` in `T` over `k⟦w⟧`:
`W'(T) = A(T) Q_T(T) + Q(T) A_T(T)`. -/
theorem combQX_lw_deriv_identity (W : k⟦X⟧) (A : PowerSeries k⟦X⟧) (Q : Polynomial k⟦X⟧)
    (h : PowerSeries.map (C (R := k)) W - C (X : k⟦X⟧) = A * (Q : PowerSeries k⟦X⟧)) :
    PowerSeries.map (C (R := k)) (derivative W) =
      A * (Q.derivative : PowerSeries k⟦X⟧) + Q * derivative A := by
  have hd := congrArg (derivative (R := k⟦X⟧)) h
  rw [Derivation.leibniz, derivative_coe, map_sub, derivative_C, sub_zero, smul_eq_mul,
    smul_eq_mul] at hd
  rw [← hd]
  ext n
  simp [coeff_derivative, coeff_map]

end

/-- **Weierstrass division by the Eisenstein polynomial of the uniformiser** (LOp1,
l.3182-3190). Let `W ∈ k⟦t⟧` have order `e ≥ 1` (`W(T) = T^e ε(T)`, `w = W(t)`), and let
`Q ∈ k⟦w⟧[T]` be monic of degree `e` with `Q(t) = 0`. Then
* `Q` is Eisenstein: `Q ≡ T^e (mod w)` and `Q(0)` has order one in `w`;
* `W(T) - w = A(T) Q(T)` for some `A ∈ k⟦w⟧⟦T⟧` (the remainder of the division vanishes);
* `A(T) ≡ ε(T) (mod w)`: the constant term of `[Tⁿ] A` is `[T^{n+e}] W` (so `A` is a unit);
* `W'(t) = A(t) Q_T(t)` in `k⟦t⟧`. -/
theorem combQX_weierstrass_division (W : k⟦X⟧) (e : ℕ) (he : 1 ≤ e) (hW : W.order = e)
    (Q : Polynomial k⟦X⟧) (hQm : Q.Monic) (hQd : Q.natDegree = e)
    (hQt : combQX_weierEval W Q = 0) :
    (∀ i < e, constantCoeff (Q.coeff i) = 0) ∧ coeff 1 (Q.coeff 0) ≠ 0 ∧
      ∃ A : PowerSeries k⟦X⟧,
        PowerSeries.map (C (R := k)) W - C (X : k⟦X⟧) = A * (Q : PowerSeries k⟦X⟧) ∧
        (∀ n, constantCoeff (coeff n A) = coeff (n + e) W) ∧
        PowerSeries.derivative W =
          combQX_weierEvalSeries W A * combQX_weierEval W (Polynomial.derivative Q) := by
  have hW0 := combQX_lw_constantCoeff he hW
  obtain ⟨hE1, hE2⟩ := combQX_lw_eisenstein W e he hW Q hQm hQd hQt
  refine ⟨hE1, hE2, ?_⟩
  set ev := combQX_lw_ev W hW0
  have hevQ : ev (Q : PowerSeries k⟦X⟧) = 0 := by
    rw [combQX_lw_ev_apply, combQX_lw_evalSeries_coe W hW0, ← combQX_lw_weierEval_eq, hQt]
  set I : Ideal k⟦X⟧ := Ideal.span {X} with hI
  have hD : Q.IsDistinguishedAt I :=
    { mem := fun {n} hn ↦ Ideal.mem_span_singleton.2 (X_dvd_iff.2 (hE1 n (hQd ▸ hn)))
      monic := hQm }
  have hnot : constantCoeff (1 : PowerSeries k⟦X⟧) ∉ I := by
    rw [map_one, hI, Ideal.mem_span_singleton, X_dvd_iff, map_one]
    exact one_ne_zero
  have hord := hD.coe_natDegree_eq_order_map (Q : PowerSeries k⟦X⟧) 1 hnot (mul_one _).symm
  set f : PowerSeries k⟦X⟧ := PowerSeries.map (C (R := k)) W - C (X : k⟦X⟧) with hf
  have H := hD.isWeierstrassDivisorAt'.isWeierstrassDivisionAt_div_mod f
  set A := hD.isWeierstrassDivisorAt'.div f
  set R := hD.isWeierstrassDivisorAt'.mod f
  have hRdeg : R.degree < e := by
    have := H.degree_lt
    rwa [← hord, hQd, ENat.toNat_natCast] at this
  have hfev : ev f = 0 := by
    rw [hf, map_sub, combQX_lw_ev_map_C, combQX_lw_ev_C_X, sub_self]
  have hR : R = 0 := by
    have h0 : ev (R : PowerSeries k⟦X⟧) = 0 := by
      have := congrArg ev H.eq_mul_add
      rwa [map_add, map_mul, hevQ, zero_mul, zero_add, hfev, eq_comm] at this
    rw [combQX_lw_ev_apply, combQX_lw_evalSeries_coe W hW0] at h0
    by_contra hR0
    have hRn : R.natDegree < e := (Polynomial.natDegree_lt_iff_degree_lt hR0).2 hRdeg
    rw [Polynomial.eval₂_eq_sum_range' _ hRn] at h0
    exact Polynomial.leadingCoeff_ne_zero.2 hR0
      (combQX_lw_indep he hW (fun i ↦ R.coeff i) h0 _ hRn)
  have hfA : f = A * Q := by
    rw [H.eq_mul_add, hR, Polynomial.coe_zero, add_zero, mul_comm]
  refine ⟨A, hfA, ?_, ?_⟩
  · intro n
    have hQbar : PowerSeries.map (constantCoeff (R := k)) (Q : PowerSeries k⟦X⟧) = X ^ e := by
      ext i
      rw [coeff_map, Polynomial.coeff_coe, coeff_X_pow]
      rcases lt_trichotomy i e with hi | rfl | hi
      · simp [hE1 i hi, hi.ne]
      · simp [← hQd, hQm.coeff_natDegree]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hQd ▸ hi), hi.ne']
    have := congrArg (fun F ↦ coeff (n + e) (PowerSeries.map (constantCoeff (R := k)) F)) hfA
    simp only [map_mul, hQbar, coeff_mul_X_pow, coeff_map, hf, map_sub, coeff_C] at this
    rw [← this]
    simp [show e ≠ 0 by omega]
  · have := congrArg ev (combQX_lw_deriv_identity W A Q hfA)
    rw [combQX_lw_ev_map_C, map_add, map_mul, map_mul, hevQ, zero_mul, add_zero,
      combQX_lw_ev_apply, combQX_lw_ev_apply, combQX_lw_evalSeries_coe W hW0,
      ← combQX_lw_weierEval_eq] at this
    exact this

end

end Ising3D
