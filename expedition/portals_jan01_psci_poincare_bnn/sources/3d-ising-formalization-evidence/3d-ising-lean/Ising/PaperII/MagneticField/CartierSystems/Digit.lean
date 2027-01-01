import Ising.PaperII.Automata.Energy.Sys

/-!
# Stage ExAN: digit series of a two-input system and their Frobenius system

Paper: `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, subsection
"Algebraic digit functions in two variables" (tex l.4091-4096, equation `field:frobenius`).

For a transition system `sys` reading pairs of binary digits (`cubAL_StateSys 2 S (ZMod 2)`,
stage AL), with transitions `δ_{ij} = sys.trans ![i, j]` and output in `F₂`, the coefficient
series of a state `s` is

  `D_s(U, V) = ∑_{(a, b)} out(run (a, b) s) U^a V^b ∈ F₂⟦U, V⟧`  (`exAN_stateSeries`),

the two-variable analogue of the series `𝓕_{p,s}` of stage AP. Variable `0` is `U` (the digits
of the first index), variable `1` is `V`.

* `exAN_stateFun_two_mul_add`: for a padding-invariant system, the array of the state `s` at
  `2m + ε` is the array of `δ_ε(s)` at `m`;
* `exAN_frobenius_system`: `D_s = ∑_{i,j ∈ {0,1}} U^i V^j D_{δ_{ij}(s)}²` (equation
  `field:frobenius`);
* `exAN_frobenius_unique`: the constant terms select the formal solution (induction on the sum
  of the two indices);
* `exAN_stateSeries_gen`: if the system produces the array `f` from `s`, then `D_s` is the
  generating series of `f`.
-/

set_option autoImplicit false

namespace Ising3D

open MvPowerSeries

/-- The coefficient series `D_s(U, V) ∈ F₂⟦U, V⟧` of the state `s` of a system reading pairs
of binary digits: the coefficient of `U^a V^b` is the output after reading the digits of
`(a, b)` from `s` (`cubAL_stateFun`, stage AL). -/
noncomputable def exAN_stateSeries {S : Type*} (sys : cubAL_StateSys 2 S (ZMod 2)) (s : S) :
    MvPowerSeries (Fin 2) (ZMod 2) :=
  fun e ↦ cubAL_stateFun sys s fun i ↦ e i

/-- The coefficients of the series of a state are the values of its array. -/
theorem exAN_coeff_stateSeries {S : Type*} (sys : cubAL_StateSys 2 S (ZMod 2)) (s : S)
    (e : Fin 2 →₀ ℕ) :
    coeff e (exAN_stateSeries sys s) = cubAL_stateFun sys s fun i ↦ e i :=
  rfl

/-- Reading zero digit vectors only does not change the output of a padding-invariant
system. -/
theorem exAN_fb_out_run_zero {d : ℕ} {S R : Type*} (sys : cubAL_StateSys d S R)
    (hpad : cubAL_PadInv sys) (b : ℕ) (s : S) :
    sys.out (cubAL_run sys.trans b 0 s) = sys.out s := by
  induction b generalizing s with
  | zero => rfl
  | succ b ih =>
    have hd : cubAL_digit (0 : Fin d → ℕ) = 0 := by
      funext i
      exact Fin.ext (by simp [cubAL_digit])
    have hh : cubAL_half (0 : Fin d → ℕ) = 0 := by
      funext i
      simp [cubAL_half]
    rw [cubAL_run, hd, hh, ih, hpad]

/-- Reading `b` more digit vectors after the `a` digits of `n` (all `n_i < 2^a`) does not
change the output of a padding-invariant system. -/
theorem exAN_fb_out_run_add {d : ℕ} {S R : Type*} (sys : cubAL_StateSys d S R)
    (hpad : cubAL_PadInv sys) (a b : ℕ) (n : Fin d → ℕ) (hn : ∀ i, n i < 2 ^ a) (s : S) :
    sys.out (cubAL_run sys.trans (a + b) n s) = sys.out (cubAL_run sys.trans a n s) := by
  have h0 : (fun i ↦ n i / 2 ^ a) = 0 := by
    funext i
    exact Nat.div_eq_of_lt (hn i)
  rw [cubAL_run_add, h0, exAN_fb_out_run_zero sys hpad]

/-- For a padding-invariant system the output after reading `ℓ` digit vectors of `n` does not
depend on the word length `ℓ`, as long as it contains the binary expansions of the indices. -/
theorem exAN_out_run_eq {d : ℕ} {S R : Type*} (sys : cubAL_StateSys d S R)
    (hpad : cubAL_PadInv sys) (ℓ : ℕ) (n : Fin d → ℕ) (hn : ∀ i, n i < 2 ^ ℓ) (s : S) :
    sys.out (cubAL_run sys.trans ℓ n s) = cubAL_stateFun sys s n := by
  rw [cubAL_stateFun]
  rcases le_total ℓ (cubAL_len n) with h | h
  · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
    rw [hb, exAN_fb_out_run_add sys hpad ℓ b n hn]
  · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
    rw [hb, exAN_fb_out_run_add sys hpad _ b n (cubAL_lt_two_pow_len n)]

/-- For a padding-invariant system, the array of the state `s` at `2m + ε` is the array of the
state `δ_ε(s)` at `m`. -/
theorem exAN_stateFun_two_mul_add {d : ℕ} {S R : Type*} (sys : cubAL_StateSys d S R)
    (hpad : cubAL_PadInv sys) (s : S) (m : Fin d → ℕ) (ε : Fin d → Fin 2) :
    cubAL_stateFun sys s (fun i ↦ 2 * m i + (ε i : ℕ)) =
      cubAL_stateFun sys (sys.trans ε s) m := by
  have hlt : ∀ i, 2 * m i + (ε i : ℕ) < 2 ^ (cubAL_len m + 1) := by
    intro i
    have h1 := cubAL_lt_two_pow_len m i
    have h2 := (ε i).isLt
    rw [pow_succ]
    omega
  rw [← exAN_out_run_eq sys hpad (cubAL_len m + 1) _ hlt s, cubAL_run,
    cubAL_digit_two_mul_add, cubAL_half_two_mul_add]
  rfl

/-- The array of a state at the origin is its output. -/
theorem exAN_stateFun_zero {d : ℕ} {S R : Type*} (sys : cubAL_StateSys d S R) (s : S) :
    cubAL_stateFun sys s 0 = sys.out s := by
  simp [cubAL_stateFun, cubAL_len, cubAL_run]

/-- The constant term of `D_s` is the output of `s`. -/
theorem exAN_constantCoeff_stateSeries {S : Type*} (sys : cubAL_StateSys 2 S (ZMod 2)) (s : S) :
    constantCoeff (exAN_stateSeries sys s) = sys.out s := by
  rw [← coeff_zero_eq_constantCoeff_apply, exAN_coeff_stateSeries]
  exact exAN_stateFun_zero sys s

/-- If the system produces the array `f` from the state `s`, then `D_s` is the generating
series of `f`. -/
theorem exAN_stateSeries_gen {S : Type*} (sys : cubAL_StateSys 2 S (ZMod 2)) (s : S)
    {f : (Fin 2 → ℕ) → ZMod 2} (hf : cubAL_Gen sys s f) (n : Fin 2 → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm n) (exAN_stateSeries sys s) = f n := by
  rw [exAN_coeff_stateSeries]
  exact hf (cubAL_len n) n (cubAL_lt_two_pow_len n)

/-- The monomial `U^i V^j` of `F₂⟦U, V⟧` as a `monomial`. -/
theorem exAN_fb_X_pow_mul (η : Fin 2 → Fin 2) :
    (X 0 ^ (η 0 : ℕ) * X 1 ^ (η 1 : ℕ) : MvPowerSeries (Fin 2) (ZMod 2)) =
      monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (η i : ℕ)) 1 := by
  have h : (Finsupp.single 0 (η 0 : ℕ) + Finsupp.single 1 (η 1 : ℕ) : Fin 2 →₀ ℕ) =
      Finsupp.equivFunOnFinite.symm fun i ↦ (η i : ℕ) := by
    ext i
    fin_cases i <;> simp
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul, h]

/-- Over `F₂`, squaring a series in two variables is expansion by `2`. -/
theorem exAN_fb_sq_eq_expand (g : MvPowerSeries (Fin 2) (ZMod 2)) :
    g ^ 2 = expand 2 two_ne_zero g := by
  have h := FiniteField.MvPowerSeries.expand_card g
  simp only [ZMod.card] at h
  exact h.symm

/-- The coefficient of `U^{2 m_0 + ε_0} V^{2 m_1 + ε_1}` in `U^{η_0} V^{η_1} g²` over `F₂` is
the coefficient of `U^{m_0} V^{m_1}` in `g` if `η = ε`, and `0` otherwise. -/
theorem exAN_fb_coeff_term (g : MvPowerSeries (Fin 2) (ZMod 2)) (m : Fin 2 → ℕ)
    (ε η : Fin 2 → Fin 2) :
    coeff (Finsupp.equivFunOnFinite.symm fun i ↦ 2 * m i + (ε i : ℕ))
        (X 0 ^ (η 0 : ℕ) * X 1 ^ (η 1 : ℕ) * g ^ 2) =
      if η = ε then coeff (Finsupp.equivFunOnFinite.symm m) g else 0 := by
  rw [exAN_fb_X_pow_mul, exAN_fb_sq_eq_expand, coeff_monomial_mul, one_mul]
  by_cases hηε : η = ε
  · subst hηε
    have hle : (Finsupp.equivFunOnFinite.symm fun i ↦ (η i : ℕ)) ≤
        Finsupp.equivFunOnFinite.symm fun i ↦ 2 * m i + (η i : ℕ) := by
      intro i
      simp
    have hsub : (Finsupp.equivFunOnFinite.symm fun i ↦ 2 * m i + (η i : ℕ)) -
        (Finsupp.equivFunOnFinite.symm fun i ↦ (η i : ℕ)) =
        2 • Finsupp.equivFunOnFinite.symm m := by
      ext i
      simp
    simp only [hle, ↓reduceIte, hsub, coeff_expand_smul]
  · simp only [hηε, ↓reduceIte]
    split_ifs with hle
    · obtain ⟨i, hi⟩ : ∃ i, η i ≠ ε i := by
        by_contra hcon
        push Not at hcon
        exact hηε (funext hcon)
      refine coeff_expand_of_not_dvd 2 two_ne_zero g (i := i) ?_
      have h1 := hle i
      have h2 := (η i).isLt
      have h3 := (ε i).isLt
      have h4 : (η i : ℕ) ≠ (ε i : ℕ) := fun h ↦ hi (Fin.ext h)
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at h1
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
      omega
    · rfl

/-- The coefficient extraction behind the Frobenius system: over `F₂`, the coefficient of
`U^{2 m_0 + ε_0} V^{2 m_1 + ε_1}` in `∑_{η} U^{η_0} V^{η_1} G_η²` is the coefficient of
`U^{m_0} V^{m_1}` in `G_ε`. -/
theorem exAN_fb_coeff_sum (G : (Fin 2 → Fin 2) → MvPowerSeries (Fin 2) (ZMod 2))
    (m : Fin 2 → ℕ) (ε : Fin 2 → Fin 2) :
    coeff (Finsupp.equivFunOnFinite.symm fun i ↦ 2 * m i + (ε i : ℕ))
        (∑ η : Fin 2 → Fin 2, X 0 ^ (η 0 : ℕ) * X 1 ^ (η 1 : ℕ) * G η ^ 2) =
      coeff (Finsupp.equivFunOnFinite.symm m) (G ε) := by
  rw [map_sum]
  simp only [exAN_fb_coeff_term]
  rw [Finset.sum_ite_eq' Finset.univ ε]
  simp

/-- Every exponent is `2 ⌊e/2⌋ + (e mod 2)`. -/
theorem exAN_fb_exponent_eq (e : Fin 2 →₀ ℕ) :
    e = Finsupp.equivFunOnFinite.symm fun i ↦
      2 * cubAL_half (fun j ↦ e j) i + (cubAL_digit (fun j ↦ e j) i : ℕ) := by
  ext i
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, cubAL_half, cubAL_digit]
  omega

/-- **Equation `field:frobenius` (tex l.4092-4095).** For a padding-invariant system reading
pairs of binary digits with output in `F₂`, the coefficient series of the states satisfy
`D_s(U, V) = ∑_{i,j ∈ {0,1}} U^i V^j D_{δ_{ij}(s)}(U, V)²`; the sum runs over the four digit
vectors `ε = (i, j)`, and `δ_{ij} = sys.trans ε`. -/
theorem exAN_frobenius_system {S : Type*} (sys : cubAL_StateSys 2 S (ZMod 2))
    (hpad : cubAL_PadInv sys) (s : S) :
    exAN_stateSeries sys s =
      ∑ ε : Fin 2 → Fin 2, X 0 ^ (ε 0 : ℕ) * X 1 ^ (ε 1 : ℕ) *
        exAN_stateSeries sys (sys.trans ε s) ^ 2 := by
  ext e
  conv_rhs => rw [exAN_fb_exponent_eq e]
  rw [exAN_fb_coeff_sum (fun ε ↦ exAN_stateSeries sys (sys.trans ε s)),
    exAN_coeff_stateSeries, exAN_coeff_stateSeries,
    ← exAN_stateFun_two_mul_add sys hpad s]
  congr 1
  funext i
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, cubAL_half, cubAL_digit]
  omega

/-- A family of series solving the Frobenius system has the coefficients of the state series,
when its constant terms are the outputs: induction on the sum of the two indices. -/
theorem exAN_fb_coeff_unique {S : Type*} (sys : cubAL_StateSys 2 S (ZMod 2))
    (hpad : cubAL_PadInv sys) (E : S → MvPowerSeries (Fin 2) (ZMod 2))
    (h0 : ∀ s, constantCoeff (E s) = sys.out s)
    (hE : ∀ s, E s = ∑ ε : Fin 2 → Fin 2, X 0 ^ (ε 0 : ℕ) * X 1 ^ (ε 1 : ℕ) *
      E (sys.trans ε s) ^ 2) (N : ℕ) :
    ∀ (e : Fin 2 →₀ ℕ) (s : S), e 0 + e 1 = N →
      coeff e (E s) = coeff e (exAN_stateSeries sys s) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e s hN
    by_cases he : e = 0
    · subst he
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0,
        exAN_constantCoeff_stateSeries]
    · have hlt : cubAL_half (fun j ↦ e j) 0 + cubAL_half (fun j ↦ e j) 1 < N := by
        have hne : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
          by_contra hcon
          push Not at hcon
          refine he ?_
          ext i
          fin_cases i
          · exact hcon.1
          · exact hcon.2
        simp only [cubAL_half]
        omega
      have h1 := congrArg (coeff e) (hE s)
      have h2 := congrArg (coeff e) (exAN_frobenius_system sys hpad s)
      rw [exAN_fb_exponent_eq e,
        exAN_fb_coeff_sum (fun ε ↦ E (sys.trans ε s))] at h1
      rw [exAN_fb_exponent_eq e,
        exAN_fb_coeff_sum (fun ε ↦ exAN_stateSeries sys (sys.trans ε s))] at h2
      rw [exAN_fb_exponent_eq e, h1, h2]
      exact ih _ hlt _ _ rfl

/-- **The constant terms select the formal solution** (tex l.4096, "by the same induction as
proposition `mod:prop-state-uniqueness`, now on the sum of the two indices"): a family of series
`E_s ∈ F₂⟦U, V⟧` with `E_s(0, 0) = out(s)` solving the system `field:frobenius` is the family of
the coefficient series `D_s`. -/
theorem exAN_frobenius_unique {S : Type*} (sys : cubAL_StateSys 2 S (ZMod 2))
    (hpad : cubAL_PadInv sys) (E : S → MvPowerSeries (Fin 2) (ZMod 2))
    (h0 : ∀ s, constantCoeff (E s) = sys.out s)
    (hE : ∀ s, E s = ∑ ε : Fin 2 → Fin 2, X 0 ^ (ε 0 : ℕ) * X 1 ^ (ε 1 : ℕ) *
      E (sys.trans ε s) ^ 2) :
    E = exAN_stateSeries sys := by
  funext s
  ext e
  exact exAN_fb_coeff_unique sys hpad E h0 hE _ e s rfl

end Ising3D
