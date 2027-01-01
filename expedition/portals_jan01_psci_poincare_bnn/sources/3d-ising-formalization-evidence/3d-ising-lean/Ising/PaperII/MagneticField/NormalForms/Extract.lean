import Ising.PaperII.MagneticField.NormalForms.NfDefs
import Ising.PaperII.MagneticField.NormalForms.Period
import Ising.PaperII.MagneticField.NormalForms.Hat

/-!
# Stage ExAM: coefficient extraction

For a well-formed slot sum `T` without entries of `A_L⁻¹` (stage ExAM, `ExAMNfDefs`), the
coefficient of `v^m q^k` of its value on the torus of size `L = 2m + 5` is the sum of the values
of the normal-form terms `exAM_exTerm T w` over the winding choices `w` (`exAM_exFam_val`), and
these terms satisfy the bounds `exAM_termWF` (`exAM_exFam_WF`); tex l.4089 of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`.

The ingredients are:
* the coefficient of `v^m q^k` of a finite product `c v^a q^b ∏_i F_i` of power series in two
  variables as a sum over the degree allocations `(ν_i, κ_i)` with `a + ∑ ν_i = m` and
  `b + ∑ κ_i = k` (`exAM_ex_coeff_prod`);
* the coefficient of a factor: for an entry of `B_L⁻¹` the sum over the 27 windings of the
  ordinary Green array at the shifted spatial index (periodization, stage ExAM), for an onsite
  entry a single value of the onsite array (`exAM_ex_coeff_fac`);
* the identification of the fibre of a term with the product of the fibre of `T` and the
  degree allocations, via `y = Fin.append x δ` (`exAM_ex_holds_exTerm`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### Coefficients of a product of power series in two variables -/

/-- The degree allocations of `g` factors: the tuples `δ ∈ ℕ^{g·2}`, `δ_{(i, 0)} = ν_i` and
`δ_{(i, 1)} = κ_i`, with `a + ∑_i ν_i = n₀` and `b + ∑_i κ_i = n₁`. -/
def exAM_ex_degSet (g : ℕ) (n : Fin 2 → ℕ) (a b : ℕ) : Finset (Fin (g * 2) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (g * 2) ↦ range (n 0 + n 1 + 1)).filter fun δ ↦
    a + ∑ i : Fin g, δ (finProdFinEquiv (i, 0)) = n 0 ∧
      b + ∑ i : Fin g, δ (finProdFinEquiv (i, 1)) = n 1

/-- A degree in an allocation is at most the corresponding retained index. -/
theorem exAM_ex_degSet_le {g : ℕ} {n : Fin 2 → ℕ} {a b : ℕ} {δ : Fin (g * 2) → ℕ}
    (h : a + ∑ i : Fin g, δ (finProdFinEquiv (i, 0)) = n 0 ∧
      b + ∑ i : Fin g, δ (finProdFinEquiv (i, 1)) = n 1) (i : Fin g) :
    δ (finProdFinEquiv (i, 0)) ≤ n 0 ∧ δ (finProdFinEquiv (i, 1)) ≤ n 1 := by
  have h0 := Finset.single_le_sum (f := fun i : Fin g ↦ δ (finProdFinEquiv (i, 0)))
    (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have h1 := Finset.single_le_sum (f := fun i : Fin g ↦ δ (finProdFinEquiv (i, 1)))
    (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Membership in `exAM_ex_degSet`: only the two degree constraints matter. -/
theorem exAM_ex_mem_degSet {g : ℕ} {n : Fin 2 → ℕ} {a b : ℕ} {δ : Fin (g * 2) → ℕ} :
    δ ∈ exAM_ex_degSet g n a b ↔
      a + ∑ i : Fin g, δ (finProdFinEquiv (i, 0)) = n 0 ∧
        b + ∑ i : Fin g, δ (finProdFinEquiv (i, 1)) = n 1 := by
  simp only [exAM_ex_degSet, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  rintro h j
  obtain ⟨⟨i, t⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hi := exAM_ex_degSet_le h i
  have ht : t = 0 ∨ t = 1 := by omega
  rcases ht with rfl | rfl <;> omega

/-- Coefficients of `c v^a q^b ∏_i F_i` in `R⟦v, q⟧`: the coefficient of `v^{n₀} q^{n₁}` is
`c ∑_δ ∏_i [v^{ν_i} q^{κ_i}] F_i` over the degree allocations `δ = (ν_i, κ_i)_i` with
`a + ∑ ν_i = n₀` and `b + ∑ κ_i = n₁`. -/
theorem exAM_ex_coeff_prod {R : Type*} [CommRing R] (g : ℕ) (c : R) (a b : ℕ)
    (F : Fin g → MvPowerSeries (Fin 2) R) (n : Fin 2 → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
        (MvPowerSeries.C c * MvPowerSeries.X 0 ^ a * MvPowerSeries.X 1 ^ b * ∏ i, F i) =
      c * ∑ δ ∈ exAM_ex_degSet g n a b, ∏ i, MvPowerSeries.coeff
        (Finsupp.equivFunOnFinite.symm
          ![δ (finProdFinEquiv (i, 0)), δ (finProdFinEquiv (i, 1))]) (F i) := by
  classical
  set E : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b] with hE
  have hmono : MvPowerSeries.C c * MvPowerSeries.X 0 ^ a * MvPowerSeries.X 1 ^ b * ∏ i, F i =
      MvPowerSeries.C c * (MvPowerSeries.monomial E 1 * ∏ i, F i) := by
    have hX : (MvPowerSeries.X 0 ^ a * MvPowerSeries.X 1 ^ b : MvPowerSeries (Fin 2) R) =
        MvPowerSeries.monomial E 1 := by
      have hE' : (Finsupp.single 0 a + Finsupp.single 1 b : Fin 2 →₀ ℕ) = E := by
        ext t
        fin_cases t <;> simp [hE]
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
        mul_one, hE']
    rw [← hX]
    ring
  rw [hmono, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial_mul]
  congr 1
  have hEle : E ≤ Finsupp.equivFunOnFinite.symm n ↔ a ≤ n 0 ∧ b ≤ n 1 := by
    rw [Finsupp.le_def]
    simp [hE, Fin.forall_fin_two]
  split_ifs with hle
  · rw [hEle] at hle
    rw [one_mul, MvPowerSeries.coeff_prod]
    refine Finset.sum_nbij'
      (fun l j ↦ l (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
      (fun δ ↦ Finsupp.equivFunOnFinite.symm fun i ↦ Finsupp.equivFunOnFinite.symm
        ![δ (finProdFinEquiv (i, 0)), δ (finProdFinEquiv (i, 1))]) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_finsuppAntidiag] at hl
      rw [exAM_ex_mem_degSet]
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hl.1
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hl.1
      simp only [Finsupp.finsetSum_apply, Finsupp.coe_tsub, Pi.sub_apply,
        Finsupp.equivFunOnFinite_symm_apply_apply, hE, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      simp only [Equiv.symm_apply_apply]
      omega
    · intro δ hδ
      rw [exAM_ex_mem_degSet] at hδ
      rw [Finset.mem_finsuppAntidiag]
      refine ⟨?_, Finset.subset_univ _⟩
      ext t
      simp only [Finsupp.finsetSum_apply, Finsupp.coe_tsub, Pi.sub_apply,
        Finsupp.equivFunOnFinite_symm_apply_apply, hE]
      fin_cases t
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        omega
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        omega
    · intro l _
      ext i t
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Equiv.symm_apply_apply]
      fin_cases t <;> rfl
    · intro δ _
      funext j
      obtain ⟨⟨i, t⟩, rfl⟩ := finProdFinEquiv.surjective j
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Equiv.symm_apply_apply]
      fin_cases t <;> rfl
    · intro l _
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hli : Finsupp.equivFunOnFinite.symm ![l (finProdFinEquiv.symm (finProdFinEquiv
          (i, (0 : Fin 2)))).1 (finProdFinEquiv.symm (finProdFinEquiv (i, (0 : Fin 2)))).2,
          l (finProdFinEquiv.symm (finProdFinEquiv (i, (1 : Fin 2)))).1
            (finProdFinEquiv.symm (finProdFinEquiv (i, (1 : Fin 2)))).2] = l i := by
        ext t
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Equiv.symm_apply_apply]
        fin_cases t <;> rfl
      rw [hli]
  · symm
    apply Finset.sum_eq_zero
    intro δ hδ
    rw [exAM_ex_mem_degSet] at hδ
    rw [hEle] at hle
    omega

/-- The product of a mapped list as a product over the positions of the list. -/
theorem exAM_ex_prod_map_get {α M : Type*} [CommMonoid M] (l : List α) (f : α → M) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  conv_lhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

/-! ### The variables of a term -/

/-- Reading `(m, k, x, δ)` along `exAM_embT` gives `(m, x)`. -/
theorem exAM_ex_append_embT (s e : ℕ) (n : Fin 2 → ℕ) (x : Fin s → ℕ) (δ : Fin e → ℕ) :
    (fun i ↦ (Fin.append n (Fin.append x δ) : Fin (2 + (s + e)) → ℕ) (exAM_embT s e i)) =
      Fin.cons (n 0) x := by
  funext i
  cases i using Fin.cases with
  | zero => simp [exAM_embT, Fin.append_left]
  | succ i => simp [exAM_embT, Fin.append_left, Fin.append_right]

/-- A form pulled back along `exAM_embT` evaluates at `(m, k, x, δ)` as at `(m, x)`. -/
theorem exAM_ex_eval_comap_embT {s e : ℕ} (f : cubAM_AffForm (s + 1)) (n : Fin 2 → ℕ)
    (x : Fin s → ℕ) (δ : Fin e → ℕ) :
    cubAM_formEval (cubAM_formComap (exAM_embT s e) f) (Fin.append n (Fin.append x δ)) =
      cubAN_ev f (n 0) x := by
  rw [cubAM_formEval_comap, exAM_ex_append_embT, cubAN_ev]

/-- The degree form of factor `a` evaluates to the degree `δ_{(a, t)}`. -/
theorem exAM_ex_eval_degForm (s g : ℕ) (a : Fin g) (t : Fin 2) (n : Fin 2 → ℕ)
    (x : Fin s → ℕ) (δ : Fin (g * 2) → ℕ) :
    cubAM_formEval (exAM_degForm s g a t) (Fin.append n (Fin.append x δ)) =
      δ (finProdFinEquiv (a, t)) := by
  rw [exAM_degForm, cubAM_formEval_coord, Fin.append_right, Fin.append_right]

/-- The degree constraint holds at `(m, k, x, δ)` iff `e + ∑_a δ_{(a, t)} = n_t`. -/
theorem exAM_ex_holds_degRel (s g : ℕ) (t : Fin 2) (e : ℕ) (n : Fin 2 → ℕ) (x : Fin s → ℕ)
    (δ : Fin (g * 2) → ℕ) :
    cubAM_Holds (exAM_degRel s g t e) (Fin.append n (Fin.append x δ)) ↔
      e + ∑ a : Fin g, δ (finProdFinEquiv (a, t)) = n t := by
  have hsum : ∑ j : Fin (g * 2),
      (if (finProdFinEquiv.symm j).2 = t then (1 : ℤ) else 0) * (δ j : ℤ) =
        ((∑ a : Fin g, δ (finProdFinEquiv (a, t)) : ℕ) : ℤ) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Nat.cast_sum]
  have hn : ∑ j : Fin 2, (if j = t then (-1 : ℤ) else 0) * (n j : ℤ) = -(n t : ℤ) := by
    simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  simp only [exAM_degRel, cubAM_Holds, cubAM_formEval, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, hsum, hn]
  omega

/-- The relation of a term at `(m, k, x, δ)`: the relation of the slot sum holds at `(m, x)`
and the degrees satisfy `pv + ∑ ν_a = m`, `pq + ∑ κ_a = k`. -/
theorem exAM_ex_holds_exTerm {p : ℕ} (T : exAM_SS p) (w : Fin T.fac.length → Fin 3 → Fin 3)
    (n : Fin 2 → ℕ) (x : Fin T.s → ℕ) (δ : Fin (T.fac.length * 2) → ℕ) :
    cubAM_Holds (exAM_exTerm T w).rel (Fin.append n (Fin.append x δ)) ↔
      cubAM_Holds T.rel (Fin.cons (n 0) x) ∧
        (T.pv + ∑ a : Fin T.fac.length, δ (finProdFinEquiv (a, 0)) = n 0 ∧
          T.pq + ∑ a : Fin T.fac.length, δ (finProdFinEquiv (a, 1)) = n 1) := by
  simp only [exAM_exTerm, cubAM_Holds]
  rw [cubAM_holds_relComap, exAM_ex_append_embT, exAM_ex_holds_degRel, exAM_ex_holds_degRel]

/-- Every tuple on `s + e` variables is `Fin.append x δ`. -/
theorem exAM_ex_append_split {s e : ℕ} (y : Fin (s + e) → ℕ) :
    Fin.append (fun i ↦ y (Fin.castAdd e i)) (fun j ↦ y (Fin.natAdd s j)) = y :=
  Fin.append_castAdd_natAdd

/-! ### The arguments and the coefficients of a factor -/

/-- The integer arguments of the array of a factor at the cells `(m, x)`, the degrees `(ν, κ)`
and the winding digits `w`: `(ν, κ, dst - src + (2m + 5)(w - 1) + ν)` for an entry of `B_L⁻¹`
and `(ν, κ, 0, 0, 0)` otherwise. -/
def exAM_ex_argZ {s : ℕ} (φ : exAM_Fac s) (m : ℕ) (x : Fin s → ℕ) (ν κ : ℕ)
    (w : Fin 3 → Fin 3) : Fin 5 → ℤ :=
  Fin.cons (ν : ℤ) (Fin.cons (κ : ℤ) fun i ↦
    match φ.kind with
    | .loc => cubAN_ev (φ.dst i) m x - cubAN_ev (φ.src i) m x +
        (2 * m + 5 : ℤ) * cubAN_wv (w i) + ν
    | _ => 0)

/-- The affine arguments of a factor of a term evaluate at `(m, k, x, δ)` to the integer
arguments at the degrees `(δ_{(a, 0)}, δ_{(a, 1)})`. -/
theorem exAM_ex_eval_arg {s : ℕ} (g : ℕ) (φ : exAM_Fac s) (a : Fin g) (w : Fin 3 → Fin 3)
    (n : Fin 2 → ℕ) (x : Fin s → ℕ) (δ : Fin (g * 2) → ℕ) :
    (fun j ↦ cubAM_formEval (exAM_exArg g φ a w j) (Fin.append n (Fin.append x δ))) =
      exAM_ex_argZ φ (n 0) x (δ (finProdFinEquiv (a, 0))) (δ (finProdFinEquiv (a, 1))) w := by
  funext j
  cases j using Fin.cases with
  | zero =>
    simp only [exAM_exArg, exAM_ex_argZ, Fin.cons_zero]
    exact exAM_ex_eval_degForm s g a 0 n x δ
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      simp only [exAM_exArg, exAM_ex_argZ, Fin.cons_zero, Fin.cons_succ]
      exact exAM_ex_eval_degForm s g a 1 n x δ
    | succ i =>
      simp only [exAM_exArg, exAM_ex_argZ, Fin.cons_succ]
      cases φ.kind with
      | loc =>
        simp only [cubAM_formEval_add, cubAN_formEval_fsub, exAM_ex_eval_comap_embT,
          exAM_ex_eval_degForm, cubAM_formEval_const, cubAM_formEval_smul,
          cubAM_formEval_coord, Fin.append_left]
        ring
      | full => simp only [cubAM_formEval_const]
      | site => simp only [cubAM_formEval_const]

/-- The winding digits allowed for a factor: all of `{0, 1, 2}³` for an entry of `B_L⁻¹`, and
only the digit `1` (winding `0`) otherwise. -/
def exAM_ex_wset {s : ℕ} (φ : exAM_Fac s) : Finset (Fin 3 → Fin 3) :=
  if φ.kind = .loc then univ else {fun _ ↦ 1}

/-- The coefficient of `v^ν q^κ`, `ν ≤ m`, of a factor (not an entry of `A_L⁻¹`) at cells in
`{0, …, 2m + 4}`: the sum over the allowed winding digits of the reduction of the array of the
factor at its integer arguments. -/
theorem exAM_ex_coeff_fac (p m : ℕ) {s : ℕ} (φ : exAM_Fac s) (hφ : φ.kind ≠ .full)
    (x : Fin s → ℕ)
    (hx : ∀ i, (0 ≤ cubAN_ev (φ.src i) m x ∧ cubAN_ev (φ.src i) m x ≤ 2 * m + 4) ∧
      (0 ≤ cubAN_ev (φ.dst i) m x ∧ cubAN_ev (φ.dst i) m x ≤ 2 * m + 4))
    (ν κ : ℕ) (hν : ν ≤ m) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![ν, κ]) (exAM_facVal p m φ x) =
      ∑ w ∈ exAM_ex_wset φ,
        ((exAM_ghat (exAM_exLab φ) (exAM_ex_argZ φ m x ν κ w) : ℤ) : ZMod (2 ^ p)) := by
  obtain ⟨kind, lab, src, dst⟩ := φ
  have hval : ∀ (t : ℤ), 0 ≤ t → t ≤ 2 * m + 4 →
      (((t : ZMod (2 * m + 5)).val : ℕ) : ℤ) = t := by
    intro t h0 h1
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt h0 (by push_cast; omega)
  cases kind with
  | full => exact absurd rfl hφ
  | loc =>
    simp only [exAM_facVal, exAM_ex_wset, exAM_exLab, exAM_ex_argZ, ↓reduceIte]
    rw [exAM_BLp_inv_coeff_box p m ν hν (2 * m + 5) rfl]
    symm
    refine Finset.sum_nbij' (fun w i ↦ cubAN_wv (w i)) (fun z i ↦ Fin.ofNat 3 (z i + 1).toNat)
      ?_ ?_ ?_ ?_ ?_
    · intro w _
      simp only [Fintype.mem_piFinset, Finset.mem_Icc, cubAN_wv]
      intro i
      have := (w i).isLt
      omega
    · intro z _
      exact Finset.mem_univ _
    · intro w _
      funext i
      ext
      simp [cubAN_wv]
    · intro z hz
      simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hz
      funext i
      have h1 := hz i
      simp only [cubAN_wv, Fin.val_ofNat]
      omega
    · intro w _
      rw [exAM_gam]
      refine congrArg _ (congrArg _ (congrArg _ (congrArg _ (funext fun i ↦ ?_))))
      simp only [exAM_site]
      rw [hval _ (hx i).1.1 (hx i).1.2, hval _ (hx i).2.1 (hx i).2.2]
      push_cast
      ring
  | site =>
    simp only [exAM_facVal, exAM_ex_wset, exAM_exLab, exAM_ex_argZ, reduceCtorEq, ↓reduceIte,
      Finset.sum_singleton]
    exact exAM_ap_coeff p lab.1 lab.2 ν κ

/-- The integer arguments of a factor at cells in `{0, …, 2m + 4}` and degrees `ν ≤ m`,
`κ ≤ k` are at most `9 (1 + m + k)`. -/
theorem exAM_ex_argZ_le {s : ℕ} (φ : exAM_Fac s) (m k : ℕ) (x : Fin s → ℕ)
    (hx : ∀ i, (0 ≤ cubAN_ev (φ.src i) m x ∧ cubAN_ev (φ.src i) m x ≤ 2 * m + 4) ∧
      (0 ≤ cubAN_ev (φ.dst i) m x ∧ cubAN_ev (φ.dst i) m x ≤ 2 * m + 4))
    (ν κ : ℕ) (hν : ν ≤ m) (hκ : κ ≤ k) (w : Fin 3 → Fin 3) (j : Fin 5) :
    exAM_ex_argZ φ m x ν κ w j ≤ 9 * (1 + (m : ℤ) + k) := by
  cases j using Fin.cases with
  | zero =>
    simp only [exAM_ex_argZ, Fin.cons_zero]
    omega
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      simp only [exAM_ex_argZ, Fin.cons_zero, Fin.cons_succ]
      omega
    | succ i =>
      simp only [exAM_ex_argZ, Fin.cons_succ]
      cases φ.kind with
      | loc =>
        have hb := hx i
        have hw : cubAN_wv (w i) ≤ 1 := by
          have := (w i).isLt
          simp only [cubAN_wv]
          omega
        have hm : (2 * m + 5 : ℤ) * cubAN_wv (w i) ≤ 2 * m + 5 := by
          have : (0 : ℤ) ≤ 2 * m + 5 := by positivity
          nlinarith
        simp only
        omega
      | full =>
        simp only
        omega
      | site =>
        simp only
        omega

/-! ### The extraction -/

/-- The value of a well-formed slot sum is the finite sum over the box `{0, …, 2n + 4}^s`. -/
theorem exAM_ex_ssVal_eq_sum {p : ℕ} (T : exAM_SS p) (hT : exAM_ssWF T) (n : ℕ) :
    exAM_ssVal T n = ∑ x ∈ (Fintype.piFinset fun _ : Fin T.s ↦ range (2 * n + 5)).filter
      (fun x ↦ cubAM_Holds T.rel (Fin.cons n x)), exAM_ssTerm T n x := by
  rw [exAM_ssVal]
  exact cubAN_finsum_eq_box _ _ _ fun x hx i ↦ by have := (hT n x hx).1 i; omega

/-- The weight of a term at `(m, k, x, δ)`: the coefficient times the product of the
reductions of the arrays of the factors at their integer arguments. -/
theorem exAM_ex_termWeight {p : ℕ} (T : exAM_SS p) (w : Fin T.fac.length → Fin 3 → Fin 3)
    (n : Fin 2 → ℕ) (x : Fin T.s → ℕ) (δ : Fin (T.fac.length * 2) → ℕ) :
    exAM_termWeight (exAM_exTerm T w) (Fin.append n (Fin.append x δ)) =
      T.coef * ∏ a : Fin T.fac.length, ((exAM_ghat (exAM_exLab (T.fac.get a))
        (exAM_ex_argZ (T.fac.get a) (n 0) x (δ (finProdFinEquiv (a, 0)))
          (δ (finProdFinEquiv (a, 1))) (w a)) : ℤ) : ZMod (2 ^ p)) := by
  unfold exAM_termWeight
  congr 1
  exact Finset.prod_congr rfl fun a _ ↦
    congrArg (fun y ↦ ((exAM_ghat (exAM_exLab (T.fac.get a)) y : ℤ) : ZMod (2 ^ p)))
      (exAM_ex_eval_arg T.fac.length (T.fac.get a) a (w a) n x δ)

/-- The product of the allowed winding sets of the factors is the set of winding choices of
`exAM_exFam`. -/
theorem exAM_ex_piFinset_wset {p : ℕ} (T : exAM_SS p) :
    Fintype.piFinset (fun a : Fin T.fac.length ↦ exAM_ex_wset (T.fac.get a)) =
      (univ : Finset (Fin T.fac.length → Fin 3 → Fin 3)).filter fun w ↦
        ∀ a, (T.fac.get a).kind ≠ .loc → w a = fun _ ↦ 1 := by
  ext w
  simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and, exAM_ex_wset]
  refine forall_congr' fun a ↦ ?_
  by_cases h : (T.fac.get a).kind = .loc
  · simp only [h, ↓reduceIte, mem_univ, ne_eq, not_true_eq_false, IsEmpty.forall_iff]
  · simp only [h, ↓reduceIte, mem_singleton, ne_eq, not_false_eq_true, forall_const]

/-- On the fibre of a term of a well-formed slot sum, every summed variable is at most
`2m + 4 + k` (the cells by well-formedness, the degrees since they add up to at most `m`,
respectively `k`). -/
theorem exAM_ex_fibre_le {p : ℕ} {T : exAM_SS p} (hT : exAM_ssWF T)
    (w : Fin T.fac.length → Fin 3 → Fin 3) (n : Fin 2 → ℕ) (x : Fin T.s → ℕ)
    (δ : Fin (T.fac.length * 2) → ℕ)
    (h : cubAM_Holds (exAM_exTerm T w).rel (Fin.append n (Fin.append x δ)))
    (i : Fin (T.s + T.fac.length * 2)) : Fin.append x δ i ≤ 2 * n 0 + 4 + n 1 := by
  rw [exAM_ex_holds_exTerm] at h
  obtain ⟨hx, hδ⟩ := h
  refine Fin.addCases (fun k ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.append_left]
    have := (hT (n 0) x hx).1 k
    omega
  · rw [Fin.append_right]
    obtain ⟨⟨a, t⟩, rfl⟩ := finProdFinEquiv.surjective j
    have := exAM_ex_degSet_le hδ a
    have ht : t = 0 ∨ t = 1 := by omega
    rcases ht with rfl | rfl <;> omega

/-- One summand of the coefficient extraction: for `(m, x)` in the fibre of the slot sum,
`[v^m q^k]` of the summand at `x` is the sum over the degree allocations `δ` and the winding
choices `w` of the weights of the terms at `(m, k, x, δ)`. -/
theorem exAM_ex_pair {p : ℕ} (T : exAM_SS p) (hT : exAM_ssWF T)
    (hk : ∀ φ ∈ T.fac, φ.kind ≠ .full) (n : Fin 2 → ℕ) (x : Fin T.s → ℕ)
    (hx : cubAM_Holds T.rel (Fin.cons (n 0) x)) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n) (exAM_ssTerm T (n 0) x) =
      ∑ δ ∈ exAM_ex_degSet T.fac.length n T.pv T.pq,
        ∑ w ∈ (univ : Finset (Fin T.fac.length → Fin 3 → Fin 3)).filter (fun w ↦
          ∀ a, (T.fac.get a).kind ≠ .loc → w a = fun _ ↦ 1),
          exAM_termWeight (exAM_exTerm T w) (Fin.append n (Fin.append x δ)) := by
  rw [exAM_ssTerm, exAM_ex_prod_map_get, exAM_ex_coeff_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_
  rw [exAM_ex_mem_degSet] at hδ
  have hcoef : ∀ a : Fin T.fac.length,
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm
          ![δ (finProdFinEquiv (a, 0)), δ (finProdFinEquiv (a, 1))])
        (exAM_facVal p (n 0) (T.fac.get a) x) =
      ∑ w ∈ exAM_ex_wset (T.fac.get a), ((exAM_ghat (exAM_exLab (T.fac.get a))
        (exAM_ex_argZ (T.fac.get a) (n 0) x (δ (finProdFinEquiv (a, 0)))
          (δ (finProdFinEquiv (a, 1))) w) : ℤ) : ZMod (2 ^ p)) := fun a ↦
    exAM_ex_coeff_fac p (n 0) (T.fac.get a) (hk _ (List.get_mem _ _)) x
      ((hT (n 0) x hx).2 _ (List.get_mem _ _)) _ _ (exAM_ex_degSet_le hδ a).1
  simp only [hcoef]
  rw [Finset.prod_univ_sum, exAM_ex_piFinset_wset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [exAM_ex_termWeight]

/-- **Coefficient extraction** (tex l.4089). For a well-formed slot sum `T` without entries of
`A_L⁻¹` and retained indices `n = (m, k)`, the coefficient of `v^m q^k` of the value of `T` on
the torus of size `L = 2m + 5` is the sum of the values of its terms: coefficient degrees are
allocated nonnegatively with their sums prescribed by `m, k` after the explicit weights, each
entry of `B_L⁻¹` is the sum of the ordinary Green coefficients over the 27 windings at the
shifted spatial index, and each onsite entry is an onsite coefficient. -/
theorem exAM_exFam_val {p : ℕ} (T : exAM_SS p) (hT : exAM_ssWF T)
    (hk : ∀ φ ∈ T.fac, φ.kind ≠ .full) (n : Fin 2 → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n) (exAM_ssVal T (n 0)) =
      ((exAM_exFam T).map fun U ↦ exAM_termVal U n).sum := by
  set B := (Fintype.piFinset fun _ : Fin T.s ↦ range (2 * n 0 + 5)).filter
    (fun x ↦ cubAM_Holds T.rel (Fin.cons (n 0) x)) with hB
  set N := exAM_ex_degSet T.fac.length n T.pv T.pq with hN
  set W := (univ : Finset (Fin T.fac.length → Fin 3 → Fin 3)).filter (fun w ↦
    ∀ a, (T.fac.get a).kind ≠ .loc → w a = fun _ ↦ 1) with hW
  have hR : ((exAM_exFam T).map fun U ↦ exAM_termVal U n).sum =
      ∑ w ∈ W, exAM_termVal (exAM_exTerm T w) n := by
    rw [exAM_exFam, List.map_map, Finset.sum_map_toList]
    rfl
  rw [hR, exAM_ex_ssVal_eq_sum T hT, map_sum]
  have hP : ∀ x ∈ B, MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
      (exAM_ssTerm T (n 0) x) = ∑ δ ∈ N, ∑ w ∈ W,
        exAM_termWeight (exAM_exTerm T w) (Fin.append n (Fin.append x δ)) :=
    fun x hx ↦ exAM_ex_pair T hT hk n x (Finset.mem_filter.1 hx).2
  rw [Finset.sum_congr rfl hP]
  have hprod : (∑ x ∈ B, ∑ δ ∈ N, ∑ w ∈ W,
      exAM_termWeight (exAM_exTerm T w) (Fin.append n (Fin.append x δ))) =
      ∑ q ∈ B ×ˢ N, ∑ w ∈ W,
        exAM_termWeight (exAM_exTerm T w) (Fin.append n (Fin.append q.1 q.2)) := by
    simp only [Finset.sum_product]
  rw [hprod, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hbd : ∀ y : Fin (exAM_exTerm T w).d → ℕ,
      cubAM_Holds (exAM_exTerm T w).rel (Fin.append n y) → ∀ i, y i < 2 * n 0 + 5 + n 1 := by
    intro y hy i
    obtain ⟨x, δ, rfl⟩ : ∃ (x : Fin T.s → ℕ) (δ : Fin (T.fac.length * 2) → ℕ),
        y = Fin.append x δ := ⟨_, _, (exAM_ex_append_split y).symm⟩
    have := exAM_ex_fibre_le hT w n x δ hy i
    omega
  rw [exAM_termVal, exAD_affSum_def, cubAN_finsum_eq_box _ _ (2 * n 0 + 5 + n 1) hbd]
  refine Finset.sum_nbij' (fun q ↦ Fin.append q.1 q.2)
    (fun y ↦ (fun k ↦ y (Fin.castAdd _ k), fun j ↦ y (Fin.natAdd _ j))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, δ⟩ hq
    simp only [Finset.mem_product, hB, Finset.mem_filter, hN, exAM_ex_mem_degSet] at hq
    have hh : cubAM_Holds (exAM_exTerm T w).rel (Fin.append n (Fin.append x δ)) :=
      (exAM_ex_holds_exTerm T w n x δ).2 ⟨hq.1.2, hq.2⟩
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 ?_, hh⟩
    have := exAM_ex_fibre_le hT w n x δ hh i
    dsimp only
    omega
  · intro y hy
    obtain ⟨x, δ, rfl⟩ : ∃ (x : Fin T.s → ℕ) (δ : Fin (T.fac.length * 2) → ℕ),
        y = Fin.append x δ := ⟨_, _, (exAM_ex_append_split y).symm⟩
    have hh := (Finset.mem_filter.1 hy).2
    obtain ⟨hx, hδ⟩ := (exAM_ex_holds_exTerm T w n x δ).1 hh
    simp only [Fin.append_left, Fin.append_right, Finset.mem_product, hB, Finset.mem_filter,
      hN, exAM_ex_mem_degSet, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨⟨fun k ↦ ?_, hx⟩, hδ⟩
    have := (hT (n 0) x hx).1 k
    omega
  · rintro ⟨x, δ⟩ _
    simp only [Fin.append_left, Fin.append_right]
  · intro y _
    exact exAM_ex_append_split y
  · intro q _
    rfl

/-- The terms of a well-formed slot sum satisfy the bounds of bounded affine summation: all
auxiliary indices are at most a fixed multiple of `m + k + 1` (tex l.4089). -/
theorem exAM_exFam_WF {p : ℕ} (T : exAM_SS p) (hT : exAM_ssWF T) :
    ∀ U ∈ exAM_exFam T, exAM_termWF U := by
  intro U hU
  simp only [exAM_exFam, List.mem_map, Finset.mem_toList] at hU
  obtain ⟨w, _, rfl⟩ := hU
  intro n y hy
  obtain ⟨x, δ, rfl⟩ : ∃ (x : Fin T.s → ℕ) (δ : Fin (T.fac.length * 2) → ℕ),
      y = Fin.append x δ := ⟨_, _, (exAM_ex_append_split y).symm⟩
  have hfib := exAM_ex_fibre_le hT w n x δ hy
  obtain ⟨hx, hδ⟩ := (exAM_ex_holds_exTerm T w n x δ).1 hy
  refine ⟨fun i ↦ ?_, fun a j ↦ ?_⟩
  · have := hfib i
    rw [Fin.sum_univ_two]
    omega
  · have hle := exAM_ex_degSet_le hδ a
    refine (congrFun (exAM_ex_eval_arg T.fac.length (T.fac.get a) a (w a) n x δ) j).trans_le ?_
    rw [Fin.sum_univ_two, ← add_assoc]
    exact exAM_ex_argZ_le (T.fac.get a) (n 0) (n 1) x ((hT (n 0) x hx).2 _ (List.get_mem _ _))
      _ _ hle.1 hle.2 (w a) j

end Ising3D
