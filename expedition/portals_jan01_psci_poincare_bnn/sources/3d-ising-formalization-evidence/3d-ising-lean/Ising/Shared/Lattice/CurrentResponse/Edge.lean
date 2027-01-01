import Ising.Shared.Lattice.CurrentResponse.Ext

/-!
# Random-current responses: nearest-neighbour edge deletion (stage U5, P2-EDGE-DELETION)

For a bond `e = s(a, b) ∈ E`, `H = E \ e`, `t = tanh J_e`, `c = ⟨σ_a σ_b⟩_E`, `q = ⟨σ_a σ_b⟩_H`:

* `curResp_insert` (11): `Z_∅(E) = Z_∅(H)(cosh J_e + q sinh J_e)`,
  `Z_{ab}(E) = Z_∅(H)(sinh J_e + q cosh J_e)`, `c = (t + q)/(1 + tq)`.
* `curResp_edge_pgf` (12): the one-edge generating functions, by the substitution
  `J_e ↦ J_e z` (`curResp_currentWeight_update`) and the insertion formula for couplings of any
  sign.
* `curResp_edge_factorial` (13): the factorial moments, by the shift `n ↦ n + r δ_e`
  (`curResp_singleF_descFactorial`).
* `curResp_alpha_delta` (14), (15): `α = P(e pivotal)`, `δ = P(e closed)`.
* `curResp_pivCount_rec` (16): the pivotal-count recursion `R_G = 1 - α - δ + α s + δ R_H`,
  and `b_G = α + δ b_H`.
* `curResp_reduced_response` (17), (18).
-/

open Filter Topology Finset

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

/-! ### Hyperbolic facts -/

/-- `1 - tanh² x = 1 / cosh² x`. -/
theorem curResp_one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos x).ne'
  field_simp
  linear_combination Real.cosh_sq_sub_sinh_sq x

/-- `tanh x > 0` for `x > 0`. -/
theorem curResp_tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hx) (Real.cosh_pos x)

/-- `tanh x ≥ 0` for `x ≥ 0`. -/
theorem curResp_tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hx) (Real.cosh_pos x).le

/-- The derivative of `tanh` is `1 - tanh²`. -/
theorem curResp_hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hf : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y := by
    funext y
    exact Real.tanh_eq_sinh_div_cosh y
  rw [hf]
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
    (Real.cosh_pos x).ne').congr_deriv ?_
  have hc := (Real.cosh_pos x).ne'
  field_simp

/-! ### Insertion of the bond -/

/-- The bond set `E \ e` inherits the validity of `E`. -/
theorem curResp_erase_valid (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (f : Sym2 V) :
    ∀ e ∈ E.erase f, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs :=
  fun e h ↦ hE e (Finset.mem_of_mem_erase h)

/-- `∅ Δ {a, b} = {a, b}`. -/
theorem curResp_empty_symmDiff (X : Finset V) : symmDiff (∅ : Finset V) X = X :=
  bot_symmDiff X

/-- `{a, b} Δ {a, b} = ∅`. -/
theorem curResp_symmDiff_self (X : Finset V) : symmDiff X X = ∅ := symmDiff_self X

/-- The two insertion identities in terms of current sums, with `q Z_∅(H) = Z_{ab}(H)`. -/
theorem curResp_insert_aux (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) {a b : V} (he : s(a, b) ∈ E) :
    currentSum E J ∅ = currentSum (E.erase s(a, b)) J ∅ *
        (Real.cosh (J s(a, b)) + curResp_corr Vs (E.erase s(a, b)) J {a, b} *
          Real.sinh (J s(a, b))) ∧
      currentSum E J {a, b} = currentSum (E.erase s(a, b)) J ∅ *
        (Real.sinh (J s(a, b)) + curResp_corr Vs (E.erase s(a, b)) J {a, b} *
          Real.cosh (J s(a, b))) := by
  obtain ⟨hab, ha, hb⟩ := curResp_ends Vs E hE he
  have hH := curResp_erase_valid Vs E hE s(a, b)
  have hp := curResp_pair_subset ha hb
  have h0 := curResp_currentSum_insert Vs E J hE he ∅ (Finset.empty_subset _)
  have h2 := curResp_currentSum_insert Vs E J hE he {a, b} hp
  rw [curResp_empty_symmDiff, Finset.coe_empty] at h0
  rw [curResp_symmDiff_self, Finset.coe_empty] at h2
  have hq := curResp_corr_eq_aux Vs (E.erase s(a, b)) J hH {a, b} hp
  have hZH := curResp_currentSum_empty_pos Vs (E.erase s(a, b)) J hH
  have hZab : currentSum (E.erase s(a, b)) J ↑({a, b} : Finset V) =
      curResp_corr Vs (E.erase s(a, b)) J {a, b} * currentSum (E.erase s(a, b)) J ∅ := by
    rw [hq]
    field_simp
  rw [Finset.coe_pair] at hZab h0 h2
  constructor
  · rw [h0, hZab]
    ring
  · rw [h2, hZab]
    ring

/-- **Edge insertion (11).** `Z_∅(G) = Z_∅(H)(cosh J_e + q sinh J_e)`,
`Z_{ab}(G) = Z_∅(H)(sinh J_e + q cosh J_e)`, hence `c = (t + q)/(1 + tq)`, `q = c_H(a, b)`. -/
theorem curResp_insert (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) {a b : V}
    (he : s(a, b) ∈ E) :
    currentSum E J ∅ = currentSum (E.erase s(a, b)) J ∅ *
        (Real.cosh (J s(a, b)) + curResp_corr Vs (E.erase s(a, b)) J {a, b} *
          Real.sinh (J s(a, b))) ∧
      currentSum E J {a, b} = currentSum (E.erase s(a, b)) J ∅ *
        (Real.sinh (J s(a, b)) + curResp_corr Vs (E.erase s(a, b)) J {a, b} *
          Real.cosh (J s(a, b))) ∧
      curResp_corr Vs E J {a, b} =
        (Real.tanh (J s(a, b)) + curResp_corr Vs (E.erase s(a, b)) J {a, b}) /
          (1 + Real.tanh (J s(a, b)) * curResp_corr Vs (E.erase s(a, b)) J {a, b}) := by
  obtain ⟨hab, ha, hb⟩ := curResp_ends Vs E hE he
  have hH := curResp_erase_valid Vs E hE s(a, b)
  have hp := curResp_pair_subset ha hb
  obtain ⟨h0, h2⟩ := curResp_insert_aux Vs E J hE he
  refine ⟨h0, h2, ?_⟩
  have hq0 : 0 ≤ curResp_corr Vs (E.erase s(a, b)) J {a, b} :=
    graphGibbs_prod_spin_nonneg Vs _ J hH (fun e h ↦ hJ e (Finset.mem_of_mem_erase h)) _ hp
  have hj := hJ _ he
  have hs := Real.sinh_nonneg_iff.2 hj
  have hc := Real.cosh_pos (J s(a, b))
  have hZH := curResp_currentSum_empty_pos Vs (E.erase s(a, b)) J hH
  rw [curResp_corr_eq_aux Vs E J hE {a, b} hp, Finset.coe_pair, h0, h2,
    Real.tanh_eq_sinh_div_cosh]
  have hden : 0 < Real.cosh (J s(a, b)) +
      curResp_corr Vs (E.erase s(a, b)) J {a, b} * Real.sinh (J s(a, b)) := by positivity
  field_simp

/-! ### One-edge generating functions and factorial moments -/

/-- `w_J(n) z^{n_f} = w_{J'}(n)` with `J'` the coupling `J` with `J_f` replaced by `J_f z`. -/
theorem curResp_currentWeight_update (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) {f : Sym2 V}
    (hf : f ∈ E) (z : ℝ) (n : E → ℕ) :
    currentWeight E J n * z ^ n ⟨f, hf⟩ =
      currentWeight E (Function.update J f (J f * z)) n := by
  classical
  unfold currentWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨f, hf⟩ : E)),
    ← Finset.mul_prod_erase Finset.univ
      (fun e : E ↦ Function.update J f (J f * z) e ^ n e / ((n e).factorial : ℝ))
      (Finset.mem_univ (⟨f, hf⟩ : E))]
  have h1 : ∀ e ∈ Finset.univ.erase (⟨f, hf⟩ : E),
      Function.update J f (J f * z) e ^ n e / ((n e).factorial : ℝ) =
        J e ^ n e / ((n e).factorial : ℝ) := by
    intro e he'
    have hne : (e : Sym2 V) ≠ f := fun h ↦ (Finset.ne_of_mem_erase he') (Subtype.ext h)
    rw [Function.update_of_ne hne]
  rw [Finset.prod_congr rfl h1]
  simp only [Function.update_self, mul_pow]
  ring

/-- The generating sum `Σ_{∂n = A} w(n) z^{n_f}` is a current sum at the coupling `J_f z`. -/
theorem curResp_singleF_pow (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) {f : Sym2 V} (hf : f ∈ E)
    (z : ℝ) (A : Set V) :
    curResp_singleF E J A (fun n ↦ z ^ n ⟨f, hf⟩) =
      currentSum E (Function.update J f (J f * z)) A := by
  unfold curResp_singleF currentSum
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n ∈ {n : E → ℕ | currentSources E n = A}
  · rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn, curResp_currentWeight_update]
  · rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hn]

/-- **One-edge generating functions (12).** `E^∅ z^{n_e} = (cosh(J_e z) + q sinh(J_e z)) /
(cosh J_e + q sinh J_e)` and `E^{ab} z^{n_e} = (sinh(J_e z) + q cosh(J_e z)) /
(sinh J_e + q cosh J_e)` (the second when `Z_{ab} > 0`). -/
theorem curResp_edge_pgf (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) {a b : V}
    (he : s(a, b) ∈ E) (z : ℝ) :
    curResp_singleF E J ∅ (fun n ↦ z ^ n ⟨s(a, b), he⟩) / currentSum E J ∅ =
        (Real.cosh (J s(a, b) * z) + curResp_corr Vs (E.erase s(a, b)) J {a, b} *
          Real.sinh (J s(a, b) * z)) /
        (Real.cosh (J s(a, b)) + curResp_corr Vs (E.erase s(a, b)) J {a, b} *
          Real.sinh (J s(a, b))) ∧
      (0 < currentSum E J {a, b} →
        curResp_singleF E J {a, b} (fun n ↦ z ^ n ⟨s(a, b), he⟩) / currentSum E J {a, b} =
          (Real.sinh (J s(a, b) * z) + curResp_corr Vs (E.erase s(a, b)) J {a, b} *
            Real.cosh (J s(a, b) * z)) /
          (Real.sinh (J s(a, b)) + curResp_corr Vs (E.erase s(a, b)) J {a, b} *
            Real.cosh (J s(a, b)))) := by
  have _ := hJ
  set J' := Function.update J s(a, b) (J s(a, b) * z) with hJ'
  obtain ⟨h0, h2⟩ := curResp_insert_aux Vs E J hE he
  obtain ⟨h0', h2'⟩ := curResp_insert_aux Vs E J' hE he
  have hcong : ∀ e ∈ E.erase s(a, b), J' e = J e := fun e h ↦
    Function.update_of_ne (Finset.ne_of_mem_erase h) _ _
  have hZ : currentSum (E.erase s(a, b)) J' ∅ = currentSum (E.erase s(a, b)) J ∅ :=
    curResp_currentSum_congr _ hcong ∅
  have hq : curResp_corr Vs (E.erase s(a, b)) J' {a, b} =
      curResp_corr Vs (E.erase s(a, b)) J {a, b} := by
    unfold curResp_corr graphGibbs
    have hsum : ∀ S : Finset V, ∑ e ∈ E.erase s(a, b), J' e * pairSpin S e =
        ∑ e ∈ E.erase s(a, b), J e * pairSpin S e := fun S ↦
      Finset.sum_congr rfl fun e h ↦ by rw [hcong e h]
    simp only [hsum]
  have hJe : J' s(a, b) = J s(a, b) * z := Function.update_self _ _ _
  rw [hZ, hq, hJe] at h0' h2'
  have hZH := curResp_currentSum_empty_pos Vs (E.erase s(a, b)) J
    (curResp_erase_valid Vs E hE s(a, b))
  refine ⟨?_, fun _ ↦ ?_⟩
  · rw [curResp_singleF_pow E J he z, ← hJ', h0', h0, mul_div_mul_left _ _ hZH.ne']
  · rw [curResp_singleF_pow E J he z, ← hJ', h2', h2, mul_div_mul_left _ _ hZH.ne']

/-- Raising a current by `r` at the bond `f = s(a, b)`:
`w(m + r δ_f) · (m_f + r)_r = w(m) J_f^r`. -/
theorem curResp_currentWeight_add_unit_desc (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) {a b : V}
    (he : s(a, b) ∈ E) (m : E → ℕ) (r : ℕ) :
    currentWeight E J (m + r • adcsUnit E a b) *
        ((m ⟨s(a, b), he⟩ + r).descFactorial r : ℝ) =
      currentWeight E J m * J s(a, b) ^ r := by
  unfold currentWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨s(a, b), he⟩ : E)),
    ← Finset.mul_prod_erase Finset.univ (fun e : E ↦ J e ^ m e / ((m e).factorial : ℝ))
      (Finset.mem_univ (⟨s(a, b), he⟩ : E))]
  have h1 : ∀ e ∈ Finset.univ.erase (⟨s(a, b), he⟩ : E),
      J e ^ (m + r • adcsUnit E a b) e / (((m + r • adcsUnit E a b) e).factorial : ℝ) =
        J e ^ m e / ((m e).factorial : ℝ) := by
    intro e hne
    have hne' : s(a, b) ≠ (e : Sym2 V) :=
      fun h ↦ (Finset.ne_of_mem_erase hne) (Subtype.ext h.symm)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, adcsUnit_of_ne E hne', mul_zero,
      add_zero]
  rw [Finset.prod_congr rfl h1]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, adcsUnit_self E he, mul_one]
  have hfact : ((m ⟨s(a, b), he⟩).factorial : ℝ) *
      ((m ⟨s(a, b), he⟩ + r).descFactorial r : ℝ) =
        ((m ⟨s(a, b), he⟩ + r).factorial : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (show r ≤ m ⟨s(a, b), he⟩ + r by omega)
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hd : ((m ⟨s(a, b), he⟩ + r).descFactorial r : ℝ) ≠ 0 := by
    have : 0 < (m ⟨s(a, b), he⟩ + r).descFactorial r :=
      Nat.descFactorial_pos.2 (by omega)
    exact_mod_cast this.ne'
  have hf0 : ((m ⟨s(a, b), he⟩).factorial : ℝ) ≠ 0 := by positivity
  rw [← hfact, pow_add]
  field_simp

/-- **Factorial-moment sums.** `Σ_{∂n = A} w(n) (n_f)_r = J_f^r Z_{A'}` with `A' = A Δ {a, b}`
for odd `r` and `A' = A` for even `r` (shift `n = m + r δ_f`). -/
theorem curResp_singleF_descFactorial (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) {a b : V}
    (he : s(a, b) ∈ E) (A : Set V) (r : ℕ) :
    curResp_singleF E J A (fun n ↦ ((n ⟨s(a, b), he⟩).descFactorial r : ℝ)) =
      J s(a, b) ^ r * currentSum E J (if Odd r then symmDiff A {a, b} else A) := by
  classical
  unfold curResp_singleF currentSum
  set g : (E → ℕ) → (E → ℕ) := fun m ↦ m + r • adcsUnit E a b with hg
  have hinj : Function.Injective g := fun m m' h ↦ add_right_cancel h
  have hsupp : Function.support (Set.indicator {n : E → ℕ | currentSources E n = A}
      (fun n ↦ currentWeight E J n * ((n ⟨s(a, b), he⟩).descFactorial r : ℝ))) ⊆
        Set.range g := by
    intro n hn
    have hle : r ≤ n ⟨s(a, b), he⟩ := by
      by_contra hlt
      push Not at hlt
      apply hn
      by_cases hm : n ∈ {n : E → ℕ | currentSources E n = A}
      · rw [Set.indicator_of_mem hm, Nat.descFactorial_eq_zero_iff_lt.2 hlt, Nat.cast_zero,
          mul_zero]
      · exact Set.indicator_of_notMem hm _
    refine ⟨n - r • adcsUnit E a b, ?_⟩
    have hle' : r • adcsUnit E a b ≤ n := by
      intro e
      by_cases hab : s(a, b) = (e : Sym2 V)
      · have hee : e = ⟨s(a, b), he⟩ := Subtype.ext hab.symm
        subst hee
        simp only [Pi.smul_apply, smul_eq_mul, adcsUnit_self E he, mul_one]
        exact hle
      · simp only [Pi.smul_apply, smul_eq_mul, adcsUnit_of_ne E hab, mul_zero, zero_le]
    exact tsub_add_cancel_of_le hle'
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hval : (m + r • adcsUnit E a b) ⟨s(a, b), he⟩ = m ⟨s(a, b), he⟩ + r := by
    simp [adcsUnit_self E he]
  have hsrc : currentSources E (m + r • adcsUnit E a b) = A ↔
      currentSources E m = if Odd r then symmDiff A {a, b} else A := by
    rw [adcs_currentSources_add_nsmul E he]
    by_cases hr : Odd r
    · simp only [hr, ↓reduceIte]
      constructor
      · intro h
        rw [← h, symmDiff_symmDiff_cancel_right]
      · intro h
        rw [h, symmDiff_symmDiff_cancel_right]
    · simp only [hr, ↓reduceIte]
  by_cases hm : currentSources E m = if Odd r then symmDiff A {a, b} else A
  · rw [Set.indicator_of_mem (show g m ∈ {n : E → ℕ | currentSources E n = A} from hsrc.2 hm),
      Set.indicator_of_mem (show m ∈ {n : E → ℕ |
        currentSources E n = if Odd r then symmDiff A {a, b} else A} from hm)]
    simp only [hg]
    rw [hval, curResp_currentWeight_add_unit_desc E J he m r]
    ring
  · rw [Set.indicator_of_notMem (show g m ∉ {n : E → ℕ | currentSources E n = A} from
        fun h ↦ hm (hsrc.1 h)),
      Set.indicator_of_notMem (show m ∉ {n : E → ℕ |
        currentSources E n = if Odd r then symmDiff A {a, b} else A} from hm), mul_zero]

/-- **Factorial moments (13).** `E^∅ (n_e)_r = J_e^r [1 or c]` and `E^{ab} (n_e)_r = J_e^r
[1 or 1/c]` for `r` even or odd. -/
theorem curResp_edge_factorial (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) {a b : V}
    (he : s(a, b) ∈ E) (hpos : 0 < curResp_corr Vs E J {a, b}) (r : ℕ) :
    curResp_singleF E J ∅ (fun n ↦ ((n ⟨s(a, b), he⟩).descFactorial r : ℝ)) /
        currentSum E J ∅ =
        J s(a, b) ^ r * (if Even r then 1 else curResp_corr Vs E J {a, b}) ∧
      curResp_singleF E J {a, b} (fun n ↦ ((n ⟨s(a, b), he⟩).descFactorial r : ℝ)) /
        currentSum E J {a, b} =
        J s(a, b) ^ r * (if Even r then 1 else (curResp_corr Vs E J {a, b})⁻¹) := by
  obtain ⟨hab, ha, hb⟩ := curResp_ends Vs E hE he
  have hp := curResp_pair_subset ha hb
  have hc := curResp_corr_eq Vs E J hE hJ {a, b} hp
  rw [Finset.coe_pair] at hc
  have hZ0 := currentSum_empty_pos E J hJ
  have hZab : currentSum E J {a, b} ≠ 0 := by
    intro h
    rw [hc, h, zero_div] at hpos
    exact lt_irrefl 0 hpos
  rw [curResp_singleF_descFactorial E J he, curResp_singleF_descFactorial E J he]
  have h1 : symmDiff (∅ : Set V) {a, b} = {a, b} := bot_symmDiff _
  have h2 : symmDiff ({a, b} : Set V) {a, b} = ∅ := symmDiff_self _
  by_cases hr : Even r
  · have hr' : ¬ Odd r := Nat.not_odd_iff_even.2 hr
    simp only [hr, hr', ↓reduceIte]
    constructor
    · field_simp
    · field_simp
  · have hr' : Odd r := Nat.not_even_iff_odd.1 hr
    simp only [hr, hr', ↓reduceIte, h1, h2]
    rw [hc]
    constructor
    · ring
    · field_simp

/-! ### Pivot and absence probabilities -/

/-- The absence weight: `W_E^{ab,∅}[e closed] = Z_{ab}(H) Z_∅(H)`. -/
theorem curResp_dcw_absent (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hJ : ∀ e ∈ E, 0 ≤ J e) {a b : V} (he : s(a, b) ∈ E) (A B : Set V) :
    doubleCurrentWeight E J A B (fun G ↦ s(a, b) ∉ G.edgeSet) =
      currentSum (E.erase s(a, b)) J A * currentSum (E.erase s(a, b)) J B := by
  rw [← doubleCurrentWeight_true _ J (fun e h ↦ hJ e (Finset.mem_of_mem_erase h)),
    ← curResp_dcw_erase E hE J A B he]
  simp only [and_true]

/-- **Direct-edge pivot and absence probabilities (14), (15).** With `t = tanh J_e`, `J_e > 0`,
`c = c_G(a, b) > 0`: `α = t(1 - c²)/(c(1 - t²))` and `δ = (c - t)(1 - tc)/(c(1 - t²))`. -/
theorem curResp_alpha_delta (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) {a b : V}
    (hab : a ≠ b) (he : s(a, b) ∈ E) (hJe : 0 < J s(a, b))
    (hpos : 0 < curResp_corr Vs E J {a, b}) :
    doubleCurrentProb E J {a, b} ∅ (curResp_pivotal a b s(a, b)) =
        Real.tanh (J s(a, b)) * (1 - curResp_corr Vs E J {a, b} ^ 2) /
          (curResp_corr Vs E J {a, b} * (1 - Real.tanh (J s(a, b)) ^ 2)) ∧
      doubleCurrentProb E J {a, b} ∅ (fun G ↦ s(a, b) ∉ G.edgeSet) =
        (curResp_corr Vs E J {a, b} - Real.tanh (J s(a, b))) *
          (1 - Real.tanh (J s(a, b)) * curResp_corr Vs E J {a, b}) /
          (curResp_corr Vs E J {a, b} * (1 - Real.tanh (J s(a, b)) ^ 2)) := by
  obtain ⟨-, ha, hb⟩ := curResp_ends Vs E hE he
  have hE' : ∀ e ∈ E, ¬ e.IsDiag := fun e h ↦ (hE e h).1
  have hp := curResp_pair_subset ha hb
  have hs := Real.sinh_pos_iff.2 hJe
  have hco := Real.cosh_pos (J s(a, b))
  have h1t := curResp_one_sub_tanh_sq (J s(a, b))
  have ht := Real.tanh_eq_sinh_div_cosh (J s(a, b))
  constructor
  · have h := curResp_cov_pivotal Vs E J hE hJ hab ha hb hpos he hJe
    rw [curResp_symmDiff_self, curResp_corr_empty, Real.sinh_two_mul] at h
    rw [h1t, ht]
    have hcne : curResp_corr Vs E J {a, b} ≠ 0 := hpos.ne'
    have key : doubleCurrentProb E J {a, b} ∅ (curResp_pivotal a b s(a, b)) =
        (1 - curResp_corr Vs E J {a, b} * curResp_corr Vs E J {a, b}) *
          (Real.sinh (J s(a, b)) * Real.cosh (J s(a, b))) / curResp_corr Vs E J {a, b} := by
      rw [h]
      field_simp
    rw [key]
    field_simp
  · -- the absence probability through the insertion formulas
    have hH := curResp_erase_valid Vs E hE s(a, b)
    have hJH : ∀ e ∈ E.erase s(a, b), 0 ≤ J e := fun e h ↦ hJ e (Finset.mem_of_mem_erase h)
    obtain ⟨h0, h2, h3⟩ := curResp_insert Vs E J hE hJ he
    set q := curResp_corr Vs (E.erase s(a, b)) J {a, b} with hq_def
    have hq0 : 0 ≤ q := graphGibbs_prod_spin_nonneg Vs _ J hH hJH _ hp
    have hqH := curResp_corr_eq Vs (E.erase s(a, b)) J hH hJH {a, b} hp
    rw [Finset.coe_pair] at hqH
    have hZH := currentSum_empty_pos (E.erase s(a, b)) J hJH
    have hZabH : currentSum (E.erase s(a, b)) J {a, b} =
        q * currentSum (E.erase s(a, b)) J ∅ := by
      rw [hq_def, hqH]
      field_simp
    rw [doubleCurrentProb, curResp_dcw_absent E J hE' hJ he, doubleCurrentWeight_true E J hJ,
      h0, h2, hZabH, h3]
    have htpos : 0 < Real.tanh (J s(a, b)) := curResp_tanh_pos hJe
    have hst : Real.sinh (J s(a, b)) = Real.tanh (J s(a, b)) * Real.cosh (J s(a, b)) := by
      rw [ht]
      field_simp
    rw [hst]
    set T := Real.tanh (J s(a, b)) with hT
    set j := J s(a, b) with hj
    have h1T : 1 - T ^ 2 = 1 / Real.cosh j ^ 2 := h1t
    have hd1 : 0 < 1 + T * q := by positivity
    have hd2 : 0 < T + q := by positivity
    have hd3 : 0 < 1 - T ^ 2 := by
      rw [h1T]
      positivity
    have hco2 : Real.cosh j ^ 2 = 1 / (1 - T ^ 2) := by
      rw [h1T]
      field_simp
    have hlhs : q * currentSum (E.erase s(a, b)) J ∅ * currentSum (E.erase s(a, b)) J ∅ /
        (currentSum (E.erase s(a, b)) J ∅ * (T * Real.cosh j + q * Real.cosh j) *
          (currentSum (E.erase s(a, b)) J ∅ * (Real.cosh j + q * (T * Real.cosh j)))) =
        q / (Real.cosh j ^ 2 * ((T + q) * (1 + T * q))) := by
      field_simp
    rw [hlhs, hco2]
    field_simp
    ring

/-! ### The pivotal-count recursion -/

omit [DecidableEq V] in
/-- If the direct bond `e = s(a, b)` is open, deleting another bond `f` keeps `a ↔ b`. -/
theorem curResp_reach_of_direct (G : SimpleGraph V) {a b : V} {f : Sym2 V}
    (he : s(a, b) ∈ G.edgeSet) (hf : f ≠ s(a, b)) : (G.deleteEdges {f}).Reachable a b := by
  refine SimpleGraph.Adj.reachable ?_
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨he, ?_⟩
  rw [Set.mem_singleton_iff]
  exact fun h ↦ hf h.symm

open Classical in
/-- If `e = s(a, b)` is open and pivotal, it is the only pivotal bond. -/
theorem curResp_pivCount_of_pivotal (E : Finset (Sym2 V)) (G : SimpleGraph V) {a b : V}
    (he : s(a, b) ∈ E) (hpiv : curResp_pivotal a b s(a, b) G) :
    curResp_pivCount E a b G = 1 := by
  unfold curResp_pivCount
  rw [Finset.card_eq_one]
  refine ⟨s(a, b), ?_⟩
  ext f
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hf⟩
    by_contra hne
    exact hf.2 (curResp_reach_of_direct G hpiv.1 hne)
  · rintro rfl
    exact ⟨he, hpiv⟩

open Classical in
/-- If `e = s(a, b)` is open but not pivotal, no bond is pivotal. -/
theorem curResp_pivCount_of_not_pivotal (E : Finset (Sym2 V)) (G : SimpleGraph V) {a b : V}
    (hopen : s(a, b) ∈ G.edgeSet) (hpiv : ¬ curResp_pivotal a b s(a, b) G) :
    curResp_pivCount E a b G = 0 := by
  unfold curResp_pivCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ hf
  by_cases hfe : f = s(a, b)
  · subst hfe
    exact hpiv hf
  · exact hf.2 (curResp_reach_of_direct G hopen hfe)

open Classical in
/-- If `e = s(a, b)` is closed, the pivotal bonds of `E` are those of `E \ e`. -/
theorem curResp_pivCount_of_absent (E : Finset (Sym2 V)) (G : SimpleGraph V) {a b : V}
    (hclosed : s(a, b) ∉ G.edgeSet) :
    curResp_pivCount E a b G = curResp_pivCount (E.erase s(a, b)) a b G := by
  unfold curResp_pivCount
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  rw [Finset.mem_filter]
  exact fun h ↦ hclosed h.2.1

/-- A three-way split of an event along the direct bond: pivotal, open and not pivotal,
closed. -/
theorem curResp_dcw_split3 (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (A B : Set V) {a b : V} (Q : SimpleGraph V → Prop) :
    doubleCurrentWeight E J A B Q =
      doubleCurrentWeight E J A B (fun G ↦ curResp_pivotal a b s(a, b) G ∧ Q G) +
        doubleCurrentWeight E J A B
          (fun G ↦ (s(a, b) ∈ G.edgeSet ∧ ¬ curResp_pivotal a b s(a, b) G) ∧ Q G) +
        doubleCurrentWeight E J A B (fun G ↦ s(a, b) ∉ G.edgeSet ∧ Q G) := by
  rw [SwitchingAux.weight_add E J hJ A B Q (fun G ↦ s(a, b) ∈ G.edgeSet ∧ Q G)
    (fun G ↦ s(a, b) ∉ G.edgeSet ∧ Q G) (fun _ _ _ _ ↦ ⟨by tauto, by tauto⟩)]
  rw [SwitchingAux.weight_add E J hJ A B (fun G ↦ s(a, b) ∈ G.edgeSet ∧ Q G)
    (fun G ↦ curResp_pivotal a b s(a, b) G ∧ Q G)
    (fun G ↦ (s(a, b) ∈ G.edgeSet ∧ ¬ curResp_pivotal a b s(a, b) G) ∧ Q G)
    (fun _ _ _ _ ↦ ⟨by unfold curResp_pivotal; tauto, by tauto⟩)]

omit [DecidableEq V] in
/-- An event conjoined with a decided equation. -/
theorem curResp_dcw_and_eq (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A B : Set V)
    (P : SimpleGraph V → Prop) (N : SimpleGraph V → ℕ) (m k : ℕ)
    (hN : ∀ G, P G → N G = m) :
    doubleCurrentWeight E J A B (fun G ↦ P G ∧ N G = k) =
      if k = m then doubleCurrentWeight E J A B P else 0 := by
  by_cases hk : k = m
  · subst hk
    simp only [↓reduceIte]
    congr 1
    funext G
    apply propext
    constructor
    · exact fun h ↦ h.1
    · exact fun h ↦ ⟨h, hN G h⟩
  · simp only [hk, ↓reduceIte]
    rw [← curResp_dcw_false E J A B]
    congr 1
    funext G
    apply propext
    constructor
    · exact fun h ↦ hk (by rw [← h.2, hN G h.1])
    · exact False.elim

/-- **Pivotal-count recursion (16).** If `q = c_H(a, b) > 0`, then for every `k`,
`P_G(B = k) = (1 - α - δ)[k = 0] + α [k = 1] + δ P_H(B = k)`; hence `b_G = α + δ b_H`. -/
theorem curResp_pivCount_rec (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) {a b : V}
    (hab : a ≠ b) (he : s(a, b) ∈ E) (hJe : 0 < J s(a, b))
    (hq : 0 < curResp_corr Vs (E.erase s(a, b)) J {a, b}) :
    (∀ k : ℕ,
      doubleCurrentProb E J {a, b} ∅ (fun G ↦ curResp_pivCount E a b G = k) =
        (1 - doubleCurrentProb E J {a, b} ∅ (curResp_pivotal a b s(a, b)) -
            doubleCurrentProb E J {a, b} ∅ (fun G ↦ s(a, b) ∉ G.edgeSet)) *
          (if k = 0 then 1 else 0) +
        doubleCurrentProb E J {a, b} ∅ (curResp_pivotal a b s(a, b)) *
          (if k = 1 then 1 else 0) +
        doubleCurrentProb E J {a, b} ∅ (fun G ↦ s(a, b) ∉ G.edgeSet) *
          doubleCurrentProb (E.erase s(a, b)) J {a, b} ∅
            (fun G ↦ curResp_pivCount (E.erase s(a, b)) a b G = k)) ∧
      curResp_meanPiv E J a b =
        doubleCurrentProb E J {a, b} ∅ (curResp_pivotal a b s(a, b)) +
          doubleCurrentProb E J {a, b} ∅ (fun G ↦ s(a, b) ∉ G.edgeSet) *
            curResp_meanPiv (E.erase s(a, b)) J a b := by
  have _ := hab
  have _ := hJe
  obtain ⟨-, ha, hb⟩ := curResp_ends Vs E hE he
  have hE' : ∀ e ∈ E, ¬ e.IsDiag := fun e h ↦ (hE e h).1
  have hH := curResp_erase_valid Vs E hE s(a, b)
  have hJH : ∀ e ∈ E.erase s(a, b), 0 ≤ J e := fun e h ↦ hJ e (Finset.mem_of_mem_erase h)
  have hp := curResp_pair_subset ha hb
  -- normalisers
  set NG := doubleCurrentWeight E J {a, b} ∅ (fun _ ↦ True) with hNG
  set NH := doubleCurrentWeight (E.erase s(a, b)) J {a, b} ∅ (fun _ ↦ True) with hNH
  have hqH := curResp_corr_eq Vs (E.erase s(a, b)) J hH hJH {a, b} hp
  rw [Finset.coe_pair] at hqH
  have hZH := currentSum_empty_pos (E.erase s(a, b)) J hJH
  have hZabH : 0 < currentSum (E.erase s(a, b)) J {a, b} := by
    rw [hqH] at hq
    exact (div_pos_iff_of_pos_right hZH).1 hq
  have hNHpos : 0 < NH := by
    rw [hNH, doubleCurrentWeight_true _ J hJH]
    exact mul_pos hZabH hZH
  have hNG0 : 0 ≤ NG := doubleCurrentWeight_nonneg E J hJ _ _ _
  have habs : doubleCurrentWeight E J {a, b} ∅ (fun G ↦ s(a, b) ∉ G.edgeSet) = NH := by
    rw [curResp_dcw_absent E J hE' hJ he, hNH, doubleCurrentWeight_true _ J hJH]
  have hNGpos : 0 < NG := by
    have hle : doubleCurrentWeight E J {a, b} ∅ (fun G ↦ s(a, b) ∉ G.edgeSet) ≤ NG :=
      doubleCurrentWeight_mono E J hJ _ _ fun _ _ ↦ trivial
    rw [habs] at hle
    exact hNHpos.trans_le hle
  set Wp := doubleCurrentWeight E J {a, b} ∅ (curResp_pivotal a b s(a, b)) with hWp
  have hsplitT := curResp_dcw_split3 E J hJ {a, b} ∅ (a := a) (b := b) (fun _ ↦ True)
  simp only [and_true] at hsplitT
  rw [habs] at hsplitT
  constructor
  · intro k
    have hsplit := curResp_dcw_split3 E J hJ {a, b} ∅ (a := a) (b := b)
      (fun G ↦ curResp_pivCount E a b G = k)
    have h1 : doubleCurrentWeight E J {a, b} ∅
        (fun G ↦ curResp_pivotal a b s(a, b) G ∧ curResp_pivCount E a b G = k) =
          if k = 1 then Wp else 0 :=
      curResp_dcw_and_eq E J _ _ _ _ 1 k fun G hG ↦ curResp_pivCount_of_pivotal E G he hG
    have h2 : doubleCurrentWeight E J {a, b} ∅
        (fun G ↦ (s(a, b) ∈ G.edgeSet ∧ ¬ curResp_pivotal a b s(a, b) G) ∧
          curResp_pivCount E a b G = k) =
          if k = 0 then doubleCurrentWeight E J {a, b} ∅
            (fun G ↦ s(a, b) ∈ G.edgeSet ∧ ¬ curResp_pivotal a b s(a, b) G) else 0 :=
      curResp_dcw_and_eq E J _ _ _ _ 0 k fun G hG ↦
        curResp_pivCount_of_not_pivotal E G hG.1 hG.2
    have h3 : doubleCurrentWeight E J {a, b} ∅
        (fun G ↦ s(a, b) ∉ G.edgeSet ∧ curResp_pivCount E a b G = k) =
          doubleCurrentWeight (E.erase s(a, b)) J {a, b} ∅
            (fun G ↦ curResp_pivCount (E.erase s(a, b)) a b G = k) := by
      rw [← curResp_dcw_erase E hE' J _ _ he]
      congr 1
      funext G
      apply propext
      constructor
      · rintro ⟨hc, hk⟩
        exact ⟨hc, by rw [← curResp_pivCount_of_absent E G hc, hk]⟩
      · rintro ⟨hc, hk⟩
        exact ⟨hc, by rw [curResp_pivCount_of_absent E G hc, hk]⟩
    rw [h1, h2, h3] at hsplit
    simp only [doubleCurrentProb]
    rw [← hNG, ← hNH, hsplit, habs]
    have hmid : doubleCurrentWeight E J {a, b} ∅
        (fun G ↦ s(a, b) ∈ G.edgeSet ∧ ¬ curResp_pivotal a b s(a, b) G) = NG - Wp - NH := by
      linarith
    rw [hmid]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, zero_ne_one]
      field_simp
      ring
    · by_cases hk1 : k = 1
      · subst hk1
        simp only [↓reduceIte, one_ne_zero]
        field_simp
        ring
      · simp only [hk0, hk1, ↓reduceIte]
        field_simp
        ring
  · unfold curResp_meanPiv
    rw [← Finset.add_sum_erase E _ he, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hfe : f ≠ s(a, b) := Finset.ne_of_mem_erase hf
    have hW : doubleCurrentWeight E J {a, b} ∅ (curResp_pivotal a b f) =
        doubleCurrentWeight (E.erase s(a, b)) J {a, b} ∅ (curResp_pivotal a b f) := by
      rw [← curResp_dcw_erase E hE' J _ _ he]
      congr 1
      funext G
      apply propext
      constructor
      · intro h
        exact ⟨fun hopen ↦ h.2 (curResp_reach_of_direct G hopen hfe), h⟩
      · exact fun h ↦ h.2
    simp only [doubleCurrentProb]
    rw [← hNG, ← hNH, hW, habs]
    field_simp

/-! ### Reduced responses -/

/-- **Reduced homogeneous response (17), (18).** At constant coupling `K > 0`, with
`c = c_G(a, b)`, `q = c_H(a, b) > 0`, `t = tanh K`:
`c' = 1 - c² + ((c - t)(1 - tc)/t) b_H = 1 - c² + (1 - t²)/(1 + tq)² · q'`. -/
theorem curResp_reduced_response (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) {a b : V} (hab : a ≠ b) (ha : a ∈ Vs)
    (hb : b ∈ Vs) (he : s(a, b) ∈ E) {K : ℝ} (hK : 0 < K)
    (hq : 0 < curResp_corr Vs (E.erase s(a, b)) (fun _ ↦ K) {a, b}) :
    HasDerivAt (fun K' ↦ curResp_corr Vs E (fun _ ↦ K') {a, b})
        (1 - curResp_corr Vs E (fun _ ↦ K) {a, b} ^ 2 +
          (curResp_corr Vs E (fun _ ↦ K) {a, b} - Real.tanh K) *
            (1 - Real.tanh K * curResp_corr Vs E (fun _ ↦ K) {a, b}) / Real.tanh K *
            curResp_meanPiv (E.erase s(a, b)) (fun _ ↦ K) a b) K ∧
      ∀ q' : ℝ, HasDerivAt (fun K' ↦ curResp_corr Vs (E.erase s(a, b)) (fun _ ↦ K') {a, b})
          q' K →
        HasDerivAt (fun K' ↦ curResp_corr Vs E (fun _ ↦ K') {a, b})
          (1 - curResp_corr Vs E (fun _ ↦ K) {a, b} ^ 2 +
            (1 - Real.tanh K ^ 2) /
              (1 + Real.tanh K * curResp_corr Vs (E.erase s(a, b)) (fun _ ↦ K) {a, b}) ^ 2 *
              q') K := by
  have hJ : ∀ e ∈ E, 0 ≤ (fun _ ↦ K) e := fun _ _ ↦ hK.le
  have htpos := curResp_tanh_pos hK
  obtain ⟨-, -, hc⟩ := curResp_insert Vs E (fun _ ↦ K) hE hJ he
  set q := curResp_corr Vs (E.erase s(a, b)) (fun _ ↦ K) {a, b} with hq_def
  set c := curResp_corr Vs E (fun _ ↦ K) {a, b} with hc_def
  set T := Real.tanh K with hT
  have hd1 : 0 < 1 + T * q := by positivity
  have hcpos : 0 < c := by
    rw [hc]
    positivity
  have h1t := curResp_one_sub_tanh_sq K
  rw [← hT] at h1t
  have hd3 : 0 < 1 - T ^ 2 := by
    rw [h1t]
    positivity
  constructor
  · have hd := curResp_homog_deriv Vs E hE hab ha hb hK hcpos
    obtain ⟨-, hrec⟩ := curResp_pivCount_rec Vs E (fun _ ↦ K) hE hJ hab he hK hq
    obtain ⟨hα, hδ⟩ := curResp_alpha_delta Vs E (fun _ ↦ K) hE hJ hab he hK hcpos
    refine hd.congr_deriv ?_
    rw [hrec, hα, hδ]
    simp only [← hc_def, ← hT]
    -- `sinh 2K (1 - t²) = 2t`
    have hkey : Real.sinh (2 * K) = 2 * T / (1 - T ^ 2) := by
      rw [Real.sinh_two_mul, h1t, hT, Real.tanh_eq_sinh_div_cosh]
      have hco := (Real.cosh_pos K).ne'
      field_simp
    rw [hkey]
    field_simp
  · intro q' hq'
    have hev : (fun K' ↦ curResp_corr Vs E (fun _ ↦ K') {a, b}) =ᶠ[𝓝 K]
        fun K' ↦ (Real.tanh K' + curResp_corr Vs (E.erase s(a, b)) (fun _ ↦ K') {a, b}) /
          (1 + Real.tanh K' * curResp_corr Vs (E.erase s(a, b)) (fun _ ↦ K') {a, b}) := by
      filter_upwards [Ioi_mem_nhds hK] with K' hK'
      obtain ⟨-, -, h⟩ := curResp_insert Vs E (fun _ ↦ K') hE (fun _ _ ↦ le_of_lt hK') he
      exact h
    have hden : 1 + Real.tanh K *
        curResp_corr Vs (E.erase s(a, b)) (fun _ ↦ K) {a, b} ≠ 0 := hd1.ne'
    have hD := ((curResp_hasDerivAt_tanh K).add hq').div
      ((hasDerivAt_const K (1 : ℝ)).add ((curResp_hasDerivAt_tanh K).mul hq')) hden
    refine (hD.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, ← hT, ← hq_def]
    rw [hc]
    field_simp
    ring

end

end Ising3D
