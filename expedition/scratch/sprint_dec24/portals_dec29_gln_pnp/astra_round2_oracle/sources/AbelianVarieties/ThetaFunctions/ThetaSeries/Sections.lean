import AbelianVarieties.ThetaFunctions.ThetaSeries.QuasiPeriods
import AbelianVarieties.ThetaFunctions.ThetaSeries.SectionsLemmas

namespace AnalyticThetaSeries.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ}

namespace ThetaSections

open MeasureTheory Filter Topology

variable {k : ℝ} {F : V n → ℂ}

noncomputable def co (k : ℝ) (F : V n → ℂ) (a : n → ℝ) (l : n → ℤ) : ℂ :=
  ∫ x in cube 0, ex (-(k * (cx a ⬝ᵥ cx x) + 2 * (ci l ⬝ᵥ cx x))) * F (a, x)

structure Inv (k : ℝ) (F : V n → ℂ) : Prop where
  p₁ : ∀ a x m, F (a, x + rl m) = ex (k * (cx a ⬝ᵥ ci m)) * F (a, x)
  p₂ : ∀ x m, F (rl m, x) = ex (-(k * (ci m ⬝ᵥ cx x))) * F (0, x)

omit [DecidableEq n] in
theorem dot (a b : n → ℝ) : ((a ⬝ᵥ b : ℝ) : ℂ) = cx a ⬝ᵥ cx b := by simp [dotProduct, cx]

omit [DecidableEq n] in
theorem inv_of {e : (n → ℤ) × (n → ℤ) → ℤ} (he : ∀ l, l.1 ⬝ᵥ l.2 = 0 → e l = 0)
    (h : ∀ l, tr k (lat l) F = (-1 : ℂ) ^ e l • F) : Inv k F := by
  have l1 (m : n → ℤ) : lat (0, m) = (0, rl m) := by ext i <;> simp [lat, rl]
  have l2 (m : n → ℤ) : lat (m, 0) = (rl m, 0) := by ext i <;> simp [lat, rl]
  refine ⟨fun a x m => ?_, fun x m => ?_⟩
  · have := congrFun (h (0, m)) (a, x)
    rw [he _ (by simp), zpow_zero, one_smul, tr, l1, sym] at this
    simp only [zero_dotProduct, zero_sub, ofReal_neg, dot, cx_rl_eq_ci, Prod.mk_add_mk, add_zero] at this
    rw [← this, ← mul_assoc, ← ex_add, dotProduct_comm]
    simp [ex_zero]
  · have := congrFun (h (m, 0)) (0, x)
    rw [he _ (by simp), zpow_zero, one_smul, tr, l2, sym] at this
    simp only [zero_dotProduct, sub_zero, dot, cx_rl_eq_ci, Prod.mk_add_mk, add_zero, zero_add] at this
    rw [← this, ← mul_assoc, ← ex_add]
    simp [ex_zero]

theorem co_eq (h : InSiegelHalfSpace₂ Ω) (hF : Hol Ω k F) (hi : Inv k F) (a : n → ℝ) (l : n → ℤ) :
    co k F a l = ex (k * (cx a ⬝ᵥ Ω *ᵥ cx a) + 2 * (ci l ⬝ᵥ Ω *ᵥ cx a)) * co k F 0 l := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨P, hP⟩ := h.exists_equiv
  have p (z : n → ℂ) (m : n → ℤ) : f (z + ci m) = f z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := P.surjective z
    have := hi.p₁ a x m
    simp only [e, per, complexify_add₄, cx_rl_eq_ci, ← add_assoc] at this
    rw [dotProduct_add _ _ (ci m), mul_add, ex_add, mul_comm (ex _), mul_assoc] at this
    simpa only [hP, per] using mul_left_cancel₀ (ex_ne _) (mul_left_cancel₀ (ex_ne _) this)
  have c := const (h := fun z => ex (-(2 * (ci l ⬝ᵥ z))) * f z)
    (analytic_of_differentiableOn isOpen_univ (Differentiable.differentiableOn (by
      refine (ex_diff.comp ?_).mul hf
      unfold dotProduct
      fun_prop))) (fun z m => by
      rw [p, dotProduct_add, mul_add, neg_add, ex_add, ← mul_neg _ (_ ⬝ᵥ ci m),
        ← dotProduct_neg, show -ci m = ci (-m) from funext fun i => by simp [ci], ex_ci, mul_one])
    (Ω *ᵥ cx a)
  simp only [co, e, per, complexify_zero, mulVec_zero, zero_dotProduct, mul_zero, zero_add, ex_zero, one_mul]
  rw [← c, ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← mul_assoc, ← ex_add, ← ex_add]
  simp only [dotProduct_add]
  ring_nf

theorem zero_of {k : ℕ} (hk : k ≠ 0) (h : InSiegelHalfSpace₂ Ω) (hF : Hol Ω k F) (hi : Inv k F)
    (h0 : ∀ r : n → Fin k, co k F 0 (fun i => r i) = 0) : F = 0 := by
  have k0 : (0 : ℤ) < k := by omega
  have h1 (l : n → ℤ) : co k F 0 l = 0 := by
    let r : n → Fin k := fun i => ⟨(l i % k).toNat, by
      have := Int.emod_lt_of_pos (l i) k0
      have := Int.emod_nonneg (l i) k0.ne'
      omega⟩
    have e : ci l = ci (fun i => r i) + (k : ℂ) • ci fun i => l i / k := funext fun i => by
      have h2 : l i = (r i : ℕ) + k * (l i / k) := by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg (l i) k0.ne'), Int.emod_add_mul_ediv]
      simp only [ci, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    have := co_eq h hF hi (rl fun i => l i / k) fun i => r i
    rw [h0, mul_zero] at this
    rw [← this, co, co]
    congr 1
    funext x
    rw [hi.p₂, ← mul_assoc, ← ex_add, e, cx_rl_eq_ci, complexify_zero]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, ofReal_natCast]
    ring_nf
  funext ⟨a, x⟩
  have c := hF.continuous
  have := eq_zero (g := fun x => ex (-(k * (cx a ⬝ᵥ cx x))) * F (a, x)) (fun x m => by
    simp only [hi.p₁, complexify_add₄, cx_rl_eq_ci, dotProduct_add, ← mul_assoc, ← ex_add, ofReal_natCast]
    ring_nf) (by fun_prop) fun l => by
      have := co_eq h hF hi a l
      rw [h1, mul_zero] at this
      simpa only [co, ← mul_assoc, ← ex_add, neg_add, add_comm, ofReal_natCast] using this
  exact (mul_eq_zero.1 (congrFun this x)).resolve_left (ex_ne _)

omit [DecidableEq n] in
theorem co_sum {α : Type} [Fintype α] {F : α → V n → ℂ} (c : ∀ i, Continuous (F i)) (g : α → ℂ)
    (a : n → ℝ) (l : n → ℤ) : co k (∑ i, g i • F i) a l = ∑ i, g i * co k (F i) a l := by
  simp only [co, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← integral_const_mul, mul_left_comm _ (g _)]
  exact integral_finsetSum _ fun i _ => int (by have := c i; fun_prop)

omit [DecidableEq n] in
theorem Inv.sum {α : Type} [Fintype α] {F : α → V n → ℂ} (h : ∀ i, Inv k (F i)) (g : α → ℂ) :
    Inv k (∑ i, g i • F i) :=
  ⟨fun a x m => by simp [(h _).p₁, Finset.mul_sum, mul_left_comm],
    fun x m => by simp [(h _).p₂, Finset.mul_sum, mul_left_comm]⟩

theorem hol_sum {α : Type} [Fintype α] {F : α → V n → ℂ} (h : ∀ i, Hol Ω k (F i)) (g : α → ℂ) :
    Hol Ω k (∑ i, g i • F i) :=
  Finset.sum_induction _ (Hol Ω k) (fun _ _ => Hol.add) ⟨0, differentiable_const _, by simp⟩
    fun i _ => (h i).smul _

theorem inv_Th (h : InSiegelHalfSpace₂ Ω) : Inv 1 (ThetaSeriesValue Ω) := inv_of (fun _ => id) h.tr_lat

theorem co_Th (h : InSiegelHalfSpace₂ Ω) (a : n → ℝ) : co 1 (ThetaSeriesValue Ω) a 0 = ex (cx a ⬝ᵥ Ω *ᵥ cx a) := by
  have z : ci (0 : n → ℤ) = 0 := funext fun i => by simp [ci]
  have e (l : n → ℤ) (x : n → ℝ) : ex (ci l ⬝ᵥ (Ω *ᵥ ci l + 2 • cx x)) =
      ex (ci l ⬝ᵥ Ω *ᵥ ci l) * ex (2 * (ci l ⬝ᵥ cx x)) := by
    rw [dotProduct_add, ex_add, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have n1 (l : n → ℤ) (x : n → ℝ) : ‖ex (2 * (ci l ⬝ᵥ cx x))‖ = 1 := by
    rw [← cx_rl_eq_ci, ← dot, ex, norm_exp]
    simp
  have n2 (l : n → ℤ) : ‖ex (ci l ⬝ᵥ Ω *ᵥ ci l)‖ =
      Real.exp (-(Real.pi * (rl l ⬝ᵥ Ω.map im *ᵥ rl l))) := by
    rw [ex, norm_exp]
    simp [ci, rl, dotProduct, mulVec]
  have h1 : co 1 (ThetaSeriesValue Ω) 0 0 = 1 := by
    simp only [co, ThetaSeriesValue, theta, per, complexify_zero, z, zero_dotProduct, mulVec_zero, mul_zero, zero_add,
      neg_zero, ex_zero, one_mul]
    change ∫ x in cube 0, ∑' l : n → ℤ, ex (ci l ⬝ᵥ (Ω *ᵥ ci l + 2 • cx x)) = 1
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (fun l => int (by fun_prop)) (by
      simpa [n1, n2, measureReal_def, vol] using summable_exp_neg_quadratic_form h.2)]
    simp only [integral_const_mul, orth]
    rw [tsum_eq_single 0 fun l hl => by simp [hl]]
    simp [z, ex_zero]
  rw [co_eq h h.hol (inv_Th h), h1]
  simp [z]

theorem ex_deriv {q : ℂ → ℂ} {q' τ : ℂ} (h : HasDerivAt q q' τ) :
    HasDerivAt (fun u => ex (q u)) (Real.pi * I * q' * ex (q τ)) τ := by
  rw [mul_comm]
  exact (h.const_mul _).cexp

end ThetaSections

open ThetaSections

theorem InSiegelHalfSpace₂.Th_ne (h : InSiegelHalfSpace₂ Ω) : ThetaSeriesValue Ω ≠ 0 := by
  intro e
  have := co_Th h 0
  rw [e] at this
  exact ex_ne _ (this.symm.trans (by simp [co]))

theorem InSiegelHalfSpace₂.dim_le (h : InSiegelHalfSpace₂ Ω) {k : ℕ} (hk : k ≠ 0) {α : Type} [Fintype α] {F : α → V n → ℂ}
    (hF : ∀ i, Hol Ω k (F i))
    (hl : ∀ i l, tr k (lat l) (F i) = (-1 : ℂ) ^ (k * (l.1 ⬝ᵥ l.2)) • F i)
    (hi : LinearIndependent ℂ F) : Fintype.card α ≤ k ^ Fintype.card n := by
  have i1 := fun i => inv_of (k := k) (e := fun l => k * (l.1 ⬝ᵥ l.2)) (fun l e => by simp [e]) (hl i)
  have : LinearIndependent ℂ fun i (r : n → Fin k) => co k (F i) 0 fun j => r j :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hi g
      (zero_of hk h (hol_sum hF g) (Inv.sum i1 g) fun r => by
        rw [co_sum fun i => (hF i).continuous]
        simpa using congrFun hg r)
  simpa using this.fintype_card_le_finrank

theorem InSiegelHalfSpace₂.unique (h : InSiegelHalfSpace₂ Ω) {F : V n → ℂ} (hF : Hol Ω 1 F)
    (hl : ∀ l, tr 1 (lat l) F = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • F) : ∃ c : ℂ, F = c • ThetaSeriesValue Ω := by
  have h1 : ∀ i : Fin 2, Hol Ω 1 (![F, ThetaSeriesValue Ω] i) := Fin.forall_fin_two.2 ⟨hF, h.hol⟩
  have h2 : ∀ i : Fin 2, Inv 1 (![F, ThetaSeriesValue Ω] i) :=
    Fin.forall_fin_two.2 ⟨inv_of (fun _ => id) hl, inv_Th h⟩
  have := zero_of (k := 1) one_ne_zero h (F := ∑ i, ![1, -co 1 F 0 0] i • ![F, ThetaSeriesValue Ω] i)
    (by rw [Nat.cast_one]; exact hol_sum h1 _) (by rw [Nat.cast_one]; exact Inv.sum h2 _) fun r => by
      rw [Nat.cast_one, co_sum fun i => (h1 i).continuous,
        show (fun i => ((r i : ℕ) : ℤ)) = 0 from funext fun i => by simp]
      simp [co_Th h, complexify_zero, ex_zero]
  exact ⟨co 1 F 0 0, by simpa [add_neg_eq_zero] using this⟩

theorem InSiegelHalfSpace₂.eq_of_Th (h : InSiegelHalfSpace₂ Ω) (h' : InSiegelHalfSpace₂ Ω') {c : ℂ} (k : ThetaSeriesValue Ω = c • ThetaSeriesValue Ω') : Ω = Ω' := by
  have e (a : n → ℝ) : ex (cx a ⬝ᵥ Ω *ᵥ cx a) = c * ex (cx a ⬝ᵥ Ω' *ᵥ cx a) := by
    rw [← co_Th h, ← co_Th h', k, co, co, ← MeasureTheory.integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have c1 : c = 1 := by simpa [complexify_zero, ex_zero] using (e 0).symm
  refine sub_eq_zero.1 (quad (h.1.sub h'.1) fun a => ?_)
  obtain ⟨q, hq⟩ : ∃ q, q = cx a ⬝ᵥ (Ω - Ω') *ᵥ cx a := ⟨_, rfl⟩
  have e1 (t : ℝ) : ex (t ^ 2 * q) = 1 := by
    have := e (t • a)
    rw [c1, one_mul, show cx (t • a) = (t : ℂ) • cx a from funext fun i => by simp [cx]] at this
    refine mul_right_cancel₀ (ex_ne (((t : ℂ) • cx a) ⬝ᵥ Ω' *ᵥ ((t : ℂ) • cx a))) ?_
    rw [one_mul, ← ex_add, ← this, hq]
    simp only [sub_mulVec, dotProduct_sub, mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring_nf
  have d := (ex_deriv (((hasDerivAt_id ((1 : ℝ) : ℂ)).fun_pow 2).mul_const q)).comp_ofReal
  simp only [id, e1] at d
  rw [← hq]
  simpa using d.unique (hasDerivAt_const _ _)

theorem deriv_eq_zero_of_Th {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix n n ℂ}
    (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U) (h : ∀ u ∈ U, InSiegelHalfSpace₂ (W u)) {τ c : ℂ}
    (hτ : τ ∈ U) (k : ∀ a, IsRat a → deriv (fun u => ThetaSeriesValue (W u) a) τ = c * ThetaSeriesValue (W τ) a) (i j : n) :
    deriv (fun u => W u i j) τ = 0 := by
  let Φ : ℂ × (n → ℂ) × (n → ℂ) → ℂ := fun z =>
    ex (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * theta (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((n → ℂ) × (n → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 i j) (U ×ˢ Set.univ) :=
    (hW i j).comp differentiableOn_fst fun _ hz => hz.1
  have z1 : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have an : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analytic_of_differentiableOn o (ex_diff.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 z1 j)))).mul (analyticOnNhd_theta_family o w z1 fun z hz => h _ hz.1)
  have e1 : (fun a : V n => fderiv ℂ Φ (τ, cx a.1, cx a.2) (1, 0)) = fun a => c * ThetaSeriesValue (W τ) a :=
    Continuous.ext_on dense_isRat ((cont_deriv an).comp_continuous
      (f := fun a : V n => (τ, cx a.1, cx a.2)) (by fun_prop) fun _ => ⟨hτ, trivial⟩)
      (continuous_const.mul (h τ hτ).hol.continuous)
      fun a ha => (has_deriv an hτ (cx a.1, cx a.2)).deriv.symm.trans (k a ha)
  let D : Matrix n n ℂ := of fun i j => deriv (fun u => W u i j) τ
  have e2 (a : n → ℝ) : Real.pi * I * (cx a ⬝ᵥ D *ᵥ cx a) = c := by
    have d1 := deriv_int hU an (p := fun x => (cx a, cx x)) (by fun_prop)
      (w := fun x => ex (-((1 : ℝ) * (cx a ⬝ᵥ cx x) + 2 * (ci 0 ⬝ᵥ cx x)))) (by fun_prop) hτ
    have d2 : HasDerivAt (fun u => cx a ⬝ᵥ W u *ᵥ cx a) (cx a ⬝ᵥ D *ᵥ cx a) τ :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        ((hW i j).hasDerivAt (hU.mem_nhds hτ)).mul_const _).const_mul _
    have d3 := d1.unique ((ex_deriv d2).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => co_Th (h u hu) a))
    simp only [fun x => congrFun e1 (a, x), mul_left_comm _ c,
      MeasureTheory.integral_const_mul] at d3
    change c * co 1 (ThetaSeriesValue (W τ)) a 0 = _ at d3
    rw [co_Th (h τ hτ)] at d3
    exact (mul_right_cancel₀ (ex_ne _) d3).symm
  have c0 : c = 0 := by simpa [complexify_zero] using (e2 0).symm
  have s : D.IsSymm := IsSymm.ext fun i j => Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => (h u hu).1.apply i j)
  exact congrFun (congrFun (quad s fun a => by simpa [c0] using e2 a) i) j

end AnalyticThetaSeries.K
