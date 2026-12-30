import AbelianVarieties.EffectiveTheta.ModularCone.Growth

namespace ModularCone

open MvPolynomial Filter Topology

variable {τ : Type} [Fintype τ] {Z : Set ((τ → ℂ) × ℂ)} {D : MvPolynomial τ ℂ} {P : Polynomial (MvPolynomial τ ℂ)}
  {C : ℝ}

omit [Fintype τ] in
private theorem eventually_eq_of_simple {u : τ → ℂ} {b : (τ → ℂ) → ℂ} (hb : ContinuousAt b u)
    (h : P.derivative.eval₂ (eval u) (b u) ≠ 0) : ∀ᶠ z : (τ → ℂ) × ℂ in 𝓝 (u, b u),
      P.eval₂ (eval z.1) z.2 = P.eval₂ (eval z.1) (b z.1) → z.2 = b z.1 := by
  let G (z : (τ → ℂ) × ℂ) : ℂ :=
    ∑ k ∈ P.support, eval z.1 (P.coeff k) * ∑ i ∈ Finset.range k, z.2 ^ i * b z.1 ^ (k - 1 - i)
  have hc : ContinuousAt G (u, b u) := by
    have hb' : ContinuousAt (fun z : (τ → ℂ) × ℂ => b z.1) (u, b u) :=
      ContinuousAt.comp (f := Prod.fst) hb continuousAt_fst
    refine tendsto_finsetSum _ fun k _ => ContinuousAt.mul
      ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousAt (tendsto_finsetSum _ fun i _ => ?_)
    exact (continuousAt_snd.pow i).mul (hb'.pow _)
  have h0 : G (u, b u) ≠ 0 := by
    rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum] at h
    simpa only [G, geom_sum₂_self, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul,
      map_natCast, Polynomial.eval₂_natCast, mul_assoc] using h
  filter_upwards [hc.eventually_ne h0] with z hz e
  refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hz)
  rw [← sub_eq_zero, Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    ← Finset.sum_sub_distrib] at e
  rw [← e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, geom_sum₂_mul, mul_sub]

private theorem differentiableAt_coeff_prod {u : τ → ℂ} {s : Finset ℂ} {b : ℂ → (τ → ℂ) → ℂ}
    (h : ∀ v ∈ s, DifferentiableAt ℂ (b v) u) (j : ℕ) :
    DifferentiableAt ℂ (fun u => (∏ v ∈ s, (Polynomial.X - Polynomial.C (b v u))).coeff j) u := by
  induction s using Finset.cons_induction generalizing j with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    refine .sub ?_ (h.1.mul (ih h.2 j))
    cases j with
    | zero => simp
    | succ j => simpa only [Polynomial.coeff_X_mul] using ih h.2 j

private theorem norm_coeff_prod_le {s : Finset ℂ} {B : ℝ} (h : ∀ v ∈ s, ‖v‖ ≤ B) (j : ℕ) :
    ‖(∏ v ∈ s, (Polynomial.X - Polynomial.C v)).coeff j‖ ≤ (1 + B) ^ s.card := by
  induction s using Finset.cons_induction generalizing j with
  | empty => cases j <;> simp [Polynomial.coeff_one]
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at h
    have hB := (norm_nonneg a).trans h.1
    rw [Finset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Finset.card_cons, pow_succ',
      add_mul, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_mul_le _ _).trans
      (mul_le_mul h.1 (ih h.2 j) (norm_nonneg _) hB)))
    cases j with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, norm_zero]
      positivity
    | succ j => simpa only [Polynomial.coeff_X_mul] using ih h.2 j

private theorem exists_branches (root : ∀ z ∈ Z, P.eval₂ (eval z.1) z.2 = 0)
    (simple : ∀ z ∈ Z, eval z.1 D ≠ 0 → P.derivative.eval₂ (eval z.1) z.2 ≠ 0)
    (branch : ∀ z ∈ Z, eval z.1 D ≠ 0 → ∃ b : (τ → ℂ) → ℂ, DifferentiableAt ℂ b z.1 ∧ b z.1 = z.2 ∧
      ∀ᶠ u in 𝓝 z.1, (u, b u) ∈ Z)
    (closed : ∀ z ∈ closure Z, eval z.1 D ≠ 0 → z ∈ Z) (bound : ∀ z ∈ Z, ‖z.2‖ ≤ C * ‖z.1‖)
    {V : (τ → ℂ) → Finset ℂ} (hV : ∀ u, eval u D ≠ 0 → ∀ v, v ∈ V u ↔ (u, v) ∈ Z) {u : τ → ℂ}
    (h : eval u D ≠ 0) : ∃ b : ℂ → (τ → ℂ) → ℂ, (∀ v ∈ V u, DifferentiableAt ℂ (b v) u) ∧
      ∀ᶠ w in 𝓝 u, V w = (V u).image (b · w) ∧ Set.InjOn (b · w) (V u) := by
  choose! b b1 b2 b3 using fun v (hv : v ∈ V u) => branch (u, v) ((hV u h v).1 hv) h
  refine ⟨b, b1, ?_⟩
  have inj : ∀ᶠ w in 𝓝 u, ∀ v ∈ V u, ∀ v' ∈ V u, b v w = b v' w → v = v' := by
    simp only [eventually_all_finset]
    intro v hv v' hv'
    rcases eq_or_ne v v' with rfl | hne
    · exact .of_forall fun _ _ => rfl
    · have := ((b1 v hv).continuousAt.sub (b1 v' hv').continuousAt).eventually_ne (y := 0)
        (by simpa only [Pi.sub_apply, b2 v hv, b2 v' hv', sub_ne_zero] using hne)
      exact this.mono fun w hw e => absurd (sub_eq_zero.2 e) hw
  have surj : ∀ᶠ w in 𝓝 u, ∀ y ∈ Metric.closedBall (0 : ℂ) (C * ‖u‖ + 1), (w, y) ∈ Z → ∃ v ∈ V u, b v w = y := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ => ?_
    by_cases hy : (u, y) ∈ Z
    · have hv := (hV u h y).2 hy
      have := eventually_eq_of_simple (P := P) (b1 y hv).continuousAt (by rw [b2 y hv]; exact simple _ hy h)
      rw [b2 y hv] at this
      filter_upwards [this, (continuousAt_fst (p := (u, y))).eventually (b3 y hv)] with z h1 h2 h3
      exact ⟨y, hv, (h1 ((root _ h3).trans (root _ h2).symm)).symm⟩
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun c => hy (closed _ c h)] with z h1 h2
      exact absurd (subset_closure h2) h1
  have near : ∀ᶠ w in 𝓝 u, C * ‖w‖ < C * ‖u‖ + 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (lt_add_one _)
  filter_upwards [inj, surj, near, (eventually_all_finset _).2 b3,
    (MvPolynomial.continuous_eval D).continuousAt.eventually_ne h] with w h1 h2 h3 h4 h5
  refine ⟨Finset.ext fun y => ?_, fun v hv v' hv' => h1 v hv v' hv'⟩
  rw [hV w h5, Finset.mem_image]
  exact ⟨fun hy => h2 y (mem_closedBall_zero_iff.2 ((bound _ hy).trans h3.le)) hy,
    fun ⟨v, hv, e⟩ => e ▸ h4 v hv⟩

theorem exists_monic_of_branches (root : ∀ z ∈ Z, P.eval₂ (eval z.1) z.2 = 0)
    (simple : ∀ z ∈ Z, eval z.1 D ≠ 0 → P.derivative.eval₂ (eval z.1) z.2 ≠ 0)
    (branch : ∀ z ∈ Z, eval z.1 D ≠ 0 → ∃ b : (τ → ℂ) → ℂ, DifferentiableAt ℂ b z.1 ∧ b z.1 = z.2 ∧
      ∀ᶠ u in 𝓝 z.1, (u, b u) ∈ Z)
    (closed : ∀ z ∈ closure Z, eval z.1 D ≠ 0 → z ∈ Z) (bound : ∀ z ∈ Z, ‖z.2‖ ≤ C * ‖z.1‖)
    {u₀ : τ → ℂ} (h₀ : eval u₀ D ≠ 0) : ∃ Q : Polynomial (MvPolynomial τ ℂ), Q.Monic ∧ Q.natDegree ≤ P.natDegree ∧
      ∀ᶠ u in 𝓝 u₀, ∀ v, (u, v) ∈ Z → Q.eval₂ (eval u) v = 0 := by
  classical
  let V (u : τ → ℂ) : Finset ℂ := (P.map (eval u)).roots.toFinset.filter fun v => (u, v) ∈ Z
  have hV (u) (hu : eval u D ≠ 0) (v) : v ∈ V u ↔ (u, v) ∈ Z := by
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2
      ((Polynomial.mem_roots fun e => simple (u, v) h hu ?_).2 ?_), h⟩⟩
    · rw [← Polynomial.eval_map, ← Polynomial.derivative_map, e, map_zero, Polynomial.eval_zero]
    · rw [Polynomial.IsRoot, Polynomial.eval_map]
      exact root (u, v) h
  have card (u) : (V u).card ≤ P.natDegree := (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
  clear_value V
  let R (u : τ → ℂ) : Polynomial ℂ := ∏ v ∈ V u, (Polynomial.X - Polynomial.C v)
  have poly (j : ℕ) : ∃ q : MvPolynomial τ ℂ, ∀ᶠ u in 𝓝 u₀, (R u).coeff j = eval u q := by
    refine exists_polynomial_of_growth (D := D) (a := fun u => (R u).coeff j) (C := (1 + |C|) ^ P.natDegree)
      (e := P.natDegree) (fun u hu => ?_)
      (fun u hu => ?_) h₀
    · obtain ⟨b, b1, b2⟩ := exists_branches root simple branch closed bound hV hu
      refine (differentiableAt_coeff_prod b1 j).congr_of_eventuallyEq (b2.mono fun w hw => ?_)
      simp only [R]
      rw [hw.1, Finset.prod_image hw.2]
    · refine (norm_coeff_prod_le (B := |C| * ‖u‖) (fun v hv => (bound _ ((hV u hu v).1 hv)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) j).trans ?_
      have h1 : 0 ≤ |C| * ‖u‖ := by positivity
      rw [← mul_pow]
      exact (pow_le_pow_right₀ (by linarith) (card u)).trans
        (pow_le_pow_left₀ (by linarith) (by nlinarith [abs_nonneg C, norm_nonneg u]) _)
  choose q hq using poly
  obtain ⟨b, -, b2⟩ := exists_branches root simple branch closed bound hV h₀
  have hd := Polynomial.degree_sum_fin_lt fun j : Fin (V u₀).card => q j
  refine ⟨_, Polynomial.monic_X_pow_add hd, le_trans ?_ (card u₀), ?_⟩
  · exact Polynomial.natDegree_le_iff_degree_le.2
      ((Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_X_pow_le _) hd.le))
  filter_upwards [b2, eventually_all.2 fun j : Fin (V u₀).card => hq j,
    (MvPolynomial.continuous_eval D).continuousAt.eventually_ne h₀] with u h1 h2 h3 v hv
  have m : (R u).Monic := Polynomial.monic_prod_of_monic _ _ fun v _ => Polynomial.monic_X_sub_C v
  have d : (R u).natDegree = (V u₀).card := by
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, h1.1, Finset.card_image_of_injOn h1.2]
  have e : (R u).eval v = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero ((hV u h3 v).2 hv) (by simp)
  rw [m.as_sum, d, Finset.sum_range] at e
  simpa [Polynomial.eval₂_finsetSum, Polynomial.eval_finsetSum, h2] using e

end ModularCone
