import AbelianVarieties.ThetaFunctions.ThetaSeries.TorsionValues

namespace AnalyticThetaSeries.K

open Complex Matrix Topology

theorem exists_character_of_prod_four_const {E A : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [CommGroup A] {S : Set E} (ho : IsOpen S) (hd : Dense S) {h : E → A} {s₀ : E} {c : A}
    (H : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x + y + z + w = s₀ → h x * h y * h z * h w = c) :
    ∃ (χ : E → A) (C : A), (∀ x y, χ (x + y) = χ x * χ y) ∧ ∀ w ∈ S, h w = C * χ w := by
  have o1 : ∀ s : E, IsOpen {z | s - z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d1 : ∀ s : E, Dense {z | s - z ∈ S} := fun s =>
    hd.preimage (Homeomorph.subLeft s).isOpenMap
  have o2 : ∀ s : E, IsOpen {z | s + z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d2 : ∀ s : E, Dense {z | s + z ∈ S} := fun s =>
    hd.preimage (Homeomorph.addLeft s).isOpenMap
  have e1 : ∀ s : E, ∃ z, z ∈ S ∧ s - z ∈ S := fun s =>
    (hd.inter_of_isOpen_left (d1 s) ho).nonempty
  choose w hw using e1
  let φ : E → A := fun s => h (w s) * h (s - w s)
  have i1 : ∀ s z, z ∈ S → s - z ∈ S → h z * h (s - z) * φ (s₀ - s) = c := by
    intro s z a b
    rw [← H z a (s - z) b _ (hw (s₀ - s)).1 _ (hw (s₀ - s)).2 (by abel)]
    simp only [φ, mul_assoc]
  have i2 : ∀ x y, x ∈ S → y ∈ S → φ (x + y) = h x * h y := by
    intro x y a b
    have p := i1 (x + y) x a (by simpa using b)
    have q := i1 (x + y) _ (hw _).1 (hw _).2
    rw [← q] at p
    have := mul_right_cancel p
    simp only [add_sub_cancel_left] at this
    exact this.symm
  have i3 : ∀ s t, φ s * φ t = φ 0 * φ (s + t) := by
    intro s t
    obtain ⟨z, ⟨⟨z1, z2⟩, z3⟩, z4⟩ := (((hd.inter_of_isOpen_left (d1 s) ho).inter_of_isOpen_right
      (d1 0) (o1 0)).inter_of_isOpen_right (d2 t) (o2 t)).nonempty
    have a := i2 _ _ z1 z2
    have b := i2 _ _ z3 z4
    have c := i2 _ _ z1 z3
    have d := i2 _ _ z2 z4
    rw [show z + (s - z) = s by abel] at a
    rw [show 0 - z + (t + z) = t by abel] at b
    rw [show z + (0 - z) = 0 by abel] at c
    rw [show s - z + (t + z) = s + t by abel] at d
    rw [a, b, c, d]
    exact mul_mul_mul_comm _ _ _ _
  refine ⟨fun s => φ s / φ 0, φ (w 0) / h (w 0), fun x y => ?_, fun x hx => ?_⟩
  · rw [div_mul_div_comm, i3, mul_div_mul_left_eq_div]
  · rw [div_mul_div_comm, i3, i2 _ _ (hw 0).1 hx, mul_comm (φ 0), mul_div_mul_right_eq_div,
      mul_div_cancel_left]

theorem dense_ne_zero_of_differentiable₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) : Dense {z | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    analytic_of_differentiableOn isOpen_univ hf.differentiableOn
  intro z
  by_contra hz
  apply hn
  have : f =ᶠ[𝓝 z] 0 := by
    rw [mem_closure_iff_frequently, Filter.not_frequently] at hz
    filter_upwards [hz] with y hy
    simpa using hy
  funext y
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
    this (Set.mem_univ y)

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {m : ℕ}

theorem ex_add_eq_mul (s t : ℂ) : ex (s + t) = ex s * ex t := by
  simp only [ex, mul_add, Complex.exp_add]

theorem ex_apply_ne_zero (s : ℂ) : ex s ≠ 0 := Complex.exp_ne_zero _

theorem ex_zero_eq_one : ex 0 = 1 := by simp [ex]

omit [DecidableEq n] in
theorem sym_add_left_eq (a b c : V n) : sym (a + b) c = sym a c + sym b c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem sym_add_right_eq (a b c : V n) : sym a (b + c) = sym a b + sym a c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem sym_smul_left_eq (r : ℝ) (a b : V n) : sym (r • a) b = r * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem sym_smul_right_eq (r : ℝ) (a b : V n) : sym a (r • b) = r * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem sym_antisymm (a b : V n) : sym a b = - sym b a := by
  simp only [sym]; rw [dotProduct_comm a.1, dotProduct_comm a.2]; ring

omit [DecidableEq n] in
theorem sym_zero_right₂ (a : V n) : sym a 0 = 0 := by simp [sym]

theorem neg_one_zpow_mul_self₂ (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow]; simp

theorem thetaSeriesValue_add_lat (h : InSiegelHalfSpace₂ Ω) (l : (n → ℤ) × (n → ℤ)) (y : V n) :
    ThetaSeriesValue Ω (y + lat l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (lat l) y : ℝ)) * ThetaSeriesValue Ω y := by
  have := congrFun (h.tr_lat l) y
  simp only [tr, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul] at this
  rw [mul_right_comm, ← this, mul_right_comm, ← ex_add_eq_mul]
  simp [ex_zero_eq_one]

theorem hol_thetaSeriesValue_prod_four (h : InSiegelHalfSpace₂ Ω) {a b c d : V n} (hs : a + b + c + d = 0) :
    Hol Ω 1 fun x => ThetaSeriesValue Ω ((1 / 2 : ℝ) • x + a) * ThetaSeriesValue Ω ((1 / 2 : ℝ) • x + b) *
      ThetaSeriesValue Ω ((1 / 2 : ℝ) • x + c) * ThetaSeriesValue Ω ((1 / 2 : ℝ) • x + d) := by
  obtain ⟨P, hP⟩ := h.exists_equiv
  have := Hol.prod (k := 1) h (α := Fin 4) (W := fun _ => Ω) (fun _ => h) (l := fun _ => 1)
    (G := fun i => tr 1 (![a, b, c, d] i) (ThetaSeriesValue Ω)) (fun i => h.hol.tr h _)
    (fun _ => (1 / 2 : ℝ) • LinearMap.id) (fun _ => (1 / 2 : ℂ) • (1 : Matrix n n ℂ))
    (fun _ x => by
      rw [← hP, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      funext i
      simp)
    (fun x y => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, sym_smul_left_eq,
        sym_smul_right_eq, Fin.sum_univ_four]
      ring)
  convert this using 2 with x
  simp only [Fin.prod_univ_four, tr, LinearMap.smul_apply, LinearMap.id_apply, ofReal_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set y := (1 / 2 : ℝ) • x
  have e : ex (sym a y) * ex (sym b y) * ex (sym c y) * ex (sym d y) = 1 := by
    rw [← ex_add_eq_mul, ← ex_add_eq_mul, ← ex_add_eq_mul, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← sym_add_left_eq, ← sym_add_left_eq, ← sym_add_left_eq, hs, sym_antisymm,
      sym_zero_right₂]
    simp [ex_zero_eq_one]
  linear_combination (-(ThetaSeriesValue Ω (y + a) * ThetaSeriesValue Ω (y + b) * ThetaSeriesValue Ω (y + c) * ThetaSeriesValue Ω (y + d))) * e

theorem thetaSeriesValue_prod_four (h : InSiegelHalfSpace₂ Ω) (hm : Even m) (h0 : m ≠ 0) {a b c d : V n} (hs : a + b + c + d = 0) :
    ∃ e : ThetaIndex n m → ℂ, ∀ x : V n, ∑ i, e i * vec m Ω x i =
      ThetaSeriesValue Ω ((m / 2 : ℝ) • x + a) * ThetaSeriesValue Ω ((m / 2 : ℝ) • x + b) *
      ThetaSeriesValue Ω ((m / 2 : ℝ) • x + c) * ThetaSeriesValue Ω ((m / 2 : ℝ) • x + d) := by
  obtain ⟨e, he⟩ := h.span hm h0 (hol_thetaSeriesValue_prod_four h hs) (fun l => by
    obtain ⟨k, rfl⟩ := hm
    funext x
    have e1 : (1 / 2 : ℝ) • (x + ((k + k : ℕ) : ℝ) • lat l) =
        (1 / 2 : ℝ) • x + lat ((k : ℤ) • l) := by
      ext i <;> simp [lat] <;> ring
    have e2 : ((k + k : ℕ) : ℝ) • lat l = (2 : ℝ) • lat ((k : ℤ) • l) := by
      ext i <;> simp [lat] <;> ring
    simp only [tr, e1]
    rw [e2]
    generalize (k : ℤ) • l = l'
    have e3 : x = (2 : ℝ) • (1 / 2 : ℝ) • x := by rw [smul_smul]; simp
    generalize (1 / 2 : ℝ) • x = y at e3
    subst e3
    simp only [add_right_comm y (lat l'), thetaSeriesValue_add_lat h]
    have s := neg_one_zpow_mul_self₂ (l'.1 ⬝ᵥ l'.2)
    generalize (-1 : ℂ) ^ (l'.1 ⬝ᵥ l'.2) = ε at s
    have e : ex ((1 : ℝ) * sym ((2 : ℝ) • lat l') ((2 : ℝ) • y)) * ex (-(sym (lat l') (y + a) : ℝ)) *
        ex (-(sym (lat l') (y + b) : ℝ)) * ex (-(sym (lat l') (y + c) : ℝ)) *
        ex (-(sym (lat l') (y + d) : ℝ)) = 1 := by
      have z : sym (lat l') a + sym (lat l') b + sym (lat l') c + sym (lat l') d = 0 := by
        rw [← sym_add_right_eq, ← sym_add_right_eq, ← sym_add_right_eq, hs, sym_zero_right₂]
      have z' := congrArg (fun r : ℝ => (r : ℂ)) z
      rw [← ex_add_eq_mul, ← ex_add_eq_mul, ← ex_add_eq_mul, ← ex_add_eq_mul, ← ex_zero_eq_one]
      congr 1
      simp only [sym_add_right_eq, sym_smul_left_eq, sym_smul_right_eq]
      push_cast at z' ⊢
      linear_combination -z'
    have s2 : ε * ε * ε * ε = 1 := by rw [s, one_mul, s]
    linear_combination (ThetaSeriesValue Ω (y + a) * ThetaSeriesValue Ω (y + b) * ThetaSeriesValue Ω (y + c) * ThetaSeriesValue Ω (y + d)) *
      (ε * ε * ε * ε * e + s2))
  refine ⟨e, fun x => ?_⟩
  have := congrFun he ((m : ℝ) • x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_smul] at this
  rw [show (m / 2 : ℝ) = 1 / 2 * m by ring, this]
  rfl

end AnalyticThetaSeries.K
