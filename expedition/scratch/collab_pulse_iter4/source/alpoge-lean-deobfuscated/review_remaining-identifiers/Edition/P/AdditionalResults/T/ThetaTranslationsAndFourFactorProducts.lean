/- Reading edition
Derives a lattice translation formula and expresses products of four shifted theta
functions with zero total shift as finite linear combinations at even positive levels.
-/

import P.AdditionalResults.A.AlgebraicityOfThetaTorsionValues

namespace Transcendence.K

open Complex Matrix Topology

theorem character_of_constant_fourfold_prod {E A : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [CommGroup A] {S : Set E} (ho : IsOpen S) (hd : Dense S) {h : E → A} {s₀ : E} {c : A}
    (H : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x + y + z + w = s₀ → h x * h y * h z * h w = c) :
    ∃ (χ : E → A) (C : A), (∀ x y, χ (x + y) = χ x * χ y) ∧ ∀ w ∈ S, h w = C * χ w := by
  have hSubPreimageOpen : ∀ s : E, IsOpen {z | s - z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d1 : ∀ s : E, Dense {z | s - z ∈ S} := fun s =>
    hd.preimage (Homeomorph.subLeft s).isOpenMap
  have hAddPreimageOpen : ∀ s : E, IsOpen {z | s + z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d2 : ∀ s : E, Dense {z | s + z ∈ S} := fun s =>
    hd.preimage (Homeomorph.addLeft s).isOpenMap
  have e1 : ∀ s : E, ∃ z, z ∈ S ∧ s - z ∈ S := fun s =>
    (hd.inter_of_isOpen_left (d1 s) ho).nonempty
  choose w hw using e1
  let φ : E → A := fun s => h (w s) * h (s - w s)
  have hTripleProductEq : ∀ s z, z ∈ S → s - z ∈ S → h z * h (s - z) * φ (s₀ - s) = c := by
    intro s z a b
    rw [← H z a (s - z) b _ (hw (s₀ - s)).1 _ (hw (s₀ - s)).2 (by abel)]
    simp only [φ, mul_assoc]
  have hPhiAddOnS : ∀ x y, x ∈ S → y ∈ S → φ (x + y) = h x * h y := by
    intro x y a b
    have p := hTripleProductEq (x + y) x a (by simpa using b)
    have q := hTripleProductEq (x + y) _ (hw _).1 (hw _).2
    rw [← q] at p
    have := mul_right_cancel p
    simp only [add_sub_cancel_left] at this
    exact this.symm
  have hPhiMulEq : ∀ s t, φ s * φ t = φ 0 * φ (s + t) := by
    intro s t
    obtain ⟨z, ⟨⟨hSubMemS, hZMemS⟩, hTranslateMemS⟩, hLastTranslateMemS⟩ := (((hd.inter_of_isOpen_left (d1 s) ho).inter_of_isOpen_right
      (d1 0) (hSubPreimageOpen 0)).inter_of_isOpen_right (d2 t) (hAddPreimageOpen t)).nonempty
    have a := hPhiAddOnS _ _ hSubMemS hZMemS
    have b := hPhiAddOnS _ _ hTranslateMemS hLastTranslateMemS
    have c := hPhiAddOnS _ _ hSubMemS hTranslateMemS
    have d := hPhiAddOnS _ _ hZMemS hLastTranslateMemS
    rw [show z + (s - z) = s by abel] at a
    rw [show 0 - z + (t + z) = t by abel] at b
    rw [show z + (0 - z) = 0 by abel] at c
    rw [show s - z + (t + z) = s + t by abel] at d
    rw [a, b, c, d]
    exact mul_mul_mul_comm _ _ _ _
  refine ⟨fun s => φ s / φ 0, φ (w 0) / h (w 0), fun x y => ?_, fun x hx => ?_⟩
  · rw [div_mul_div_comm, hPhiMulEq, mul_div_mul_left_eq_div]
  · rw [div_mul_div_comm, hPhiMulEq, hPhiAddOnS _ _ (hw 0).1 hx, mul_comm (φ 0), mul_div_mul_right_eq_div,
      mul_div_cancel_left]

theorem dense_nonzero_of_entire_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) : Dense {z | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    analyticOnNhd_of_differentiableOn2 isOpen_univ hf.differentiableOn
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

theorem ex_add3 (s t : ℂ) : ex (s + t) = ex s * ex t := by
  simp only [ex, mul_add, Complex.exp_add]

theorem ex_ne_zero3 (s : ℂ) : ex s ≠ 0 := Complex.exp_ne_zero _

theorem ex_zero3 : ex 0 = 1 := by simp [ex]

omit [DecidableEq n] in
theorem sym_add_left2 (a b c : V n) : sym (a + b) c = sym a c + sym b c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem sym_add_right2 (a b c : V n) : sym a (b + c) = sym a b + sym a c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem sym_smul_left3 (r : ℝ) (a b : V n) : sym (r • a) b = r * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem sym_smul_right3 (r : ℝ) (a b : V n) : sym a (r • b) = r * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem sym_skew (a b : V n) : sym a b = - sym b a := by
  simp only [sym]; rw [dotProduct_comm a.1, dotProduct_comm a.2]; ring

omit [DecidableEq n] in
theorem sym_zero_right (a : V n) : sym a 0 = 0 := by simp [sym]

theorem neg_one_zpow_mul_self (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow]; simp

theorem theta_lattice_shift (h : CellAssignment Ω) (l : (n → ℤ) × (n → ℤ)) (y : V n) :
    thetaChar Ω (y + localShiftPoint l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (localShiftPoint l) y : ℝ)) * thetaChar Ω y := by
  have := congrFun (h.translate_lattice_thetaChar l) y
  simp only [translateWitt, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul] at this
  rw [mul_right_comm, ← this, mul_right_comm, ← ex_add3]
  simp [ex_zero3]

theorem four_theta_product_holomorphic (h : CellAssignment Ω) {a b c d : V n} (hs : a + b + c + d = 0) :
    IsHolomorphicAtIdentity Ω 1 fun x => thetaChar Ω ((1 / 2 : ℝ) • x + a) * thetaChar Ω ((1 / 2 : ℝ) • x + b) *
      thetaChar Ω ((1 / 2 : ℝ) • x + c) * thetaChar Ω ((1 / 2 : ℝ) • x + d) := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  have := IsHolomorphicAtIdentity.abelianProd (k := 1) h (α := Fin 4) (W := fun _ => Ω) (fun _ => h) (l := fun _ => 1)
    (G := fun i => translateWitt 1 (![a, b, c, d] i) (thetaChar Ω)) (fun i => h.holomorphic.translateWitt h _)
    (fun _ => (1 / 2 : ℝ) • LinearMap.id) (fun _ => (1 / 2 : ℂ) • (1 : Matrix n n ℂ))
    (fun _ x => by
      rw [← hP, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      funext i
      simp)
    (fun x y => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, sym_smul_left3,
        sym_smul_right3, Fin.sum_univ_four]
      ring)
  convert this using 2 with x
  simp only [Fin.prod_univ_four, translateWitt, LinearMap.smul_apply, LinearMap.id_apply, ofReal_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set y := (1 / 2 : ℝ) • x
  have e : ex (sym a y) * ex (sym b y) * ex (sym c y) * ex (sym d y) = 1 := by
    rw [← ex_add3, ← ex_add3, ← ex_add3, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← sym_add_left2, ← sym_add_left2, ← sym_add_left2, hs, sym_skew,
      sym_zero_right]
    simp [ex_zero3]
  linear_combination (-(thetaChar Ω (y + a) * thetaChar Ω (y + b) * thetaChar Ω (y + c) * thetaChar Ω (y + d))) * e

theorem exists_four_theta_expansion_even (h : CellAssignment Ω) (hm : Even m) (h0 : m ≠ 0) {a b c d : V n} (hs : a + b + c + d = 0) :
    ∃ e : LayeredIndex n m → ℂ, ∀ x : V n, ∑ i, e i * scaledTranslatedThetaChar m Ω x i =
      thetaChar Ω ((m / 2 : ℝ) • x + a) * thetaChar Ω ((m / 2 : ℝ) • x + b) *
      thetaChar Ω ((m / 2 : ℝ) • x + c) * thetaChar Ω ((m / 2 : ℝ) • x + d) := by
  obtain ⟨e, he⟩ := h.span_bounded_elements_eq_top hm h0 (four_theta_product_holomorphic h hs) (fun l => by
    obtain ⟨k, rfl⟩ := hm
    funext x
    have e1 : (1 / 2 : ℝ) • (x + ((k + k : ℕ) : ℝ) • localShiftPoint l) =
        (1 / 2 : ℝ) • x + localShiftPoint ((k : ℤ) • l) := by
      ext i <;> simp [localShiftPoint] <;> ring
    have e2 : ((k + k : ℕ) : ℝ) • localShiftPoint l = (2 : ℝ) • localShiftPoint ((k : ℤ) • l) := by
      ext i <;> simp [localShiftPoint] <;> ring
    simp only [translateWitt, e1]
    rw [e2]
    generalize (k : ℤ) • l = l'
    have hDoubleHalfEq : x = (2 : ℝ) • (1 / 2 : ℝ) • x := by rw [smul_smul]; simp
    generalize (1 / 2 : ℝ) • x = y at hDoubleHalfEq
    subst hDoubleHalfEq
    simp only [add_right_comm y (localShiftPoint l'), theta_lattice_shift h]
    have s := neg_one_zpow_mul_self (l'.1 ⬝ᵥ l'.2)
    generalize (-1 : ℂ) ^ (l'.1 ⬝ᵥ l'.2) = ε at s
    have e : ex ((1 : ℝ) * sym ((2 : ℝ) • localShiftPoint l') ((2 : ℝ) • y)) * ex (-(sym (localShiftPoint l') (y + a) : ℝ)) *
        ex (-(sym (localShiftPoint l') (y + b) : ℝ)) * ex (-(sym (localShiftPoint l') (y + c) : ℝ)) *
        ex (-(sym (localShiftPoint l') (y + d) : ℝ)) = 1 := by
      have z : sym (localShiftPoint l') a + sym (localShiftPoint l') b + sym (localShiftPoint l') c + sym (localShiftPoint l') d = 0 := by
        rw [← sym_add_right2, ← sym_add_right2, ← sym_add_right2, hs, sym_zero_right]
      have z' := congrArg (fun r : ℝ => (r : ℂ)) z
      rw [← ex_add3, ← ex_add3, ← ex_add3, ← ex_add3, ← ex_zero3]
      congr 1
      simp only [sym_add_right2, sym_smul_left3, sym_smul_right3]
      push_cast at z' ⊢
      linear_combination -z'
    have s2 : ε * ε * ε * ε = 1 := by rw [s, one_mul, s]
    linear_combination (thetaChar Ω (y + a) * thetaChar Ω (y + b) * thetaChar Ω (y + c) * thetaChar Ω (y + d)) *
      (ε * ε * ε * ε * e + s2))
  refine ⟨e, fun x => ?_⟩
  have := congrFun he ((m : ℝ) • x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_smul] at this
  rw [show (m / 2 : ℝ) = 1 / 2 * m by ring, this]
  rfl

end Transcendence.K
