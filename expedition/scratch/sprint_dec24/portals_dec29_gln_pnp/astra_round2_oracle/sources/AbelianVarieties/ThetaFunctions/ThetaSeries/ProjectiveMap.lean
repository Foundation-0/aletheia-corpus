import AbelianVarieties.ThetaFunctions.ThetaSeries.TorsionValues
import AbelianVarieties.ThetaFunctions.ThetaSeries.ProjectiveMapLemmas

namespace AnalyticThetaSeries.K

open Complex Matrix Topology

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

theorem dense_ne_zero_of_hol (h : InSiegelHalfSpace₂ Ω) {k : ℝ} {F : V n → ℂ} (hF : Hol Ω k F) (hn : F ≠ 0) :
    Dense {x | F x ≠ 0} := by
  obtain ⟨P, hP⟩ := h.exists_equiv
  obtain ⟨f, hf, e⟩ := hF
  have f0 : f ≠ 0 := by
    rintro rfl
    exact hn (funext fun a => by simp [e])
  have := (dense_ne_zero_of_differentiable₂ hf f0).preimage P.toHomeomorph.isOpenMap
  convert this using 1
  ext x
  simp [e, ex_apply_ne_zero, hP]

theorem isOpen_thetaSeriesValue_add_ne_zero (h : InSiegelHalfSpace₂ Ω) (a : V n) : IsOpen {x | ThetaSeriesValue Ω (a + x) ≠ 0} :=
  isOpen_ne_fun (h.hol.continuous.comp (by fun_prop)) continuous_const

theorem dense_thetaSeriesValue_add_ne_zero (h : InSiegelHalfSpace₂ Ω) (a : V n) : Dense {x | ThetaSeriesValue Ω (a + x) ≠ 0} :=
  (dense_ne_zero_of_hol h h.hol h.Th_ne).preimage (Homeomorph.addLeft a).isOpenMap

theorem InSiegelHalfSpace₂.vec_ne (h : InSiegelHalfSpace₂ Ω) (hm : Even m) (h0 : m ≠ 0) (a : V n) : vec m Ω a ≠ 0 := by
  intro hv
  set y := (m / 2 : ℝ) • a with hy
  obtain ⟨u, u1, u2⟩ := ((dense_thetaSeriesValue_add_ne_zero h y).inter_of_isOpen_left (dense_thetaSeriesValue_add_ne_zero h (-y))
    (isOpen_thetaSeriesValue_add_ne_zero h y)).nonempty
  obtain ⟨e, he⟩ := thetaSeriesValue_prod_four h hm h0 (a := u) (b := u) (c := -u) (d := -u) (by abel)
  have := he a
  rw [hv, ← hy] at this
  have u3 : ThetaSeriesValue Ω (y + -u) ≠ 0 := by
    rw [← Th_neg, show -(y + -u) = -y + u by abel]
    exact u2
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero u1 u1) u3) u3 this.symm

omit [Fintype n] in
theorem lat_single_zero (i : n) : lat (Pi.single i 1, 0) = ((Pi.single i 1, 0) : V n) := by
  ext j
  · by_cases e : j = i
    · subst e; simp [lat]
    · simp [lat, e]
  · simp [lat]

omit [Fintype n] in
theorem lat_zero_single (i : n) : lat (0, Pi.single i 1) = ((0, Pi.single i 1) : V n) := by
  ext j
  · simp [lat]
  · by_cases e : j = i
    · subst e; simp [lat]
    · simp [lat, e]

theorem linearMap_eq_zero_of_lat {N : V n →ₗ[ℝ] ℝ} (hN : ∀ l, N (lat l) = 0) : N = 0 := by
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [lat_single_zero] using hN (Pi.single i 1, 0)
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [lat_zero_single] using hN (0, Pi.single i 1)

theorem norm_ex_ofReal₂ (r : ℝ) : ‖ex r‖ = 1 := by
  rw [ex, show (Real.pi : ℂ) * I * r = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem exists_int_of_ex_two_mul_eq_one {r : ℝ} (h : ex ((2 * r : ℝ) : ℂ) = 1) : ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have p : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by simp) I_ne_zero
  have : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ p
    push_cast at hk
    linear_combination hk / 2
  exact_mod_cast this

theorem tr_thetaSeriesValue_add_lat (h : InSiegelHalfSpace₂ Ω) (a w : V n) (l : (n → ℤ) × (n → ℤ)) :
    tr 1 a (ThetaSeriesValue Ω) (w + lat l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (lat l) w : ℝ)) *
      ex ((2 * sym a (lat l) : ℝ) : ℂ) * tr 1 a (ThetaSeriesValue Ω) w := by
  simp only [tr, add_right_comm w (lat l), thetaSeriesValue_add_lat h]
  have e : ex ((1 : ℝ) * sym a (w + lat l)) * ex (-(sym (lat l) (w + a) : ℝ)) =
      ex (-(sym (lat l) w : ℝ)) * ex ((2 * sym a (lat l) : ℝ) : ℂ) * ex ((1 : ℝ) * sym a w) := by
    rw [← ex_add_eq_mul, ← ex_add_eq_mul, ← ex_add_eq_mul]
    congr 1
    rw [sym_add_right_eq, sym_add_right_eq, sym_antisymm (lat l) a]
    push_cast
    ring
  linear_combination ((-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ThetaSeriesValue Ω (w + a)) * e

omit [DecidableEq n] in
theorem tr_thetaSeriesValue_prod_four (a : V n) {x y z w : V n} (hs : x + y + z + w = 0) :
    tr 1 a (ThetaSeriesValue Ω) x * tr 1 a (ThetaSeriesValue Ω) y * tr 1 a (ThetaSeriesValue Ω) z * tr 1 a (ThetaSeriesValue Ω) w =
      ThetaSeriesValue Ω (a + x) * ThetaSeriesValue Ω (a + y) * ThetaSeriesValue Ω (a + z) * ThetaSeriesValue Ω (a + w) := by
  have e : ex ((1 : ℝ) * sym a x) * ex ((1 : ℝ) * sym a y) * ex ((1 : ℝ) * sym a z) *
      ex ((1 : ℝ) * sym a w) = 1 := by
    simp only [ofReal_one, one_mul]
    rw [← ex_add_eq_mul, ← ex_add_eq_mul, ← ex_add_eq_mul, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← sym_add_right_eq, ← sym_add_right_eq, ← sym_add_right_eq, hs, sym_zero_right₂]
    simp [ex_zero_eq_one]
  simp only [tr, add_comm _ a]
  linear_combination (ThetaSeriesValue Ω (a + x) * ThetaSeriesValue Ω (a + y) * ThetaSeriesValue Ω (a + z) * ThetaSeriesValue Ω (a + w)) * e

theorem InSiegelHalfSpace₂.vec_inj (h : InSiegelHalfSpace₂ Ω) {a a' : V n} {c : ℂ} (k : vec 2 Ω a = c • vec 2 Ω a') :
    ∃ l, a = a' + lat l := by
  classical
  obtain ⟨P, hP⟩ := h.exists_equiv
  have c0 : c ≠ 0 := by
    rintro rfl
    exact h.vec_ne even_two two_ne_zero a (by simpa using k)
  set F := tr 1 a (ThetaSeriesValue Ω) with hF
  set G := tr 1 a' (ThetaSeriesValue Ω) with hG
  set S : Set (V n) := {x | ThetaSeriesValue Ω (a + x) ≠ 0} ∩ {x | ThetaSeriesValue Ω (a' + x) ≠ 0} with hS
  have ho : IsOpen S := (isOpen_thetaSeriesValue_add_ne_zero h a).inter (isOpen_thetaSeriesValue_add_ne_zero h a')
  have hd : Dense S := (dense_thetaSeriesValue_add_ne_zero h a).inter_of_isOpen_left (dense_thetaSeriesValue_add_ne_zero h a')
    (isOpen_thetaSeriesValue_add_ne_zero h a)
  have F0 : ∀ x ∈ S, F x ≠ 0 := fun x hx =>
    mul_ne_zero (ex_apply_ne_zero _) (by rw [add_comm]; exact hx.1)
  have G0 : ∀ x ∈ S, G x ≠ 0 := fun x hx =>
    mul_ne_zero (ex_apply_ne_zero _) (by rw [add_comm]; exact hx.2)
  let r : V n → ℂˣ := fun x =>
    if hx : x ∈ S then Units.mk0 (F x / G x) (div_ne_zero (F0 x hx) (G0 x hx)) else 1
  have hr : ∀ x ∈ S, (r x : ℂ) = F x / G x := fun x hx => by simp only [r, dif_pos hx]; rfl
  obtain ⟨χ, C, hχ, hC⟩ := exists_character_of_prod_four_const ho hd (h := r) (s₀ := 0) (c := Units.mk0 c c0) (by
    intro x hx y hy z hz w hw hs
    apply Units.ext
    simp only [Units.val_mul, hr _ hx, hr _ hy, hr _ hz, hr _ hw, Units.val_mk0]
    obtain ⟨e, he⟩ := thetaSeriesValue_prod_four h even_two two_ne_zero hs
    have e1 := he a
    have e2 := he a'
    simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      one_smul] at e1 e2
    rw [← tr_thetaSeriesValue_prod_four _ hs] at e1 e2
    have e3 : F x * F y * F z * F w = c * (G x * G y * G z * G w) := by
      rw [hF, hG, ← e1, ← e2, k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have := G0 x hx
    have := G0 y hy
    have := G0 z hz
    have := G0 w hw
    field_simp
    linear_combination e3)
  let X : V n → ℂ := fun x => χ x
  have X0 : ∀ x, X x ≠ 0 := fun x => (χ x).ne_zero
  have XX : ∀ x y, X (x + y) = X x * X y := fun x y => by simp only [X, hχ, Units.val_mul]
  have XS : ∀ x ∈ S, X x = F x / G x / C := fun x hx => by
    rw [← hr x hx, hC x hx]
    simp [X]
  have X1 : X 0 = 1 := by
    have := XX 0 0
    rw [add_zero] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (X0 0)
  obtain ⟨f, hf, ef⟩ := h.hol.tr h a
  obtain ⟨g, hg, eg⟩ := h.hol.tr h a'
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ (fun z => X (P.symm z)) (P w) := by
    have g0 : g (P w) ≠ 0 := by
      have := G0 w hw
      rw [hG, eg, ← hP] at this
      exact right_ne_zero_of_mul this
    have : DifferentiableAt ℂ (fun z => f z * (g z)⁻¹ * (C : ℂ)⁻¹) (P w) :=
      ((hf _).mul ((hg _).inv g0)).mul_const _
    apply this.congr_of_eventuallyEq
    have : ∀ᶠ z in 𝓝 (P w), P.symm z ∈ S :=
      P.symm.continuous.continuousAt.eventually (ho.mem_nhds (by simpa using hw))
    filter_upwards [this] with z hz
    rw [XS _ hz, hF, hG, ef, eg, mul_div_mul_left _ _ (ex_apply_ne_zero _), ← hP, P.apply_symm_apply,
      div_eq_mul_inv, div_eq_mul_inv]
  have D2 : Differentiable ℂ fun z => X (P.symm z) := by
    intro z₀
    have : (fun z => X (P.symm z)) =
        fun z => X (P.symm (z + (P w - z₀))) * X (P.symm (z₀ - P w)) := by
      funext z
      rw [← XX, ← map_add]
      congr 2
      abel
    rw [this]
    refine DifferentiableAt.mul_const ?_ _
    exact DifferentiableAt.comp (g := fun z => X (P.symm z)) z₀ (by simpa using D1) (by fun_prop)
  have Xc : Continuous X := by
    have := D2.continuous.comp P.continuous
    convert this using 1
    funext x
    simp
  have Xl : ∀ l, X (lat l) = ex ((2 * sym (a - a') (lat l) : ℝ) : ℂ) := by
    intro l
    obtain ⟨u, u1, u2⟩ := (hd.inter_of_isOpen_left
      (hd.preimage (Homeomorph.addRight (lat l)).isOpenMap) ho).nonempty
    have e1 := XS _ u2
    simp only [Homeomorph.coe_addRight] at e1
    rw [XX, XS _ u1, hF, hG, tr_thetaSeriesValue_add_lat h, tr_thetaSeriesValue_add_lat h, ← hF, ← hG] at e1
    have e2 : ex ((2 * sym a (lat l) : ℝ) : ℂ) =
        ex ((2 * sym (a - a') (lat l) : ℝ) : ℂ) * ex ((2 * sym a' (lat l) : ℝ) : ℂ) := by
      rw [← ex_add_eq_mul, ← ofReal_add, ← mul_add, ← sym_add_left_eq, sub_add_cancel]
    rw [e2] at e1
    have := F0 u u1
    have := G0 u u1
    have := C.ne_zero
    have := ex_apply_ne_zero (-(sym (lat l) u : ℝ))
    have := ex_apply_ne_zero ((2 * sym a' (lat l) : ℝ) : ℂ)
    have : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) ≠ 0 := zpow_ne_zero _ (by simp)
    field_simp at e1
    exact e1
  let N : V n →+ ℝ := AddMonoidHom.mk' (fun x => Real.log ‖X x‖) fun x y => by
    rw [XX, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (X0 x)) (norm_ne_zero_iff.2 (X0 y))]
  have Nc : Continuous N := Xc.norm.log fun x => norm_ne_zero_iff.2 (X0 x)
  have N0 := linearMap_eq_zero_of_lat (N := (N.toRealLinearMap Nc : V n →ₗ[ℝ] ℝ)) fun l => by
    change Real.log ‖X (lat l)‖ = 0
    rw [Xl, norm_ex_ofReal₂, Real.log_one]
  have Xn : ∀ x, ‖X x‖ = 1 := fun x => by
    have : Real.log ‖X x‖ = 0 := LinearMap.congr_fun N0 x
    rw [← Real.exp_log (norm_pos_iff.2 (X0 x)), this, Real.exp_zero]
  have Xe : ∀ x, X x = 1 := fun x => by
    have := D2.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (by
        rintro _ ⟨z, rfl⟩
        simp [Xn])) (P x) (P 0)
    simpa [X1] using this
  have I : ∀ l, ∃ k : ℤ, sym (a - a') (lat l) = k := fun l => exists_int_of_ex_two_mul_eq_one (by rw [← Xl, Xe])
  choose κ hκ using I
  refine ⟨(fun i => κ (0, Pi.single i 1), fun i => -κ (Pi.single i 1, 0)), ?_⟩
  ext i
  · have := hκ (0, Pi.single i 1)
    rw [lat_zero_single] at this
    simp [sym] at this
    simp only [lat, Prod.fst_add, Pi.add_apply]
    linarith
  · have := hκ (Pi.single i 1, 0)
    rw [lat_single_zero] at this
    simp [sym] at this
    simp only [lat, Prod.snd_add, Pi.add_apply]
    push_cast
    linarith

omit [Fintype n] [DecidableEq n] in
theorem cx_add_eq (a b : n → ℝ) : cx (a + b) = cx a + cx b := by
  funext i; simp [cx]

theorem analyticOnNhd_theta_univ (h : InSiegelHalfSpace₂ Ω) : AnalyticOnNhd ℂ (theta Ω) Set.univ :=
  analyticOnNhd_theta_family (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h

theorem exists_sum_hvec_eq_theta_prod_four (h : InSiegelHalfSpace₂ Ω) {a b c d : n → ℂ} (hs : a + b + c + d = 0) :
    ∃ e : ThetaIndex n 2 → ℂ, ∀ z, ∑ i, e i * hvec 2 Ω z i =
      theta Ω (z + a) * theta Ω (z + b) * theta Ω (z + c) * theta Ω (z + d) := by
  obtain ⟨P, hP⟩ := h.exists_equiv
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨c, rfl⟩ := P.surjective c
  obtain ⟨d, rfl⟩ := P.surjective d
  have hs' : a + b + c + d = 0 := P.injective (by simpa using hs)
  obtain ⟨e, he⟩ := thetaSeriesValue_prod_four h even_two two_ne_zero hs'
  set K := ex (cx a.1 ⬝ᵥ P a + cx b.1 ⬝ᵥ P b + cx c.1 ⬝ᵥ P c + cx d.1 ⬝ᵥ P d) with hK
  have K0 : K ≠ 0 := ex_apply_ne_zero _
  refine ⟨fun i => K⁻¹ * e i, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := he x
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    one_smul, h.vec_eq, ThetaSeriesValue, ← hP, map_add, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    cx_add_eq] at e1
  have e2 : ex ((cx x.1 + cx a.1) ⬝ᵥ (P x + P a)) * ex ((cx x.1 + cx b.1) ⬝ᵥ (P x + P b)) *
      ex ((cx x.1 + cx c.1) ⬝ᵥ (P x + P c)) * ex ((cx x.1 + cx d.1) ⬝ᵥ (P x + P d)) =
      ex (2 ^ 2 * (cx x.1 ⬝ᵥ P x)) * K := by
    rw [hK, ← ex_add_eq_mul, ← ex_add_eq_mul, ← ex_add_eq_mul, ← ex_add_eq_mul]
    congr 1
    have s1 : cx x.1 ⬝ᵥ P a + cx x.1 ⬝ᵥ P b + cx x.1 ⬝ᵥ P c + cx x.1 ⬝ᵥ P d = 0 := by
      rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, hs, dotProduct_zero]
    have s2 : cx a.1 ⬝ᵥ P x + cx b.1 ⬝ᵥ P x + cx c.1 ⬝ᵥ P x + cx d.1 ⬝ᵥ P x = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, ← cx_add_eq, ← cx_add_eq,
        ← cx_add_eq, ← Prod.fst_add, ← Prod.fst_add, ← Prod.fst_add, hs']
      simp [cx, dotProduct]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s1 + s2
  have E0 := ex_apply_ne_zero (2 ^ 2 * (cx x.1 ⬝ᵥ P x))
  apply mul_left_cancel₀ (mul_ne_zero E0 K0)
  have e3 : ex (2 ^ 2 * (cx x.1 ⬝ᵥ P x)) * K * ∑ i, K⁻¹ * e i * hvec 2 Ω (P x) i =
      ∑ i, e i * (ex (2 ^ 2 * (cx x.1 ⬝ᵥ P x)) * hvec 2 Ω (P x) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [e3, e1, ← e2]
  ring

theorem theta_quasi_periodic (h : InSiegelHalfSpace₂ Ω) (l : (n → ℤ) × (n → ℤ)) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z,
    theta Ω (z + per Ω (lat l)) = κ * ex (-2 * (cx (lat l).1 ⬝ᵥ z)) * theta Ω z := by
  obtain ⟨P, hP⟩ := h.exists_equiv
  refine ⟨(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(cx (lat l).1 ⬝ᵥ P (lat l))),
    mul_ne_zero (zpow_ne_zero _ (by simp)) (ex_apply_ne_zero _), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := thetaSeriesValue_add_lat h l x
  generalize lat l = y at e1 ⊢
  simp only [ThetaSeriesValue, ← hP, map_add, Prod.fst_add, cx_add_eq] at e1
  have s : cx x.1 ⬝ᵥ P y = cx y.1 ⬝ᵥ P x - (sym y x : ℝ) := by
    have : cx x.1 ⬝ᵥ Ω *ᵥ cx y.1 = cx y.1 ⬝ᵥ Ω *ᵥ cx x.1 := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1.eq]
    have c1 : ∀ u v : n → ℝ, cx u ⬝ᵥ cx v = ((u ⬝ᵥ v : ℝ) : ℂ) := fun u v => by
      simp [cx, dotProduct]
    simp only [hP, per, dotProduct_add, this, c1, sym]
    rw [dotProduct_comm x.1]
    push_cast
    ring
  have e2 : ex ((cx x.1 + cx y.1) ⬝ᵥ (P x + P y)) * ex (-(cx y.1 ⬝ᵥ P y)) *
      ex (-2 * (cx y.1 ⬝ᵥ P x)) = ex (-(sym y x : ℝ)) * ex (cx x.1 ⬝ᵥ P x) := by
    rw [← ex_add_eq_mul, ← ex_add_eq_mul, ← ex_add_eq_mul]
    congr 1
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s
  apply mul_left_cancel₀ (ex_apply_ne_zero ((cx x.1 + cx y.1) ⬝ᵥ (P x + P y)))
  rw [← hP, e1]
  linear_combination (-(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * theta Ω (P x)) * e2

omit [DecidableEq n] in
theorem hasDerivAt_comp_line {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (n → ℂ) → F}
    (hf : Differentiable ℂ f) (z a t : n → ℂ) :
    HasDerivAt (fun s : ℂ => f (z + s • t + a)) (fderiv ℂ f (z + a) t) 0 := by
  have := (hf (z + a)).hasFDerivAt.hasLineDerivAt t
  simp only [add_right_comm z _ a]
  exact this

theorem InSiegelHalfSpace₂.eq_zero_of_fderiv_thetaVector_eq_smul (h : InSiegelHalfSpace₂ Ω) {z t : n → ℂ} {c : ℂ}
    (k : fderiv ℂ (hvec 2 Ω) z t = c • hvec 2 Ω z) : t = 0 := by
  obtain ⟨P, hP⟩ := h.exists_equiv
  have an := analyticOnNhd_theta_univ h
  have dθ : Differentiable ℂ (theta Ω) := differentiableOn_univ.1 an.differentiableOn
  have dv : Differentiable ℂ (hvec 2 Ω) := differentiableOn_univ.1
    (analyticOnNhd_hvec (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  let D : (n → ℂ) → ℂ := fun w => fderiv ℂ (theta Ω) w t
  have dD : Differentiable ℂ D :=
    (differentiableOn_univ.1 an.fderiv.differentiableOn).clm_apply (differentiable_const _)
  have θ0 : theta Ω ≠ 0 := fun e => h.Th_ne (funext fun a => by simp [ThetaSeriesValue, e])
  have hd := dense_ne_zero_of_differentiable₂ dθ θ0
  have ho : IsOpen {w | theta Ω w ≠ 0} := isOpen_ne_fun dθ.continuous continuous_const
  obtain ⟨χ, C, hχ, hC⟩ := exists_character_of_prod_four_const ho hd
    (h := fun w => Multiplicative.ofAdd (D w / theta Ω w)) (s₀ := z + z + z + z)
    (c := Multiplicative.ofAdd c) (by
    intro x hx y hy u hu w hw hs
    obtain ⟨e, he⟩ := exists_sum_hvec_eq_theta_prod_four h (a := x - z) (b := y - z) (c := u - z) (d := w - z)
      (by rw [← sub_eq_zero.2 hs]; abel)
    have l1 := (((hasDerivAt_comp_line dθ z (x - z) t).fun_mul (hasDerivAt_comp_line dθ z (y - z) t)).fun_mul
      (hasDerivAt_comp_line dθ z (u - z) t)).fun_mul (hasDerivAt_comp_line dθ z (w - z) t)
    have l2 := hasDerivAt_comp_line dv z 0 t
    simp only [add_zero, k] at l2
    have l3 := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 l2 i).const_mul (e i)
    simp only [he] at l3
    have l4 := l1.unique l3
    have l5 : ∑ i, e i * (c • hvec 2 Ω z) i = c * ∑ i, e i * hvec 2 Ω z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [l5, he] at l4
    simp only [zero_smul, add_zero, add_sub_cancel] at l4
    rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    congr 1
    have hx' : theta Ω x ≠ 0 := hx
    have hy' : theta Ω y ≠ 0 := hy
    have hu' : theta Ω u ≠ 0 := hu
    have hw' : theta Ω w ≠ 0 := hw
    simp only [D]
    field_simp
    linear_combination l4)
  let N : (n → ℂ) →+ ℂ := AddMonoidHom.mk' (fun x => (χ x).toAdd) fun x y => by
    rw [hχ, toAdd_mul]
  have NS : ∀ w, theta Ω w ≠ 0 → N w = D w / theta Ω w - C.toAdd := fun w hw => by
    have := congrArg Multiplicative.toAdd (hC w hw)
    rw [toAdd_mul, toAdd_ofAdd] at this
    rw [this]
    simp [N]
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ N w := by
    have : DifferentiableAt ℂ (fun w => D w * (theta Ω w)⁻¹ - C.toAdd) w :=
      ((dD _).mul ((dθ _).inv hw)).sub_const _
    apply this.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hw] with x hx
    rw [NS x hx, div_eq_mul_inv]
  have D2 : Differentiable ℂ N := by
    intro z₀
    have : (N : (n → ℂ) → ℂ) = fun x => N (x + (w - z₀)) + N (z₀ - w) := by
      funext x
      rw [← map_add]
      congr 1
      abel
    rw [this]
    refine DifferentiableAt.add_const _ ?_
    exact DifferentiableAt.comp (g := N) z₀ (by simpa using D1) (by fun_prop)
  have NL : ∀ x, N x = fderiv ℂ N 0 x := fun x => by
    have a := (N.toRealLinearMap D2.continuous).hasFDerivAt (x := 0)
    have b := (D2 0).hasFDerivAt.restrictScalars ℝ
    have := HasFDerivAt.unique a b
    exact DFunLike.congr_fun this x
  have Nl : ∀ l, N (per Ω (lat l)) = Real.pi * I * (-2 * (cx (lat l).1 ⬝ᵥ t)) := by
    intro l
    obtain ⟨κ, κ0, hκ⟩ := theta_quasi_periodic h l
    have l1 := hasDerivAt_comp_line dθ w (per Ω (lat l)) t
    have l2 := hasDerivAt_comp_line dθ w 0 t
    simp only [add_zero] at l2
    have l3 : HasDerivAt (fun s : ℂ => Real.pi * I * (-2 * (cx (lat l).1 ⬝ᵥ (w + s • t))))
        (Real.pi * I * (-2 * (cx (lat l).1 ⬝ᵥ t))) 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const (cx (lat l).1 ⬝ᵥ t)).const_add
        (cx (lat l).1 ⬝ᵥ w)).const_mul (-2)).const_mul (Real.pi * I)
    have l4 := (l3.cexp.const_mul κ).fun_mul l2
    simp only [hκ, ex] at l1
    have l5 := l1.unique l4
    simp only [zero_smul, add_zero] at l5
    have hw' : theta Ω w ≠ 0 := hw
    have hw2 : theta Ω (w + per Ω (lat l)) ≠ 0 := by
      rw [hκ]
      exact mul_ne_zero (mul_ne_zero κ0 (ex_apply_ne_zero _)) hw'
    have e1 := NS _ hw2
    rw [map_add, NS _ hw', hκ] at e1
    simp only [D, l5, ex] at e1
    have := Complex.exp_ne_zero (Real.pi * I * (-2 * (cx (lat l).1 ⬝ᵥ w)))
    generalize cexp (Real.pi * I * (-2 * (cx (lat l).1 ⬝ᵥ w))) = E at e1 this
    field_simp at e1
    apply mul_left_cancel₀ hw'
    linear_combination e1
  have L0 : fderiv ℂ N 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro i
    ext
    have := Nl (0, Pi.single i 1)
    have e : per Ω (lat (0, Pi.single i 1)) = Pi.single i 1 := by
      rw [lat_zero_single]
      funext j
      by_cases e : j = i
      · subst e; simp [per, cx, mulVec, dotProduct]
      · simp [per, cx, mulVec, dotProduct, e]
    rw [e, NL, lat_zero_single] at this
    simpa [cx, dotProduct] using this
  funext i
  have := Nl (Pi.single i 1, 0)
  rw [NL, L0, lat_single_zero] at this
  have e : cx (Pi.single i 1) ⬝ᵥ t = t i := by
    have : cx (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst e; simp [cx]
      · simp [cx, e]
    rw [this, single_one_dotProduct]
  simpa [e] using this

end AnalyticThetaSeries.K
