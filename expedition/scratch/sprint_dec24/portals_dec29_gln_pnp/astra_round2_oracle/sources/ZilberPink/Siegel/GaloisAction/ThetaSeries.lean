import ZilberPink.Siegel.GaloisAction.ThetaDatum
import ZilberPink.Siegel.GaloisAction.FourierTrigonometricSeries
import ZilberPink.Siegel.LieAlgebraStatements
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaGaloisAction
open Matrix Complex Filter Topology
variable {g : ℕ}

def term (τ : Pt g) (y : SymplecticIndex g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((cz n - y ∘ .inr) ⬝ᵥ τ *ᵥ (cz n - y ∘ .inr) / 2 + (cz n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)
def thC (τ : Pt g) (y : SymplecticIndex g → ℂ) : ℂ := ∑' n, term τ y n
def chi (m : SymplecticIndex g → ℤ) : ℂ := ex (cz (m ∘ .inl) ⬝ᵥ cz (m ∘ .inr) / 2)
def thetaSeriesTerm₂ (τ : Pt g) (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ := ex (cz n ⬝ᵥ τ *ᵥ cz n / 2 + cz n ⬝ᵥ z)
theorem th_eq (τ : Pt g) (y : SymplecticIndex g → ℚ) : th τ y = thC τ fun i => (y i : ℂ) := by
  unfold th thC term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, cz_apply_eq_intCast, sub_eq_add_neg, neg_div]
theorem om_J_eq_dotProduct (x y : SymplecticIndex g → ℂ) : om (J (Fin g) ℤ) x y = -((x ∘ .inl) ⬝ᵥ (y ∘ .inr)) + (x ∘ .inr) ⬝ᵥ (y ∘ .inl) := by
  simp [om, J, dotProduct, mulVec, mc_apply, one_apply]
theorem form_J : Form (J (Fin g) ℤ) := ⟨J_transpose _ _, J_squared _ _⟩
theorem mr_J_eq_J : mr (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [J, realMatrixOfInt_apply, one_apply]
theorem cz_dotProduct_cz {κ : Type} [Fintype κ] (a b : κ → ℤ) : cz a ⬝ᵥ cz b = (a ⬝ᵥ b : ℤ) := by simp [dotProduct, cz_apply_eq_intCast]
theorem sym_dot {τ : Pt g} (h : τ.IsSymm) (a b : Fin g → ℂ) : a ⬝ᵥ τ *ᵥ b = b ⬝ᵥ τ *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
theorem complexTheta_add_intVector (τ : Pt g) (m : SymplecticIndex g → ℤ) (y : SymplecticIndex g → ℂ) :
    thC τ (y + cz m) = chi m * ex (om (J (Fin g) ℤ) (cz m) y / 2) * thC τ y := by
  rw [thC, thC, ← tsum_mul_left, ← (Equiv.addRight (m ∘ .inr)).tsum_eq]
  congr 1; ext n
  have e1 : (y + cz m) ∘ .inl = y ∘ .inl + cz (m ∘ .inl) := rfl
  have e2 : (y + cz m) ∘ .inr = y ∘ .inr + cz (m ∘ .inr) := rfl
  have e3 : (cz m) ∘ .inl = cz (m ∘ .inl) := rfl
  have e4 : (cz m) ∘ .inr = cz (m ∘ .inr) := rfl
  simp only [term, chi, ← ex_add, Equiv.coe_addRight, e1, e2, e3, e4, map_add, add_sub_add_right_eq_sub, om_J_eq_dotProduct]
  refine ex_congr (n ⬝ᵥ (m ∘ .inl)) ?_
  rw [← cz_dotProduct_cz]
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm (cz (m ∘ .inl))]
  ring
theorem complexTheta_fixed_by_translation {τ : Pt g} (h : τ.IsSymm) (w : Fin g → ℂ) : Fix (J (Fin g) ℤ) (thC τ) (Sum.elim (τ *ᵥ w) w) := by
  intro y
  rw [thC, thC, ← tsum_mul_left]
  congr 1; ext n
  have e1 : (y + Sum.elim (τ *ᵥ w) w) ∘ .inl = y ∘ .inl + τ *ᵥ w := rfl
  have e2 : (y + Sum.elim (τ *ᵥ w) w) ∘ .inr = y ∘ .inr + w := rfl
  simp only [term, ← ex_add, e1, e2, om_J_eq_dotProduct, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  generalize cz n - y ∘ .inr = u
  congr 1
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_sub, mulVec_sub, dotProduct_comm (τ *ᵥ w),
    sym_dot h w u]
  ring
theorem term_eq {τ : Pt g} (h : τ.IsSymm) (y : SymplecticIndex g → ℂ) (n : Fin g → ℤ) : term τ y n =
    ex (((y ∘ .inr) ⬝ᵥ τ *ᵥ (y ∘ .inr) - (y ∘ .inr) ⬝ᵥ (y ∘ .inl)) / 2) * thetaSeriesTerm₂ τ (y ∘ .inl - τ *ᵥ (y ∘ .inr)) n := by
  simp only [term, thetaSeriesTerm₂, ← ex_add]
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, mulVec_sub, sym_dot h (y ∘ .inr) (cz n)]
  ring
theorem summable_pi {f : ℤ → ℝ} (h0 : ∀ n, 0 ≤ f n) (hf : Summable f) : Summable fun n : Fin g → ℤ => ∏ i, f (n i) := by
  refine summable_of_sum_le (c := ∏ _i : Fin g, ∑' n, f n) (fun n => Finset.prod_nonneg fun i _ => h0 _) fun s => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
    (fun n hn => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hn)
    fun n _ _ => Finset.prod_nonneg fun i _ => h0 _).trans ?_
  rw [← Finset.prod_univ_sum _ fun _ n => f n]
  gcongr <;> first
    | exact hf.sum_le_tsum _ fun n _ => h0 n
    | exact fun i _ => Finset.sum_nonneg fun n _ => h0 n
    | exact Finset.sum_nonneg fun n _ => h0 n
theorem exists_pos_mul_sum_sq_le_of_posDef {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  obtain ⟨c, hc, H⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_forall_le' (f := fun x => x ⬝ᵥ Y *ᵥ x) (a := 0)
    (by unfold mulVec dotProduct; fun_prop) fun x hx => by
      simpa using h.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)
  refine ⟨c / (g + 1), by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn := norm_pos_iff.2 hx
  have h1 := H (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1
  have h2 : ∑ i, x i ^ 2 ≤ g * ‖x‖ ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => x i ^ 2) (‖x‖ ^ 2) fun i _ =>
      sq_le_sq' (neg_le_of_abs_le (norm_le_pi_norm x i)) (le_of_abs_le (norm_le_pi_norm x i))
    simpa using this
  rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hc.le, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) g),
    mul_pos (mul_pos hn hn) hc]
def thetaTermBound (c R : ℝ) (n : Fin g → ℤ) : ℝ := ∏ i, Real.exp (-Real.pi * (c * (n i) ^ 2 - 2 * R * |n i|))
theorem summable_thetaSeries_bound {c : ℝ} (hc : 0 < c) (R : ℝ) : Summable (thetaTermBound (g := g) c R) :=
  summable_pi (f := fun n => Real.exp (-Real.pi * (c * n ^ 2 - 2 * R * |n|))) (fun _ => (Real.exp_pos _).le)
    (by simpa using summable_pow_mul_jacobiTheta₂_term_bound R hc 0)
theorem norm_thetaSeriesTerm_le₂ {τ : Pt g} {c R : ℝ} (hc : ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map im *ᵥ x) {z : Fin g → ℂ}
    (hz : ‖z‖ ≤ R) (n : Fin g → ℤ) : ‖thetaSeriesTerm₂ τ z n‖ ≤ thetaTermBound c R n := by
  rw [thetaSeriesTerm₂, norm_ex, thetaTermBound, ← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (cz n ⬝ᵥ τ *ᵥ cz n / 2 + cz n ⬝ᵥ z).im =
      ((fun i => (n i : ℝ)) ⬝ᵥ τ.map im *ᵥ fun i => (n i : ℝ)) / 2 + ∑ i, n i * (z i).im := by
    simp [dotProduct, mulVec, cz_apply_eq_intCast]
  have h2 : -∑ i, 2 * R * ((|n i| : ℤ) : ℝ) ≤ 2 * ∑ i, n i * (z i).im := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have a := ((abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)).trans hz
    have b := neg_abs_le (n i * (z i).im)
    rw [abs_mul] at b
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left a (abs_nonneg (n i : ℝ))]
  rw [h1]
  nlinarith [hc fun i => (n i : ℝ), Real.pi_pos]
theorem summable_norm_thetaSeriesTerm {τ : Pt g} (h : τ ∈ siegel g) (z : Fin g → ℂ) : Summable fun n => ‖thetaSeriesTerm₂ τ z n‖ := by
  obtain ⟨c, hc, H⟩ := exists_pos_mul_sum_sq_le_of_posDef h.2
  exact (summable_thetaSeries_bound hc ‖z‖).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_thetaSeriesTerm_le₂ H le_rfl)
theorem term_summable {τ : Pt g} (h : τ ∈ siegel g) (y : SymplecticIndex g → ℂ) : Summable fun n => ‖term τ y n‖ := by
  simp only [term_eq h.1, norm_mul]; exact (summable_norm_thetaSeriesTerm h _).mul_left _
theorem ent_of_diff {κ : Type} [Fintype κ] {f : (κ → ℂ) → ℂ} (h : Differentiable ℂ f) : Ent f :=
  ⟨h.continuous, fun p q => h.comp (by fun_prop)⟩
theorem entire_tsum_thetaSeriesTerm {τ : Pt g} (h : τ ∈ siegel g) : Ent fun z => ∑' n, thetaSeriesTerm₂ τ z n := by
  obtain ⟨c, hc, H⟩ := exists_pos_mul_sum_sq_le_of_posDef h.2
  have ht : ∀ n, Ent fun z => thetaSeriesTerm₂ τ z n := fun n => ent_of_diff (by unfold thetaSeriesTerm₂ dotProduct; fun_prop)
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, fun p q ζ => ?_⟩
  · exact (continuousOn_tsum (s := Metric.ball 0 (‖z‖ + 1)) (fun n => (ht n).1.continuousOn) (summable_thetaSeries_bound hc _)
      fun n x hx => norm_thetaSeriesTerm_le₂ H (mem_ball_zero_iff.1 hx).le n).continuousAt
      (Metric.isOpen_ball.mem_nhds (by simp))
  · refine (differentiableOn_tsum_of_summable_norm (U := Metric.ball 0 (‖ζ‖ + 1))
      (summable_thetaSeries_bound hc (‖p‖ + (‖ζ‖ + 1) * ‖q‖)) (fun n => ((ht n).2 p q).differentiableOn) Metric.isOpen_ball
      fun n x hx => norm_thetaSeriesTerm_le₂ H ((norm_add_le _ _).trans ?_) n).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simp))
    rw [norm_smul]; gcongr; exact (mem_ball_zero_iff.1 hx).le
theorem entire_complexTheta {τ : Pt g} (h : τ ∈ siegel g) : Ent (thC τ) := by
  unfold thC
  simp only [term_eq h.1, tsum_mul_left]
  refine (ent_of_diff (by unfold mulVec dotProduct Function.comp; fun_prop)).mul ?_
  have := (entire_tsum_thetaSeriesTerm h).comp (LinearMap.funLeft ℂ ℂ (Sum.inl : _ → SymplecticIndex g) - τ.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr) 0
  simp only [add_zero] at this; exact this
theorem complexTheta_ne_zero {τ : Pt g} (h : τ ∈ siegel g) : thC τ ≠ 0 := by
  intro h0
  have := four_uniq (summable_norm_thetaSeriesTerm h 0) id (fun t => by
    refine Eq.trans ?_ (congrFun h0 (Sum.elim (cr t) 0))
    simp [thC, term, thetaSeriesTerm₂, ex_add]) 0
  have h2 := this.unique (hasSum_single (0 : Fin g → ℤ) fun b hb => by simp [hb.symm])
  simp [thetaSeriesTerm₂, ex_zero] at h2
theorem eig_iff (l1 : L1) {τ : Pt g} (h : τ ∈ siegel g) (v : SymplecticIndex g → ℂ) :
    rc (cx τ) *ᵥ v = I • v ↔ ∃ w, v = Sum.elim (τ *ᵥ w) w := by
  have h1 : ∀ w, rc (cx τ) *ᵥ Sum.elim (τ *ᵥ w) w = I • Sum.elim (τ *ᵥ w) w := fun w => by
    have := congrArg (· *ᵥ w) ((((l1 g).1 τ h).2.2.2.2 _).2 rfl)
    simp only [← mulVec_mulVec, smul_mulVec, fromRows_mulVec, one_mulVec] at this
    exact this
  refine ⟨fun hv => ⟨v ∘ .inr, ?_⟩, by rintro ⟨w, rfl⟩; exact h1 w⟩
  set z := v ∘ .inl - τ *ᵥ (v ∘ .inr) with hz
  have e : v - Sum.elim (τ *ᵥ (v ∘ .inr)) (v ∘ .inr) = Sum.elim z 0 := by ext (i | i) <;> simp [hz]
  have h2 : rc (cx τ) *ᵥ Sum.elim z 0 = I • Sum.elim z 0 := by rw [← e, mulVec_sub, hv, h1, smul_sub]
  have h3 : rc (τ.map im)⁻¹ *ᵥ z = 0 := by
    ext i; simpa [cx, mulVec, dotProduct, rc_apply] using congrFun h2 (.inr i)
  have h4 : z = 0 := by
    have := congrArg (rc (τ.map im) *ᵥ ·) h3
    simpa [← map_mul, mul_nonsing_inv _ h.2.det_pos.ne'.isUnit] using this
  rw [← sub_eq_zero, e, h4]; simp
theorem datum (l1 : L1) {τ : Pt g} (h : τ ∈ siegel g) : Datum (J (Fin g) ℤ) chi (cx τ) (thC τ) := by
  have hH : thC τ ∈ HolomorphicForComplexStructure (J (Fin g) ℤ) (cx τ) := ⟨entire_complexTheta h, fun v hv => by
    obtain ⟨w, rfl⟩ := (eig_iff l1 h v).1 hv; exact complexTheta_fixed_by_translation h.1 w⟩
  have hL : ∀ m, L (J (Fin g) ℤ) (cz m) (thC τ) = chi m • thC τ := fun m => law_iff.2 (complexTheta_add_intVector τ m)
  have A : ∀ f ∈ HolomorphicForComplexStructure (J (Fin g) ℤ) (cx τ), (∀ m, L (J (Fin g) ℤ) (cz m) f = chi m • f) →
      Ent (fun z => f (Sum.elim z 0)) ∧ Per (fun z => f (Sum.elim z 0)) ∧
        (avg (fun z => f (Sum.elim z 0)) 0 = 0 → f = 0) := fun f hf hl => by
    have hx := fun w => hf.2 _ ((eig_iff l1 h _).2 ⟨w, rfl⟩)
    have a1 : Ent (fun z => f (Sum.elim z 0)) := by
      convert hf.1.comp (fromRows (1 : Pt g) (0 : Pt g)).mulVecLin 0 using 3
      ext (i | i) <;> simp
    have a2 : Per (fun z => f (Sum.elim z 0)) := fun z m => by
      have := law_iff.1 (hl (Sum.elim m 0)) (Sum.elim z 0)
      have e : cz (Sum.elim m 0 : SymplecticIndex g → ℤ) = Sum.elim (cz m) 0 := by ext (i | i) <;> simp [cz_apply_eq_intCast]
      rw [e, om_J_eq_dotProduct] at this
      simpa [← Sum.elim_add_add, chi, ex_zero] using this
    refine ⟨a1, a2, fun h0 => funext fun y => ?_⟩
    have a3 := avg_zero a1 a2 (fun n => ⟨ex (cz n ⬝ᵥ τ *ᵥ cz n / 2), τ *ᵥ (-cz n), fun z => by
      have b1 := law_iff.1 (hl (Sum.elim 0 n)) (Sum.elim z 0)
      have e : cz (Sum.elim 0 n : SymplecticIndex g → ℤ) = Sum.elim (0 : Fin g → ℂ) (cz n) := by ext (i | i) <;> simp [cz_apply_eq_intCast]
      have b2 := hx (-cz n) (Sum.elim z (cz n))
      rw [e, om_J_eq_dotProduct] at b1
      rw [om_J_eq_dotProduct] at b2
      simp only [← Sum.elim_add_add, chi, Sum.elim_comp_inl, Sum.elim_comp_inr, add_zero, zero_add, map_zero,
        zero_dotProduct, zero_div, ex_zero, neg_zero, one_mul, add_neg_cancel] at b1 b2
      rw [add_comm, b2, b1, ← mul_assoc, ← mul_assoc, ← ex_add, ← ex_add]
      congr 2
      simp only [mulVec_neg, neg_dotProduct, dotProduct_comm (τ *ᵥ cz n)]
      ring⟩) h0
    have := hx (y ∘ .inr) (Sum.elim (y ∘ .inl - τ *ᵥ (y ∘ .inr)) 0)
    rw [a3, mul_zero, ← Sum.elim_add_add] at this
    simpa using this
  refine ⟨form_J, ((l1 g).1 τ h).1, by rw [mr_J_eq_J]; exact ((l1 g).1 τ h).2.1, fun m => ?_, hH, hL, complexTheta_ne_zero h,
    fun f hf hl => ?_⟩
  · rw [chi, ← ex_add, add_halves, cz_dotProduct_cz, ex_int]
  · obtain ⟨a1, a2, a3⟩ := A _ hH hL
    obtain ⟨b1, b2, -⟩ := A f hf hl
    have h0 := fun h' => complexTheta_ne_zero h (a3 h')
    set c := avg (fun z => f (Sum.elim z 0)) 0 / avg (fun z => thC τ (Sum.elim z 0)) 0 with hc
    refine ⟨c, sub_eq_zero.1 ((A _ (sub_mem hf (Submodule.smul_mem _ c hH)) fun m => ?_).2.2 ?_)⟩
    · rw [map_sub, map_smul, hl, hL, smul_sub, smul_comm]
    · have := MeasureTheory.integral_sub (hat_int b1.1 b2 0) ((hat_int a1.1 a2 0).const_mul c)
      rw [MeasureTheory.integral_const_mul] at this
      refine this.trans ?_
      change avg _ 0 - c * avg _ 0 = 0
      rw [hc, div_mul_cancel₀ _ h0, sub_self]

end SiegelZilberPink.ThetaGaloisAction
