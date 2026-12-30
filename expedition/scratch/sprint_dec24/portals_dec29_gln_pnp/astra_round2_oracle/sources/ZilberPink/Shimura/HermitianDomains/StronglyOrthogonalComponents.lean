import ZilberPink.Shimura.HermitianDomains.KillingForm
import ZilberPink.Shimura.HermitianDomains.FunctionalCalculus

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Finset
variable {n : ℕ} {L : LieLat n} {y H b u v w : Fin n → ℝ} {m μ : ℝ}

variable (L) in
def qf (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(killingFormMatrix L ℝ * tht L y)
variable (L) in
def MemCartanComplement (y H : Fin n → ℝ) : Prop := tht L y *ᵥ H = -H
theorem bracket_eigenvector_add (a : ad L ℝ H *ᵥ u = m • u) (c : ad L ℝ H *ᵥ v = μ • v) :
    ad L ℝ H *ᵥ ad L ℝ u *ᵥ v = (m + μ) • ad L ℝ u *ᵥ v := by rw [jac, a, c, ad_smul, smul_mulVec, mulVec_smul, add_smul]
theorem half {M : Type} [AddCommGroup M] [Module ℝ M] {x : M} (h : x = -x) : x = 0 := by
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero
theorem memCartanComplement_iff_ad_ad : MemCartanComplement L y H ↔ ad L ℝ y *ᵥ ad L ℝ y *ᵥ H = -H := by
  rw [MemCartanComplement, tht, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec]
  exact ⟨fun h => by linear_combination (norm := module) (2 : ℝ)⁻¹ • h, fun h => by rw [h]; module⟩
variable (h : y ∈ pts L)
include h
theorem cartanForm_posDef : (qf L y).PosDef := h.2
theorem tt (v : Fin n → ℝ) : tht L y *ᵥ tht L y *ᵥ v = v := by rw [mulVec_mulVec, involution_mul_involution_eq_one h.1, one_mulVec]
theorem transpose_involution_mul_killingMatrix : (tht L y)ᵀ * killingFormMatrix L ℝ = killingFormMatrix L ℝ * tht L y := by
  linear_combination (norm := noncomm_ring) (Hm_involution h.1).preserves_killingForm (involution_mul_involution_eq_one h.1) * tht L y - (tht L y)ᵀ * killingFormMatrix L ℝ * involution_mul_involution_eq_one h.1
theorem bracket_eq_zero_of_cartanInvolution_fixed (e : tht L y *ᵥ w = w) : ad L ℝ y *ᵥ w = 0 := half (by rw [← neg_mulVec, ← ad_mul_involution_eq_neg h.1, ← mulVec_mulVec, e])
theorem Pp_ad_mulVec (w : Fin n → ℝ) : MemCartanComplement L y (ad L ℝ y *ᵥ w) := by rw [MemCartanComplement, mulVec_mulVec, involution_mul_ad_eq_neg h.1, neg_mulVec]
theorem MemCartanComplement.anti (p : MemCartanComplement L y H) : tht L y * ad L ℝ H = -(ad L ℝ H * tht L y) := by rw [Hm_involution h.1, p, ad_neg, neg_mul]
theorem MemCartanComplement.sym (p : MemCartanComplement L y H) : (ad L ℝ H)ᵀ * qf L y = qf L y * ad L ℝ H := by
  rw [qf]
  linear_combination (norm := noncomm_ring) killingFormMatrix L ℝ * p.anti h - transpose_ad_mul_killingMatrix (L := L) H * tht L y
theorem MemCartanComplement.eig (p : MemCartanComplement L y H) (e : ad L ℝ H *ᵥ v = m • v) : ad L ℝ H *ᵥ tht L y *ᵥ v = -m • tht L y *ᵥ v := by
  rw [mulVec_mulVec, ← neg_eq_iff_eq_neg.2 (p.anti h), neg_mulVec, ← mulVec_mulVec, e, mulVec_smul, neg_smul]
theorem MemCartanComplement.le (p : MemCartanComplement L y H) (z : 0 ≤ μ) (k : y ∈ Submodule.span ℝ {w | ∃ a, -μ ≤ a ∧ ad L ℝ H *ᵥ w = a • w})
    (e : ad L ℝ H *ᵥ v = m • v) (o : v ≠ 0) : m ≤ μ := by
  obtain ⟨c⟩ := nonempty_symmetricFunctionalCalculus (cartanForm_posDef h) (p.sym h)
  have W : ∀ t x, x ∈ Submodule.span ℝ {w | ∃ a, t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} →
      ad L ℝ y *ᵥ x ∈ Submodule.span ℝ {w | ∃ a, -μ + t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} := fun t x q =>
    ((Submodule.map₂_span_span ℝ (mulVecBilin ℝ ℝ ∘ₗ adL L ℝ) _ _).le.trans (Submodule.span_mono (by
      rintro _ ⟨u, ⟨a, a1, a2⟩, w, ⟨a', b1, b2⟩, rfl⟩
      exact ⟨_, add_le_add a1 b1, bracket_eigenvector_add a2 b2⟩))) (Submodule.apply_mem_map₂ _ k q)
  by_contra g
  have q := (Submodule.span_le (p := LinearMap.ker (mulVecLin (c.E (-m))))).2
    (by rintro w ⟨a, a1, a2⟩; exact c.E_ne a2 (by linarith : -m < a).ne') (W _ _ (W m v (Submodule.subset_span ⟨m, le_rfl, e⟩)))
  have r := c.E_same (p.eig h e)
  nth_rw 1 [tht] at r
  rw [add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec, mulVec_add, mulVec_smul, show c.E (-m) *ᵥ _ = 0 from q,
    c.E_ne e (by linarith : -m < m).ne', smul_zero, add_zero] at r
  exact o (by rw [← tt h v, ← r, mulVec_zero])

omit h
variable (L) in
def cr (y e : Fin n → ℝ) : Fin n → ℝ := (-2 : ℝ) • ad L ℝ e *ᵥ tht L y *ᵥ e
variable (L) in
structure O0 (y : Fin n → ℝ) {ι : Type} [Fintype ι] (e : ι → Fin n → ℝ) : Prop where
  adCommuteTheta : ∀ i j, ad L ℝ (e i) *ᵥ e j = 0 ∧ (i ≠ j → ad L ℝ (e i) *ᵥ tht L y *ᵥ e j = 0)
  rest : ∀ i, ad L ℝ (y - ∑ j, (e j + tht L y *ᵥ e j)) *ᵥ e i = 0
  sl2 : ∀ i, ad L ℝ (ad L ℝ (e i) *ᵥ tht L y *ᵥ e i) *ᵥ e i = -(2 : ℝ)⁻¹ • e i
include h
theorem Pp_cr (e : Fin n → ℝ) : MemCartanComplement L y (cr L y e) := by
  rw [MemCartanComplement, cr, mulVec_smul, (Hm_involution h.1).br, tt h, ad_alt, smul_neg]

theorem spec (p : MemCartanComplement L y H) (c : SymmetricFunctionalCalculus (qf L y) (ad L ℝ H)) : ∃ t : Finset ℝ, (∀ a ∈ t, 0 < a ∧ c.E a *ᵥ y ≠ 0) ∧
    O0 L y (fun a : t => c.E a *ᵥ y) ∧ H = ∑ a : t, a.1 • cr L y (c.E a *ᵥ y) := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → Fin n → ℝ, ∀ a, c.E a *ᵥ y = J a := ⟨_, fun _ => rfl⟩
  simp only [hJ]
  have f1 : ∀ a, ad L ℝ H *ᵥ J a = a • J a := fun a => hJ a ▸ c.E_eig a y
  have f2 : ∀ a, tht L y *ᵥ J a = J (-a) := fun a => by
    have := congrArg (· *ᵥ y) (c.tw c (φ := Neg.neg) (fun _ _ _ e => p.eig h e) fun x => if x = -a then 1 else 0)
    simp only [← mulVec_mulVec, involution_mulVec_self, Function.comp_def, neg_inj] at this
    rw [← hJ, ← hJ]; exact this.symm
  have f4 : ∀ w β ν, ad L ℝ H *ᵥ w = β • w → c.E ν *ᵥ ad L ℝ w *ᵥ y = ad L ℝ w *ᵥ J (ν - β) := fun w β ν e => by
    have := congrArg (· *ᵥ y) (c.tw c (φ := (β + ·)) (fun _ _ _ e' => bracket_eigenvector_add e e') fun x => if x = ν then 1 else 0)
    simp only [← mulVec_mulVec, Function.comp_def, ← eq_sub_iff_add_eq'] at this
    rw [← hJ]; exact this
  have f0 : ∀ a, a ∉ c.s → J a = 0 := fun a m => by rw [← hJ, c.E_off m, zero_mulVec]
  have g : ∀ a a', a + a' ≠ 0 → ad L ℝ (J a) *ᵥ J a' = 0 := fun a a' z => by
    obtain ⟨ν, rfl⟩ : ∃ ν, a' = ν - a := ⟨a + a', by ring⟩
    replace z : ν ≠ 0 := by simpa using z
    have k : ∀ i : ℕ, ad L ℝ (J a) *ᵥ J (ν - a) = ad L ℝ (J (a + i * ν)) *ᵥ J (ν - (a + i * ν)) := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        have := congrArg (c.E ν *ᵥ ·) (bracket_eq_zero_of_cartanInvolution_fixed h (w := J (a + i * ν) + J (-(a + i * ν))) (by rw [mulVec_add, f2, f2, neg_neg, add_comm]))
        simp only [ad_alt y, ad_add, add_mulVec, mulVec_neg, mulVec_add, f4 _ _ _ (f1 _), mulVec_zero] at this
        rw [ih, show a + (i + 1 : ℕ) * ν = ν - -(a + i * ν) by push_cast; ring, sub_sub_cancel, ad_alt (J (ν - _))]
        linear_combination (norm := module) -this
    obtain ⟨_, ⟨i, rfl⟩, m⟩ := (Set.infinite_range_of_injective (f := fun i : ℕ => a + i * ν) fun i j e =>
      Nat.cast_injective (mul_right_cancel₀ z (add_left_cancel e))).exists_notMem_finset c.s
    rw [k i, f0 _ m, ad_0, zero_mulVec]
  have f6 : ∀ a, ad L ℝ (J a) *ᵥ y = ad L ℝ (J a) *ᵥ J (-a) := fun a => by
    rw [← c.E_sum y, mulVec_sum]
    simp only [hJ]
    exact sum_eq_single _ (fun a' _ e => g _ _ fun z => e (eq_neg_of_add_eq_zero_right z)) fun m => by rw [f0 _ m, mulVec_zero]
  have f7 : ∀ a, ad L ℝ y *ᵥ (J a - J (-a)) = cr L y (J a) := fun a => by
    rw [cr, f2, mulVec_sub, ad_alt y, ad_alt y, f6, f6, neg_neg a, ad_alt (J (-a))]; module
  let t := c.s.filter fun a => 0 < a ∧ J a ≠ 0
  have dec : ∀ f : ℝ → ℝ, c.F f *ᵥ y = f 0 • J 0 + ∑ a : t, (f a • J a + f (-a) • J (-a)) := fun f => by
    have n0 : ∀ a, J a ≠ 0 → J (-a) ≠ 0 := fun a z e => z (by rw [← neg_neg a, ← f2, e, mulVec_zero])
    rw [sum_coe_sort t fun a => f a • J a + f (-a) • J (-a), sum_add_distrib, ← sum_image (s := t) (g := Neg.neg)
      (f := fun a => f a • J a) neg_injective.injOn, ← sum_union, ← sum_insert (f := fun a => f a • J a),
      ← congrArg (c.F f).mulVec (c.E_sum y), mulVec_sum]
    · simp only [hJ, c.app (f1 _)]
      refine sum_congr_of_eq_on_inter (fun a m q => smul_eq_zero_of_right _ (by_contra fun z => q ?_))
        (fun a _ m => smul_eq_zero_of_right _ (f0 a m)) fun _ _ _ => rfl
      rcases lt_trichotomy a 0 with l | rfl | l
      exacts [mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨-a, mem_filter.2 ⟨by_contra fun m => n0 a z (f0 _ m), neg_pos.2 l,
        n0 a z⟩, neg_neg a⟩)), mem_insert_self _ _, mem_insert_of_mem (mem_union_left _ (mem_filter.2 ⟨m, l, z⟩))]
    · simp [t]
    · refine disjoint_left.2 fun a m q => ?_
      obtain ⟨a', q', rfl⟩ := mem_image.1 q
      linarith [(mem_filter.1 m).2.1, (mem_filter.1 q').2.1]
  have ps : ∀ a : t, 0 < a.1 := fun a => (mem_filter.1 a.2).2.1
  refine ⟨t, fun a m => (mem_filter.1 m).2, ⟨fun i j => ⟨g _ _ (add_pos (ps i) (ps j)).ne', fun z => ?_⟩, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [f2]; exact g _ _ fun e => z (Subtype.ext (add_neg_eq_zero.1 e))
  · have := dec 1
    simp only [map_one, one_mulVec, Pi.one_apply, one_smul] at this
    simp only [f2, sub_eq_of_eq_add this]
    exact g _ _ (by rw [zero_add]; exact (ps i).ne')
  · have k := f4 (cr L y (J i)) 0 i (by rw [cr, f2, mulVec_smul, bracket_eigenvector_add (f1 _) (f1 _), add_neg_cancel, smul_comm])
    rw [ad_alt, ← f7, memCartanComplement_iff_ad_ad.1 (show MemCartanComplement L y (J i - J (-i)) by rw [MemCartanComplement, mulVec_sub, f2, f2, neg_neg, neg_sub]), neg_neg, mulVec_sub,
      c.E_same (f1 _), c.E_ne (f1 _) (by linarith [ps i] : -i.1 < i.1).ne, sub_zero, sub_zero, f7, cr, ad_smul, smul_mulVec] at k
    linear_combination (norm := module) (2 : ℝ)⁻¹ • k
  · have := congrArg (ad L ℝ y *ᵥ ·) (dec id)
    simp only [c.id, ad_alt H, mulVec_neg, memCartanComplement_iff_ad_ad.1 p, neg_neg, id, zero_smul, zero_add, neg_smul, ← sub_eq_add_neg, ← smul_sub,
      mulVec_sum, mulVec_smul, f7] at this
    exact this

end ShimuraZilberPink.L
