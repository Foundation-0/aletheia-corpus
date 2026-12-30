import ZilberPink.Shimura.HermitianDomains.CartanDecomposition

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {L : LieLat n} {y y' z Y b : Fin n → ℝ}

variable (L) in
def bl (y : Fin n → ℝ) : Set (Fin n → ℝ) := {b | MemCartanComplement L y b ∧ (qf L y * (1 - ad L ℝ b)).PosDef}
variable (L) in
def ph (y b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ y
@[fun_prop] theorem ad_cont {R : Type} [RCLike R] : Continuous (ad L R) := (adL L R).continuous_of_finiteDimensional
theorem isUnit_det_one_sub_ad_of_mem_ball (m : b ∈ bl L y) : IsUnit (1 - ad L ℝ b).det :=
  (right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne m.2.det_pos.ne')).isUnit
theorem eq_cayleyTransform_iff (m : b ∈ bl L y) : y' = ph L z b ↔ (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ z :=
  ⟨fun e => by rw [e, ph, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (isUnit_det_one_sub_ad_of_mem_ball m)],
    fun e => by rw [ph, ← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_one_sub_ad_of_mem_ball m), one_mulVec]⟩
theorem continuousAt_cayleyTransform (m : b ∈ bl L y) : ContinuousAt (ph L y) b := by
  have a : ContinuousAt (fun b => (1 - ad L ℝ b)⁻¹) b := ContinuousAt.comp (f := fun b => 1 - ad L ℝ b)
    (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (isUnit_det_one_sub_ad_of_mem_ball m).unit)) (by fun_prop)
  exact (Continuous.matrix_mulVec continuous_id continuous_const).continuousAt.comp (a.mul (by fun_prop))
theorem convex_bl : Convex ℝ (bl L y) := convex_iff_forall_pos.2 fun a p b q s t hs ht e => ⟨by
  rw [MemCartanComplement, mulVec_add, mulVec_smul, mulVec_smul, p.1, q.1]; module, by
  convert (p.2.smul hs).add (q.2.smul ht) using 1
  rw [← mul_smul_comm, ← mul_smul_comm, ← mul_add, ad_add, ad_smul, ad_smul]
  congr 1
  linear_combination (norm := module) e.symm • (1 : Matrix (Fin n) (Fin n) ℝ)⟩
variable (h : y ∈ pts L)
include h
theorem zero_mem_ball_and_cayleyTransform_zero : 0 ∈ bl L y ∧ y = ph L y 0 := by
  have : 0 ∈ bl L y := ⟨by simp [MemCartanComplement], by simpa [ad_0] using cartanForm_posDef h⟩
  exact ⟨this, (eq_cayleyTransform_iff this).2 (by simp [ad_0])⟩
theorem le_one {a : ℝ} {v : Fin n → ℝ} (s : ∀ v, 0 ≤ v ⬝ᵥ (qf L y * (1 - ad L ℝ b)) *ᵥ v) (e : ad L ℝ b *ᵥ v = a • v) (d : v ≠ 0) :
    a ≤ 1 := by
  have := s v
  rw [← mulVec_mulVec, show (1 - ad L ℝ b) *ᵥ v = (1 - a) • v by rw [sub_mulVec, e, one_mulVec]; module, mulVec_smul,
    dotProduct_smul] at this
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left this ((cartanForm_posDef h).dotProduct_mulVec_pos d))
theorem rel_exp (p : MemCartanComplement L y b) (s : ∀ v, 0 ≤ v ⬝ᵥ (qf L y * (1 - ad L ℝ b)) *ᵥ v)
    (e : (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ y) :
    b ∈ bl L y ∧ ∃ Y, MemCartanComplement L y Y ∧ y' = exp (ad L ℝ Y) *ᵥ y ∧ ad L ℝ Y *ᵥ b = 0 := by
  obtain ⟨c⟩ := nonempty_symmetricFunctionalCalculus (cartanForm_posDef h) (p.sym h)
  obtain ⟨t, t1, o, k⟩ := spec h p c
  replace k : b = FrameBracketCombination L y _ _ := k
  have lt : ∀ a : t, |a.1| < 1 := fun ⟨a, m⟩ => abs_lt.2 ⟨neg_one_lt_zero.trans (t1 a m).1,
    (le_one h s (c.E_eig a y) (t1 a m).2).lt_of_ne (by
      rintro rfl
      have w : c.E 1 * ad L ℝ b = c.E 1 := (congrArg _ c.id.symm).trans ((map_mul _ _ _).symm.trans
        (c.ext _ _ fun x _ => by by_cases q : x = 1 <;> simp [q]))
      have := congrArg (c.E 1).mulVec e
      rw [mulVec_mulVec, mulVec_mulVec, mul_sub, mul_add, w, mul_one, sub_self, zero_mulVec, add_mulVec] at this
      exact (t1 1 m).2 (half (eq_neg_of_add_eq_zero_left this.symm)))⟩
  generalize (fun a : t => c.E a *ᵥ y) = f at o k
  clear t1 c
  subst k
  have m : _ ∈ bl L y := ⟨p, o.posDef_mul_one_sub_ad h _ lt⟩
  exact ⟨m, _, memCartanComplement_frameCombination h _, ((eq_cayleyTransform_iff m).2 e).trans ((eq_cayleyTransform_iff m).2 (o.key h _ (fun a => Real.log ((1 + a.1) / (1 - a.1))) fun a => by
    have := abs_lt.1 (lt a)
    rw [Real.exp_log (div_pos (by linarith) (by linarith)), mul_div_cancel₀ _ (by linarith)])).symm, o.hh h _ _⟩
theorem exists_cayleyTransform_eq_exp (m : b ∈ bl L y) : ∃ Y, MemCartanComplement L y Y ∧ ph L y b = exp (ad L ℝ Y) *ᵥ y ∧ ad L ℝ Y *ᵥ b = 0 :=
  (rel_exp h m.1 m.2.posSemidef.dotProduct_mulVec_nonneg ((eq_cayleyTransform_iff m).1 rfl)).2
theorem exists_mem_ball_exp_eq_cayleyTransform (p : MemCartanComplement L y Y) : ∃ b ∈ bl L y, exp (ad L ℝ Y) *ᵥ y = ph L y b := by
  obtain ⟨c⟩ := nonempty_symmetricFunctionalCalculus (cartanForm_posDef h) (p.sym h)
  obtain ⟨t, -, o, k⟩ := spec h p c
  replace k : Y = FrameBracketCombination L y _ _ := k
  generalize (fun a : t => c.E a *ᵥ y) = f at o k
  clear c
  subst k
  have m : _ ∈ bl L y := ⟨memCartanComplement_frameCombination h _, o.posDef_mul_one_sub_ad h (fun a => (Real.exp a - 1) / (Real.exp a + 1)) fun a => by
    have := Real.exp_pos a
    rw [abs_lt, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> linarith⟩
  exact ⟨_, m, (eq_cayleyTransform_iff m).2 (o.key h _ _ fun a => by
    have := Real.exp_pos a
    field_simp
    ring)⟩
theorem isCompact_closedBall_cartanComplement : IsCompact {b | MemCartanComplement L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (qf L y * (1 - ad L ℝ b)) *ᵥ v} := by
  refine cpt (cartanForm_posDef h) n ((isClosed_eq (by fun_prop) continuous_neg).inter (by
    change IsClosed {b | ∀ v, 0 ≤ v ⬝ᵥ (qf L y * (1 - ad L ℝ b)) *ᵥ v}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop))) fun b ⟨p, s⟩ => ?_
  obtain ⟨c⟩ := nonempty_symmetricFunctionalCalculus (cartanForm_posDef h) (p.sym h)
  have := c.tr (1 - id * id) fun a m => by
    obtain ⟨v, d, k⟩ := c.eig a m
    have := le_one h s k d
    have := le_one h s (p.eig h k) fun q => d (by rw [← tt h v, q, mulVec_zero])
    change 0 ≤ 1 - a * a
    nlinarith
  rw [map_sub, map_mul, map_one, c.id, trace_sub, trace_one, Fintype.card_fin, sub_nonneg] at this
  rwa [qf, neg_mulVec, ← mulVec_mulVec, p, mulVec_neg, neg_neg, killingMatrix_eq_trace_ad_mul_ad]
variable (L) in
def TT (y : Fin n → ℝ) (W : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y' | ∃ b, (MemCartanComplement L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (qf L y * (1 - ad L ℝ b)) *ᵥ v) ∧ ∃ z ∈ W, (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ z}
theorem tt_closed {W : Set (Fin n → ℝ)} (w : IsCompact W) : IsClosed (TT L y W) := by
  have := isCompact_iff_compactSpace.1 ((isCompact_closedBall_cartanComplement h).prod w)
  convert isClosedMap_snd_of_compactSpace (X := ↥({b | MemCartanComplement L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (qf L y * (1 - ad L ℝ b)) *ᵥ v} ×ˢ W))
    {q | (1 - ad L ℝ q.1.1.1) *ᵥ q.2 = (1 + ad L ℝ q.1.1.1) *ᵥ q.1.1.2} (isClosed_eq (by fun_prop) (by fun_prop))
  exact Set.ext fun x => ⟨fun ⟨b, p, z, m, e⟩ => ⟨(⟨(b, z), p, m⟩, x), e, rfl⟩, fun ⟨⟨⟨_, p⟩, _⟩, e, r⟩ => ⟨_, p.1, _, p.2, r ▸ e⟩⟩
theorem tt_one : TT L y {y} = ph L y '' bl L y := Set.ext fun x =>
  ⟨fun ⟨b, p, z, m, e⟩ => by
    subst m
    exact ⟨b, (rel_exp h p.1 p.2 e).1, ((eq_cayleyTransform_iff (rel_exp h p.1 p.2 e).1).2 e).symm⟩,
  fun ⟨b, m, e⟩ => ⟨b, ⟨m.1, m.2.posSemidef.dotProduct_mulVec_nonneg⟩, y, rfl, (eq_cayleyTransform_iff m).1 e.symm⟩⟩
theorem same (k : z ∈ pts L) (t : tht L z = tht L y) (d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det ≠ 0) : z = y := by
  have c := ad_bracket_eq_commutator (L := L) y z
  rw [bracket_eq_zero_of_cartanInvolution_fixed h (t ▸ involution_mulVec_self), ad_0] at c
  have s : ad L ℝ z ^ 2 = ad L ℝ y ^ 2 := smul_right_injective _ two_ne_zero (add_left_cancel t)
  have a := h.1
  have a' := k.1
  have : (ad L ℝ y - ad L ℝ z) ^ 2 = 0 := ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_left_cancel (by
    generalize ad L ℝ y = A at *
    generalize ad L ℝ z = B at *
    rw [show (A - B) ^ 2 = 2 * (A ^ 2 - A * B) by linear_combination (norm := noncomm_ring) s - c]
    linear_combination (norm := noncomm_ring) 8 * (A * a) - 4 * (a * B) + 4 * (A * B * s) - 4 * (A * a') + 4 * (A * c * B) +
      4 * (A ^ 2 * s))
  by_contra q
  have r := (cartanForm_posDef h).dotProduct_mulVec_pos (sub_ne_zero.2 (Ne.symm q))
  rw [qf, neg_mulVec, ← mulVec_mulVec, mulVec_sub (tht L y), involution_mulVec_self, ← t, involution_mulVec_self, dotProduct_neg, star_trivial, killingMatrix_eq_trace_ad_mul_ad, ad_sub,
    ← pow_two, this, trace_zero, neg_zero] at r
  exact r.false
theorem dom_eq : dom L y = ph L y '' bl L y ∧ IsClosed (dom L y) := by
  suffices dom L y = ph L y '' bl L y from ⟨this, this ▸ tt_one h ▸ tt_closed h isCompact_singleton⟩
  refine Set.Subset.antisymm ?_ ((convex_bl.isPreconnected.image _ fun b m => (continuousAt_cayleyTransform m).continuousWithinAt).subset_connectedComponentIn
    ⟨0, (zero_mem_ball_and_cayleyTransform_zero h).1, (zero_mem_ball_and_cayleyTransform_zero h).2.symm⟩ (by
      rintro _ ⟨b, m, rfl⟩
      obtain ⟨Y, p, e, -⟩ := exists_cayleyTransform_eq_exp h m
      exact e ▸ p.ex_pts h))
  let W := {z | tht L z = tht L y} ∩ ({z | ad L ℝ z ^ 3 = -ad L ℝ z} ∩ {z | (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det = 0})
  have w : IsCompact W := cpt (cartanForm_posDef h) (-(ad L ℝ y ^ 2).trace) ((isClosed_eq (by unfold tht; fun_prop) continuous_const).inter
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) continuous_const))) fun z m => by
      rw [qf, neg_mulVec, ← mulVec_mulVec, ← show tht L z = tht L y from m.1, involution_mulVec_self, dotProduct_neg, killingMatrix_eq_trace_ad_mul_ad, ← pow_two,
        show ad L ℝ z ^ 2 = ad L ℝ y ^ 2 from smul_right_injective _ two_ne_zero (add_left_cancel m.1)]
  have dj : ∀ x ∈ ph L y '' bl L y, x ∉ TT L y W := by
    rintro _ ⟨b, m, rfl⟩ ⟨b', p, z, ⟨t, c, d⟩, e⟩
    replace t : tht L z = tht L y := t
    obtain ⟨Y, q, r, -⟩ := exists_cayleyTransform_eq_exp h m
    obtain ⟨-, Y', q', r', -⟩ := rel_exp (y := z) ⟨c, show (qf L z).PosDef by rw [qf, t]; exact h.2⟩ (by rw [MemCartanComplement, t]; exact p.1)
      (by rw [qf, t]; exact p.2) e
    obtain rfl := cartanDecomposition_unique h q (by rw [MemCartanComplement, ← t]; exact q') t (r.symm.trans r')
    replace d : (4 + (ad L ℝ z - ad L ℝ z) ^ 2).det = 0 := d
    rw [sub_self, zero_pow two_ne_zero, add_zero] at d
    exact (PosDef.ofNat 4).det_pos.ne' d
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (tt_one h ▸ tt_closed h isCompact_singleton) (tt_closed h w) (fun x m => ?_) (Set.eq_empty_of_forall_notMem fun x m =>
      dj x m.2.1 m.2.2)).resolve_right fun s => dj y ⟨0, (zero_mem_ball_and_cayleyTransform_zero h).1, (zero_mem_ball_and_cayleyTransform_zero h).2.symm⟩ (s (mem_connectedComponentIn h))
  obtain ⟨Y, p, z, k, t, rfl⟩ := car h (connectedComponentIn_subset _ _ m)
  obtain ⟨b, q, e⟩ := exists_mem_ball_exp_eq_cayleyTransform k (Y := Y) (by rw [MemCartanComplement, t]; exact p)
  by_cases d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det = 0
  · exact .inr ⟨b, ⟨by rw [MemCartanComplement, ← t]; exact q.1, by rw [qf, ← t]; exact q.2.posSemidef.dotProduct_mulVec_nonneg⟩, z, ⟨t, k.1, d⟩,
      (eq_cayleyTransform_iff q).1 e⟩
  · obtain rfl := same h k t d
    exact .inl ⟨b, q, e.symm⟩

end ShimuraZilberPink.L
