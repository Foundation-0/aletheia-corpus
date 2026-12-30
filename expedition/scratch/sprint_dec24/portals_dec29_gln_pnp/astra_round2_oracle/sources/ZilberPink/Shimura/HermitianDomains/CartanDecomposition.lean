import ZilberPink.Shimura.HermitianDomains.StronglyOrthogonalComponents

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Finset
open NormedSpace (exp)
variable {n : ℕ} {L : LieLat n} {y y' z Y Y' b v : Fin n → ℝ} {m μ : ℝ} {ι : Type} [Fintype ι] {e : ι → Fin n → ℝ}

variable (L) in
def FrameBracketCombination (y : Fin n → ℝ) (e : ι → Fin n → ℝ) (τ : ι → ℝ) : Fin n → ℝ := ∑ i, τ i • cr L y (e i)
variable (L) in
def y0 (y : Fin n → ℝ) (e : ι → Fin n → ℝ) : Fin n → ℝ := y - ∑ j, (e j + tht L y *ᵥ e j)
theorem O0.c1 (o : O0 L y e) (i : ι) : ad L ℝ (cr L y (e i)) *ᵥ e i = e i := by
  rw [cr, ad_smul, smul_mulVec, o.sl2]; module
theorem O0.c2 (o : O0 L y e) {i j : ι} (d : i ≠ j) : ad L ℝ (cr L y (e i)) *ᵥ e j = 0 := by
  rw [cr, ad_smul, smul_mulVec, ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, (o.adCommuteTheta i j).1, ad_alt _ (e j),
    (o.adCommuteTheta j i).2 d.symm]
  simp
theorem O0.he (o : O0 L y e) (τ : ι → ℝ) (j : ι) : ad L ℝ (FrameBracketCombination L y e τ) *ᵥ e j = τ j • e j := by
  rw [FrameBracketCombination, ad_sum, sum_mulVec, sum_eq_single j (fun i _ d => by rw [ad_smul, smul_mulVec, o.c2 d, smul_zero]) (by simp), ad_smul,
    smul_mulVec, o.c1]
variable (h : y ∈ pts L)
include h
theorem memCartanComplement_frameCombination (τ : ι → ℝ) : MemCartanComplement L y (FrameBracketCombination L y e τ) := by
  rw [MemCartanComplement, FrameBracketCombination, mulVec_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [mulVec_smul, Pp_cr h, smul_neg]
theorem th_y0 : tht L y *ᵥ y0 L y e = y0 L y e := by
  simp only [y0, mulVec_sub, involution_mulVec_self, mulVec_sum, mulVec_add, tt h, add_comm]
namespace O0
variable (o : O0 L y e) (τ : ι → ℝ)
include o
theorem hf (j : ι) : ad L ℝ (FrameBracketCombination L y e τ) *ᵥ tht L y *ᵥ e j = -τ j • tht L y *ᵥ e j := (memCartanComplement_frameCombination h τ).eig h (o.he τ j)
theorem r2 (i : ι) : ad L ℝ (y0 L y e) *ᵥ tht L y *ᵥ e i = 0 := by
  rw [← th_y0 h, ← (Hm_involution h.1).br, show ad L ℝ (y0 L y e) *ᵥ e i = 0 from o.rest i, mulVec_zero]
theorem h0 : ad L ℝ (FrameBracketCombination L y e τ) *ᵥ y0 L y e = (0 : ℝ) • y0 L y e := by
  rw [ad_alt, FrameBracketCombination, mulVec_sum, sum_eq_zero, neg_zero, zero_smul]
  intro i _
  rw [cr, mulVec_smul, mulVec_smul, jac, o.r2 h, show ad L ℝ (y0 L y e) *ᵥ e i = 0 from o.rest i, ad_0]
  simp
theorem hh (τ' : ι → ℝ) : ad L ℝ (FrameBracketCombination L y e τ) *ᵥ FrameBracketCombination L y e τ' = 0 := by
  nth_rw 2 [FrameBracketCombination]
  rw [mulVec_sum]
  exact sum_eq_zero fun i _ => by rw [cr, mulVec_smul, mulVec_smul, bracket_eigenvector_add (o.he τ i) (o.hf h τ i)]; simp
theorem app (c : SymmetricFunctionalCalculus (qf L y) (ad L ℝ (FrameBracketCombination L y e τ))) (f : ℝ → ℝ) :
    c.F f *ᵥ y = f 0 • y0 L y e + ∑ i, (f (τ i) • e i + f (-τ i) • tht L y *ᵥ e i) := by
  rw [← c.app (o.h0 h τ), y0, mulVec_sub, mulVec_sum]
  simp only [mulVec_add, c.app (o.he τ _), c.app (o.hf h τ _), sub_add_cancel]
theorem le (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (FrameBracketCombination L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : m ≤ μ :=
  (memCartanComplement_frameCombination h τ).le h z (Set.mem_of_eq_of_mem (sub_add_cancel y _).symm (add_mem
    (Submodule.subset_span ⟨0, neg_nonpos.2 z, o.h0 h τ⟩) (sum_mem fun i _ => add_mem
      (Submodule.subset_span ⟨_, (abs_le.1 (t i)).1, o.he τ i⟩)
      (Submodule.subset_span ⟨_, neg_le_neg (abs_le.1 (t i)).2, o.hf h τ i⟩)))) k d
theorem ge (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (FrameBracketCombination L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : -m ≤ μ :=
  o.le h τ z t ((memCartanComplement_frameCombination h τ).eig h k) fun q => d (by rw [← tt h v, q, mulVec_zero])
theorem nil' (t : ∀ i, |τ i| ≤ 1) (k : ad L ℝ (FrameBracketCombination L y e τ) *ᵥ v = (1 : ℝ) • v) : ad L ℝ v ^ 3 = 0 := by
  obtain ⟨c⟩ := nonempty_symmetricFunctionalCalculus (cartanForm_posDef h) ((memCartanComplement_frameCombination (e := e) h τ).sym h)
  refine c.ext' fun a _ u q => by_contra fun d => ?_
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at d
  linarith [o.le h τ zero_le_one t (bracket_eigenvector_add k (bracket_eigenvector_add k (bracket_eigenvector_add k q))) d,
    o.ge h τ zero_le_one t q fun w => d (by simp only [w, mulVec_zero])]
theorem nil (s t : Finset ι) (d : Disjoint s t) : ad L ℝ (∑ i ∈ s, e i + ∑ i ∈ t, tht L y *ᵥ e i) ^ 3 = 0 := by
  classical
  refine o.nil' h (fun i => if i ∈ s then 1 else -1) (fun i => by split_ifs <;> simp) ?_
  rw [mulVec_add, mulVec_sum, mulVec_sum, one_smul]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i a => by rw [o.he, if_pos a, one_smul])
    (sum_congr rfl fun i a => by rw [o.hf h, if_neg (disjoint_right.1 d a), neg_neg, one_smul])
theorem posDef_mul_one_sub_ad (t : ∀ i, |τ i| < 1) : (qf L y * (1 - ad L ℝ (FrameBracketCombination L y e τ))).PosDef := by
  obtain ⟨c⟩ := nonempty_symmetricFunctionalCalculus (cartanForm_posDef h) ((memCartanComplement_frameCombination (e := e) h τ).sym h)
  have := c.pos (1 - id) fun a q => by
    obtain ⟨v, d, k⟩ := c.eig a q
    exact sub_pos.2 ((o.le h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d).trans_lt ((pi_norm_lt_iff one_pos).2 t))
  rwa [map_sub, map_one, c.id] at this
end O0
omit h in
theorem ex_eq {Q : Matrix (Fin n) (Fin n) ℝ} (c : SymmetricFunctionalCalculus Q (ad L ℝ Y)) :
    exp (ad L ℝ Y) = c.F Real.exp ∧ exp (-ad L ℝ Y) = c.F (Real.exp ∘ Neg.neg) :=
  ⟨(congrArg exp c.id.symm).trans (c.exp id), (congrArg exp (by rw [map_neg, c.id])).trans (c.exp (-id))⟩
omit h in
theorem ex_inv (A : Matrix (Fin n) (Fin n) ℝ) : exp A * exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem O0.key (o : O0 L y e) (τ l : ι → ℝ) (t : ∀ i, (1 - τ i) * Real.exp (l i) = 1 + τ i) :
    (1 - ad L ℝ (FrameBracketCombination L y e τ)) *ᵥ exp (ad L ℝ (FrameBracketCombination L y e l)) *ᵥ y = (1 + ad L ℝ (FrameBracketCombination L y e τ)) *ᵥ y := by
  obtain ⟨c⟩ := nonempty_symmetricFunctionalCalculus (cartanForm_posDef h) ((memCartanComplement_frameCombination (e := e) h l).sym h)
  have := o.app h l c 1
  rw [map_one, one_mulVec] at this
  rw [(ex_eq c).1, o.app h, congrArg (1 + ad L ℝ (FrameBracketCombination L y e τ)).mulVec this]
  simp only [sub_mulVec, add_mulVec, one_mulVec, mulVec_add, mulVec_sum, mulVec_smul, o.he, o.hf h, o.h0 h, Real.exp_zero,
    Pi.one_apply, one_smul, zero_smul, add_zero, sub_zero]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  have k : (1 + τ i) * Real.exp (-l i) = 1 - τ i := by rw [← t, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linear_combination (norm := module) t i • e i + k • tht L y *ᵥ e i
theorem MemCartanComplement.ex (p : MemCartanComplement L y Y) : PreservesBracket₂ L (exp (ad L ℝ Y)) ∧ exp (ad L ℝ Y) * tht L y = tht L y * exp (-ad L ℝ Y) ∧
    (qf L y * exp (-ad L ℝ Y)).PosDef ∧ ∀ b, ad L ℝ Y *ᵥ b = 0 → exp (ad L ℝ Y) *ᵥ b = b := by
  obtain ⟨c⟩ := nonempty_symmetricFunctionalCalculus (cartanForm_posDef h) (p.sym h)
  rw [(ex_eq c).1, (ex_eq c).2]
  refine ⟨c.ind (f := (AddMonoidHom.mulLeft (c.F Real.exp)).comp (adL L ℝ).toAddMonoidHom)
    (g := (AddMonoidHom.mulRight (c.F Real.exp)).comp (adL L ℝ ∘ₗ mulVecLin (c.F Real.exp)).toAddMonoidHom) fun a _ u k => ?_,
    c.tw c (fun _ _ _ k => p.eig h k) _, c.pos _ fun _ _ => Real.exp_pos _, fun b k => by
      rw [c.app (k.trans (zero_smul ℝ b).symm), Real.exp_zero, one_smul]⟩
  change _ * ad L ℝ u = ad L ℝ (_ *ᵥ u) * _
  rw [c.tw c (φ := (a + ·)) fun _ _ _ k' => bracket_eigenvector_add k k', c.app k, ad_smul, smul_mul_assoc, ← mul_smul_comm, ← map_smul]
  exact congrArg _ (c.ext _ _ fun x _ => Real.exp_add a x)
theorem MemCartanComplement.ex_pts (p : MemCartanComplement L y Y) : exp (ad L ℝ Y) *ᵥ y ∈ pts L := (p.ex h).1.pts (ex_inv _) h
theorem car (h' : y' ∈ pts L) : ∃ Y, MemCartanComplement L y Y ∧ ∃ z ∈ pts L, tht L z = tht L y ∧ y' = exp (ad L ℝ Y) *ᵥ z := by
  have q : (qf L y * (tht L y' * tht L y)).PosDef := by
    have := (cartanForm_posDef h').conjTranspose_mul_mul_same (B := tht L y) (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (involution_mul_involution_eq_one h.1)))
    change ((tht L y)ᵀ * _ * _).PosDef at this
    convert this using 1
    simp only [qf]
    linear_combination (norm := noncomm_ring) transpose_involution_mul_killingMatrix h * tht L y' * tht L y
  obtain ⟨c⟩ := nonempty_symmetricFunctionalCalculus (cartanForm_posDef h) (T := tht L y' * tht L y) (by
    have : (qf L y * _)ᵀ = _ := q.1
    rwa [transpose_mul, show (qf L y)ᵀ = _ from (cartanForm_posDef h).1] at this)
  have ps : ∀ a ∈ c.s, 0 < a := fun a m => let ⟨_, d, k⟩ := c.eig a m; eig_pos (cartanForm_posDef h) q k d
  let f : ℝ → ℝ := fun x => Real.log x / 2
  obtain ⟨Y, hY⟩ := der_inner h (δ := c.F f) (c.ind (f := (adL L ℝ ∘ₗ mulVecLin (c.F f)).toAddMonoidHom)
    (g := ((LinearMap.mulLeft ℝ (c.F f) - LinearMap.mulRight ℝ (c.F f)) ∘ₗ adL L ℝ).toAddMonoidHom) fun a m u k => by
      change ad L ℝ (_ *ᵥ u) = _ * ad L ℝ u - ad L ℝ u * _
      rw [c.tw c (φ := (a * ·)) fun _ _ _ k' => by
          rw [((Hm_involution h'.1).mul (Hm_involution h.1)).br, k, k', ad_smul, smul_mulVec, mulVec_smul, smul_smul],
        c.app k, ad_smul, ← mul_sub, ← map_sub, c.ext _ (f a • 1) fun x w => by
          simp [f, Real.log_mul (ps a m).ne' (ps x w).ne', add_div], map_smul, map_one, mul_smul_comm, mul_one])
  have p : MemCartanComplement L y Y := ad_inj h (by
    have := c.tw c (M := tht L y) (φ := Inv.inv) (fun a m u k => by
      rw [← mulVec_mulVec, tt h, eq_inv_smul_iff₀ (ps a m).ne', ← mulVec_smul, ← k, ← mulVec_mulVec, tt h']) f
    rw [c.ext (f ∘ Inv.inv) (-f) fun x _ => by simp [f, neg_div], map_neg, hY] at this
    rw [(Hm_involution h.1).ad_eq (involution_mul_involution_eq_one h.1), ad_neg, mul_assoc, this, ← mul_assoc, involution_mul_involution_eq_one h.1, one_mul])
  have g : exp (ad L ℝ Y) * exp (ad L ℝ Y) = tht L y' * tht L y := by
    rw [← hY, c.exp, ← map_mul]
    exact (c.ext _ id fun x w => (Real.exp_add _ _).symm.trans (by rw [add_halves]; exact Real.exp_log (ps x w))).trans c.id
  have i := ex_inv (ad L ℝ Y)
  have i' := mul_eq_one_comm.1 i
  refine ⟨Y, p, _, ((p.ex h).1.inv i).pts i' h', ?_, by rw [mulVec_mulVec, i, one_mulVec]⟩
  rw [((p.ex h).1.inv i).tht i']
  linear_combination (norm := noncomm_ring) i' * exp (ad L ℝ Y) * tht L y * exp (ad L ℝ Y) + (p.ex h).2.1 * exp (ad L ℝ Y) +
    tht L y * i' - exp (-ad L ℝ Y) * g * tht L y * exp (ad L ℝ Y) - exp (-ad L ℝ Y) * tht L y' * involution_mul_involution_eq_one h.1 * exp (ad L ℝ Y)
theorem MemCartanComplement.sq (p : MemCartanComplement L y Y) (t : tht L z = tht L y) : tht L y * tht L (exp (ad L ℝ Y) *ᵥ z) = exp (-ad L ℝ Y) * exp (-ad L ℝ Y) := by
  rw [(p.ex h).1.tht (ex_inv _), t, (p.ex h).2.1, ← mul_assoc, ← mul_assoc, involution_mul_involution_eq_one h.1, one_mul]
theorem cartanDecomposition_unique (p : MemCartanComplement L y Y) (p' : MemCartanComplement L y Y') (t : tht L z = tht L y) (k : exp (ad L ℝ Y) *ᵥ y = exp (ad L ℝ Y') *ᵥ z) :
    z = y := by
  obtain ⟨c⟩ := nonempty_symmetricFunctionalCalculus (cartanForm_posDef h) (p.sym h)
  have s := (p.sq h rfl).symm.trans (k ▸ p'.sq h t)
  have : exp (-ad L ℝ Y) = exp (-ad L ℝ Y') := c.ext' fun a _ u w => by_contra fun d => by
    have w' := c.app w (Real.exp ∘ Neg.neg)
    rw [← (ex_eq c).2] at w'
    refine (eig_pos (cartanForm_posDef h) (p'.ex h).2.2.1 (a := -Real.exp (-a)) ?_ (sub_ne_zero.2 d)).not_gt (neg_neg_of_pos (Real.exp_pos _))
    rw [mulVec_sub, mulVec_mulVec u (exp (-ad L ℝ Y')) (exp (-ad L ℝ Y')), ← s, ← mulVec_mulVec, w', mulVec_smul, mulVec_smul, w']
    simp only [Function.comp]
    module
  rw [← one_mulVec z, ← mul_eq_one_comm.1 (ex_inv (ad L ℝ Y')), ← mulVec_mulVec, ← k, ← this, mulVec_mulVec,
    mul_eq_one_comm.1 (ex_inv _), one_mulVec]

end ShimuraZilberPink.L
