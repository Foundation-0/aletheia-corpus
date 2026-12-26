/- Reading edition
Develops a transfer from p-adic vectors to complex vectors through a fixed projection,
proving intertwining relations, weight-space compatibility, injectivity on
idempotent-fixed vectors and lifting of commutation and bound properties.
-/

import P.PureShimura.G.GaloisConjugateProjectionLifts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.CellAssignment
open Matrix Polynomial
open L (harm)
open E (ComplexSubfield)
open SubdataAndModularForms (hMem8)

theorem comm_of_idempotent_split {R : Type} [Ring R] {e k d : R} (a : e * k = k * e) (b : e * d = d * e) (c : k * (1 - e) = 1 - e)
    (h : e * (d * k) = e * (k * d) ∨ d * k * e = k * d * e) : d * k = k * d := by
  have p : e * (d * k) = d * k * e := by rw [← mul_assoc, b, mul_assoc, a, mul_assoc]
  have q : e * (k * d) = k * d * e := by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]
  rw [p, q, or_self] at h
  calc d * k = d * (k * (1 - e)) + d * k * e := by noncomm_ring
    _ = k * (1 - e) * d + k * (e * d) := by rw [c, h, b, mul_sub, sub_mul, b, mul_one, one_mul, mul_assoc]
    _ = k * d := by noncomm_ring
theorem injOn_zpow {u : ℂ} {c : ℕ} (u0 : u ≠ 0) (h : ∀ k, 0 < k → k ≤ 2 * c → u ^ k ≠ 1) : Set.InjOn (fun i : ℤ => u ^ i) (Set.Icc (-c) c) := by
  have p : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ j ∈ Set.Icc (-c : ℤ) c, u ^ i = u ^ j → ¬ i < j := fun i a j b e n =>
    h (j - i).toNat (by omega) (by have := a.1; have := b.2; omega) (by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ u0, e, div_self (zpow_ne_zero _ u0)])
  exact fun i a j b e => le_antisymm (not_lt.1 (p j b i a e.symm)) (not_lt.1 (p i a j b e))
theorem norm_intCast_pos_and_inv_le {l : ℕ} [Fact l.Prime] {a : ℤ} {q : ℕ} (h : a ∣ q) (q0 : 0 < q) : 0 < ‖(a : ℚ_[l])‖ ∧ ‖(a : ℚ_[l])‖⁻¹ ≤ ‖(q : ℚ_[l])‖⁻¹ := by
  obtain ⟨k, e⟩ := h
  have p : 0 < ‖(q : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 q0.ne')
  have : ‖(q : ℚ_[l])‖ ≤ ‖(a : ℚ_[l])‖ := by
    rw [← Int.cast_natCast, e, Int.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
  exact ⟨p.trans_le this, inv_anti₀ p this⟩

variable {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q) {l : ℕ} [Fact l.Prime] (v : Place2 l) {a : Type}
def exceptionRateNNReal (y : Vec2 D₁.n ℚ_[l]) : Vec2 D.n ℂ := b.J' *ᵥ (v.κ ∘ y)
def UniformPowerComparison (A : SquareMatrix D₁.n ℚ_[l]) (A₀ : SquareMatrix D.n ℂ) : Prop := b.J' * A.map v.κ = A₀ * b.J'
def HasBoundedDuplicationModel (y : Vec2 D₁.n ℚ_[l]) (y₀ : Vec2 D.n ℂ) (F₀ : ComplexSubfield) : Prop :=
  ∀ σ : IsIntegralAutomorph, b.J'.map σ *ᵥ (v.κ ∘ y) = 0 ∨ ∃ ρ, v.IsProductDecomp ρ ∧ IsRelated2 F₀ σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ y₀
variable {b v} {A B e₁ e : SquareMatrix D₁.n ℚ_[l]} {A₀ B₀ e₀ : SquareMatrix D.n ℂ} {x y h : Vec2 D₁.n ℚ_[l]} {y₀ : Vec2 D.n ℂ} {F₀ : ComplexSubfield}
theorem UniformPowerComparison.mul (p : UniformPowerComparison b v A A₀) (r : UniformPowerComparison b v B B₀) : UniformPowerComparison b v (A * B) (A₀ * B₀) := by
  unfold UniformPowerComparison at *; rw [mul_supported, ← Matrix.mul_assoc, p, Matrix.mul_assoc, r, Matrix.mul_assoc]
theorem UniformPowerComparison.mul_vec_eq_of_cm_fixed_torsion (p : UniformPowerComparison b v A A₀) (y : Vec2 D₁.n ℚ_[l]) : exceptionRateNNReal b v (A *ᵥ y) = A₀ *ᵥ exceptionRateNNReal b v y := by
  unfold UniformPowerComparison exceptionRateNNReal at *; rw [modularAction, mulVec_mulVec, p, mulVec_mulVec]
theorem UniformPowerComparison.wittVariables (p : UniformPowerComparison b v A A₀) (r : UniformPowerComparison b v A B₀) : A₀ * ε = B₀ * ε := by
  rw [← b.conj_mul_eq2.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← p, ← r]
theorem intertwines_zero : UniformPowerComparison b v 0 0 := by unfold UniformPowerComparison; rw [inverse_matching_holds, Matrix.mul_zero, Matrix.zero_mul]
theorem intertwines_of_upper {g : FiniteGrowthAlgebra D₁.n} (h : b.Upper g A₀) : UniformPowerComparison b v (shiftedCoordEval l g).1 A₀ := by unfold UniformPowerComparison; rw [ratLift_map_embed, h.2]
theorem transfer_zero2 : exceptionRateNNReal b v 0 = 0 := by unfold exceptionRateNNReal; rw [valuation_pointX_nonneg_of_torsion, mulVec_zero]
theorem transfer_sub : exceptionRateNNReal b v (x - y) = exceptionRateNNReal b v x - exceptionRateNNReal b v y := by unfold exceptionRateNNReal; rw [comp_sub2, mulVec_sub]
theorem HasBoundedDuplicationModel.affineLineGrading (p : HasBoundedDuplicationModel b v y y₀ F₀) {r : ℝ} (hrZeroCond : 0 ≤ r) (h : logT v.toVal r y₀) : logT (padicVal l) (l ^ q.factorization l * r) y :=
  vecBound_embed_iff.1 <| bound_of_conjugate_bounds b hrZeroCond fun σ => by
    rcases p σ with e | ⟨ρ, d, -, e⟩ <;> rw [e]
    exacts [fun i => (map_zero _).trans_le hrZeroCond, (vecBound_comp_compatible_iff d).2 h]
theorem HasBoundedDuplicationModel.isBounded_iff2 (hε : ε ∈ lieCenter D.L ℂ) (p : HasBoundedDuplicationModel b v y y₀ F₀) {c : ℕ} (h : residualTerm2 D.L c y₀) : residualTerm2 D₁.L c y :=
  (boundedWeights_map_iff v.κ).1 <| boundedWeights_of_conj b hε fun σ => by
    rcases p σ with e | ⟨ρ, -, -, e⟩ <;> rw [e]
    exacts [boundedWeights_zero c, (boundedWeights_map_iff ρ).2 h]
theorem ad_intertwines_transfer (hε : ε ∈ lieCenter D.L ℂ) (y : Vec2 D₁.n ℚ_[l]) : UniformPowerComparison b v (ad D₁.L ℚ_[l] y) (ad D.L ℂ (exceptionRateNNReal b v y)) := by
  unfold UniformPowerComparison; rw [scaleFilter]; exact hom b hε (.refl ℂ) _
theorem transfer_mem_weightSpace (hε : ε ∈ lieCenter D.L ℂ) {i : ℤ} (m : y ∈ wt D₁.L h i) : exceptionRateNNReal b v y ∈ wt D.L (exceptionRateNNReal b v h) i :=
  mulVec_mem_weightSpace_of_intertwine (hom b hε (.refl ℂ) _) ((mem_weightSpace_map_iff v.κ).2 m)
theorem HasBoundedDuplicationModel.perm_apply_eq_of_fixes_torsion (p : HasBoundedDuplicationModel b v y y₀ F₀) (hyPos : y₀ ≠ 0) (f : ∀ i j, y₀ i * y₀ j ∈ F₀) {δ : FiniteGrowthAlgebra D₁.n} (u : b.Upper δ A₀) {P : ℂ[X]}
    (e : aeval A₀ P = ad D.L ℂ y₀) {k : padicGL D₁.n l} (g : k ∈ G D₁.L ℚ_[l]) (c : (shiftedCoordEval l δ).1 * k.1 = k.1 * (shiftedCoordEval l δ).1) : k.1 *ᵥ y = y := by
  have H (K) (g : K ∈ G D₁.L ℂ) (c : K.1 * hMem8 δ.1 = hMem8 δ.1 * K.1) : K.1 *ᵥ b.J *ᵥ y₀ = b.J *ᵥ y₀ := by
    refine PureShimura2.L.ad_injective D₁.mem (K.isUnit.mul_right_cancel ?_)
    rw [← (mem_G_iff.1 g).1, b.conj_mul_eq2.2.2.2.2.2.2, ← e, Matrix.mul_assoc b.J, ← slotDegree u.2 P, ← Matrix.mul_assoc b.J, ← mul_assoc,
      ← (mem_G_iff.1 g).2 _ b.conj_mul_eq2.2.2.2.2.1, mul_assoc, slotDegree c P, mul_assoc]
  have c' : k.1.map v.κ * hMem8 δ.1 = hMem8 δ.1 * k.1.map v.κ := by rw [← ratLift_map_embed (v := v), ← mul_supported, ← mul_supported, c]
  refine comp_injective4 v.κ ?_
  rw [modularAction, eq_sum_galois_conjugates b (v.κ ∘ y), mulVec_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases p σ with e | ⟨ρ, -, r, e⟩ <;> rw [e]
  · rw [mulVec_zero, mulVec_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hyPos
  have s : ρ ∘ y₀ = (σ (y₀ j) / ρ (y₀ j)) • σ ∘ y₀ := funext fun i => by
    rw [Pi.smul_apply, Function.comp_apply, Function.comp_apply, smul_eq_mul, div_mul_eq_mul_div, ← map_mul, r _ (f j i), map_mul,
      mul_div_cancel_left₀ _ ((_root_.map_ne_zero ρ).2 hj)]
  have : (k.1.map v.κ).map σ.symm *ᵥ b.J *ᵥ y₀ = b.J *ᵥ y₀ := H _ (map_mem_lieGroup2 (σ.symm : ℂ →+* ℂ) (map_mem_lieGroup2 v.κ g))
    (show (k.1.map v.κ).map σ.symm * _ = _ * (k.1.map v.κ).map σ.symm by rw [← ratMatrix_map_aut σ.symm, ← mul_supported, ← mul_supported, c'])
  rw [s, mulVec_smul, mulVec_smul, ← modularAction, ← map_symm_map4 σ (k.1.map v.κ), ← modularAction, this]

variable (t : IsCompatibleIdempotent b v e₁)
include t
theorem IsCompatibleIdempotent.transfer_injective_on_fixed (p : e₁ *ᵥ x = x) (r : e₁ *ᵥ y = y) (h : exceptionRateNNReal b v x = exceptionRateNNReal b v y) : x = y := by rw [← p, ← r]; exact t.idem_mulVec_eq_of_proj_eq h
theorem IsCompatibleIdempotent.eq_of_intertwines_on_fixed (p : e₁ * A = A) (r : e₁ * B = B) (h : UniformPowerComparison b v A A₀) (h' : UniformPowerComparison b v B B₀) (e : A₀ = B₀) : A = B := by
  rw [← p, ← r]; exact t.idem_mul_eq_of_proj_eq (h.trans (e ▸ h'.symm))
theorem IsCompatibleIdempotent.powAct (p : e₁ *ᵥ y = y) (le : F₀ ≤ F) : HasBoundedDuplicationModel b v y (exceptionRateNNReal b v y) F₀ := fun σ =>
  (t.cases p σ).imp_right fun ⟨ρ, a, c, d⟩ => ⟨ρ, a, fun z m => c z (le m), d⟩
theorem IsCompatibleIdempotent.entryBound_of_projected (p : e₁ * A = A) {r : ℝ} (hrZeroCond : 0 ≤ r) (h : RationalPeriodMap v.toVal r (b.J' * A.map v.κ)) : RationalPeriodMap (padicVal l) (l ^ q.factorization l * r) A :=
  fun i j => (t.powAct (y := fun i => A i j) (funext fun i => congrFun (congrFun p i) j) le_rfl).affineLineGrading hrZeroCond (fun i => h i j) i
variable (hε : ε ∈ lieCenter D.L ℂ)
include hε
theorem IsCompatibleIdempotent.mem_weightSpace_of_transfer {i : ℤ} (p : e₁ *ᵥ y = y) (m : exceptionRateNNReal b v y ∈ wt D.L (exceptionRateNNReal b v h) i) : y ∈ wt D₁.L h i :=
  mem_weightSpace_iff2.2 <| t.transfer_injective_on_fixed (by rw [mulVec_mulVec, t.dist_sq_le_of_segment hε, ← mulVec_mulVec, p]) (by rw [mulVec_smul, p]) <| by
    rw [(ad_intertwines_transfer hε h).mul_vec_eq_of_cm_fixed_torsion, mem_weightSpace_iff2.1 m]; unfold exceptionRateNNReal; rw [comp_smul4, mulVec_smul, map_intCast]
theorem IsCompatibleIdempotent.perm_apply_eq_of_fixes_torsion {g : padicGL D₁.n l} (m : g ∈ G D₁.L ℚ_[l]) (r : UniformPowerComparison b v g.1 A₀) (p : e₁ *ᵥ y = y) (h : A₀ *ᵥ exceptionRateNNReal b v y = exceptionRateNNReal b v y) :
    g.1 *ᵥ y = y := t.transfer_injective_on_fixed (by rw [mulVec_mulVec, (mem_G_iff.1 m).2 _ (t.dist_sq_le_of_segment hε), ← mulVec_mulVec, p]) p ((r.mul_vec_eq_of_cm_fixed_torsion y).trans h)
theorem IsCompatibleIdempotent.lift_commutes_of_fixes {δ : FiniteGrowthAlgebra D₁.n} (u : b.Upper δ A₀) {P : ℂ[X]} (e : aeval (ad D.L ℂ (exceptionRateNNReal b v h)) P = A₀) {k : padicGL D₁.n l}
    (g : k ∈ G D₁.L ℚ_[l]) (o : k.1 * (1 - e₁) = 1 - e₁) (f : k.1 *ᵥ h = h) : (shiftedCoordEval l δ).1 * k.1 = k.1 * (shiftedCoordEval l δ).1 := by
  refine comm_of_idempotent_split ((mem_G_iff.1 g).2 _ (t.dist_sq_le_of_segment hε)) ((mem_G_iff.1 (map_mem_lieGroup2 _ u.1)).2 _ (t.dist_sq_le_of_segment hε)) o (.inl (t.idem_mul_eq_of_proj_eq ?_))
  have p : b.J' * hMem8 δ.1 = b.J' * aeval (ad D₁.L ℂ (v.κ ∘ h)) P := by
    rw [u.2, ← e]; exact (slotDegree (hom b hε (.refl ℂ) _) P).symm
  have r : k.1.map v.κ * ad D₁.L ℂ (v.κ ∘ h) = ad D₁.L ℂ (v.κ ∘ h) * k.1.map v.κ := by rw [← scaleFilter, ← mul_supported, ← mul_supported, (mem_G_iff.1 g).1, f]
  obtain ⟨K, s⟩ : ∃ K : SquareMatrix D.n ℂ, b.J' * k.1.map v.κ = K * b.J' := ⟨_, composeLeft b (.refl ℂ) ((mem_G_iff.1 (map_mem_lieGroup2 v.κ g)).2 _ b.conj_mul_eq2.2.2.2.2.1)⟩
  rw [mul_supported, mul_supported, ratLift_map_embed, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p, s, Matrix.mul_assoc, Matrix.mul_assoc, p, ← slotDegree r P,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, s]
theorem IsCompatibleIdempotent.hasActiveRole {c c' : ℕ} {E E' : Vec2 D₁.n ℚ_[l]} {P : Prop} (T : IsPrimrecBoundedIndex D.L c e₀ (exceptionRateNNReal b v h) (exceptionRateNNReal b v x) (exceptionRateNNReal b v E) (exceptionRateNNReal b v E') P) (le : c ≤ c')
    (r : UniformPowerComparison b v e e₀) (hIdem4 : ε * e₀ = e₀) (he : e₁ * e = e) (hh : e₁ *ᵥ h = h) (hx : e₁ *ᵥ x = x) (hE : e₁ *ᵥ E = E)
    (hF : e₁ *ᵥ E' = E') : IsPrimrecBoundedIndex D₁.L c' e h x E E' P := by
  have s1 {y} (h : e *ᵥ y = y) : e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, he]
  have hProjFixesImage {y} (h : e *ᵥ y = y) : e₀ *ᵥ exceptionRateNNReal b v y = exceptionRateNNReal b v y := by rw [← r.mul_vec_eq_of_cm_fixed_torsion, h]
  have up {y} (h : e₁ *ᵥ y = y) (p : e₀ *ᵥ exceptionRateNNReal b v y = exceptionRateNNReal b v y) : e *ᵥ y = y :=
    t.transfer_injective_on_fixed (by rw [mulVec_mulVec, he]) h ((r.mul_vec_eq_of_cm_fixed_torsion y).trans p)
  have nz {y} (h : e *ᵥ y = y) (p : exceptionRateNNReal b v y = 0) : y = 0 := t.transfer_injective_on_fixed (s1 h) (mulVec_zero _) (p.trans transfer_zero2.symm)
  have s2 (a) : e₁ * (ad D₁.L ℚ_[l] a * e) = ad D₁.L ℚ_[l] a * e := by rw [← mul_assoc, t.dist_sq_le_of_segment hε, mul_assoc, he]
  have hProjFixesProduct (a) : e₁ * (e * a) = e * a := by rw [← mul_assoc, he]
  have e' : e₀ * ε = e₀ := ((isUnit_iff_isUnit_det _).2 (PureShimura2.L.killing_det_ne_zero D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← T.main_of_bounds.2.1, mul_assoc, ← lieCenter_transpose_killing hε, ← mul_assoc, ← transpose_mul, hIdem4])
  refine ⟨⟨t.eq_of_intertwines_on_fixed (hProjFixesProduct _) he (r.mul r) r T.main_of_bounds.1, matrix_map_injective v.κ ?_, fun a p => ⟨t.eq_of_intertwines_on_fixed (s2 a) (hProjFixesProduct _) ((ad_intertwines_transfer hε a).mul r) (r.mul (ad_intertwines_transfer hε a))
      (T.main_of_bounds.2.2 _ (hProjFixesImage p)).1, fun z => nz p ((T.main_of_bounds.2.2 _ (hProjFixesImage p)).2 ?_)⟩⟩, ⟨up hh T.mem.1, up hE T.mem.2.1, up hF T.mem.2.2.1,
      t.eq_of_intertwines_on_fixed (s2 _) (mul_zero _) ((ad_intertwines_transfer hε _).mul r) intertwines_zero (by rw [transfer_sub, r.mul_vec_eq_of_cm_fixed_torsion, T.mem.2.2.2.1]),
      fun z => T.mem.2.2.2.2.1 (z ▸ transfer_zero2), fun z => T.mem.2.2.2.2.2 (z ▸ transfer_zero2)⟩,
    ⟨(t.powAct hh le_rfl).isBounded_iff2 hε (boundedWeights_mono T.isBounded_iff2.1 le), (t.powAct hx le_rfl).isBounded_iff2 hε T.isBounded_iff2.2.1, t.mem_weightSpace_of_transfer hε hx T.isBounded_iff2.2.2.1, t.mem_weightSpace_of_transfer hε hE T.isBounded_iff2.2.2.2.1,
      t.mem_weightSpace_of_transfer hε hF T.isBounded_iff2.2.2.2.2⟩, fun y i k p m m' n => T.binaryValuation _ i k (hProjFixesImage p) (transfer_mem_weightSpace hε m) (transfer_mem_weightSpace hε m') (mt (nz p) n),
    fun n => t.mem_weightSpace_of_transfer hε hE (T.one n), fun n => ?_⟩
  · rw [mul_supported, mul_supported, killingMatrix_map, transpose_map]
    refine killing_self_adjoint_of_conj b hε fun σ => ?_
    by_cases n : On2 v F σ
    · obtain ⟨ρ, d, g⟩ := n
      exact ⟨e₀.map ρ, by rw [conj_mul_embed_eq_map b d g, r, mul_supported, map_eq_of_agree_on_entries b.rat.2.1 g], by rw [← killingMatrix_map ρ, ← transpose_map, ← mul_supported, ← mul_supported, T.main_of_bounds.2.1]⟩
    · exact ⟨0, by rw [t.idem_mul_eq_iff.1 he σ n, Matrix.zero_mul], by simp⟩
  · have := ((ad_intertwines_transfer hε a).mul r).wittVariables (z ▸ intertwines_zero)
    rwa [mul_assoc, e', zero_mul] at this
  · obtain ⟨a1, a2, a3, hActionBound, m, hExponentBound⟩ := T.two n
    exact ⟨up hx a1, t.mem_weightSpace_of_transfer hε hE a2, t.mem_weightSpace_of_transfer hε hF a3, t.transfer_injective_on_fixed (by rw [mulVec_mulVec, t.dist_sq_le_of_segment hε, ← mulVec_mulVec, hF]) hx
      (((ad_intertwines_transfer hε E).mul_vec_eq_of_cm_fixed_torsion E').trans hActionBound), m, fun y i p w n => hExponentBound _ i (hProjFixesImage p) (transfer_mem_weightSpace hε w) (mt (nz p) n)⟩
end PureShimura2.PadicLevelBounds.CellAssignment
