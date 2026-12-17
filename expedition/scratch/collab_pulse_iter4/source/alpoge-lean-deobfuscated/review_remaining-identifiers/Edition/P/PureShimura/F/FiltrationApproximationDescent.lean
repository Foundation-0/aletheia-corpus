/- Reading edition
Characterizes congruence and filtration-approximation subgroups by entrywise bounds, and
shows an approximation property for a complex element descends to its p-adic lift with an
improved factor lᵐ.
-/

import P.PureShimura.G.GaloisConjugateProjectionLifts
import P.PureShimura.A.ArithmeticMonodromyReductionSteps

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.CellAssignment
open Matrix Polynomial
open L (harm)
open E (ComplexSubfield)
open SubdataAndModularForms (hMem8)

theorem additional_joint_input_proof {n l : ℕ} [Fact l.Prime] {x : Fin n → ℚ_[l]} {z : ℚ_[l]} {t : ℝ} {m : ℕ} (ht : t * l ^ m < l)
    (H : ∀ s, 0 ≤ s → (∀ i, ‖x i‖ ≤ s) → ‖z‖ ≤ t * s) {s : ℝ} (s0 : 0 ≤ s) (h : ∀ i, ‖x i‖ ≤ s) : ‖z‖ ≤ ((l : ℝ) ^ m)⁻¹ * s := by
  have hlPos : (0 : ℝ) < l := Nat.cast_pos.2 (Fact.out : l.Prime).pos
  by_cases e : x = 0
  · exact ((H 0 le_rfl fun i => by simp [e]).trans_eq (mul_zero t)).trans (by positivity)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 e
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (‖x ·‖) ⟨i, Finset.mem_univ i⟩
  have p : 0 < ‖x j‖ := (norm_pos_iff.2 hi).trans_le (hj i (Finset.mem_univ i))
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (z / x j) (-m)).2 (by
    rw [norm_div, zpow_add_one₀ hlPos.ne', _root_.zpow_neg, zpow_natCast, ← div_eq_inv_mul]
    exact ((div_le_iff₀ p).2 (H _ p.le fun i => hj i (Finset.mem_univ i))).trans_lt ((lt_div_iff₀ (by positivity)).2 ht))
  rw [norm_div, div_le_iff₀ p, _root_.zpow_neg, zpow_natCast] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h j) (by positivity))

section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] (v : Val K)
def PreservesFiltrationApprox (h : Vec2 n K) (r : ℝ) (g : SquareMatrix n K) : Prop :=
  ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → logT v s x → ∃ y ∈ lo L h i, logT v s y ∧ logT v (|r| * s) (g *ᵥ x - y)
variable {L v} {g : GL (Fin n) K} {h : Vec2 n K} {r : ℝ}
theorem mem_scaleStab_iff : g ∈ filtrationApproxSubgroup L v h r ↔ (RationalPeriodMap v 1 g.1 ∧ PreservesFiltrationApprox L v h r g.1) ∧ RationalPeriodMap v 1 g⁻¹.1 ∧ PreservesFiltrationApprox L v h r g⁻¹.1 := Submonoid.mem_units_iff _ _
theorem mem_congruence_iff : g ∈ congruenceSubgroup3 L v r ↔ g ∈ G L K ∧ (RationalPeriodMap v 1 g.1 ∧ RationalPeriodMap v |r| (g.1 - 1)) ∧ RationalPeriodMap v 1 g⁻¹.1 ∧ RationalPeriodMap v |r| (g⁻¹.1 - 1) :=
  Subgroup.mem_inf.trans (and_congr_right' (Submonoid.mem_units_iff _ _))
theorem vecBound_sub {a : Type} {x y : a → K} (p : logT v r x) (q : logT v r y) : logT v r (x - y) := by
  rw [sub_eq_add_neg]; exact logT.add p fun i => by simpa using q i
end

variable {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q)
section
variable {K : Type} [Field K] {v : Val K}
theorem matBound_ext {r : ℝ} (hrZeroCond : 0 ≤ r) {A : SquareMatrix D.n K} (h : RationalPeriodMap v r A) : RationalPeriodMap v r (b.ext K A) := fun i j => by
  rw [GaloisTransferData.ext, Matrix.sum_apply]
  refine nu_sum_le _ hrZeroCond fun k _ => ?_
  simpa only [one_mul, mul_one] using ((show RationalPeriodMap v 1 (height_mul2 K (b.O k * b.ι)) from fun _ _ => val_intCast_le_one v _).mul h one_pos.le hrZeroCond).mul
    (show RationalPeriodMap v 1 (height_mul2 K (b.X k)) from fun _ _ => val_intCast_le_one v _) (by positivity) one_pos.le i j
theorem ext_sub_one (A : SquareMatrix D.n K) : b.ext K A - 1 = b.ext K (A - 1) := by
  have := congrArg (Int.castRingHom K).mapMatrix b.one.1
  rw [map_one, map_sum] at this
  rw [← this, GaloisTransferData.ext, GaloisTransferData.ext, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, RingHom.mapMatrix_apply, mul_supported]; rfl
end

variable {l : ℕ} [Fact l.Prime] {v : Place2 l}
theorem approxFilt_lift_of_conj (hε : ε ∈ lieCenter D.L ℂ) {k : SquareMatrix D.n ℚ_[l]} {k₁ : SquareMatrix D₁.n ℚ_[l]}
    (e : ∀ σ : IsIntegralAutomorph, b.J'.map σ * k₁.map v.κ = k.map v.κ * b.J'.map σ) (one_le_I_two : RationalPeriodMap (padicVal l) 1 k₁) {h : Vec2 D₁.n ℚ_[l]} {h₀ : Vec2 D.n ℂ}
    (hc : ∀ σ : IsIntegralAutomorph, b.J'.map σ *ᵥ (v.κ ∘ h) = 0 ∨ ∃ ρ, v.IsProductDecomp ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ h) = ρ ∘ h₀) {r B : ℝ} {c m : ℕ}
    (f : PreservesFiltrationApprox D.L v.toVal h₀ r (k.map v.κ)) (z : residualTerm2 D₁.L c h) (hBNonneg : 0 ≤ B)
    (g : ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad D₁.L ℂ (v.κ ∘ h)}, RationalPeriodMap v.toVal B π ∧ ∀ i, ∀ y ∈ wt D₁.L (v.κ ∘ h) i,
      (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = 0))
    (N : B * (l ^ q.factorization l * (|r| * l ^ q.factorization l)) * l ^ m < l) : PreservesFiltrationApprox D₁.L (padicVal l) h ((l : ℝ) ^ m)⁻¹ k₁ := by
  intro i x hx s s0 lx
  obtain ⟨π, p1, p2, hPi⟩ := g {j | ¬ j ≤ i}
  rw [Algebra.adjoin_singleton_eq_range_aeval] at p1
  obtain ⟨p, p1⟩ := p1
  obtain ⟨π, rfl⟩ : ∃ π' : SquareMatrix D₁.n ℚ_[l], π'.map v.κ = π := ⟨_, by rw [aeval_map_ringHom3, scaleFilter]; exact p1⟩
  have l1 : (1 : ℝ) ≤ l ^ m := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)
  have A : logT (padicVal l) (((l : ℝ) ^ m)⁻¹ * s) (π *ᵥ k₁ *ᵥ x) := fun j => additional_joint_input_proof N (fun s s0 lx => by
    have : ∀ σ : IsIntegralAutomorph, ∃ y ∈ lo D.L (b.J'.map σ *ᵥ (v.κ ∘ h)) i, logT v.toVal (|r| * (l ^ q.factorization l * s))
        (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y) := fun σ => by
      have a1 := mulVec_mem_lowerFilt_of_intertwine (hom b hε σ _) (mulVec_mem_lo_of_intertwine v.κ hx)
      have a2 := (matBound_of_denominator_conj v b.quarterMin.2.1 b.rat.2.2.2.1 σ).mul_vec_eq_of_cm_fixed_torsion (vecBound_embed_iff.2 lx) (by positivity) s0
      generalize b.J'.map σ *ᵥ (v.κ ∘ x) = u at a1 a2
      rcases hc σ with c0 | ⟨ρ, d, c0⟩ <;> rw [c0] at a1 ⊢
      · refine ⟨_, mulVec_mem_lowerFilt_of_intertwine (A := k.map v.κ) (by simp [PureShimura2.L.ad_zero]) a1, fun j => ?_⟩
        rw [sub_self, Pi.zero_apply, map_zero]; positivity
      · obtain ⟨y, hyOne, -, y2⟩ := f i (ρ.symm ∘ u) (by simpa only [show ρ.symm ∘ ρ ∘ h₀ = h₀ from comp_symm_apply_vec ρ.symm h₀] using mulVec_mem_lo_of_intertwine ρ.symm a1) _
          (by positivity) ((vecBound_comp_compatible_iff (fixesField_symm d)).2 a2)
        exact ⟨_, mulVec_mem_lo_of_intertwine ρ hyOne, by simpa only [comp_sub2, modularAction, complex_invariant_mono d, comp_symm_apply_vec] using (vecBound_comp_compatible_iff d).2 y2⟩
    choose y hyOne y2 using this
    have E : v.κ ∘ (π *ᵥ k₁ *ᵥ x) = π.map v.κ *ᵥ ∑ σ ∈ b.s, b.J.map σ *ᵥ (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y σ) := by
      rw [modularAction, modularAction, eq_sum_galois_conjugates b (k₁.map v.κ *ᵥ _), mulVec_sum, mulVec_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mulVec_sub, mulVec_sub, weightSup_induction (π.map v.κ *ᵥ · = 0) (mulVec_zero _) (fun x y p q => by rw [mulVec_add, p, q, add_zero])
        (fun j a y m => (hPi j y m).2 (not_not.2 a)) (mulVec_mem_lowerFilt_of_intertwine (hom' b hε σ _) (hyOne σ)), sub_zero, mulVec_mulVec _ (b.J'.map σ), e,
        ← mulVec_mulVec]
    have := p2.mul_vec_eq_of_cm_fixed_torsion (x := ∑ σ ∈ b.s, b.J.map σ *ᵥ (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y σ)) (fun j => by
      rw [Finset.sum_apply]
      exact nu_sum_le _ (by positivity) fun σ _ => (matBound_of_denominator_conj v b.quarterMin.2.1 b.rat.2.2.1 σ).mul_vec_eq_of_cm_fixed_torsion (y2 σ) (by positivity) (by positivity) j)
      hBNonneg (by positivity : (0 : ℝ) ≤ l ^ q.factorization l * (|r| * (l ^ q.factorization l * s)))
    rw [← E] at this
    exact (vecBound_embed_iff.1 this j).trans_eq (by ring)) s0 lx
  refine ⟨k₁ *ᵥ x - π *ᵥ k₁ *ᵥ x, weight_induction_of_bounded z (fun y => y - π *ᵥ y ∈ lo D₁.L h i) (by simp) (fun x y p q => by
      simpa only [mulVec_add, add_sub_add_comm] using add_mem p q) (fun j _ y m => ?_) _,
    vecBound_sub (one_mul s ▸ one_le_I_two.mul_vec_eq_of_cm_fixed_torsion lx one_pos.le s0) fun j => (A j).trans (mul_le_of_le_one_left s0 (inv_le_one_of_one_le₀ l1)), ?_⟩
  · have := hPi j _ ((mem_weightSpace_map_iff v.κ).2 m)
    rw [← modularAction, ← valuation_pointX_nonneg_of_torsion v.κ] at this
    by_cases a : j ≤ i
    · rw [comp_injective4 _ (this.2 (not_not.2 a)), sub_zero]; exact mem_lowerFilt_of_weight_le a m
    · rw [comp_injective4 _ (this.1 a), sub_self]; exact zero_mem _
  · rwa [sub_sub_cancel, abs_of_nonneg (by positivity)]

theorem step_of_residuePowerLifting (hE : ResiduePowerLifting) : DeepCongruenceInPGroup := by
  intro c c₁
  obtain ⟨N, hN⟩ := good_reduction_bound_holds2 c₁
  refine ⟨N + 2, fun C C' hC => ⟨0, fun D D' i q s τ q₁ κ l m k hk p0 k₁ g₁ e₁ => ?_⟩⟩
  obtain ⟨-, -, hEq, -, -, num, hNum⟩ := κ.on l m
  rw [hEq]
  generalize κ.d l m = d at hNum
  have hε := s.proj2.1.fa.2.2.1
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ κ.b hε).1 ℚ_[l] (τ.v l).κ
  have t : IsCompatibleIdempotent κ.b (τ.v l) d.e₁ := ⟨hNum.on.1, fun σ n => (hNum.off σ n).1⟩
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have hrZeroCond := (τ.pl l m).2.2.2.1
  have ok : withinBounds κ.D₁.L (τ.v l).toVal c₁ (l.1 ^ q₁.factorization l) := ⟨d.ok.1.1, by
    rw [← killingMatrix_map (τ.v l).κ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_natCast (τ.v l).κ, ← map_mul, (τ.v l).nm]
    exact d.ok.1.2⟩
  have e1 {y} (h : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, d.cut.2.2.1]
  have H (k) (hk : k ∈ congruenceSubgroup3 D.L (padicVal l) (l.1 ^ (C * q₁.factorization l))⁻¹) (p0 : padicGLToComplex (τ.v l) k ∈ galoisStabilizer τ l) (k₁) (e : k₁ = (Φ ⟨k, hk.1⟩).1.1) :
      (RationalPeriodMap (padicVal l) 1 k₁ ∧ RationalPeriodMap (padicVal l) |((l.1 : ℝ) ^ (C * q₁.factorization l))⁻¹| (k₁ - 1)) ∧
      ∀ h ∈ [d.h, d.h'], PreservesFiltrationApprox κ.D₁.L (padicVal l) h ((l.1 : ℝ) ^ (τ.a l + C * q₁.factorization l))⁻¹ k₁ := by
    obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
    rw [← e] at a1 a2
    have one_le_I_two : RationalPeriodMap (padicVal l) 1 k₁ := a1 ▸ matBound_ext κ.b one_pos.le (mem_congruence_iff.1 hk).2.1.1
    refine ⟨⟨one_le_I_two, by rw [a1, ext_sub_one]; exact matBound_ext κ.b (abs_nonneg _) (mem_congruence_iff.1 hk).2.1.2⟩, fun h hCond => ?_⟩
    have z : residualTerm2 κ.D₁.L c₁ h := by
      rcases List.mem_pair.1 hCond with rfl | rfl
      exacts [d.ty.1.isBounded_iff2.1, d.ty.2]
    refine approxFilt_lift_of_conj κ.b hε a2 one_le_I_two (h₀ := τ.h) (fun σ => ?_) (mem_scaleStab_iff.1 p0.2).1.2 z (by positivity) (hN _ _ _ _ _ ok _ ((boundedWeights_map_iff _).2 z)
      (vecBound_embed_iff.2 (d.rowSchedule.1 h (by rcases List.mem_pair.1 hCond with rfl | rfl <;> simp)))) (lt_of_le_of_lt ?_ num)
    · rcases List.mem_pair.1 hCond with rfl | rfl
      · exact (t.cases (e1 d.ty.1.mem.1) σ).imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, hNum.on.2.2.1 ▸ b⟩
      · by_cases n : On2 (τ.v l) i.F σ
        · exact .inl (by rw [← t.on n, ← mulVec_mulVec, ← modularAction, d.cut.2.2.2.2, valuation_pointX_nonneg_of_torsion, mulVec_zero])
        · exact (hNum.off σ n).2.2.imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, b⟩
    · generalize q₁.factorization l = β
      rw [abs_of_pos hrZeroCond, show ((l.1 : ℝ) ^ β) ^ N * (l.1 ^ β * (τ.r l * l.1 ^ β)) * l.1 ^ (τ.a l + C * β) =
        τ.r l * l.1 ^ (τ.a l + (C + (N + 2)) * β) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)) hrZeroCond.le
  obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
  have hKOneEq : k₁ = (Φ ⟨k, hk.1⟩).1 := Units.ext (e₁.trans a1.symm)
  obtain ⟨u1, hU1Spec⟩ := H k hk p0 k₁.1 (by rw [hKOneEq])
  obtain ⟨invWitness, hInvSpec⟩ := H k⁻¹ (inv_mem hk) (map_inv (padicGLToComplex (τ.v l)) k ▸ inv_mem p0) k₁⁻¹.1
    (by rw [hKOneEq]; exact congrArg (·.1.1) (map_inv Φ ⟨k, hk.1⟩).symm)
  rw [← hKOneEq] at a2
  obtain ⟨⟨⟨baseMap, hInvariant⟩, pt⟩, -⟩ := p0
  replace hInvariant := fun σ : IsIntegralAutomorph => mem_centralizer_iff7.1 hInvariant _ ⟨σ, rfl⟩
  replace pt := fun a m => mem_stabilizer_iff3.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 pt a) m)
  have a3 : κ.b.J' * k₁.1.map (τ.v l).κ = (padicGLToComplex (τ.v l) k).1 * κ.b.J' := a2 (.refl ℂ)
  have c1 := (mem_G_iff.1 g₁).2 _ d.cut.1
  refine ⟨⟨⟨⟨mem_congruence_iff.2 ⟨g₁, u1, invWitness⟩, mem_centralizer_iff7.2 ?_⟩, mem_stabilizer_iff3.2 ?_⟩, mem_scaleStab_iff.2 ⟨⟨u1.1, hU1Spec _ (by simp)⟩, invWitness.1, hInvSpec _ (by simp)⟩⟩,
    mem_scaleStab_iff.2 ⟨⟨u1.1, hU1Spec _ (by simp)⟩, invWitness.1, hInvSpec _ (by simp)⟩⟩
  · rintro _ (rfl | rfl)
    · have := t.idem_mul_eq_of_proj_eq (A := d.e * k₁.1) (B := k₁.1 * d.e) (by
        rw [mul_supported, mul_supported, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hNum.on.2.1, a3, Matrix.mul_assoc, Matrix.mul_assoc, hNum.on.2.1, a3,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        exact congrArg (· * κ.b.J') (hInvariant (.refl ℂ)))
      rwa [← mul_assoc, ← mul_assoc, c1, mul_assoc k₁.1, d.cut.2.2.1] at this
    · refine matrix_map_injective (τ.v l).κ (matrix_eq_of_conj_proj_eq κ.b fun σ => ?_)
      have := mem_centralizer_singleton_iff2.1 ((s.proj2.1.ww.2.2.2.2.2.2.2 _ (map_mem_lieGroup2 (σ.symm : ℂ →+* ℂ) baseMap)).1 (mem_centralizer_singleton_iff2.2 (matrix_map_injective σ (by
        rw [mul_supported, mul_supported]; exact (map_symm_map4 σ (padicGLToComplex (τ.v l) k).1).symm ▸ hInvariant σ))) fun a m => mem_stabilizer_iff3.2 (comp_injective4 σ (by
        rw [modularAction]; exact (map_symm_map4 σ (padicGLToComplex (τ.v l) k).1).symm ▸ pt _ (conj_mem_degreeBlock σ m))))
      replace this : s.w.1.map σ * k.1.map (τ.v l).κ = k.1.map (τ.v l).κ * s.w.1.map σ := by
        rw [← map_symm_map4 σ (k.1.map _), ← mul_supported, ← mul_supported]; exact congrArg (Matrix.map · σ) this
      rw [mul_supported, mul_supported, ratLift_map_embed, ← Matrix.mul_assoc, ← Matrix.mul_assoc, up κ.b κ.saturation5.2.1, a2, Matrix.mul_assoc, Matrix.mul_assoc,
        up κ.b κ.saturation5.2.1, a2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this]
  · have e2 : d.e₁ *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := by rw [mulVec_sub, mulVec_mulVec, d.cut.2.2.1, d.cut.2.2.2.1]
    have hProjEq : κ.b.J' *ᵥ ((τ.v l).κ ∘ (d.x - d.e *ᵥ d.x)) = τ.x - i.e *ᵥ τ.x := by
      rw [comp_sub2, modularAction, mulVec_sub, mulVec_mulVec, hNum.on.2.1, ← mulVec_mulVec, hNum.on.2.2.2]
    have := t.idem_mulVec_eq_of_proj_eq (x := k₁.1 *ᵥ (d.x - d.e *ᵥ d.x)) (y := d.x - d.e *ᵥ d.x) (by
      rw [modularAction, mulVec_mulVec, a3, ← mulVec_mulVec, hProjEq]
      rcases τ.htPos2.mem.2.2.2.2 with h | h
      · exact pt _ (h ▸ s.proj2.1.mu.2.2.2.2.1)
      · rw [h, sub_self, mulVec_zero])
    rwa [mulVec_mulVec, c1, ← mulVec_mulVec, e2] at this
end PureShimura2.PadicLevelBounds.CellAssignment
