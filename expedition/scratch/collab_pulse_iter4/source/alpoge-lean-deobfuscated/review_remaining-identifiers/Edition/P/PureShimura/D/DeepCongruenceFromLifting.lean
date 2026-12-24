/- Reading edition
Combines an auxiliary uniform bound with residue-power lifting to prove the deep
congruence statement in p-groups, choosing the depth N + 2 from the auxiliary bound.
-/

import P.PureShimura.F.FiltrationApproximationDescent
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.CellAssignment
open Matrix Polynomial
open L (harm)
open E (ComplexSubfield)
open SubdataAndModularForms (hMem8)
section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] (v : Val K)
variable {L v} {g : GL (Fin n) K} {h : Vec2 n K} {r : ℝ}
end
variable {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q)
section
variable {K : Type} [Field K] {v : Val K}
end
variable {l : ℕ} [Fact l.Prime] {v : Place2 l}
theorem deep_congruence_of_lifting [PureShimuraBounds2.T.Sc] (intervalGrading : T.GoodReductionBound2) (hE : ResiduePowerLifting) : PureShimura2.PadicLevelBounds.T.DeepCongruenceInPGroup := by
  intro c c₁
  obtain ⟨N, hN⟩ := intervalGrading c₁
  refine ⟨N + 2, fun C C' hC => ⟨0, fun D D' i q s τ q₁ κ l m k hk p0 k₁ g₁ e₁ => ?_⟩⟩
  obtain ⟨-, -, hEq, -, -, num, hNum⟩ := κ.on l m
  rw [hEq]
  generalize κ.d l m = d at hNum
  have hε := s.proj2.1.fa.2.2.1
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ κ.b hε).1 ℚ_[l] (τ.v l).κ
  have t : IsCompatibleIdempotent κ.b (τ.v l) d.e₁ := ⟨hNum.on.1, fun σ n => (hNum.off σ n).1⟩
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have hChartBound := (τ.pl l m).2.2.2.1
  have ok : withinBounds κ.D₁.L (τ.v l).toVal c₁ (l.1 ^ q₁.factorization l) := ⟨d.ok.1.1, by
    rw [← killingMatrix_map (τ.v l).κ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_natCast (τ.v l).κ, ← map_mul, (τ.v l).nm]
    exact d.ok.1.2⟩
  have e1 {y} (h : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, d.cut.2.2.1]
  have H (k) (hk : k ∈ congruenceSubgroup3 D.L (padicVal l) (l.1 ^ (C * q₁.factorization l))⁻¹) (p0 : padicGLToComplex (τ.v l) k ∈ galoisStabilizer τ l) (k₁) (e : k₁ = (Φ ⟨k, hk.1⟩).1.1) :
      (RationalPeriodMap (padicVal l) 1 k₁ ∧ RationalPeriodMap (padicVal l) |((l.1 : ℝ) ^ (C * q₁.factorization l))⁻¹| (k₁ - 1)) ∧
      ∀ h ∈ [d.h, d.h'], PreservesFiltrationApprox κ.D₁.L (padicVal l) h ((l.1 : ℝ) ^ (τ.a l + C * q₁.factorization l))⁻¹ k₁ := by
    obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
    rw [← e] at a1 a2
    have hThetaLevelOne : RationalPeriodMap (padicVal l) 1 k₁ := a1 ▸ matBound_ext κ.b one_pos.le (mem_congruence_iff.1 hk).2.1.1
    refine ⟨⟨hThetaLevelOne, by rw [a1, ext_sub_one]; exact matBound_ext κ.b (abs_nonneg _) (mem_congruence_iff.1 hk).2.1.2⟩, fun h hCond => ?_⟩
    have z : residualTerm2 κ.D₁.L c₁ h := by
      rcases List.mem_pair.1 hCond with rfl | rfl
      exacts [d.ty.1.isBounded_iff2.1, d.ty.2]
    refine approxFilt_lift_of_conj κ.b hε a2 hThetaLevelOne (h₀ := τ.h) (fun σ => ?_) (mem_scaleStab_iff.1 p0.2).1.2 z (by positivity) (hN _ _ _ _ _ ok _ ((boundedWeights_map_iff _).2 z)
      (vecBound_embed_iff.2 (d.rowSchedule.1 h (by rcases List.mem_pair.1 hCond with rfl | rfl <;> simp)))) (lt_of_le_of_lt ?_ num)
    · rcases List.mem_pair.1 hCond with rfl | rfl
      · exact (t.cases (e1 d.ty.1.mem.1) σ).imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, hNum.on.2.2.1 ▸ b⟩
      · by_cases n : On2 (τ.v l) i.F σ
        · exact .inl (by rw [← t.on n, ← mulVec_mulVec, ← modularAction, d.cut.2.2.2.2, valuation_pointX_nonneg_of_torsion, mulVec_zero])
        · exact (hNum.off σ n).2.2.imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, b⟩
    · generalize q₁.factorization l = β
      rw [abs_of_pos hChartBound, show ((l.1 : ℝ) ^ β) ^ N * (l.1 ^ β * (τ.r l * l.1 ^ β)) * l.1 ^ (τ.a l + C * β) =
        τ.r l * l.1 ^ (τ.a l + (C + (N + 2)) * β) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)) hChartBound.le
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
