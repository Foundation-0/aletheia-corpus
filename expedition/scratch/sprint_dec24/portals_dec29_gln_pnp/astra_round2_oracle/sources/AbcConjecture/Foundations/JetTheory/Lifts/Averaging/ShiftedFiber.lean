module

public import AbcConjecture.Foundations.JetTheory.Lifts.Averaging.FiberAtSix

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Lift
open HCone

section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
theorem entropy_coordinateRestriction : H (CoordinateRestriction₂ B.I) = Real.log q + Real.log q' := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  have unif := B.unif h h'
  rw [← le_antisymm (H_mono (uniform_coordinateRestriction _).1 (B.funOf_coordinateRestriction₃ h h').1) (H_mono unif.1 (B.funOf_coordinateRestriction₃ h h').2), unif.H,
    Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (NeZero.ne _) (NeZero.ne _)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense]
theorem shadow_eq_fixedProj (hp : 7 ≤ p) (θ : ℝ≥0) {z : W.M.F} (hz : Fix (pair B.X B.Y) z) : cQ θ B z =
    prZ (CoordinateRestriction₂ B.I) (hZ p (fun v => (n3 v : ℤ)) (fun v => B.g (n3 v) • z) 6 ⊞₂ θ • negCoordinateFiltration W B.I) := by
  have label : ∀ v, Fix (CoordinateRestriction₂ B.I) (B.g v • z) := fun v =>
    ((hz.mono (B.funOf_coordinateRestriction₃ h h').1).smul (B.g v)).mono fun ω ω' e => (B.ren v).inv.2 ω ω' e
  have fix : Fix (CoordinateRestriction₂ B.I) (hZ p (fun v => (n3 v : ℤ)) (fun v => B.g (n3 v) • z) 6) := fun g hg => by
    rw [smul_integerNodeFiber (threeNodes_injective_algebraicClosure hp)]
    exact congrArg (hZ p _ · 6) (funext fun v => label _ g hg)
  rw [cQ, cut_eq (B := Blk.names B.I) (T := CoordinateRestriction₂ B.I) rfl fix, Blk.neg, Blk.names, one_smul]
end Shadow

theorem norm_fixedProj_le {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ : Type} (Z : NameSampleSpace → Γ) (u : W.M.F) :
    nrm (prZ Z u) ≤ nrm u := by
  have cc := (cone_fix (X := W.M.F) Z).1.cconv (cone_fix Z).2
  have := (Hadamard.proj_lip cc).dist_le_mul u 0
  rwa [Hadamard.proj_eq_self cc (cone_fix Z).1.zero, NNReal.coe_one, one_mul] at this

theorem thetaNNReal_le_two_mul {s : Sc} (h : 0 ≤ s.lam) : (thetaNNReal s.eta s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ s.eta := sq_nonneg _
  rw [thetaNNReal, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by positivity)

variable {A : Arith} {d : Degree A} {C : ℝ} {C₀ : ℕ}

theorem op_six_neg (hA : HeightLaws d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in adm,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset Name) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (CoordinateRestriction₂ I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      nrm w ≤ ∑ v, nrm (y v) + 2 * s.lam * √(H (CoordinateRestriction₂ I)) + 8 ∧
      Most (s.ti c) fun p : PrimeWindow₂ C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFiltration p.1 w) (hZ (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (n3 v : ℤ)) yb 6 ⊞₂
          θ • negCoordinateFiltration (A.res p.1) I) ≤ ∑ v, dist (A.reduceFiltration p.1 (y v)) (yb v) + 15 := by
  obtain ⟨C₁, six⟩ := op_six hA h₀ (c + 3)
  obtain ⟨C₂, neg⟩ := exists_isRat_near_negCoordinateFiltration hA (c + 3)
  obtain ⟨C₃, box⟩ := op_box hA h₀ (c + 3)
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, ?_⟩
  filter_upwards [six, neg, box, ev_lam_ge 18, ev_lam 1 2, ev_J 2 m, ev_J_ge 2, eventually_mul_pow_mul_tinyError_le 2 1 (c + 1), eventually_mul_pow_mul_tinyError_le 2 0 c,
    eventually_error_pos_antitone] with s six neg box hl tl hm hJ small₁ small₂ ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  have h1 : 1 ≤ s.lam := by linarith
  have pw : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have τ1 : ∀ a, s.ti a ≤ 1 := fun a => by simpa [Sc.ti] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have JJ : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul hJ hJ (by norm_num) (by linarith)]
  obtain ⟨h, rat, nrmh, nearh⟩ := six y R D hy (hR.trans (pw (by omega))) hD
  obtain ⟨n₀, rat₀, near₀⟩ := neg I hI
  have ratθ : IsRat d (θ • n₀) (2 * s.lam * s.t ^ 2) (2 * s.lam ^ m) := by
    refine (rat₀.smul hA θ).mono (by gcongr) ?_
    calc θ * s.lam ^ C₂ ≤ 2 * s.lam * s.lam ^ C₂ := by gcongr
      _ = 2 * s.lam ^ (C₂ + 1) := by ring
      _ ≤ 2 * s.lam ^ m := by gcongr; omega
  have nearθ : dist (θ • n₀) (θ • negCoordinateFiltration A.toLeveledPartitionPartyModel I) ≤ 1 := by
    rw [HCone.dist_smul]
    rw [pow_one] at small₁
    exact le_trans (by gcongr) (small₁.trans (τ1 _))
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₃ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨pw (by omega), pw (by omega), by positivity⟩
  obtain ⟨w, ratw, nearw, nearwP⟩ := box h (θ • n₀) _ _ _ _ rat ratθ
    (by linarith [step c, pw (show c + 1 ≤ c + 3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, pw (show 2 + 1 ≤ c + 3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, ratw.mono (by linarith) (by linarith [step m]), ?_, (nearh.and nearwP).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have nneg : nrm (negCoordinateFiltration A.toLeveledPartitionPartyModel I) = √(H (CoordinateRestriction₂ I)) := by
      rw [← (subGaussian_negCoordinateFiltration (W := A.toLeveledPartitionPartyModel) I).2, Real.sqrt_sq (nrm_nonneg _)]
    have nθ : nrm (θ • negCoordinateFiltration A.toLeveledPartitionPartyModel I) ≤ 2 * s.lam * √(H (CoordinateRestriction₂ I)) := by
      rw [nrm_smul, nneg]
      gcongr
    have := dist_box h (θ • n₀) 0 0
    rw [box_zero] at this
    unfold nrm at nrmh nθ ⊢
    linarith [dist_triangle w (h ⊞₂ θ • n₀) 0, dist_triangle (θ • n₀) (θ • negCoordinateFiltration A.toLeveledPartitionPartyModel I) 0, τ1 (c + 3)]
  · rw [pow_zero, mul_one] at small₂
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  · have h₃ := (lipschitz_dist_reduction_le p.1 _ _).trans nearθ
    rw [Arith.reduceFil_smul p.1 θ (negCoordinateFiltration _ I), reduction_negCoordinateFiltration] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((dist_box _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [τ1 (c + 3)]

end AbcFoundations.JetTheory.Lift
