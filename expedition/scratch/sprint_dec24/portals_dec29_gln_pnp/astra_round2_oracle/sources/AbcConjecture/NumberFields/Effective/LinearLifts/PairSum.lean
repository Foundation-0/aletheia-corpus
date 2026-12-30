import AbcConjecture.NumberFields.Effective.LinearLifts.Statement

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory HCone

namespace PairSumOf

section Cone
variable {X : Type*} [MetricSpace X] [HCone X] [Hadamard X]

theorem inner_boxSum_left (x y : X) : ip x (x ⊞₂ y) = nrm x ^ 2 + ip x y := by
  rw [ip, nrm_box_sq, dist_box_self, ip]; ring

theorem dist_box_two (x y : X) : dist (x ⊞₂ y) ((2 : ℝ≥0) • x) ^ 2 = dist x y ^ 2 := by
  rw [dist_sq_eq, dist_sq_eq x y, nrm_box_sq, nrm_smul, coneInner_smul_right, coneInner_comm (x ⊞₂ y) x, inner_boxSum_left]
  push_cast; ring
end Cone

section Span
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} [W.IsDense] {Γ Δ : Type}

theorem prod_span {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') {a b : W.M.F} (ha : InInvariantPolarCone a) (hb : InInvariantPolarCone b)
    (hab : InInvariantPolarCone (a ⊞₂ b)) (fa : Fix Z a) (fb : Fix Z b) {x x' y y' : W.M.F}
    (hx : x ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b}) (hx' : x' ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hy : Fix Z' y) (hy' : Fix Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ ip (x ⊞₂ y) (x' ⊞₂ y') = ip x x' + ip y y' := by
  obtain ⟨B, hB, hB'⟩ := h.exists_blk
  have flat := flat_pair a b
  refine (N_prod (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.off hB') (hy'.off hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨inInvariantPolarCone_smul_box_smul ha hb hab (fun q hq => ⟨ha.inner_eq_zero_of_invariant (fa.onFin h.1) hq, hb.inner_eq_zero_of_invariant (fb.onFin h.1) hq⟩) c d,
    (cone_on B).1.box _ ((cone_on B).1.smul c _ (fa.on hB)) _ ((cone_on B).1.smul d _ (fb.on hB))⟩
end Span

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n j : ℕ} {η l : ℝ}

omit [Fact p.Prime] in
theorem unif_neg_pair {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} (h : Unif (pair E₁ E₂)) :
    Unif (pair (fun ω => -E₂ ω) (ln E₁ E₂ 0)) := by
  have := FiniteVariables.unif_equiv h
    { toFun := fun q => (-q.2, q.1), invFun := fun q => (q.2, -q.1),
      left_inv := fun q => by simp, right_inv := fun q => by simp }
  convert this using 1
  funext ω
  simp [ln, pair]

theorem unif_pairs {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} (h : Unif (pair E₁ E₂)) :
    Unif (pair E₂ (ln E₁ E₂ (-1))) ∧ Unif (pair (ln E₁ E₂ 0) (ln E₁ E₂ (-1))) := by
  obtain ⟨uB, u₂, ind⟩ := unif_pair_iff.1 (WindowTowerLifts.uniform_pair_linearForm h (-1))
  obtain ⟨uA, indA⟩ := ShiftOrder.shift u₂ ind.symm fun c => c
  have e : (fun ω => E₂ ω + ln E₁ E₂ (-1) ω) = ln E₁ E₂ 0 := funext fun ω => by simp [ln]
  rw [e] at uA indA
  exact ⟨unif_pair_iff.2 ⟨u₂, uB, ind.symm⟩, unif_pair_iff.2 ⟨uA, uB, indA⟩⟩

variable (T : Tower W n l η)

theorem box_lines (hj : j < n) (hle : ShiftLe (T.G j) (T.G (j + 1)))
    (hU : IsNormalPoint fun E => T.G (j + 1) E ⊞₂ T.G j E)
    (hUU : ShiftLe (fun E => T.G (j + 1) E ⊞₂ T.G j E) fun E => T.G (j + 1) E ⊞₂ T.G j E)
    {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} (hE : Unif (pair E₁ E₂)) (σ : ℤ) :
    line T j E₁ E₂ 0 ⊞₂ line T j E₁ E₂ (-1) =
      loNNReal η l • ((T.G (j + 1) (ln E₁ E₂ σ) ⊞₂ T.G j (ln E₁ E₂ σ)) ⊞₂ (T.G (j + 1) E₂ ⊞₂ T.G j E₂)) := by
  set U : (NameSampleSpace → ZMod (p ^ n)) → W.M.F := fun E => T.G (j + 1) E ⊞₂ T.G j E
  set A := ln E₁ E₂ 0
  set B := ln E₁ E₂ (-1)
  obtain ⟨hEB, hAB⟩ := unif_pairs hE
  obtain ⟨u₁, u₂, -⟩ := unif_pair_iff.1 hE
  obtain ⟨uA, uB, iAB⟩ := unif_pair_iff.1 hAB
  have h₀ : T.G (j + 1) A ⊞₂ T.G j E₂ = T.G (j + 1) A ⊞₂ T.G j B := by
    have := hle _ _ (unif_neg_pair hE)
    rw [T.G_neg j hj.le E₂ u₂] at this
    rw [box_comm, ← this, box_comm]
    congr 2
    funext ω
    simp [B, ln]; ring
  have h₁ : T.G (j + 1) B ⊞₂ T.G j E₂ = T.G (j + 1) B ⊞₂ T.G j A := by
    have := hle _ _ hEB
    rw [box_comm, ← this, box_comm]
    congr 2
    funext ω
    simp [A, ln]
  have h₂ := (N_prod_var iAB ((T.GIsNormalPoint (j + 1) hj).inN A uA) ((T.GIsNormalPoint j hj.le).inN A uA) (hU.inN A uA)
    ((T.GIsNormalPoint (j + 1) hj).eqv.fix uA) ((T.GIsNormalPoint j hj.le).eqv.fix uA) ((T.GIsNormalPoint j hj.le).eqv.fix uB)
    ((T.GIsNormalPoint (j + 1) hj).eqv.fix uB)).2.2
  have h₃ : U A ⊞₂ U B = U E₂ ⊞₂ U B := by
    rw [← hUU _ _ hEB]
    congr 2
    funext ω
    simp [A, ln]
  have step : ∀ t : ℤ, U (ln E₁ E₂ (t + 1)) ⊞₂ U E₂ = U (ln E₁ E₂ t) ⊞₂ U E₂ := fun t => by
    rw [← hUU _ _ (WindowTowerLifts.uniform_pair_linearForm hE t)]
    congr 2
    funext ω
    simp [ln]; ring
  have shift : ∀ m : ℤ, U (ln E₁ E₂ (σ + m)) ⊞₂ U E₂ = U (ln E₁ E₂ σ) ⊞₂ U E₂ := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [← add_assoc, step, ih]
    | pred m ih => rw [← ih, ← step, show σ + (-(m : ℤ) - 1) + 1 = σ + -(m : ℤ) by ring]
  have hσ := shift (-1 - σ)
  rw [add_sub_cancel] at hσ
  simp only [line, Double.lab, Double.Ga_one_eq_G_succ]
  rw [← smul_box, h₀, h₁, box_comm (T.G (j + 1) B), h₂, box_comm (T.G j B)]
  change loNNReal η l • (U A ⊞₂ U B) = loNNReal η l • (U (ln E₁ E₂ σ) ⊞₂ U E₂)
  rw [h₃, box_comm, hσ]
end Tower

end PairSumOf

theorem pairSumOf : PairSumOf := by
  unfold PairSumOf PairSum
  intro cons p _ _ Wb n j η l S E₁ E₂ σ hpar hfrom hj hE
  obtain ⟨hle, hU, hUU⟩ := cons S hpar hfrom hj
  obtain ⟨uL, u₂, iL⟩ := unif_pair_iff.1 (WindowTowerLifts.uniform_pair_linearForm hE σ)
  rw [PairSumOf.box_lines S.T hj hle hU hUU hE σ]
  simp only [line, Double.lab, Double.Ga_one_eq_G_succ]
  have hlo : 0 ≤ lo η l := by
    rw [lo]; nlinarith [hpar.η4, hpar.l2, hpar.η0]
  have hw : 0 ≤ wd η := by linarith [hpar.wd_le.1, hpar.η0]
  have hN : ((loNNReal η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ hlo
  have na := (S.T.G_nrm (j + 1) hj _ uL).1
  have nb := (S.T.G_nrm j hj.le _ uL).1
  have n₀ := (S.T.G_nrm j hj.le _ u₂).1
  have n₁ := (S.T.G_nrm (j + 1) hj _ u₂).1
  have dab : dist (S.T.G j (ln E₁ E₂ σ)) (S.T.G (j + 1) (ln E₁ E₂ σ)) ^ 2 = wd η := by
    simpa [boxConvexCombination] using (S.T.mix_nrm j hj 0 ⟨le_rfl, zero_le_one⟩ _ uL).2.2
  have d₀ : dist (S.T.G j E₂) (S.T.G (j + 1) E₂) ^ 2 = wd η := by
    simpa [boxConvexCombination] using (S.T.mix_nrm j hj 0 ⟨le_rfl, zero_le_one⟩ _ u₂).2.2
  have span := fun x x' y y' : S.W.M.F => PairSumOf.prod_span (x := x) (x' := x') (y := y) (y' := y') iL ((S.T.GIsNormalPoint (j + 1) hj).inN _ uL) ((S.T.GIsNormalPoint j hj.le).inN _ uL)
    (hU.inN _ uL) ((S.T.GIsNormalPoint (j + 1) hj).eqv.fix uL) ((S.T.GIsNormalPoint j hj.le).eqv.fix uL)
  have f₀ := (S.T.GIsNormalPoint j hj.le).eqv.fix u₂
  have fU := hU.eqv.fix u₂
  have hq : lineNorm η l j ^ 2 = lo η l ^ 2 * ((2 * j + 1) * wd η) := by
    rw [lineNorm, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [coneInner_smul_smul, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, PairSumOf.inner_boxSum_left,
      box_comm (S.T.G (j + 1) E₂), PairSumOf.inner_boxSum_left, ip, ip, hN, hq, na, nb, n₀, n₁, dist_comm, dab, d₀]
    push_cast
    ring
  · rw [smul_smul (2 : ℝ≥0) (loNNReal η l), mul_comm (2 : ℝ≥0), ← smul_smul, HCone.dist_smul, smul_box, mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((cone_fix E₂).1.smul 2 _ f₀)).1, PairSumOf.dist_box_two,
      box_comm (S.T.G (j + 1) E₂), PairSumOf.dist_box_two, hN, dist_comm, dab, d₀]
    ring
end AbcNumberFields.E.LiftsS
