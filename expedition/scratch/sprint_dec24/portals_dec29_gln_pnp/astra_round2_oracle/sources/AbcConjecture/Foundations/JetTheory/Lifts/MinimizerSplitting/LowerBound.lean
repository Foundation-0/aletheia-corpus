module

public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.UpperBound
public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.IndependentCopies

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MinimizerSplitting
open HCone

variable {K : Type} [Field K] [Infinite K]

section Sums
variable {M : FiniteLengthSystem.{0} K} {hM : M.mass = 1} {L : CurveLat M hM} {u : ℕ → Fil L.S} {R D : ℝ}

theorem inRange_zero {S : Type*} [RkLat S] : InRange (0 : Fil S) 0 :=
  ⟨Fil.const_step_of_le neg_zero.le, fun _ ha => Fil.const_step_of_lt ha⟩

theorem curveFiber_zero (L : CurveLat M hM) (s : K) : L.evF s 0 = 0 := by simpa using L.evalFil_smul s 0 0

theorem curveDegree_zero (L : CurveLat M hM) : L.dgF 0 = 0 := by simpa using L.degreeFil_smul 0 0

theorem boxSum_bounds (hR : 0 ≤ R) (hu : ∀ l, InRange (u l) R ∧ L.dgF (u l) ≠ ∞ ∧ (L.dgF (u l)).toReal ≤ D) (k : ℕ) :
    InRange (boxSum u k) (k * R) ∧ L.dgF (boxSum u k) ≠ ∞ ∧ (L.dgF (boxSum u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [boxSum, curveDegree_zero] using inRange_zero
  | succ k ih =>
    have hkR : 0 ≤ k * R := by positivity
    have dg := degree_box_ne_top_and_le (R := k * R + R) (ih.1.mono (by linarith)) ((hu k).1.mono (by linarith)) ih.2.1
      (hu k).2.1
    rw [boxSum, Nat.cast_succ, add_one_mul, add_one_mul]
    exact ⟨ih.1.box (hu k).1, dg.1, dg.2.trans (add_le_add ih.2.2 (hu k).2.2)⟩

variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}

theorem rootMeanSquare_dist_fiber_boxSum_le (hν : Spread ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, InRange (u l) R ∧ L.dgF (u l) ≠ ∞ ∧ (L.dgF (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    rootMeanSquare (fun i => dist (L.evF (ν i) (boxSum u k)) (boxSum (fun l => L.evF (ν i) (u l)) k)) ≤ k * ε := by
  induction k with
  | zero => simp [boxSum, curveFiber_zero, rootMeanSquare]
  | succ k ih =>
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (hu 0).2.2
    obtain ⟨range, fin, dg⟩ := boxSum_bounds hR hu k
    have step := rootMeanSquare_dist_fiber_box_le (R := N * R) (ε := ε) hν (by positivity) (range.mono (by gcongr; linarith))
      ((hu k).1.mono (le_mul_of_one_le_left hR (by linarith [k.cast_nonneg (α := ℝ)]))) fin (hu k).2.1 hε₀ <| by
        have : (L.dgF (boxSum u k)).toReal + (L.dgF (u k)).toReal ≤ N * D := by nlinarith [(hu k).2.2]
        calc _ ≤ 2 * (π * (2 * (N * R) * (N * D))) := by gcongr
          _ = 4 * π * N ^ 2 * R * D := by ring
          _ ≤ ε ^ 2 := hε
    refine ((rootMeanSquare_mono (fun _ => dist_nonneg) fun i => ?_).trans (rootMeanSquare_add_le _ _)).trans
      ((add_le_add step (ih (by omega))).trans_eq (by push_cast; ring))
    refine (dist_triangle _ (L.evF (ν i) (boxSum u k) ⊞₂ L.evF (ν i) (u k)) _).trans (add_le_add le_rfl ?_)
    simpa [boxSum] using dist_box (L.evF (ν i) (boxSum u k)) (L.evF (ν i) (u k))
      (boxSum (fun l => L.evF (ν i) (u l)) k) (L.evF (ν i) (u k))

theorem mean_curves_degree_and_fibers (hν : Spread ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, InRange (u l) R ∧ L.dgF (u l) ≠ ∞ ∧ (L.dgF (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) : L.dgF (sN u N) ≠ ∞ ∧ (L.dgF (sN u N)).toReal ≤ D ∧
    rootMeanSquare (fun i => dist (L.evF (ν i) (sN u N)) (sN (fun l => L.evF (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, fin, dg⟩ := boxSum_bounds hR hu N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [sN, L.degreeFil_smul, L.evalFil_smul, HCone.dist_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
    NNReal.coe_natCast]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top fin, (inv_mul_le_iff₀ hN').2 dg, ?_⟩
  rw [rootMeanSquare_const_mul (by positivity), inv_mul_le_iff₀ hN']
  exact rootMeanSquare_dist_fiber_boxSum_le hν hπ hR hu hε₀ hε le_rfl
end Sums

variable {W : LeveledPartitionPartyModel K}

theorem exists_act (L : CurveLat W.M W.mass) (g : Ren) : ∃ Ψ : Fil L.S → Fil L.S,
    (∀ ζ s, L.evF s (Ψ ζ) = g • L.evF s ζ) ∧ (∀ ζ, L.dgF (Ψ ζ) ≤ L.dgF ζ) ∧ (∀ ζ R, InRange ζ R → InRange (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : Fil L.S), 0 ≤ ϑ →
      L.IsMin ν ϑ z ζ → L.IsMin ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, h⟩ := L.exists_pushforward_curve (W.act.hom g) (W.act.hom g⁻¹) (W.act_length g) (W.act_length g⁻¹) fun A => by
    rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, h⟩

variable [W.IsDense] {Γ Δ : Type} {E : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ}

omit [Infinite K] in
theorem dist_mean_copies_sq_le {Wv : ℕ → NameSampleSpace → Γ} {g : ℕ → Ren} (h : IsIidOver Z Wv g) (hi : Indep (Wv 0) Z) {x z : W.M.F}
    (hN : InInvariantPolarCone x) (hx : Fix (Wv 0) x) (hz : Fix Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (sN (fun l => g l • (x ⊞₂ z)) N) z ^ 2 ≤ nrm (x ⊞₂ z) ^ 2 / N := by
  have fix : Fix (pair Z (Wv 0)) (x ⊞₂ z) :=
    fix_box (hx.mono fun _ _ e => congrArg Prod.snd e) (hz.mono fun _ _ e => congrArg Prod.fst e)
  have mean := (mean_var h fix).1 N hN₀
  rwa [proj_box_eq_of_indep hi (fun _ _ e => e) hN hx hz, proj_eq_self_of_fix hz] at mean

theorem below [Fintype Γ] (L : CurveLat W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x xc z : ι → W.M.F} {ξ : Fil L.S} (hν : Spread ν π) (hπ : 0 ≤ π) (hϑ : 0 ≤ ϑ) (hR : 0 ≤ R)
    (hE : Unif E) (hi : Indep E Z) (hx : ∀ i, InInvariantPolarCone (x i) ∧ Fix E (x i) ∧ dist (xc i) (x i) ≤ τ) (hz : ∀ i, Fix Z (z i))
    (hA : ∀ i, nrm (xc i ⊞₂ z i) ≤ A) (h : L.IsMin ν ϑ (fun i => xc i ⊞₂ z i) ξ) (hξ : InRange ξ R) {N : ℕ}
    (hN : 0 < N) (hκ₀ : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.dgF ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.dgF ζ ≠ ∞ ∧
      L.PenalizedMeanSquareDistance ν ϑ z ζ ≤ L.PenalizedMeanSquareDistance ν ϑ (fun i => xc i ⊞₂ z i) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨Wv, g, rfl, iid⟩ := exists_iid hE hi
  choose Ψ ev dg range _ using fun l => exists_act L (g l)
  obtain ⟨fin, dgN, fib⟩ := mean_curves_degree_and_fibers (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  have unclip : ∀ i, dist (x i ⊞₂ z i) (xc i ⊞₂ z i) ≤ τ := fun i =>
    (dist_box _ _ _ _).trans (by simpa [dist_comm] using (hx i).2.2)
  refine ⟨_, fin, ?_⟩
  have tri : gap L ν z (sN (fun l => Ψ l ξ) N) ≤ gap L ν (fun i => xc i ⊞₂ z i) ξ + (τ + κ + ε) := by
    refine (rootMeanSquare_le_add (add_nonneg hτ hκ₀) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right fib _) _)
    have long : nrm (x i ⊞₂ z i) ≤ A + τ := by linarith [nrm_le_add (x i ⊞₂ z i) (xc i ⊞₂ z i), unclip i, hA i]
    have labels : dist (sN (fun l => g l • (x i ⊞₂ z i)) N) (z i) ≤ κ := by
      refine (abs_le_of_sq_le_sq' ((dist_mean_copies_sq_le iid hi (hx i).1 (hx i).2.1 (hz i) hN).trans (le_trans ?_ hκ)) hκ₀).2
      gcongr
      exact nrm_nonneg _
    have fibres : dist (sN (fun l => g l • (x i ⊞₂ z i)) N) (sN (fun l => L.evF (ν i) (Ψ l ξ)) N) ≤
        τ + dist (xc i ⊞₂ z i) (L.evF (ν i) ξ) := lipschitz_dist_sN_le_of_dist_le _ _ _ (by positivity) fun l _ => by
      rw [ev, _root_.dist_smul]
      linarith [dist_triangle (x i ⊞₂ z i) (xc i ⊞₂ z i) (L.evF (ν i) ξ), unclip i]
    beta_reduce
    linarith [dist_triangle4_left (sN (fun l => g l • (x i ⊞₂ z i)) N) (sN (fun l => L.evF (ν i) (Ψ l ξ)) N) (z i)
      (L.evF (ν i) (sN (fun l => Ψ l ξ) N)), dist_comm (L.evF (ν i) (sN (fun l => Ψ l ξ) N))
      (sN (fun l => L.evF (ν i) (Ψ l ξ)) N)]
  have sq := pow_le_pow_left₀ (rootMeanSquare_nonneg _) tri 2
  have cross := mul_le_mul_of_nonneg_right (min_le h hϑ hA).1 (show 0 ≤ τ + κ + ε by positivity)
  have dgϑ := mul_le_mul_of_nonneg_left dgN hϑ
  rw [energy_eq_gap_sq_add_degree, energy_eq_gap_sq_add_degree]
  linarith

end AbcFoundations.JetTheory.MinimizerSplitting
