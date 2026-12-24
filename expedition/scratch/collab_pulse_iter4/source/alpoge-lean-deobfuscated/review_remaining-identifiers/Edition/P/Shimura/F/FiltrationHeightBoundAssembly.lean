/- Reading edition
Produces admissible bounded integer vectors of polynomial size in the level for reduced
points, then combines this estimate with chart inputs to derive the main counting
statement.
-/

import P.Shimura.T.TangentSpacesAndTranscendence
import P.Shimura.T.ThetaChartCovers
import P.Shimura.L.LocalHermitianChartCovers

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.N
open Matrix PureShimura2 MixedDatum
variable {g r : ℕ} {B : MixedDatum g}

theorem exists_bounded_filtration_vector (a : OptimalSubvarietyInputs) (b : LieAndAnalyticInputs) (P : IntGL B.E.n) {c : ℝ} (hc : 0 < c) : ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ (N : ℕ) (l : B.L r) p, 1 ≤ N →
    MixedShimura2.IsReducedMixedPoint c p.1 → B.E.IntegralChangeOfBasis P c (B.flipFirstBlock p) → IsAdmissibleExtension l p → SizeAtMost2 l N → ∃ v, GaussianFiltrationData l (C * N ^ (e + 2)) v := by
  obtain ⟨e, ms⟩ := a.l.projRealize g r c hc
  obtain ⟨C, hC2⟩ := b.exists_cell_projection_bound B.E P c hc
  have c1 : (1 : ℝ) ≤ 3 ^ e := one_le_pow₀ (by norm_num)
  refine ⟨3 ^ e + |C|, e, le_add_of_le_of_nonneg c1 (abs_nonneg C), fun N l p n1 h1 h2 h3 ⟨h4, N', h5, hNPrimeProp⟩ => ?_⟩
  obtain ⟨H, L, hHLCond, hHLAux, hHLSpec⟩ := ms _ _ N h1 h3.1 h4
  obtain ⟨v, v1, v2⟩ := hC2 _ _ N' h2 (negStep.torsionCompat_of_admissible h3.2) hNPrimeProp
  have hOneLeN : (1 : ℝ) ≤ N := Nat.one_le_cast.2 n1
  have y : ∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ (3 ^ e + |C|) * N ^ (e + 2) := fun z h =>
    le_trans (by exact_mod_cast h) (((pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ 3 * N by linarith) e).trans_eq
      (mul_pow _ _ _)).trans (mul_le_mul (le_add_of_nonneg_right (abs_nonneg C)) (pow_le_pow_right₀ hOneLeN le_self_add)
        (by positivity) (by positivity)))
  exact ⟨Sum.elim (fun x => H x.1 x.2.1 x.2.2) fun x => v x.1 x.2, Sum.rec (fun x => y _ (hHLCond _ _ _).1) fun x => (v1 _ _).trans
    (mul_le_mul ((le_abs_self C).trans (le_add_of_nonneg_left (by positivity))) ((pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.2 h5) 2).trans (pow_le_pow_right₀ hOneLeN le_add_self)) (by positivity) (by positivity)),
    (congrArg (Submodule.span ℂ <| Set.range ·) (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans hHLAux.symm,
    ⟨L, fun k i j => y _ (hHLCond k i j).2, hHLSpec⟩, N', hNPrimeProp.1, v2⟩

theorem main_counting_statement (a : OptimalSubvarietyInputs) (b : LieAndAnalyticInputs) (l1 : SpecialSubvarietyAxioms) (routing_lower_bound : SpecialLocalParametrization) : CountingGivesAnalyticCurve := fun g r B M δ κ β _ _ θ 𝒯 P 𝔠 c ε hM h3 hθ hc hε => by
  obtain ⟨C₁, e, c1, hd⟩ := exists_bounded_filtration_vector (r := r) a b P hc
  obtain ⟨n, _, 𝔊, g1, g2⟩ := exists_cover2 (g := g) (r := r) a.G.chart2 a.G.analyticOnNhd_of_differentiableOn hM hc
  obtain ⟨n', _, targetSet2, hStepCond, hFinalProp⟩ := exists_finite_chart_cover_of_set b.aut b.relfinrank_bounds_of_orbit_card hM b.slice b.rowSchedule b.hSliceRank h3 hθ 𝔠
  obtain ⟨m, hm⟩ : ∃ m, ∀ U (T : Siegel2.CoordinateFamily (g + r)), MixedShimura2.exists_lift_embedding U T < m ∧ MixedShimura2.periodGraphPairRank U T < m := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  obtain ⟨C, hC⟩ := SubringCounting.embedInterval (fun i : (n × n') × Fin m × Fin m => left_independent_input_proof (β := β) (δ := δ) a b (covered b.aut b.relfinrank_bounds_of_orbit_card (g1 i.1.1) (hStepCond i.1.2) hc)
    hc (show 0 < ε / (e + 2 : ℕ) by positivity) (i.2.1, i.2.2)) (targetSet2 := {q | IntegralChangeOfBasis P 𝔠 c q.1}) fun q h =>
      let ⟨i, u⟩ := g2 _ h.1
      let ⟨j, w⟩ := hFinalProp _ h.2.1
      ⟨((i, j), ⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), ⟨u, w, h.1⟩, rfl⟩
  refine ⟨C * C₁ ^ (ε / (e + 2 : ℕ)), fun N F l f n1 hf hF hcard => ?_⟩
  obtain ⟨_, hp, p', hp', Y, v, q, x, d, r1, r2, hImageEq, rfl, hAuxProp, hRAux, hGrowth, hCoordEq⟩ := hC ⟨f, hf⟩ (C₁ * N ^ (e + 2)) F l
    (one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ (Nat.one_le_cast.2 n1))) (fun p m =>
      let ⟨u1, hLeMul3, hEvalIff2, u4⟩ := hF p m
      ⟨u1, u4, u1.1, hLeMul3, hd N _ p n1 u1.1 u1.2.2 hLeMul3 hEvalIff2⟩) (by
      rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        mul_div_cancel₀ _ (by positivity), ← mul_assoc])
  obtain ⟨t1, t2⟩ := slice_and_transcendence_of_curve a b l1 routing_lower_bound r1 r2 hImageEq hAuxProp hRAux hGrowth fun t m => (hCoordEq t m).2
  exact ⟨_, hp, p', hp', ((((l1 g r B).2 _ _).1 (hF p' hp').2.1).2 _).2 (((((l1 g r B).2 _ _).1 r2).2 _).1 t1), x, hImageEq, rfl,
    fun t m => (hCoordEq t m).1, t2⟩

end MixedShimura3.N
