/- Reading edition
Weakens auxiliary coordinate hypotheses and uses Ackermann estimates to obtain a bounded
parameter controlling a family of conditions for pairs of period data.
-/

import P.PureShimura.L.LevelBoundAlgebraicAssembly
import P.SpecialPoints.E.EffectiveStabilizerBoundFramework

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 3000
namespace PureShimuraBounds2.EffectiveStabilizerBounds
open PureShimura2

theorem coordinate_witness_of_degree_data {S : Scheme2} {D : Datum2} {n R : ℕ} (h : uniformAuxiliaryCoordinateData S D n R) : boundedCoordinateWitness S D n R := by
  obtain ⟨c, l, r, z, hz, -⟩ := h
  refine ⟨c, l, r, z, fun D ι X M a b c d e f => ?_⟩
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := hz D ι X M a b c d e f
  exact ⟨⟨w, h1, h2⟩, fun Ξ hXi => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ hXi; ⟨s, 𝔇, h5⟩, h4⟩
theorem hNext2 {R : ℕ} (b : ScaleAtLeast65536 R) : (ack 6)^[T.affineLineGrading 8] R ≤ ack 8 R := by
  have t : ∀ c, (ack 6)^[c] R ≤ ack 7 (R + c) := fun c => by
    induction c with
    | zero => exact (lt_ack_right 7 R).le
    | succ c h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right 6 h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := R) (by unfold ScaleAtLeast65536 at b; omega)
  have p : T.affineLineGrading 8 ≤ 2 ^ r := le_trans (by norm_num [T.affineLineGrading]) (Nat.pow_le_pow_right two_pos (show 2700 ≤ r by unfold ScaleAtLeast65536 at b; omega))
  have q := @Nat.lt_two_pow_self r
  rw [ack_succ_succ]
  refine (t _).trans (ack_mono_right 7 (le_trans ?_ (ack_mono_left r (show 3 ≤ 7 + 1 by decide))))
  generalize T.affineLineGrading 8 = x at p
  show _ ≤ ack 3 r
  rw [ack_three, pow_add]; omega
theorem exists_bounded_pairedDomainWitness (ty : GeometricPointStabilizers.TorusDecompositionFacts) (el : GeometricPointStabilizers.uniformPointStabilizerBound) (approximate_nilpotent_ad_exp : E.ArithmeticElementsLiftToSiegel) (minLie : F.MinimalLieDomainProperties) (aut : Siegel2.F.domainAutomorphismProperties) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (up : GeometricPointStabilizers.ChartPointLiftsAlongMorphism) (coordForm : GeometricPointStabilizers.ModularFormSpaceAxioms)
    (fr : explicitStabilizerConstants) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (hMulBound7 : ∀ R, ack 8 R ≤ F R) {S : Scheme2} {D D' : Datum2} {R : ℕ} (cr : SubdataAndModularForms.hasBoundedRepresentationData D) (a : hzPrimeBound D R) (b : hzPrimeBound D' R)
    (exceptionRateNNReal : ∀ n R', R ≤ R' → D.n ≤ n → n ≤ R' → boundedCoordinateWitness S D n (F R')) :
    ∃ n ≤ F R, ∀ j R', R ≤ R' → j ≤ R' → existsBounded (hxPolar F R') (pairedDomainWitness D D' n j) := by
  let _ : T.Sc := ⟨ack 6, ack_mono_right 6, fun _ => le_rfl⟩
  let _ : T.HasSizeBound Datum2 := ⟨fun X => .boundedWitness (hzPrimeBound X)⟩
  have : X.hzPrimeBound := ⟨fun X R (h : ∃ r ≤ R, hzPrimeBound X r) => h.elim fun _ h => ⟨h.2.sz.1.trans h.1, fun i j k =>
    (Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 ((h.2.sz.2 i j k).trans h.1))⟩⟩
  have e : ∀ R', R ≤ R' → T.PortIndex (T.affineLineGrading 8) R' ≤ F R' := fun R' l => (hNext2 (le_trans a.hundred_le_lam l)).trans (hMulBound7 R')
  have i : ∀ x, x ≤ F x := fun x => (lt_ack_right 8 x).le.trans (hMulBound7 x)
  obtain ⟨c₁, l, h⟩ := (PadicLevelBounds.level_bound_algebraic_of_inputs ty (fun X => .boundedWitness (el X) fun R (h : ∃ r ≤ R, hzPrimeBound X r) => h.elim fun _ h =>
      h.2.uniform_point_stabilizer_bound.imp fun _ x => ⟨x.1.trans (h.1.trans (T.le_port_index _ _)), x.2⟩)
    (PadicLevelBounds.Ab.fixed_point_orbit_bound_of_degree cn up coordForm fun n s => ⟨n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2)), (fr n).2.2.2.2 s⟩) approximate_nilpotent_ad_exp minLie aut S
    D D' cr).exists_of_bound (R := R) ⟨⟨R, le_rfl, a⟩, R, le_rfl, b⟩
  obtain ⟨c, k, r, z, w⟩ := exceptionRateNNReal (max D.n c₁) (F R) (i R) (le_max_left _ _) (max_le (a.sz.1.trans (i R)) (le_trans l (e R le_rfl)))
  obtain ⟨n, l, h⟩ := (h c r z fun D ι Y M s k => w D ι Y M s (k.trans (le_max_right _ _))).exists_of_bound (R := R) ⟨⟨R, le_rfl, a⟩, R, le_rfl, b⟩
  refine ⟨n, le_trans l (e R le_rfl), fun j R' p q => ?_⟩
  have u := (i R').trans (i _)
  exact ((h j).exists_of_bound (R := F (F R')) ⟨⟨⟨⟨R, p.trans u, a⟩, R, p.trans u, b⟩, k.trans (g.mono (g.mono p))⟩, q.trans u⟩).imp fun c x =>
    ⟨le_trans x.1 ((e _ (p.trans u)).trans (Function.monotone_iterate_of_id_le i (by decide : 3 ≤ 99) R')), x.2⟩
end PureShimuraBounds2.EffectiveStabilizerBounds
