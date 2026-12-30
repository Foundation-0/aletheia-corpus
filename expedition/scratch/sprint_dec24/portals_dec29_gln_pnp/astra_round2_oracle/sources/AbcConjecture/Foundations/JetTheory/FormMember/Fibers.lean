module

public import AbcConjecture.Foundations.JetTheory.BandCurves
public import AbcConjecture.Foundations.JetTheory.Order

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime]

abbrev ResData (p : ℕ) [Fact p.Prime] := LeveledPartitionPartyModel (AlgebraicClosure (ZMod p))

namespace FormMemberDigits
variable {M : FiniteLengthSystem.{0} (Kb p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

private theorem invFun_rat (v : OnePoint (ZMod p)) : Function.invFun (rat (K := Kb p) p) (rat p v) = v :=
  Function.leftInverse_invFun (rat p).injective v

theorem dist_rationalNodeFiber_le (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (hR p N z s) (hR p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  simpa only [hR, Finset.sum_map, invFun_rat] using hInf_lip p (N.map (rat p))
    (fun v => z (Function.invFun (rat p) v)) (fun v => z' (Function.invFun (rat p) v)) (rat p s)

theorem rationalNodeFiber_congr (h : ∀ v ∈ N, z v = z' v) (s) : hR p N z s = hR p N z' s :=
  dist_le_zero.1 ((dist_rationalNodeFiber_le N z z' s).trans_eq (Finset.sum_eq_zero fun v hv => by rw [h v hv, dist_self]))

theorem rationalNodeFiber_box_smul_level₂ {n n' : M.F} (hn : Fil.Opp n n') (hk : ∀ v ∈ N, Fil.Keeps n n' (z v)) (c : ℝ≥0) (s) :
    hR p N (fun v => z v ⊞₂ c • n) s = hR p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have keeps : ∀ v ∈ N.map (rat (K := Kb p) p), Fil.Keeps n n' (z (Function.invFun (rat p) v)) := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
    rw [invFun_rat]
    exact hk u hu
  simpa only [hR, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    hInf_keep p _ _ (rat p s) hn keeps fun _ => c
end FormMemberDigits
open FormMemberDigits

variable {W : ResData p}
theorem smul_rationalNodeFiber (g : Ren) (N) (z : OnePoint (ZMod p) → W.M.F) (s) : g • hR p N z s = hR p N (fun v => g • z v) s :=
  (hInf_hom p _ _ _ (W.act.hom g) (W.act_length g Unit)).symm
theorem fibCone_fixed (S : Set Ren) : FibCone {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(cone_fixed S).1, (cone_fixed S).2, fun N z s hz g hg => by
    rw [smul_rationalNodeFiber]
    exact rationalNodeFiber_congr N (fun v hv => hz v hv g hg) s⟩
theorem fibCone_fix {Γ : Type} (Z : NameSampleSpace → Γ) : FibCone {y : W.M.F | Fix Z y} := fibCone_fixed {g | variableMap₂ g Z = Z}
theorem rationalNodeFiber_box_smul_FZ [W.IsDense] {Γ Δ : Type} [Fintype Γ] {T : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hT : Unif T) (h : Indep T Z) (N)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, Fix Z (y v)) (c : ℝ≥0) (s) :
    hR p N (fun v => y v ⊞₂ c • FZ W T) s = hR p N y s ⊞₂ ((N.card : ℝ≥0) * c) • FZ W T := by
  obtain ⟨B, hB, hZ⟩ := hT.exists_blk h
  rw [← hB.top]
  exact rationalNodeFiber_box_smul_level₂ N B.opp (fun v hv => Blk.keeps_off ((hy v hv).off hZ)) c s

theorem FormMemberDigits.fibCone_tendsto (g : ℕ → Ren) :
    FibCone₂ {q : W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} where
  zero := by simpa only [Set.mem_ofPred_eq, g_zero] using tendsto_const_nhds
  smul c x x' h := by
    simpa only [Set.mem_ofPred_eq, smul_comm _ c, Function.comp_def] using
      (HCone.continuous_smul.tendsto (c, x')).comp (tendsto_const_nhds.prodMk_nhds h)
  box x x' y y' h h' := by
    simpa only [Set.mem_ofPred_eq, g_box, Function.comp_def] using
      (continuous_box.tendsto (x', y')).comp (h.prodMk_nhds h')
  closed := isClosed_of_closure_subset fun q hq => Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨r, hr, near⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 hr (ε / 3) (by positivity)] with n hn
    have h₁ : dist q.1 r.1 ≤ dist q r := le_max_left _ _
    have h₂ : dist q.2 r.2 ≤ dist q r := le_max_right _ _
    have := dist_triangle4 (g n • q.1) (g n • r.1) r.2 q.2
    rw [_root_.dist_smul, dist_comm r.2] at this
    linarith
  fib N z z' s h := by
    have sum : Tendsto (fun n => ∑ v ∈ N, dist (g n • z v) (z' v)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum N fun v hv => tendsto_iff_dist_tendsto_zero.1 (h v hv)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) sum)
    rw [smul_rationalNodeFiber]
    exact dist_rationalNodeFiber_le N _ _ s

namespace Bands
variable (B : Bands p W.M) (g : Ren)
theorem length_move_bandSystem (ι : Type) [Fintype ι] (S : B.M₀.Sub ι) :
    FiniteLengthSystem.lg (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = FiniteLengthSystem.lg S := (W.act_length g ι _).trans (B.lg ι S)
def move : Bands p W.M := { B with φ := (W.act.hom g).comp B.φ, lg := B.length_move_bandSystem g }
theorem move_F (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold F
  split_ifs
  exacts [rfl, (g_zero g).symm]
theorem move_H (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold H
  split_ifs
  exacts [rfl, (g_zero g).symm]
end Bands

end AbcFoundations.JetTheory
