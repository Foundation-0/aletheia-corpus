module
public import AbcConjecture.Foundations.WittJets.ExactJets.Level
public import AbcConjecture.Foundations.WittJets.ExactJets.Combinations
public import AbcConjecture.Foundations.JetTheory.GradedPoints.Words
import AbcConjecture.Foundations.WittJets.ExactJets.FrameLaws.NormalForm
import AbcConjecture.Foundations.WittJets.ExactJets.FrameLaws.GradingEnds
import AbcConjecture.Foundations.JetTheory.GradedPoints.Invariant

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p m : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} [W.IsDense] (S : Sys D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} (ok : Ok p γ lam)
namespace Sys
include ok

theorem flatCone_zeta_split (g : FinitaryGLZModPow p m) : FlatCone {y | Cone (S.zM γ lam ι '' {N | Split g N}) y} := by
  refine ⟨.zero, fun c _ hx => .smul c hx, fun _ hx _ hy => .box hx hy, fun x hx y hy z hz => ?_⟩
  obtain ⟨d, fit, hx, hy, hz⟩ := ((eventually_fits g).and ((S.cone_mem_forms ok hx).and
    ((S.cone_mem_forms ok hy).and (S.cone_mem_forms ok hz)))).exists
  exact (S.flat_forms ok fit).add x hx y hy z hz

theorem normal_of_mem_cone_zeta_split (g : FinitaryGLZModPow p m) (y : W.M.F) (h : Cone (S.zM γ lam ι '' {N | Split g N}) y) : Normal y :=
  let ⟨_, fit, hy⟩ := ((eventually_fits g).and (S.cone_mem_forms ok h)).exists
  S.normal_forms ok fit hy

theorem exists_opp (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o, Fil.Opp (S.zM γ lam ι (ln (JetTheory.fr (1 : FinitaryGLZModPow p m) l) j)) o ∧
    ∀ N, (∃ j' ≤ j, N = ln (JetTheory.fr (1 : FinitaryGLZModPow p m) l) j') ∨ LivesOffFrameVector 1 l N →
      Fil.Keeps (S.zM γ lam ι (ln (JetTheory.fr (1 : FinitaryGLZModPow p m) l) j)) o (S.zM γ lam ι N) := by
  have line : ∀ j' ≤ j, S.zM γ lam ι (ln (JetTheory.fr (1 : FinitaryGLZModPow p m) l) j') = S.G γ (m + 1) j' (fm ι (eA l : AA p m)) :=
    fun j' h => (S.moduleZeta_eq_frameZeta_of_fg (fg_line _ _)).trans (S.frameZeta_lineModule ok.pf isUnimodularVector_eA (h.trans hj))
  obtain ⟨o, opp, hN, on, keeps⟩ := S.exists_opp_G (ι := ι) ok l hj
  rw [line j le_rfl]
  refine ⟨o, opp, ?_⟩
  rintro N (⟨j', h, rfl⟩ | off)
  · exact line j' h ▸ keeps j' h
  · obtain ⟨d, hd⟩ := S.livesOn_of_livesOffFrameVector (ι := ι) ok off
    have isNormalPoint₂ := S.isNormalPoint_exactJet ok.pf hj
    have onG := (isNormalPoint₂.eqv.fix (unif_form_basis (ι := ι) (l := l))).livesOn (dependsOn_fm_eA_of_nam_mem (Finset.mem_singleton_self _))
    rw [opp.keeps_iff, coneInner_comm, inner_eq_zero_of_inN_of_livesOn disjoint_others (isNormalPoint₂.inN _ unif_form_basis) onG hd, coneInner_comm,
      inner_eq_zero_of_inN_of_livesOn disjoint_others hN on hd, add_zero]

open Classical in
private theorem eventually_zeta_eq {N : Sm p m} (h : IsAdmissibleModule N) : ∀ᶠ d in atTop, S.zM γ lam ι N =
    if N.FG then S.zF γ ι (N ⊓ low p m d) else S.zF γ ι (N ⊓ low p m d) ⊞₂ S.oppositeZetaLow γ lam ι m d := by
  rcases h with fg | cof
  · obtain ⟨d₀, le⟩ := fg_iff_le_low.1 fg
    filter_upwards [eventually_ge_atTop d₀] with d hd
    have mono : low p m d₀ ≤ low p m d := Finsupp.supported_mono (Set.Iio_subset_Iio hd)
    rw [ite_eq_left fg, S.moduleZeta_eq_frameZeta_of_fg fg, inf_eq_left.2 (le.trans mono)]
  · filter_upwards [eventually_forall_ge_atTop.2 cof] with d far
    rw [ite_eq_right cof.not_fg, S.zM_eq_zF_inf_low_box_negV ok far]

theorem valueInv : GradedPoints.ValueInv (fun N : {N : Sm p m // IsAdmissibleModule N} => S.zM γ lam ι N.1)
    fun (g : FinitaryGLZModPow p m) N => ⟨mv g N.1, N.2.mv g⟩ := by
  classical
  intro g σ κ _ _ t a α
  obtain ⟨d, ⟨fix, -⟩, stage⟩ := ((eventually_mv_low g).and (eventually_all.2 fun i =>
    (S.eventually_zeta_eq (ι := ι) ok (a i).2).and (S.eventually_zeta_eq (ι := ι) ok ((a i).2.mv g)))).exists
  have move : ∀ N : Sm p m, rho _ ι g • S.zF γ ι (N ⊓ low p m d) = S.zF γ ι (mv g N ⊓ low p m d) := fun N => by
    rw [S.smul_zetaFG_eq_zetaFG_map ok.pf (fg_of_le (fg_low d) inf_le_right), mv_inf, fix]
  have top : rho _ ι g • S.zF γ ι (low p m d) = S.zF γ ι (low p m d) := by rw [S.smul_zetaFG_eq_zetaFG_map ok.pf (fg_low d), fix]
  have keeps := fun N : Sm p m => S.keeps_oppositeZetaLow (ι := ι) (N := N ⊓ low p m d) ok inf_le_right
  simp only [fun i => (stage i).1, fun i => (stage i).2, fg_mv]
  exact GradedPoints.length_stepSum_move (W.act.hom (rho _ ι g)) (W.act_length _) (S.opp_oppositeZetaLow ok m d).1 top
    (fun i => move _) (fun i => move _)
    (fun i => ⟨keeps _, keeps _⟩) (fun i => ⟨keeps _, keeps _⟩) _ t α

end Sys
end AbcFoundations.WittJets
