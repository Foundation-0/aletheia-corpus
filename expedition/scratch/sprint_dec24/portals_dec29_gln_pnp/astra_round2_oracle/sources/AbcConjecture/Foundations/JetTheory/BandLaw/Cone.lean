module

public import AbcConjecture.Foundations.JetTheory.BandLaw.FixedPoints
import AbcConjecture.Foundations.JetTheory.BandLaw.Frame

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

namespace BandLaw
variable {M : FiniteLengthSystem.{0} (Kb p)} {Γ : Type} [Group Γ] (a : Act Γ M) (g : Γ)

theorem inner_action_fil (x y : M.F) : ip (a.fil g x) (a.fil g y) = ip x y := inner_mapFiltration₂ _ _ x y

theorem fibCone_graph : FibCone₂ {x : M.F × M.F | a.fil g x.1 = x.2} where
  zero := mapFiltration_zero₃ _ _
  smul := by
    rintro c x _ (rfl : a.fil g x = _)
    exact mapFiltration_smul₃ _ _ c x
  box := by
    rintro x _ y _ (rfl : a.fil g x = _) (rfl : a.fil g y = _)
    exact mapFiltration_box₂ _ _ x y
  closed := isClosed_eq ((isometry_mapFiltration₃ (a.hom g) (a.lg g Unit)).continuous.comp continuous_fst) continuous_snd
  fib N z z' s hz := by
    refine ((hInf_hom p _ _ _ (a.hom g) (a.lg g Unit)).symm.trans (hInf_congr p _ _ _ _ fun v hv => ?_) :)
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 hv
    rw [Function.leftInverse_invFun (rat p).injective v]
    exact hz v hv'

end BandLaw

variable [W.IsDense] {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j}

namespace InvMember
variable (O : InvMember D η l G) (h : Par p η l) (hG : Good D η l j G) {γ : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ)
open BandLaw
include h hG

theorem act_F_one (g : FinitaryGLZModPow p j) {c : FinitaryGL p} (hc : ∀ a, c.1 (reduceVecModP a) = reduceVecModP (g.1 a)) {d : Vec p} (hd : d ≠ 0) :
    O.T.b.fil g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have e : ∀ᶠ n in atTop, zB G (Submodule.span (ZMod p) {c.1 d}) n =
      (finitaryGLAction W j).fil g (zB G (Submodule.span (ZMod p) {d}) n) := by
    filter_upwards [FinitaryGLRing.eventually_in g, eventually_span_le d] with n hn hB
    rw [finitaryGLAction_fil, rho_smul_subspacePoint h hG hB hn fun a => ?_]
    simp only [← hc, Submodule.mem_span_singleton, ← c.1.map_smul, c.1.injective.eq_iff]
  rw [O.Z_F d hd, O.Z_F _ (by simpa using hd), O.T.b_low g _ (adm_z h hG d), O.T.low_congr (adm_z h hG _) e]

theorem act_H_one {g : FinitaryGLZModPow p j} {i : ℕ} (hg : FinitaryGLRing.MemFiniteLevel g i) {φ : Form p} (hφ : FinForm p φ) (hi : VanishesOnInitialSpan p i φ) :
    O.T.b.fil g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, on⟩ := exists_disjoint_livesOn_yH h hG hφ hi
  rw [O.Z_H φ hφ, O.T.b_fil, finitaryGLAction_fil, on _ _ (rho_renaming ιE two_le_q hg) hI.symm]

theorem inner_Gop_F_one_nonneg (g : FinitaryGLZModPow p j) (i : ℕ) {d : Vec p} (hd : d ≠ 0) : 0 ≤ ip (O.Gop g i) (O.Z.F 1 d) := by
  have hG' := G_basic h hG (reduceVecModP_fr_ne g i)
  have nG := nrm_G h hG (reduceVecModP_fr_ne g i)
  have nGop : nrm (O.Gop g i) ^ 2 = j * wd η := by rw [(opp_nrm (O.opp_Gop h hG g i)).1, O.nrm_gr, nG]
  have nF := O.nrm_F_one h hG hd
  have pos : 0 ≤ Real.log p + j * wd η := by rw [← nGop, ← nF]; positivity
  have le : dist (O.Gop g i) (O.Z.F 1 d) ≤ √(Real.log p + j * wd η) := by
    rw [O.Z_F d hd]
    refine O.T.dist_low_le (adm_erase h hG g i) (adm_z h hG d) ?_
    filter_upwards [V_split h hG g i, eventually_span_le d, FinitaryGLRing.eventually_in g, eventually_gt_atTop i]
      with n hV hB hg hi
    have e₁ := inner_Vd_self h hG n
    rw [coneInner_self, hV, nrm_box_sq, nG, inner_eq_zero_of_on_of_off hG'.1 (on_fr hG'.2) (frameBlock_off_erase h hG g i _)] at e₁
    have e₂ := inner_finsetBoxSum (zB G (Submodule.span (ZMod p) {d}) n) ((Finset.range n).erase i)
      fun k => G.up (j + 1) (fE (fr g k))
    rw [Finset.sum_congr rfl fun k hk => inner_subspacePoint_up h hG hB (reduceVecModP_fr_ne g k)
      (hg.2 k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
      Nat.cast_pred (by omega), coneInner_comm] at e₂
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_sq_eq, norm_sq_zB h hG hd hB, FrameBlockSum]
    rw [FrameBlockSum] at e₁
    linarith
  have := (Real.le_sqrt dist_nonneg pos).1 le
  rw [dist_sq_eq, nGop, nF] at this
  linarith

include hγ
theorem act_F (g : FinitaryGLZModPow p j) {a : AA p j} (ha : reduceVecModP a ≠ 0) :
    O.T.b.fil g (O.Z.F γ (reduceVecModP a)) = O.Z.F γ (reduceVecModP (g.1 a)) := by
  obtain ⟨c, hc⟩ := exists_class g
  obtain ⟨i, hi⟩ := (FinitaryGLRing.eventually_in g).exists
  rw [← hc]
  refine (O.Z.cone₂ O.Z (fibCone_graph O.T.b g) c i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 _ ha
  · exact O.act_F_one h hG g hc (ne_zero_of_not_inInitialSpan hd)
  · rw [comp_class hi hc hφ']
    exact O.act_H_one h hG hi hφ hφ'

theorem pos_of_livesOn {i : ℕ} {u : W.M.F} (hu : LivesOn (nms (p ^ (j + 1)) ιE i) u)
    (hz : ∀ d, ¬ InInitialSpan p i d → ∀ᶠ n in atTop, ip (StandardFrameSum G n) u ≤ ip (zB G (Submodule.span (ZMod p) {d}) n) u)
    {d : Vec p} (hd : d ≠ 0) : 0 ≤ ip (O.Z.F γ d) (O.gr u) := by
  rw [coneInner_comm]
  refine (O.Z.cone (fibCone_inner_nonneg O.T.mass (O.gr u)) i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
  · exact O.inner_gr_F_one_nonneg h hG (ne_zero_of_not_inInitialSpan hd) (hz d hd)
  · obtain ⟨I, hI, on⟩ := exists_disjoint_livesOn_yH h hG hφ hφ'
    rw [Set.mem_ofPred_eq, O.Z_H φ hφ, coneInner_comm]
    exact (inner_eq_zero_of_inN_of_livesOn hI.symm (hyperplanePoint_inN_and_livesOn h hG hφ).1 on hu).ge.trans (O.inner_le_inner_gr _ _)

theorem pos {i : ℕ} {u : W.M.F} (hu : Fix (CoordinateRestriction₂ (nms (p ^ (j + 1)) ιE i)) u) {d : Vec p} (hd : d ≠ 0) :
    0 ≤ ip (O.Z.F γ d) (O.gr u) := by
  refine O.pos_of_livesOn h hG hγ (hu.livesOn (dependsOn_coordinateRestriction _)) (fun d hd => ?_) hd
  obtain ⟨a, rfl⟩ := exists_reduceVecModP (j := j) d
  obtain ⟨g, rfl, hg⟩ := exists_fr hd
  exact (inner_zB_eq_inner_Vd h hG (frameBlock_off_of_coordinateRestriction hg hu)).mono fun _ hn => hn.1.ge

theorem pos_of_on {g : FinitaryGLZModPow p j} {i : ℕ} {u : W.M.F} (hu : (frBlk ιE g i).LivesOnBlock u)
    (hz : ∀ᶠ n in atTop, ∀ Bs ≤ SubspaceAtIndex p n, ip (zB G Bs n) u = 0) {d : Vec p} (hd : d ≠ 0) :
    0 ≤ ip (O.Z.F γ d) (O.gr u) := by
  obtain ⟨n, hn, hi⟩ := ((FinitaryGLRing.eventually_in g).and (eventually_gt_atTop i)).exists
  refine O.pos_of_livesOn h hG hγ (livesOn_of_on hn hi hu) (fun d _ => ?_) hd
  filter_upwards [hz, eventually_span_le d] with m hm hB
  rw [← subspacePoint_bot h hG, hm _ hB, hm _ bot_le]

theorem keeps_G (g : FinitaryGLZModPow p j) (i : ℕ) {d : Vec p} (hd : d ≠ 0) :
    Fil.Keeps (O.G' (fr g i)) (O.Gop g i) (O.Z.F γ d) ∧ ip (O.Gop g i) (O.Z.F γ d) = 0 := by
  obtain ⟨opp, off⟩ := O.opp_G h hG g i
  obtain ⟨n, hn, hi⟩ := ((FinitaryGLRing.eventually_in g).and (eventually_gt_atTop i)).exists
  have h₁ : 0 ≤ ip (O.Gop g i) (O.Z.F γ d) := by
    refine (O.Z.cone (fibCone_inner_nonneg O.T.mass (O.Gop g i)) n (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
    · exact O.inner_Gop_F_one_nonneg h hG g i (ne_zero_of_not_inInitialSpan hd)
    · obtain ⟨I, hI, on⟩ := exists_disjoint_livesOn_yH h hG hφ hφ'
      obtain ⟨k, e⟩ := off _ (off_fr_of_livesOn hn hi hI on)
      rw [opp.keeps_iff, coneInner_comm, e, zero_add] at k
      rw [Set.mem_ofPred_eq, O.Z_H φ hφ, coneInner_comm]
      exact k.ge
  have h₂ := ((O.keptAll_G h hG (reduceVecModP_fr_ne g i)).orthogonal_and_keeps_profiles hγ).1 d hd
  have h₃ := opp.ip_add_ip_nonpos (O.Z.F γ d)
  rw [opp.keeps_iff]
  rw [coneInner_comm] at h₁ h₂
  rw [coneInner_comm (O.Gop g i)]
  constructor <;> linarith
end InvMember

end AbcFoundations.JetTheory
