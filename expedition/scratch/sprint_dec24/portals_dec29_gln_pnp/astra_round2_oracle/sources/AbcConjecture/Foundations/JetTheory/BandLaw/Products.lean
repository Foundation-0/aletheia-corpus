module

public import AbcConjecture.Foundations.JetTheory.BandLaw.Cone
import AbcConjecture.Foundations.JetTheory.BandLaw.Frame

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}
variable [W.IsDense] {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j}

namespace BandLaw
theorem par_on {B : Blk} {x : W.M.F} (hx : B.LivesOnBlock x) : HCone.Par (B.neg W) (B.top W) x :=
  HCone.Par.symm ((B.opp.keeps_iff x).1 (Blk.keeps_on hx))

omit [W.IsDense] in
theorem neg_opp (B : Blk) : B.neg W ⊞₂ B.top W = 0 := (box_comm _ _).trans B.opp

theorem neg_split {B : Blk} {x x' : W.M.F} (hx : B.LivesOnBlock x) (hx' : B.LivesOnBlock x') (e : x ⊞₂ x' = B.top W) :
    (x' ⊞₂ B.neg W) ⊞₂ (x ⊞₂ B.neg W) = B.neg W := by
  have opp := neg_opp (W := W) B
  rw [← Par.assoc opp (Par.box opp (par_on hx') (par_self opp)) (par_on hx), box_comm _ x,
    ← Par.assoc opp (par_on hx) (par_on hx'), e, B.opp, zero_box]

variable (h : Par p η l) (hG : Good D η l j G) (g : FinitaryGLZModPow p j) (i : ℕ)
include h hG

theorem keeps_V : ∀ᶠ n in atTop, Fil.Keeps ((frBlk ιE g i).top W) ((frBlk ιE g i).neg W) (StandardFrameSum G n) := by
  filter_upwards [V_split h hG g i] with n hn
  have opp := (frBlk ιE g i).opp (W := W)
  rw [hn, opp.keeps_iff]
  exact Par.box opp (par_on (on_fr (G_basic h hG (reduceVecModP_fr_ne g i)).2)).symm
    ((opp.keeps_iff _).1 (Blk.keeps_off (frameBlock_off_erase h hG g i _)))

theorem inner_Vd_frameBlock_neg : ∀ᶠ n in atTop, ip (StandardFrameSum G n) ((frBlk ιE g i).neg W) = -(j * wd η) ∧
    ∀ x, (frBlk ιE g i).LivesOnBlock x → ip (StandardFrameSum G n) (x ⊞₂ (frBlk ιE g i).neg W) = ip (StandardFrameSum G n) x - j * wd η := by
  filter_upwards [keeps_V h hG g i, inner_Vd_FZ h hG (reduceVecModP_fr_ne g i)] with n hn e
  have par := ((frBlk ιE g i).opp.keeps_iff _).1 hn
  have e' : ip (StandardFrameSum G n) ((frBlk ιE g i).neg W) = -(j * wd η) := by
    rw [(frBlk_is g i).top, e] at par
    linarith
  exact ⟨e', fun x hx => by rw [Par.inner_box_of_parallel (neg_opp _) (par_on hx) (HCone.Par.symm par), e', sub_eq_add_neg]⟩

theorem inner_Vd_Cp_eq_zero : ∀ᶠ n in atTop, ip (StandardFrameSum G n) (LiftedLevelPoint D η l j (fE (fr g i))) = 0 :=
  (Cp_keeps_subspacePoint_inner_eq_zero h hG g i).2.mono fun _ hn => by rw [← subspacePoint_bot h hG, (hn _ bot_le).1]

theorem box_complement_eq_frameBlock_top : fOf G (fE (fr g i)) ⊞₂ LiftedLevelPoint D η l j (fE (fr g i)) = (frBlk ιE g i).top W := by
  rw [(frBlk_is g i).top, hG.f_compl h (unif_fr_one g i)]

theorem inner_up_Cp_box_neg : ip (G.up (j + 1) (fE (fr g i))) (LiftedLevelPoint D η l j (fE (fr g i)) ⊞₂ (frBlk ιE g i).neg W) =
    -(j * wd η) := by
  have par := par_on (on_fr (G_basic h hG (reduceVecModP_fr_ne g i)).2)
  rw [Par.inner_box_of_parallel (neg_opp _) (par_on (on_fr (inN_and_fix_Cp h hG (reduceVecModP_fr_ne g i)).2)) par, coneInner_comm,
    (hG.inner_fOf_up_and_inner_Cp_up h (unif_fr_one g i)).2.1]
  rw [HCone.Par, (frBlk_is g i).top, coneInner_comm _ (FZ W _),
    (hG.read_up h j.le_succ).2.2.2.2.1 _ (unif_fr_one g i)] at par
  linarith
end BandLaw

namespace InvMember
variable (O : InvMember D η l G) (h : Par p η l) (hG : Good D η l j G) {γ : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ)
open BandLaw
include h hG

theorem gr_top (g : FinitaryGLZModPow p j) (i : ℕ) : O.gr ((frBlk ιE g i).top W) =
    (O.G' (fr g i) ⊞₂ O.Z.F 1 (reduceVecModP (fr g i))) ⊞₂ O.gr (LiftedLevelPoint D η l j (fE (fr g i))) := by
  have ha := reduceVecModP_fr_ne g i
  rw [← O.gr_f h hG ha, ← box_complement_eq_frameBlock_top h hG]
  refine (O.T.gr_iso ?_).2
  filter_upwards [inner_Vd_FZ h hG ha, inner_Vd_fOf h hG ha, inner_Vd_Cp_eq_zero h hG g i] with n e₁ e₂ e₃
  rw [box_complement_eq_frameBlock_top h hG, (frBlk_is g i).top, e₁, e₂, e₃, add_zero]

theorem gr_neg (g : FinitaryGLZModPow p j) (i : ℕ) : O.gr ((frBlk ιE g i).neg W) =
    O.gr (LiftedLevelPoint D η l j (fE (fr g i)) ⊞₂ (frBlk ιE g i).neg W) ⊞₂ O.gr (fOf G (fE (fr g i)) ⊞₂ (frBlk ιE g i).neg W) := by
  have ha := reduceVecModP_fr_ne g i
  have hf := on_fr (f_basic h hG ha).2
  have hC := on_fr (inN_and_fix_Cp h hG ha).2
  have e := neg_split hf hC (box_complement_eq_frameBlock_top h hG g i)
  refine (congrArg _ e.symm).trans (O.T.gr_iso ?_).2
  filter_upwards [inner_Vd_frameBlock_neg h hG g i, inner_Vd_fOf h hG ha, inner_Vd_Cp_eq_zero h hG g i] with n e₁ e₂ e₃
  rw [e, e₁.1, e₁.2 _ hf, e₁.2 _ hC, e₂, e₃]
  ring

theorem gr_frameBlock_neg (i : ℕ) : O.gr (LiftedLevelPoint D η l j (fE (fr 1 i)) ⊞₂ (frBlk ιE (1 : FinitaryGLZModPow p j) i).neg W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.Gop 1 i := by
  have ha := reduceVecModP_fr_ne (1 : FinitaryGLZModPow p j) i
  have hf := f_basic h hG ha
  have hC := inN_and_fix_Cp h hG ha
  obtain ⟨-, hN, hon, -⟩ := cmp ⟨hf.1, on_fr hf.2⟩ ⟨hC.1, on_fr hC.2⟩ (box_complement_eq_frameBlock_top h hG 1 i)
  have eG := inner_up_Cp_box_neg h hG 1 i
  have eV : ∀ᶠ n in atTop, ip (StandardFrameSum G n) (LiftedLevelPoint D η l j (fE (fr 1 i)) ⊞₂ (frBlk ιE (1 : FinitaryGLZModPow p j) i).neg W) =
      -(j * wd η) := by
    filter_upwards [inner_Vd_frameBlock_neg h hG 1 i, inner_Vd_Cp_eq_zero h hG 1 i] with n e₁ e₂
    rw [e₁.2 _ (on_fr hC.2), e₂, zero_sub]
  have eH : yH D η l G (Finsupp.lapply i) =
      G.up (j + 1) (fE (fr 1 i)) ⊞₂ (LiftedLevelPoint D η l j (fE (fr 1 i)) ⊞₂ (frBlk ιE (1 : FinitaryGLZModPow p j) i).neg W) := hyperplanePoint_lapply h hG i
  generalize LiftedLevelPoint D η l j (fE (fr 1 i)) ⊞₂ (frBlk ιE (1 : FinitaryGLZModPow p j) i).neg W = v at *
  obtain ⟨iso, add⟩ := O.T.gr_iso (u := G.up (j + 1) (fE (fr 1 i))) (u' := v) (by
    filter_upwards [eventually_inner_Vd_hyperplanePoint h hG (finForm_lapply i), inner_Vd_up h hG ha, eV] with n e₁ e₂ e₃
    rw [← eH, e₁, e₂, e₃, add_neg_cancel])
  have opp := O.opp_Gop h hG 1 i
  have h₁ : ip (O.gr v) (O.G' (fr 1 i)) = -(j * wd η) := by
    rw [coneInner_comm, ip, O.nrm_gr, O.nrm_gr, iso]
    exact eG
  have h₂ : j * wd η ≤ ip (O.gr v) (O.Gop 1 i) := O.le_inner_gr_opposite h hG 1 i (eV.mono fun n hn => by
    rw [hn, coneInner_comm, inner_eq_zero_of_on_of_off hN hon (frameBlock_off_erase h hG 1 i _), zero_sub, neg_neg])
  have par : HCone.Par (O.G' (fr 1 i)) (O.Gop 1 i) (O.gr v) := le_antisymm (opp.ip_add_ip_nonpos _) (by linarith)
  rw [O.Z_H _ (finForm_lapply i), eH, add, box_comm _ (O.T.gr.fil v)]
  exact (Par.cancel opp par).symm

include hγ
theorem mass_one (i i' : ℕ) :
    ip (O.gr ((frBlk ιE (1 : FinitaryGLZModPow p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    ip (O.gr ((frBlk ιE (1 : FinitaryGLZModPow p j) i).neg W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have ha := reduceVecModP_fr_ne (1 : FinitaryGLZModPow p j) i
  have hd : (Finsupp.single i' 1 : Vec p) ≠ 0 := by simp
  have one : IsBoundedBorelProfile p 1 := IsBoundedBorelProfile.const 1
  have orth := (Cp_keeps_subspacePoint_inner_eq_zero h hG 1 i).2
  have eF : ip (O.Z.F γ (Finsupp.single i' 1)) (O.Z.F 1 (reduceVecModP (fr (1 : FinitaryGLZModPow p j) i))) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    rw [fr_one, reduceVecModP_eA]
    split_ifs with e
    · simp [e, O.Z.inner_lineBand_lineBand hγ one hd]
    · exact O.Z.inner_F_F_eq_zero_of_linearIndependent hγ one (indep_single (Ne.symm e))
  have eH : ip (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with e
    · rw [O.Z.inner_lineBand_hyperplaneBand hγ one (finForm_lapply i) (by simp [e])]
      simp
    · rw [O.Z.inner_F_H_eq_zero₂ hγ one (finForm_lapply i) hd (by simp [e]), neg_zero]
  have eG := ((O.keptAll_G h hG ha).orthogonal_and_keeps_profiles hγ).1 _ hd
  have eGop := (O.keeps_G h hG hγ 1 i hd).2
  have pC := O.pos_of_on h hG hγ (on_fr (inN_and_fix_Cp h hG ha).2) (orth.mono fun _ hn Bs hB => (hn Bs hB).1) hd
  have pf := O.pos_of_on h hG hγ ((cone_on _).1.box _ (on_fr (f_basic h hG ha).2) _ (Blk.on_top _).2)
    (orth.mono fun _ hn Bs hB => (hn Bs hB).2) hd
  have le := (O.T.gr_opp (frBlk ιE (1 : FinitaryGLZModPow p j) i).opp (keeps_V h hG 1 i)).1.ip_add_ip_nonpos (O.Z.F γ (Finsupp.single i' 1))
  have top := O.gr_top h hG 1 i
  have neg := O.gr_neg h hG 1 i
  rw [O.gr_frameBlock_neg h hG] at neg
  rw [coneInner_comm] at eG eGop
  generalize O.Z.F γ (Finsupp.single i' 1) = z at *
  have t₁ := coneInner_box_superadditive z (O.G' (fr 1 i)) (O.Z.F 1 (reduceVecModP (fr (1 : FinitaryGLZModPow p j) i)))
  have t₂ := (coneInner_box_superadditive z _ _).trans_eq (congrArg (ip z) top.symm)
  have n₁ := coneInner_box_superadditive z (O.Z.H 1 (Finsupp.lapply i)) (O.Gop 1 i)
  have n₂ := (coneInner_box_superadditive z _ _).trans_eq (congrArg (ip z) neg.symm)
  rw [coneInner_comm _ z, coneInner_comm _ z]
  constructor <;> linarith

theorem mass (g : FinitaryGLZModPow p j) (i i' : ℕ) :
    ip (O.gr ((frBlk ιE g i).top W)) (O.Z.F γ (reduceVecModP (fr g i'))) = (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    ip (O.gr ((frBlk ιE g i).neg W)) (O.Z.F γ (reduceVecModP (fr g i'))) = -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have blk : frBlk ιE g i = (frBlk ιE (1 : FinitaryGLZModPow p j) i).move (rho _ ιE g) := by simp [frBlk, Blk.move]
  obtain ⟨top, neg⟩ := Blk.top_move (W := W) (rho _ ιE g) (frBlk ιE (1 : FinitaryGLZModPow p j) i)
  have act := O.act_F h hG hγ g (reduceVecModP_fr_ne 1 i')
  rw [fr_one, reduceVecModP_eA] at act
  rw [blk, top, neg, ← finitaryGLAction_fil, ← finitaryGLAction_fil, gr, gr, ← O.T.b_fil, ← O.T.b_fil, ← act, inner_action_fil, inner_action_fil]
  exact O.mass_one h hG hγ i i'
end InvMember

end AbcFoundations.JetTheory
