module

public import AbcConjecture.Foundations.JetTheory.BandLaw.Defs
import AbcConjecture.Foundations.JetTheory.BandLaw.Frame

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}
variable [W.IsDense] {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j}

namespace InvMember
variable (O : InvMember D η l G) (h : Par p η l) (hG : Good D η l j G) {γ : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ)
open BandLaw

omit [W.IsDense] in
theorem nrm_gr (u : W.M.F) : nrm (O.gr u) = nrm u := (Fil.inner_le_mapVal _ _ _ u u).2
omit [W.IsDense] in
theorem inner_le_inner_gr (u u' : W.M.F) : ip u u' ≤ ip (O.gr u) (O.gr u') := (Fil.inner_le_mapVal _ _ _ u u').1

include h hG
theorem inner_gr_F_one_nonneg {d : Vec p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, ip (StandardFrameSum G n) u ≤ ip (zB G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ ip (O.gr u) (O.Z.F 1 d) := by
  rw [O.Z_F d hd, coneInner_comm]
  exact O.T.inner_graded_sub_ge (adm_z h hG d) u (hu.mono fun _ => sub_nonneg.2)

theorem nrm_F_one {d : Vec p} (hd : d ≠ 0) : nrm (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.Z_F d hd, O.T.nrm_low (adm_z h hG d) (r := √(Real.log p)), Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [eventually_span_le d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq, norm_sq_zB h hG hd hn, ← coneInner_self, inner_Vd_self h hG, coneInner_comm, inner_frameSum_eq_mul_width h hG hn]
  congr 1
  ring

theorem mass_m : O.Z.m.real Set.univ = Real.log p := by
  have hd : (Finsupp.single 0 1 : Vec p) ≠ 0 := by simp
  have := O.Z.inner_lineBand_lineBand (γ := 1) (γ' := 1) (IsBoundedBorelProfile.const 1) (IsBoundedBorelProfile.const 1) hd
  rw [coneInner_self, O.nrm_F_one h hG hd] at this
  simp [this]

theorem keptAll_G {a : AA p j} (ha : reduceVecModP a ≠ 0) : O.Z.KeptAll (O.G' a) := by
  refine O.Z.keptAll_of_inner_nonneg (fun d hd => O.inner_gr_F_one_nonneg h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [eventually_span_le d, eventually_support a, inner_Vd_up h hG ha] with n hn ha' e
    rw [e, inner_subspacePoint_up h hG hn ha ha']
  · obtain ⟨n, hn, ha'⟩ := ((FinForm.eventually hφ).and (eventually_support a)).exists
    have one : FinitaryGLRing.MemFiniteLevel (1 : FinitaryGLZModPow p j) n :=
      ⟨fun _ _ => rfl, fun k hk => Finsupp.support_single_subset.trans (by simpa using hk)⟩
    obtain ⟨opp, -, -, -, keeps⟩ := Vf_keeps_oppositeSubspacePoint h hG one
    have e := (opp.keeps_iff _).1 (keeps a ha ha')
    have e₁ : ip (G.up (j + 1) (fE a)) (SubspacePointAtIndex G n) = j * wd η := by rw [coneInner_comm, SubspacePointAtIndex, inner_subspacePoint_up h hG le_rfl ha ha']
    have e₂ : ip (G.up (j + 1) (fE a)) (zB G (LinearMap.ker φ ⊓ SubspaceAtIndex p n) n) = j * wd η := by
      rw [coneInner_comm, inner_subspacePoint_up h hG inf_le_right ha ha']
    rw [O.Z_H φ hφ, hyperplanePoint_eq_stage h hG hφ hn]
    refine le_trans (le_trans ?_ (coneInner_box_superadditive _ _ _)) (O.inner_le_inner_gr _ _)
    linarith

theorem keptAll_off {y : W.M.F} (hy : LivesOffEvenAndOddNames p j y) : O.Z.KeptAll (O.gr y) := by
  obtain ⟨I, hI, hn⟩ := hy
  have disj : ∀ s : Finset ℕ, Disjoint (s.image fun i => nm (p ^ (j + 1)) (ιE i)) I := fun s => by
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hn _
  have zero : ∀ n, ∀ Bs ≤ SubspaceAtIndex p n, ip (zB G Bs n) y = 0 := fun n Bs hB =>
    inner_eq_zero_of_inN_of_livesOn (disj _) (subspacePoint_inN_fix_inner_nonneg h hG hB).1 ((subspacePoint_inN_fix_inner_nonneg h hG hB).2.1.livesOn (dependsOn_coordinateRestriction _)) hI
  refine O.Z.keptAll_of_inner_nonneg (fun d hd => O.inner_gr_F_one_nonneg h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [eventually_span_le d] with n hn
    rw [← subspacePoint_bot h hG, zero n _ hn, zero n _ bot_le]
  · obtain ⟨n, hn⟩ := (FinForm.eventually hφ).exists
    have on := (hyperplanePoint_inN_and_livesOn h hG hφ).2 (Finset.range n) fun i hi => hn i (by simpa using hi)
    rw [O.Z_H φ hφ, coneInner_comm]
    exact (inner_eq_zero_of_inN_of_livesOn (disj _) (hyperplanePoint_inN_and_livesOn h hG hφ).1 on hI).ge.trans (O.inner_le_inner_gr _ _)

theorem opp_Gop (g : FinitaryGLZModPow p j) (i : ℕ) : Fil.Opp (O.G' (fr g i)) (O.Gop g i) := by
  have hG' := G_basic h hG (reduceVecModP_fr_ne g i)
  have admV : Adm (StandardFrameSum G) (StandardFrameSum G) := (adm_box (StandardFrameSum G) 0).congr (Eventually.of_forall fun _ => zero_box _)
  have e : ∀ᶠ n in atTop, StandardFrameSum G n = FrameBlockSum G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (fE (fr g i)) :=
    (V_split h hG g i).mono fun _ hn => hn.trans (box_comm _ _)
  rw [Fil.Opp, box_comm, Gop, O.T.low_box_gr (adm_erase h hG g i) (admV.congr e), ← O.T.low_congr admV e,
    O.T.low_V]
  refine e.mono fun n hn => ?_
  rw [hn]
  exact (flat_pair (FrameBlockSum G g ((Finset.range n).erase i)) (G.up (j + 1) (fE (fr g i)))).add _ ⟨1, 0, by simp⟩ _
    ⟨0, 1, by simp⟩ _ ⟨1, 1, by simp⟩

theorem le_inner_gr_opposite (g : FinitaryGLZModPow p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ ip (FrameBlockSum G g ((Finset.range n).erase i)) u - ip (StandardFrameSum G n) u) :
    r ≤ ip (O.gr u) (O.Gop g i) := by
  rw [coneInner_comm]
  exact O.T.inner_graded_sub_ge (adm_erase h hG g i) u hu

theorem opp_G (g : FinitaryGLZModPow p j) (i : ℕ) : Fil.Opp (O.G' (fr g i)) (O.Gop g i) ∧
    ∀ u, (frBlk ιE g i).Off W u → Fil.Keeps (O.G' (fr g i)) (O.Gop g i) (O.gr u) ∧ ip (O.G' (fr g i)) (O.gr u) = 0 := by
  have opp := O.opp_Gop h hG g i
  refine ⟨opp, fun u hu => ?_⟩
  have hG' := G_basic h hG (reduceVecModP_fr_ne g i)
  have h₁ : 0 ≤ ip (O.G' (fr g i)) (O.gr u) := (inner_eq_zero_of_on_of_off hG'.1 (on_fr hG'.2) hu).ge.trans (O.inner_le_inner_gr _ _)
  have h₂ := O.le_inner_gr_opposite h hG g i ((inner_zB_eq_inner_Vd h hG hu).mono fun _ hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := opp.ip_add_ip_nonpos (O.gr u)
  rw [opp.keeps_iff, coneInner_comm (O.G' _)] at *
  constructor <;> linarith

theorem gr_f {a : AA p j} (ha : reduceVecModP a ≠ 0) : O.gr (fOf G (fE a)) = O.G' a ⊞₂ O.Z.F 1 (reduceVecModP a) := by
  have e : ∀ᶠ n in atTop, fOf G (fE a) ⊞₂ StandardFrameSum G n =
      zB G (Submodule.span (ZMod p) {reduceVecModP a}) n ⊞₂ G.up (j + 1) (fE a) :=
    (eventually_support a).mono fun _ => f_box_V h hG ha
  rw [box_comm, O.Z_F _ ha, O.T.low_box_gr (adm_z h hG _) ((adm_box _ _).congr e), ← O.T.low_congr (adm_box _ _) e,
    ← O.T.gr_low]
  filter_upwards [e, inner_Vd_fOf h hG ha, inner_Vd_up h hG ha, eventually_span_le (reduceVecModP a)] with n hn hf hG' hB
  rw [← hn, hG', inner_frameSum_eq_mul_width h hG hB, (flat_pair (fOf G (fE a)) (StandardFrameSum G n)).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
    ⟨0, 1, by simp⟩, hf, inner_Vd_self h hG, add_comm]
end InvMember

end AbcFoundations.JetTheory
