module

public import AbcConjecture.Foundations.WittJets.LevelOperators.WeightedLevels
import AbcConjecture.Foundations.WittJets.LevelOperators.SplitModules.Basic

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {ι : Type}

namespace ExactModuleSystem
def Over (𝒩 : Set (Sm p m)) (x : Ω.F) : Prop :=
  ∀ (M : FiniteLengthSystem.{0} (Kb p)) (Φ : Ω.toPP.Hom M.toPP) (h : FiniteLengthSystem.PreservesLength Φ) (n : Lvl M),
    (∀ N ∈ 𝒩, n.Keeps (homFiltration h (X.ζ N))) → n.Keeps (homFiltration h x)
def OverOp (𝒩 : Set (Sm p m)) (φ : End Ω) : Prop :=
  ∀ (M : FiniteLengthSystem.{0} (Kb p)) (Φ : Ω.toPP.Hom M.toPP) (h : FiniteLengthSystem.PreservesLength Φ) (n : Lvl M),
    (∀ N ∈ 𝒩, n.Keeps (homFiltration h (X.ζ N))) → n.CommutesWithLevel₂ (homEnd Φ φ)
variable {X} {𝒩 𝒩' : Set (Sm p m)} {x y : Ω.F} {φ ψ : End Ω} {c : ℝ}
theorem Over.zeta {N : Sm p m} (h : N ∈ 𝒩) : X.Over 𝒩 (X.ζ N) := fun _ _ _ _ hn => hn N h
theorem Over.box (h : X.Over 𝒩 x) (h' : X.Over 𝒩 y) : X.Over 𝒩 (x ⊞₂ y) := fun M Φ l n hn => by
  rw [homFiltration, FiniteLengthSystem.mapFiltration_box]
  exact n.opp.keeps_box (h M Φ l n hn) (h' M Φ l n hn)
theorem Over.zero : X.Over 𝒩 0 := fun M Φ l n _ => by
  rw [homFiltration, FiniteLengthSystem.mapFiltration_zero₂, ← HCone.zero_smul n.up]
  exact n.opp.keeps_smul n.opp.keeps_left 0
theorem Over.unit {u : (End Ω)ˣ} (hu : X.OverOp 𝒩 u.1) (h : X.Over 𝒩 x) : X.Over 𝒩 (ofUnit u • x) :=
  fun M Φ l n hn => by
    rw [homFiltration_unit_smul]
    exact Lvl.CommutesWithLevel₂.keeps (hu M Φ l n hn) (h M Φ l n hn)
theorem OverOp.one : X.OverOp 𝒩 1 := fun M Φ l n _ f => by
  rw [map_one]
  exact Commute.one_right _
theorem OverOp.mul (h : X.OverOp 𝒩 φ) (h' : X.OverOp 𝒩 ψ) : X.OverOp 𝒩 (φ * ψ) := fun M Φ l n hn => by
  rw [map_mul]
  exact (h M Φ l n hn).mul (h' M Φ l n hn)
theorem OverOp.inv {u : (End Ω)ˣ} (h : X.OverOp 𝒩 u.1) : X.OverOp 𝒩 u⁻¹.1 :=
  fun M Φ l n hn => Lvl.CommutesWithLevel₂.inv (u := Units.map (homEnd Φ).toMonoidHom u) (h M Φ l n hn)
theorem OverOp.fn {N : Lvl Ω} (h : X.Over 𝒩 N.up) (h' : X.Over 𝒩 N.dn) (f : ℝ → Kb p) : X.OverOp 𝒩 (N.fn f) :=
  fun M Φ l n hn => by
    rw [N.homEnd_fn l]
    exact Lvl.com_fn_of_keeps (m := N.map l) (h M Φ l n hn) (h' M Φ l n hn) f
private theorem weightedLevel_add_up (k k' : ℕ →₀ ℤ) : (X.wl (k + k')).up = (X.wl k).up ⊞₂ (X.wl k').up := by
  have add : lin (k + k') = lin k + lin k' := funext fun v =>
    Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [Int.cast_add, add_mul]
  refine .trans (congrArg X.C.lev ?_) (X.C.lev_add _ _)
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (.of_eq add)
private theorem weightedLevel_zero_up : (X.wl 0).up = 0 := by
  refine .trans (congrArg X.C.lev ?_) X.C.lev_zero
  have zero : lin 0 = 0 := funext fun v => Finsupp.sum_zero_index
  exact Lp.ext ((MemLp.coeFn_toLp _).trans ((EventuallyEq.of_eq zero).trans (Lp.coeFn_zero ℝ 2 X.C.ν).symm))
private theorem weightedLevel_neg_up (k : ℕ →₀ ℤ) : (X.wl (-k)).up = (X.wl k).dn := by rw [weightedLevel_neg]; rfl
private def weightsOver (X : ExactModuleSystem m Ω κ) (𝒩 : Set (Sm p m)) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | X.Over 𝒩 (X.wl k).up ∧ X.Over 𝒩 (X.wl (-k)).up}
  zero_mem' := by rw [Set.mem_ofPred_eq, neg_zero, weightedLevel_zero_up]; exact ⟨.zero, .zero⟩
  add_mem' h h' := by rw [Set.mem_ofPred_eq, neg_add, weightedLevel_add_up, weightedLevel_add_up]; exact ⟨h.1.box h'.1, h.2.box h'.2⟩
  neg_mem' h := by rw [Set.mem_ofPred_eq, neg_neg]; exact h.symm
theorem over_weightLevel {k : ℕ →₀ ℤ} (h : ∀ l, k l ≠ 0 → sp (eA l) ∈ 𝒩 ∧ hyp 1 l ∈ 𝒩) :
    X.Over 𝒩 (X.wl k).up ∧ X.Over 𝒩 (X.wl k).dn := by
  rw [← weightedLevel_neg_up]
  change k ∈ weightsOver X 𝒩
  rw [← Finsupp.sum_single k]
  refine sum_mem fun l hl => ?_
  obtain ⟨line, off⟩ := h l (Finsupp.mem_support_iff.1 hl)
  rw [← mul_one (k l), ← smul_eq_mul, ← Finsupp.smul_single]
  refine (weightsOver X 𝒩).zsmul_mem ⟨?_, ?_⟩ _
  · exact X.nl_up_eq_zeta_span_eA l ▸ Over.zeta line
  · rw [weightedLevel_neg_up]
    exact X.nameLevel_down l ▸ Over.zeta off

private theorem exists_extension_grading_line (X : ExactModuleSystem m Ω κ) (g : FinitaryGLZModPow p m) (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ (M : FiniteLengthSystem.{0} (Kb p)) (Φ : Ω.toPP.Hom M.toPP) (h : FiniteLengthSystem.PreservesLength Φ) (n : Lvl M),
      (∀ N ∈ {N | LivesOffFrameVector g l N}, n.Keeps (homFiltration h (X.ζ N))) ∧
      ∀ {N : Sm p m} {x : Ω.F}, N.FG → N ≤ hyp g l → X.Over {N | LivesOffFrameVector g l N} x → n.Keeps (homFiltration h (x ⊞₂ X.ζ N)) ∧
        homFiltration h (x ⊞₂ X.ζ (N ⊔ ln (JetTheory.fr g l) j)) = homFiltration h (x ⊞₂ X.ζ N) ⊞₂ n.up := by
  obtain ⟨M, Φ, h, o, opp, keeps⟩ := X.rm g l j hj
  let n : Lvl M := ⟨homFiltration h (X.ζ (ln (JetTheory.fr g l) j)), o, opp⟩
  have off : ∀ N ∈ {N | LivesOffFrameVector g l N}, n.Keeps (homFiltration h (X.ζ N)) := fun N hN => keeps N (.inr hN)
  refine ⟨M, Φ, h, n, off, fun {N x} hN hN' hx => ⟨(hx.box (.zeta (.inl ⟨hN, hN'⟩))) M Φ h n off, ?_⟩⟩
  rw [X.zeta_sup (.inl hN) (.inl (fg_line _ _)) (SplitModules.disjoint_line hN' j)]
  simp only [homFiltration, FiniteLengthSystem.mapFiltration_box]
  exact (n.opp.box_assoc (hx M Φ h n off) (off N (.inl ⟨hN, hN'⟩))).symm
section Rm
variable {g : FinitaryGLZModPow p m} {l j : ℕ} (hj : j ≤ m + 1) {N : Sm p m} (hN : N.FG) (hN' : N ≤ hyp g l)
  (hx : X.Over {N | LivesOffFrameVector g l N} x) (hy : X.Over {N | LivesOffFrameVector g l N} y)
include hj hN hN' hx hy
theorem near_of_near_box_zeta_sup_ln (h : Near (x ⊞₂ X.ζ (N ⊔ ln (JetTheory.fr g l) j)) (y ⊞₂ X.ζ (N ⊔ ln (JetTheory.fr g l) j)) c) :
    Near (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, lg, n, -, add⟩ := exists_extension_grading_line X g l hj
  rw [← near_homFiltration lg, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (near_homFiltration lg).1 (h.cancel n.opp (add hN hN' hx).1 (add hN hN' hy).1)
theorem shifts_of_shifts_box_zeta_sup_ln (hφ : X.OverOp {N | LivesOffFrameVector g l N} φ)
    (h : Shifts φ (x ⊞₂ X.ζ (N ⊔ ln (JetTheory.fr g l) j)) (y ⊞₂ X.ζ (N ⊔ ln (JetTheory.fr g l) j)) c) :
    Shifts φ (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, lg, n, off, add⟩ := exists_extension_grading_line X g l hj
  rw [← shifts_homFiltration lg, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (shifts_homFiltration lg).1
    (h.cancel n.opp (add hN hN' hx).1 (add hN hN' hy).1 (Lvl.com_iff_stab_up_step_and_dn_step.1 (hφ M Φ lg n off)).2)
end Rm
theorem near_of_near_box_zeta_iSup_ln (g : FinitaryGLZModPow p m) (s : Finset ℕ) {j : ℕ → ℕ} (hj : ∀ l ∈ s, j l ≤ m + 1)
    (hx : ∀ l ∈ s, X.Over {N | LivesOffFrameVector g l N} x) (hy : ∀ l ∈ s, X.Over {N | LivesOffFrameVector g l N} y)
    (h : Near (x ⊞₂ X.ζ (⨆ l ∈ s, ln (JetTheory.fr g l) (j l))) (y ⊞₂ X.ζ (⨆ l ∈ s, ln (JetTheory.fr g l) (j l))) c) :
    Near x y c := by
  induction s using Finset.induction_on with
  | empty => simpa [X.laws.bot] using h
  | insert l s hl ih =>
    have mem := Finset.mem_insert_self l s
    rw [Finset.iSup_insert, sup_comm] at h
    refine ih (fun a ha => hj a (Finset.mem_insert_of_mem ha)) (fun a ha => hx a (Finset.mem_insert_of_mem ha))
      (fun a ha => hy a (Finset.mem_insert_of_mem ha)) (near_of_near_box_zeta_sup_ln (hj l mem) ?_ ?_ (hx l mem) (hy l mem) h)
    · exact Submodule.fg_biSup _ _ fun a _ => fg_line _ _
    · exact iSup₂_le fun a ha => (SplitModules.ln_le_span_singleton₂ _ _).trans (SplitModules.span_frame_le_hyperplane g fun e => hl (e ▸ ha))

variable (X) in
def ModuleWeightFixedProperty (k : ℕ →₀ ℤ) (B : Sm p m) : Prop := FamilyLevelFixedProperty (X.wl k) p fun _ (_ : Unit) => X.ζ B
namespace ModuleWeightFixedProperty
variable {k k' : ℕ →₀ ℤ} {B B' : Sm p m}
theorem of_homog (h : IsAdmissibleModule B) (e : Homog k B) : X.ModuleWeightFixedProperty k B := FamilyLevelFixedProperty.of_keeps fun _ _ => X.weightedLevel_keeps_zeta_of_homog h e
theorem add (h : X.ModuleWeightFixedProperty k B) (h' : X.ModuleWeightFixedProperty k' B) : X.ModuleWeightFixedProperty (k + k') B := familyLevelFixedProperty_weightLevel_add h h'
theorem of_smul (e : ℕ) (h : X.ModuleWeightFixedProperty ((p ^ e : ℤ) • k) B) : X.ModuleWeightFixedProperty k B := familyLevelFixedProperty_of_pow_smul e h
theorem map {g : FinitaryGLZModPow p m} (hg : GrMap g k k') (hB : IsAdmissibleModule B) (h : X.ModuleWeightFixedProperty k B) : X.ModuleWeightFixedProperty k' (mv g B) := by
  have moved := X.fp_a (g := g) h
  simp only [X.moveLevel_weightLevel hg, X.a_zeta g hB] at moved
  exact moved
theorem sup (hB : IsAdmissibleModule B) (hB' : IsAdmissibleModule B') (d : Disjoint B B') (h : X.ModuleWeightFixedProperty k B) (h' : X.ModuleWeightFixedProperty k B') :
    X.ModuleWeightFixedProperty k (B ⊔ B') := by
  rw [ModuleWeightFixedProperty, X.zeta_sup hB hB' d]
  exact FamilyLevelFixedProperty.box h h'
private theorem swap {A : Sm p m} (n : Lvl Ω) (hn : n.up = X.ζ A) (hA : IsAdmissibleModule A) (hB : IsAdmissibleModule B) (hB' : IsAdmissibleModule B')
    (sup : B' ⊔ A = B ⊔ A) (inf : B' ⊓ A = B ⊓ A) (keeps : n.Keeps (X.ζ B')) (up : (X.wl k).Keeps n.up)
    (com : n.Keeps (X.wl k).up ∧ n.Keeps (X.wl k).dn) (h : X.ModuleWeightFixedProperty k B) : X.ModuleWeightFixedProperty k B' := by
  obtain ⟨c, hc⟩ := FamilyLevelFixedProperty.box h (FamilyLevelFixedProperty.of_keeps fun _ _ => up)
  have ml : X.ζ B ⊞₂ n.up = X.ζ B' ⊞₂ n.up := by rw [hn, X.laws.mod _ _ hB hA, X.laws.mod _ _ hB' hA, sup, inf]
  exact ⟨c, hc.mono fun D hD i => Lvl.IsFinePeriodic.cancel keeps com.1 com.2 (ml ▸ hD i)⟩
private theorem drop_line {a : ℕ} (hB : B.FG) (off : B ≤ hyp 1 a) (line : B' ≤ sp (eA a)) (h : X.ModuleWeightFixedProperty k (B ⊔ B')) :
    X.ModuleWeightFixedProperty (k.erase a) B := by
  obtain ⟨j, hj, rfl⟩ := SplitModules.eq_line_of_le_span line
  have erase : k.erase a = k + Finsupp.single a (-k a) := by
    rw [Finsupp.single_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  obtain ⟨c, hc⟩ := h.add (of_homog (.inl (hB.sup (fg_line _ _))) (SplitModules.homog_single off line (-k a)))
  rw [← erase] at hc
  have lives := over_weightLevel (X := X) (𝒩 := {N | LivesOffFrameVector 1 a N}) (k := k.erase a) fun l hl =>
    SplitModules.livesOffFrameVector_of_ne fun e => hl (e ▸ Finsupp.erase_same)
  refine ⟨c, hc.mono fun D hD i f hf per => ?_⟩
  have removed := shifts_of_shifts_box_zeta_sup_ln (g := 1) hj hB off .zero .zero (.fn lives.1 lives.2 f)
    (by rw [zero_box]; exact hD i f hf per)
  simpa only [zero_box] using removed
theorem proj (hB : B.FG) (a : ℕ) (h : X.ModuleWeightFixedProperty k B) : X.ModuleWeightFixedProperty (k.erase a) (B.map (prj a)) := by
  have line : (sp (eA a) : Sm p m).FG := Submodule.fg_span_singleton _
  have fg : ((B ⊔ sp (eA a)) ⊓ hyp 1 a).FG := fg_of_le (hB.sup line) inf_le_left
  have adm : IsAdmissibleModule ((B ⊔ sp (eA a)) ⊓ hyp 1 a ⊔ B ⊓ sp (eA a)) := .inl (fg.sup (fg_of_le hB inf_le_left))
  rw [SplitModules.map_prj]
  refine drop_line fg inf_le_right (B' := B ⊓ sp (eA a)) inf_le_right ?_
  exact swap (X.nl a) (X.nl_up_eq_zeta_span_eA a) (.inl line) (.inl hB) adm (SplitModules.split_sup (SplitModules.isCompl_name a) B)
    (SplitModules.split_inf (SplitModules.isCompl_name a) B) (X.weightedLevel_keeps_zeta_of_homog adm (SplitModules.homog_single inf_le_right inf_le_right 1))
    (X.weightedLevel_keeps_up_and_dn k _).1 (X.weightedLevel_keeps_up_and_dn _ k) h
theorem inf (hB : B.FG) (a : ℕ) (h : X.ModuleWeightFixedProperty k B) : X.ModuleWeightFixedProperty (k.erase a) (B ⊓ hyp 1 a) := by
  have fg : (B ⊓ hyp 1 a).FG := fg_of_le hB inf_le_left
  have adm : IsAdmissibleModule (B ⊓ hyp 1 a ⊔ (B ⊔ hyp 1 a) ⊓ sp (eA a)) :=
    .inl (fg.sup (fg_of_le (Submodule.fg_span_singleton _) inf_le_right))
  refine drop_line fg inf_le_right (B' := (B ⊔ hyp 1 a) ⊓ sp (eA a)) inf_le_right ?_
  refine swap (X.nl a).neg (X.nameLevel_down a) (.inr (cof_hyp 1 a)) (.inl hB) adm ?_ ?_
    (X.weightedLevel_keeps_zeta_of_homog adm (SplitModules.homog_single inf_le_right inf_le_right 1)).symm (X.weightedLevel_keeps_up_and_dn k _).2
    ⟨(X.weightedLevel_keeps_up_and_dn _ k).1.symm, (X.weightedLevel_keeps_up_and_dn _ k).2.symm⟩ h
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact SplitModules.split_sup (SplitModules.isCompl_name a).symm B
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact SplitModules.split_inf (SplitModules.isCompl_name a).symm B
theorem fam (h : X.ModuleWeightFixedProperty k B) (ι : Type) : FamilyLevelFixedProperty (X.wl k) p fun _ (_ : ι) => X.ζ B := h.comp fun _ _ => ()
end ModuleWeightFixedProperty
end ExactModuleSystem

end AbcFoundations.WittJets
