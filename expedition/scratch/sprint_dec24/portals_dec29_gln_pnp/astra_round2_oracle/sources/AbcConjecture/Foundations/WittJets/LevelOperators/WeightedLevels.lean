module

public import AbcConjecture.Foundations.WittJets.Definitions.WittAction
public import AbcConjecture.Foundations.WittJets.LevelOperators.FineFunctions
import AbcConjecture.Foundations.WittJets.ExactJets.Gradings
import AbcConjecture.Foundations.WittJets.LevelOperators.CoordinateModules.Basic
import AbcConjecture.Foundations.HadamardValuedLattices.LevelFunctions.LevelSets

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory

section Modules
variable {p m : ℕ}
abbrev sp (v : AA p m) : Sm p m := Submodule.span _ {v}
def onW (p m : ℕ) (k : ℕ →₀ ℤ) (c : ℤ) : Sm p m := Finsupp.supported _ _ {l | k l = c}
def GrMap (g : FinitaryGLZModPow p m) (k k' : ℕ →₀ ℤ) : Prop := ∀ c, mv g (onW p m k c) = onW p m k' c
def Homog (k : ℕ →₀ ℤ) (N : Sm p m) : Prop := N = ⨆ c, N ⊓ onW p m k c
def shL (a : ℕ) (u : AA p m) : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m :=
  LinearMap.id + (Finsupp.lapply a).smulRight (u.erase a)
theorem shearLinear_apply (a : ℕ) (u v : AA p m) : shL a u v = v + v a • u.erase a := rfl
theorem shearLinear_neg_shearLinear (a : ℕ) (u v : AA p m) : shL a (-u) (shL a u v) = v := by simp [shearLinear_apply]
def basisShear (a : ℕ) (u : AA p m) : FinitaryGLZModPow p m :=
  ⟨{ shL a u with
      invFun := shL a (-u), left_inv := shearLinear_neg_shearLinear a u, right_inv := fun v => by simpa using shearLinear_neg_shearLinear a (-u) v },
    (eventually_gt_atTop a).mono fun l hl => by
      change shL a u _ = _
      simp [shearLinear_apply, Finsupp.single_eq_of_ne hl.ne]⟩
theorem basisShear_apply (a : ℕ) (u v : AA p m) : (basisShear a u).1 v = v + v a • u.erase a := rfl
theorem basisShear_add (a : ℕ) (u u' : AA p m) : basisShear a (u + u') = basisShear a u * basisShear a u' := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change _ = (basisShear a u).1 ((basisShear a u').1 v)
  simp only [basisShear_apply, Finsupp.erase_add, smul_add, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_same,
    _root_.smul_zero, add_zero]
  abel
theorem basisShear_zero (a : ℕ) : basisShear a (0 : AA p m) = 1 := Subtype.ext (LinearEquiv.ext fun v => by simp [basisShear_apply])
theorem mem_hyp {a : ℕ} {v : AA p m} : v ∈ hyp (1 : FinitaryGLZModPow p m) a ↔ v a = 0 := CoordinateModules.mem_hyp_one
def prj (a : ℕ) : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m := LinearMap.id - (Finsupp.lsingle a).comp (Finsupp.lapply a)
def ph (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : Sm p m := sp (p ^ i • (eA a + s • eA b)) ⊔ sp (p ^ (i + 1) • eA b)
end Modules

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {ι : Type}

namespace ExactModuleSystem
def a : FinitaryGLZModPow p m →* ValuePreservingAut (Ω.Sub Unit) := ofAct X.act
theorem a_zeta (g : FinitaryGLZModPow p m) {N : Sm p m} (h : IsAdmissibleModule N) : X.a g • X.ζ N = X.ζ (mv g N) := X.equi g N h
def mvL (g : FinitaryGLZModPow p m) (N : Lvl Ω) : Lvl Ω := N.map (X.act.keepsLg g)
theorem a_mul_tor (g : FinitaryGLZModPow p m) (N : Lvl Ω) (D : ℕ) (t : (Kb p)ˣ) :
    X.a g * ofUnit (N.tor p D t) = ofUnit ((X.mvL g N).tor p D t) * X.a g := by
  rw [a, ofAct_mul_ofUnit, N.map_tor (X.act.keepsLg g)]; rfl
theorem fp_a {g : FinitaryGLZModPow p m} {N : Lvl Ω} {y : ℕ → ι → Ω.F} (h : FamilyLevelFixedProperty N p y) :
    FamilyLevelFixedProperty (X.mvL g N) p fun D i => X.a g • y D i :=
  h.imp fun _ hc => hc.mono fun _ hD i => (Lvl.IsFinePeriodic.map_iff (X.act.keepsLg g)).2 (hD i)

theorem opp_split {A A' : Sm p m} (hA : A.FG) (hA' : Cof A') (h : IsCompl A A') : Fil.Opp (X.ζ A) (X.ζ A') :=
  X.laws.toExactModuleModularLaw.opp (.inl hA) (.inr hA') h
def spl {A A' : Sm p m} (hA : A.FG) (hA' : Cof A') (h : IsCompl A A') : Lvl Ω := ⟨_, _, X.opp_split hA hA' h⟩
theorem spl_keeps {A A' N : Sm p m} (hA : A.FG) (hA' : Cof A') (h : IsCompl A A') (hN : IsAdmissibleModule N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : (X.spl hA hA' h).Keeps (X.ζ N) := X.laws.toExactModuleModularLaw.keeps hA hA' h hN e
theorem zeta_sup {N N' : Sm p m} (h : IsAdmissibleModule N) (h' : IsAdmissibleModule N') (d : Disjoint N N') :
    X.ζ (N ⊔ N') = X.ζ N ⊞₂ X.ζ N' := (X.laws.toExactModuleModularLaw.box_of_disjoint h h' d).symm
private theorem law_line_eq {a : ℕ} {v w : AA p m} (hv : v a = 1) (hw : w a = 1) :
    (X.ζ (sp v)).law = (X.ζ (sp w)).law := by
  have opp := fun {v : AA p m} (h : v a = 1) =>
    X.opp_split (Submodule.fg_span_singleton v) (CoordinateModules.cof_hyp_one a) (CoordinateModules.isCompl_line h)
  rw [(opp hv).symm.law, (opp hw).symm.law]
theorem law_line {a : ℕ} {v : AA p m} (h : v a = 1) : (X.ζ (sp v)).law = (X.ζ (sp (eA 0))).law := by
  rcases eq_or_ne a 0 with rfl | ne
  · exact X.law_line_eq h (by simp)
  · exact (X.law_line_eq (w := eA 0 + eA a) h (by simp [ne])).trans (X.law_line_eq (a := 0) (by simp [ne]) (by simp))
theorem atomless (c : ℝ) : (X.ζ (sp (eA 0))).law {c} = 0 := by
  have fg : (sp (eA 0 : AA p m)).FG := Submodule.fg_span_singleton _
  refine X.laws.atom (.inl fg) (fun h0 => ?_) c
  have len : rlen (sp (eA 0 : AA p m)) ⊥ = (m + 1 : ℕ) := by
    rw [sp, ← line_top]
    exact length_ln_of_isUnimodularVector (isUnimodularVector_frameVector 1 0) le_rfl
  have sq := X.laws.toExactModuleModularLaw.nrm_sq_fg fg
  rw [h0, len, nrm_zero, zero_pow two_ne_zero] at sq
  exact (mul_pos X.laws.pos (by positivity)).ne sq

theorem exists_cells : ∃ C : CellAlg (ℕ → ℝ) (Ω.Sub Unit), ∀ l c,
    C.cell {x | c ≤ x l} = (X.ζ (sp (eA l))).step c ∧ C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.laws.toExactModuleModularLaw.comm_frame 1).exists_cells.imp fun _ h => h.1
def C : CellAlg (ℕ → ℝ) (Ω.Sub Unit) := X.exists_cells.choose
def _root_.AbcFoundations.WittJets.lin (k : ℕ →₀ ℤ) (x : ℕ → ℝ) : ℝ := k.sum fun l c => c * x l
private theorem cell_up (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ x l} = (X.ζ (sp (eA l))).step c :=
  (X.exists_cells.choose_spec l c).1
private theorem cell_dn (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.exists_cells.choose_spec l c).2
private theorem lin_zero : lin 0 = 0 := funext fun _ => Finsupp.sum_zero_index
private theorem lin_single (a : ℕ) : lin (Finsupp.single a 1) = fun x => x a := by
  funext x
  simp [lin]
private theorem lin_add (k k' : ℕ →₀ ℤ) : lin (k + k') = lin k + lin k' :=
  funext fun _ => Finsupp.sum_add_index' (by simp) (by simp [add_mul])
private theorem lin_smul (c : ℤ) (k : ℕ →₀ ℤ) : lin (c • k) = fun x => c * lin k x := by
  funext x
  rw [lin, Finsupp.sum_smul_index' (by simp), lin, Finsupp.mul_sum]
  simp [mul_assoc]
private theorem lin_neg (k : ℕ →₀ ℤ) : lin (-k) = -lin k := by
  funext x
  simpa using congrFun (lin_smul (-1) k) x
theorem isL2_linear (k : ℕ →₀ ℤ) : IsL2 X.C (lin k) :=
  ⟨Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).const_mul _, memLp_finsetSum _ fun l _ =>
    (LevelFunctions.memLp_of_cells X.C (measurable_pi_apply l) (X.cell_up l)).const_mul _⟩
def wl (k : ℕ →₀ ℤ) : Lvl Ω := cellLevel (X.isL2_linear k)
def nl (a : ℕ) : Lvl Ω := X.wl (Finsupp.single a 1)
private theorem weightLevel_eq_cellLevel {k : ℕ →₀ ℤ} {f : (ℕ → ℝ) → ℝ} (e : lin k = f) (hf : IsL2 X.C f) : X.wl k = cellLevel hf := by
  subst e
  rfl
private theorem nameLevel_eq_split (a : ℕ) :
    X.nl a = X.spl (Submodule.fg_span_singleton (eA a)) (CoordinateModules.cof_hyp_one a) (CoordinateModules.isCompl_line (by simp)) :=
  (X.weightLevel_eq_cellLevel (lin_single a) (lin_single a ▸ X.isL2_linear _)).trans (cellLevel_eq _ (X.cell_up a) (X.cell_dn a))
private theorem weightLevel_add (k k' : ℕ →₀ ℤ) :
    (X.wl (k + k')).up = (X.wl k).up ⊞₂ (X.wl k').up ∧ (X.wl (k + k')).dn = (X.wl k).dn ⊞₂ (X.wl k').dn := by
  rw [X.weightLevel_eq_cellLevel (lin_add k k') ((X.isL2_linear k).add (X.isL2_linear k'))]
  have e := (X.isL2_linear k).mem.toLp_add (X.isL2_linear k').mem
  exact ⟨(congrArg X.C.lev e).trans (X.C.lev_add _ _),
    (congrArg (fun f => X.C.lev (-f)) e).trans ((congrArg X.C.lev (neg_add _ _)).trans (X.C.lev_add _ _))⟩
private theorem weightedLevel_zero_up_and_dn : (X.wl 0).up = 0 ∧ (X.wl 0).dn = 0 := by
  rw [X.weightLevel_eq_cellLevel lin_zero ⟨measurable_zero, .zero⟩]
  exact ⟨X.C.lev_zero, (congrArg X.C.lev neg_zero).trans X.C.lev_zero⟩
theorem nl_up_eq_zeta_span_eA (a : ℕ) : (X.nl a).up = X.ζ (sp (eA a)) := congrArg Lvl.up (X.nameLevel_eq_split a)
theorem nameLevel_down (a : ℕ) : (X.nl a).dn = X.ζ (hyp 1 a) := congrArg Lvl.dn (X.nameLevel_eq_split a)
private theorem weightLevel_indicator_eq_zeta (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.wl k).up = X.ζ (CoordinateModules.co p m s) ∧ (X.wl k).dn = X.ζ (CoordinateModules.co p m (s : Set ℕ)ᶜ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := Finsupp.ext (by simpa using hk)
    simpa [CoordinateModules.co, X.laws.bot, X.laws.top] using X.weightedLevel_zero_up_and_dn
  | insert a s ha ih =>
    have split : k = Finsupp.single a 1 + k.erase a := by
      rw [← show k a = 1 by simp [hk], Finsupp.single_add_erase]
    obtain ⟨up, dn⟩ := ih (k := k.erase a) fun l => by
      rcases eq_or_ne l a with rfl | ne
      · simp [ha]
      · simp [hk, ne]
    have sub : ({a} : Set ℕ) ⊆ (s : Set ℕ)ᶜ := by simpa using ha
    rw [split, (X.weightLevel_add _ _).1, (X.weightLevel_add _ _).2, up, dn, ← nl, nl_up_eq_zeta_span_eA, nameLevel_down, sp, CoordinateModules.span_basis_eq_coordinate, CoordinateModules.hyp_one,
      Finset.coe_insert, Set.insert_eq, Set.compl_union]
    constructor
    · rw [CoordinateModules.co, CoordinateModules.co, CoordinateModules.co, Finsupp.supported_union]
      exact X.laws.toExactModuleModularLaw.box_of_disjoint (.inl (by simpa using CoordinateModules.fg_co {a})) (.inl (CoordinateModules.fg_co s))
        (Finsupp.disjoint_supported_supported (Set.subset_compl_iff_disjoint_right.1 sub))
    · rw [CoordinateModules.co, CoordinateModules.co, CoordinateModules.co, Finsupp.supported_inter]
      exact X.laws.toExactModuleModularLaw.box_of_codisjoint (.inr (CoordinateModules.cof_co (by simp))) (.inr (CoordinateModules.cof_co (by simp)))
        ((CoordinateModules.isCompl_co {a}).symm.codisjoint.mono_right (Finsupp.supported_mono sub))
theorem weightedLevel_up_dn_of_indicator (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.wl k).up = X.ζ (onW p m k 1) ∧ (X.wl k).dn = X.ζ (onW p m k 0) := by
  have one : {l | k l = 1} = (s : Set ℕ) := by
    ext l
    simp [hk]
  have zero : {l | k l = 0} = (s : Set ℕ)ᶜ := by
    ext l
    simp [hk]
  rw [onW, onW, one, zero]
  exact X.weightLevel_indicator_eq_zeta s hk
theorem level_zero_eq_nameLevel : X.lv 0 = X.nl 0 := Lvl.ext (by simp [nl_up_eq_zeta_span_eA, lv]) (X.nameLevel_down 0).symm
theorem weightedLevel_neg (k : ℕ →₀ ℤ) : X.wl (-k) = (X.wl k).neg := by
  rw [X.weightLevel_eq_cellLevel (lin_neg k) ⟨(X.isL2_linear k).meas.neg, (X.isL2_linear k).mem.neg⟩]
  have e := (X.isL2_linear k).mem.toLp_neg
  exact Lvl.ext (congrArg X.C.lev e) ((congrArg (fun f => X.C.lev (-f)) e).trans (congrArg X.C.lev (neg_neg _)))
theorem weightedLevel_keeps_up_and_dn (k k' : ℕ →₀ ℤ) : (X.wl k).Keeps (X.wl k').up ∧ (X.wl k).Keeps (X.wl k').dn :=
  ⟨X.C.keeps_lev _ _, X.C.keeps_lev _ _⟩
private theorem weightedLevel_ind_up_and_dn (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) :
    ((CoordinateModules.co p m {l | k l = c}).FG ∧ Cof (CoordinateModules.co p m {l | k l = c}ᶜ)) ∧
    (X.wl (CoordinateModules.ind k c)).up = X.ζ (CoordinateModules.co p m {l | k l = c}) ∧
      (X.wl (CoordinateModules.ind k c)).dn = X.ζ (CoordinateModules.co p m {l | k l = c}ᶜ) := by
  have e : {l | k l = c} = (k.support.filter (k · = c) : Set ℕ) := by
    ext l
    simpa using fun h => h ▸ hc
  have mem : ∀ l, l ∈ k.support.filter (k · = c) ↔ k l = c := fun l => (Set.ext_iff.1 e l).symm
  rw [e]
  exact ⟨⟨CoordinateModules.fg_co _, CoordinateModules.cof_co (by rw [compl_compl]; exact Finset.finite_toSet _)⟩,
    X.weightLevel_indicator_eq_zeta _ fun l => by simp only [CoordinateModules.ind_apply k hc, mem]⟩
private def keepGrp (z : Ω.F) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | (X.wl k).Keeps z}
  zero_mem' := by
    change Fil.Keeps _ _ z
    rw [X.weightedLevel_zero_up_and_dn.1, X.weightedLevel_zero_up_and_dn.2]
    exact fun a => by simp [Fil.KeepsSub]
  add_mem' {k k'} h h' := by
    change Fil.Keeps _ _ z
    rw [(X.weightLevel_add k k').1, (X.weightLevel_add k k').2]
    exact (X.wl k').opp.box_keeps (X.wl k).opp (X.weightedLevel_keeps_up_and_dn k' k).1 (X.weightedLevel_keeps_up_and_dn k' k).2 h' h
  neg_mem' {k} h := by
    change (X.wl (-k)).Keeps z
    rw [weightedLevel_neg]
    exact Fil.Keeps.symm h
theorem weightedLevel_keeps_zeta_of_homog {k : ℕ →₀ ℤ} {N : Sm p m} (h : IsAdmissibleModule N) (e : Homog k N) : (X.wl k).Keeps (X.ζ N) := by
  have mem : ∑ c ∈ k.frange, c • CoordinateModules.ind k c ∈ X.keepGrp (X.ζ N) := sum_mem fun c hc => zsmul_mem (by
    obtain ⟨⟨fg, cof⟩, up, dn⟩ := X.weightedLevel_ind_up_and_dn k (Finsupp.mem_frange.1 hc).1
    change Fil.Keeps _ _ _
    rw [up, dn]
    exact X.spl_keeps fg cof (CoordinateModules.isCompl_co _) h (CoordinateModules.split_of_homog e c)) c
  rwa [CoordinateModules.sum_ind k subset_rfl] at mem
theorem weightLevel_commute (k k' : ℕ →₀ ℤ) (f : ℝ → Kb p) : (X.wl k).CommutesWithLevel₂ ((X.wl k').fn f) :=
  Lvl.com_fn_of_keeps (X.weightedLevel_keeps_up_and_dn k k').1 (X.weightedLevel_keeps_up_and_dn k k').2 f
private def moveGrp (g : FinitaryGLZModPow p m) : AddSubgroup ((ℕ →₀ ℤ) × (ℕ →₀ ℤ)) where
  carrier := {q | X.mvL g (X.wl q.1) = X.wl q.2}
  zero_mem' := Lvl.ext ((congrArg (X.act.fil g) X.weightedLevel_zero_up_and_dn.1).trans ((X.act.fil_zero g).trans X.weightedLevel_zero_up_and_dn.1.symm))
    ((congrArg (X.act.fil g) X.weightedLevel_zero_up_and_dn.2).trans ((X.act.fil_zero g).trans X.weightedLevel_zero_up_and_dn.2.symm))
  add_mem' {q q'} h h' := by
    have up : ∀ {N N'}, X.mvL g N = N' → X.act.fil g N.up = N'.up := congrArg Lvl.up
    have dn : ∀ {N N'}, X.mvL g N = N' → X.act.fil g N.dn = N'.dn := congrArg Lvl.dn
    refine Lvl.ext ?_ ?_
    · change X.act.fil g (X.wl (q.1 + q'.1)).up = (X.wl (q.2 + q'.2)).up
      rw [(X.weightLevel_add _ _).1, (X.weightLevel_add _ _).1, X.act.fil_box, up h, up h']
    · change X.act.fil g (X.wl (q.1 + q'.1)).dn = (X.wl (q.2 + q'.2)).dn
      rw [(X.weightLevel_add _ _).2, (X.weightLevel_add _ _).2, X.act.fil_box, dn h, dn h']
  neg_mem' {q} h := by
    change X.mvL g (X.wl (-q.1)) = X.wl (-q.2)
    rw [weightedLevel_neg, weightedLevel_neg]
    exact congrArg Lvl.neg h
private theorem ind_pair_mem_moveGrp {g : FinitaryGLZModPow p m} {k k' : ℕ →₀ ℤ} (h : GrMap g k k') (c : ℤ) :
    (CoordinateModules.ind k c, CoordinateModules.ind k' c) ∈ X.moveGrp g := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [CoordinateModules.ind_zero, CoordinateModules.ind_zero]
    exact zero_mem _
  obtain ⟨⟨fg, cof⟩, up, dn⟩ := X.weightedLevel_ind_up_and_dn k hc
  obtain ⟨-, up', dn'⟩ := X.weightedLevel_ind_up_and_dn k' hc
  have off : mv g (CoordinateModules.co p m {l | k l = c}ᶜ) = CoordinateModules.co p m {l | k' l = c}ᶜ := by
    rw [CoordinateModules.co_ne, CoordinateModules.co_ne, mv, Submodule.map_iSup]
    exact iSup_congr fun c' => h c'
  refine Lvl.ext ?_ ?_
  · change X.act.fil g (X.wl (CoordinateModules.ind k c)).up = (X.wl (CoordinateModules.ind k' c)).up
    rw [up, up', X.equi g _ (.inl fg)]
    exact congrArg X.ζ (h c)
  · change X.act.fil g (X.wl (CoordinateModules.ind k c)).dn = (X.wl (CoordinateModules.ind k' c)).dn
    rw [dn, dn', X.equi g _ (.inr cof), off]
theorem moveLevel_weightLevel {g : FinitaryGLZModPow p m} {k k' : ℕ →₀ ℤ} (h : GrMap g k k') : X.mvL g (X.wl k) = X.wl k' := by
  have mem : ∑ c ∈ k.frange ∪ k'.frange, c • (CoordinateModules.ind k c, CoordinateModules.ind k' c) ∈ X.moveGrp g :=
    sum_mem fun c _ => zsmul_mem (X.ind_pair_mem_moveGrp h c) c
  have e : ∑ c ∈ k.frange ∪ k'.frange, c • (CoordinateModules.ind k c, CoordinateModules.ind k' c) = (k, k') :=
    Prod.ext (Prod.fst_sum.trans (CoordinateModules.sum_ind k Finset.subset_union_left))
      (Prod.snd_sum.trans (CoordinateModules.sum_ind k' Finset.subset_union_right))
  rwa [e] at mem
theorem moveLevel_level {g : FinitaryGLZModPow p m} (h : mv g (hyp 1 0) = hyp 1 0) {u : AA p m} (hu : g.1 (eA 0) = eA 0 + u.erase 0)
    (v : AA p m) : X.mvL g (X.lv v) = X.lv (u + g.1 (v.erase 0)) := by
  have off : g.1 (v.erase 0) 0 = 0 :=
    mem_hyp.1 (h.le (Submodule.mem_map_of_mem (mem_hyp.2 Finsupp.erase_same)))
  have e : g.1 (eA 0 + v.erase 0) = eA 0 + (u + g.1 (v.erase 0)).erase 0 := by
    rw [map_add, hu, Finsupp.erase_add, Finsupp.erase_of_notMem_support (f := g.1 _) (by simpa using off), add_assoc]
  refine Lvl.ext ?_ ?_
  · refine (X.equi g _ (.inl (Submodule.fg_span_singleton _))).trans (congrArg X.ζ ?_)
    rw [mv, Submodule.map_span, Set.image_singleton]
    exact congrArg sp e
  · exact (X.equi g _ (.inr (CoordinateModules.cof_hyp_one 0))).trans (congrArg X.ζ h)
theorem lv_keeps_zeta_of_le_hyperplane (v : AA p m) {N : Sm p m} (h : IsAdmissibleModule N) (hN : N ≤ hyp 1 0) : (X.lv v).Keeps (X.ζ N) :=
  X.laws.toExactModuleModularLaw.keeps_of_le (Submodule.fg_span_singleton _) (CoordinateModules.cof_hyp_one 0) (CoordinateModules.isCompl_line (by simp)) h (.inr hN)

variable {X} {k k' : ℕ →₀ ℤ} {y : ℕ → ι → Ω.F}
theorem familyLevelFixedProperty_weightLevel_add (h : FamilyLevelFixedProperty (X.wl k) p y) (h' : FamilyLevelFixedProperty (X.wl k') p y) : FamilyLevelFixedProperty (X.wl (k + k')) p y := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.weightLevel_eq_cellLevel (lin_add k k') ((X.isL2_linear k).add (X.isL2_linear k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i => fp_add _ _ (hD.1 i) (hD.2 i)⟩
theorem familyLevelFixedProperty_weightLevel_neg (h : FamilyLevelFixedProperty (X.wl k) p y) : FamilyLevelFixedProperty (X.wl (-k)) p y := X.weightedLevel_neg k ▸ h.neg
theorem sim_tor_add (h : FamilyLevelFixedProperty (X.wl k) p y) (h' : FamilyLevelFixedProperty (X.wl k') p y) (t : ι → (Kb p)ˣ) :
    Sim p (fun D i => ofUnit ((X.wl (k + k')).tor p D (t i)) • y D i)
      fun D i => ofUnit ((X.wl k).tor p D (t i) * (X.wl k').tor p D (t i)) • y D i := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.weightLevel_eq_cellLevel (lin_add k k') ((X.isL2_linear k).add (X.isL2_linear k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i =>
    near_tor_add _ _ (Fact.out : p.Prime).ne_zero (hD.1 i) (hD.2 i) (t i)⟩
theorem familyLevelFixedProperty_of_pow_smul {y : Ω.F} (e : ℕ) (h : FamilyLevelFixedProperty (X.wl ((p ^ e : ℤ) • k)) p fun _ (_ : Unit) => y) :
    FamilyLevelFixedProperty (X.wl k) p fun _ (_ : Unit) => y := by
  have lin_eq : lin ((p ^ e : ℤ) • k) = fun x => (p : ℝ) ^ e * lin k x := by
    rw [lin_smul]
    norm_cast
  rw [X.weightLevel_eq_cellLevel lin_eq ((X.isL2_linear k).mul _)] at h
  obtain ⟨c, h⟩ := h
  obtain ⟨D₀, h⟩ := eventually_atTop.1 h
  refine ⟨c * (p : ℝ) ^ e, (eventually_ge_atTop (D₀ + e)).mono fun D hD i => ?_⟩
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hD)
  exact fp_of_mul _ (Fact.out : p.Prime).ne_zero e (h D (le_of_add_le_add_right hD) i)
end ExactModuleSystem

end AbcFoundations.WittJets
