module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Basic
public import AbcConjecture.Foundations.WittJets.Definitions.LimitStructures
import AbcConjecture.Foundations.WittJets.LiouvillePoints.BlockFrames.Basic

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

noncomputable section

namespace AbcFoundations.WittJets
open Heights BlockFrames

def siz (R : Regime) (τ : Fin 7 → ℝ≥0) : BlockName₂ R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.l * R.J i
  | (_, true) => R.LogScaleSq

variable {R : Regime} {τ : Fin 7 → ℝ≥0} {Z : BlockName₂ R.n → IntVariableSeq} {y : Pt IntegerSeq}

private theorem isSize_and_sz_eq_pick (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : BlockName₂ R.n) :
    R.IsSize (siz R τ α) ∧ R.sz (siz R τ α) = pick (fun β => τ β.l) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [isSize_mul_J (hτ β.l).1 (hτ β.l).2, isSize_logScaleSq]

theorem exists_config₂ (R : Regime) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z, R.Config Z (siz R τ) := by
  obtain ⟨Z, hZ, -⟩ := Regime.fresh_config (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (isSize_and_sz_eq_pick hτ α).1
  exact ⟨Z, hZ⟩

theorem adm_intCast (hτ : ∀ l, 0 < τ l) (y : Pt ℤ) : Adm R τ fun l => (y l : IntegerSeq) := by
  refine fun l => ⟨Regime.exp_const _, ?_⟩
  exact (Regime.lim_eq (tendsto_posLog_const_div (y l))).trans_lt (hτ l)

theorem adm_zero (hτ : ∀ l, 0 < τ l) : Adm R τ 0 := adm_intCast hτ 0

private theorem config_step (hy : Adm R τ y) {V : BlockName₂ R.n → IntVariableSeq} (h : R.Config V (siz R τ)) (β : Blk R.n) :
    R.Config (ShearWords.shear (β, false) (β, true) (y β.l) V) (siz R τ) :=
  ShearWords.config_shear h (by simp) (mul_exp_logScaleSq_le (tendsto_posLog_div (hy β.l).1) (hy β.l).2)

theorem config_fr (h : R.Config Z (siz R τ)) (hy : Adm R τ y) : R.Config (fr y Z) (siz R τ) :=
  fr_induction (P := fun V => R.Config V (siz R τ)) h fun _ β hV => config_step hy hV β

theorem hat_fr {E} (h : R.Hat Z E) : R.Hat (fr y Z) fun p => fr (res p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := ShearDivision.hat_map h (Z' := fr y Z) (fun p => frHom (res p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => frHom_surjective _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [frHom, fr, res]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c)

def pnt (Z : BlockName₂ R.n → IntVariableSeq) (y : Pt IntegerSeq) (s t : Blk R.n → ℝ≥0) : W.X := W.K (fr y Z) (wt s t)

def ww (τ : Fin 7 → ℝ≥0) (Z : BlockName₂ R.n → IntVariableSeq) (y : Pt IntegerSeq) : W.X := pnt W Z y (fun β => τ β.l) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.Config Z (siz R τ)) (hy : Adm R τ y)
include hn hτ h

section
include hy

theorem point_add₂ (s s' t t' : Blk R.n → ℝ≥0) : pnt W Z y (s + s') (t + t') = pnt W Z y s t ⊞ pnt W Z y s' t' := by
  rw [pnt, wt_add, W.toLimData.K_add (.of_config (config_fr h hy)), pnt, pnt]

theorem point_smul₂ (ξ : ℝ≥0) (s t : Blk R.n → ℝ≥0) : pnt W Z y (ξ • s) (ξ • t) = ξ • pnt W Z y s t := by
  rw [pnt, wt_smul, W.toLimData.K_smul (.of_config (config_fr h hy)), pnt]

theorem framePoint_eq_zero {s t : Blk R.n → ℝ≥0} : pnt W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← wt_eq_zero hn]
  refine ⟨K_eq_zero W.toLimData (.of_config (config_fr h hy)), fun e => ?_⟩
  rw [pnt, e, W.toLimData.K_zero (.of_config (config_fr h hy))]

theorem point_eq_point_zero_frame {s t : Blk R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.l = 0) : pnt W Z y s t = pnt W Z 0 s t := by
  rw [pnt, pnt, fr_zero]
  refine (fr_induction (P := fun V => R.Config V (siz R τ) ∧ W.K V (wt s t) = W.K Z (wt s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨config_step hy hV β, ?_⟩).2
  rw [← e, ShearWords.shear]
  rcases hst β with le | zero
  · have size := (config_step hy hV β).hasSize (β, false)
    rw [ShearWords.shear, Function.update_self] at size
    have := W.K_shear V (β, false) (β, true) 1 (y β.l) (wt s t) (by simp) (LimData.Fam.of_config hV).1 hV.indepRes'
      (Regime.exp_const 1) (hy β.l).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [wt_false hn, wt_true hn] using lev_sing_mono _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem height_point_eq_inner (s t : Blk R.n → ℝ≥0) : W.D (pnt W Z y s t) = ip (pnt W Z y s t) (ww W τ Z y) := by
  rw [ww, pnt, pnt, wt_eq_ordWt hn (fun β => τ β.l) 0]
  refine W.height_eq_innerProduct hn (config_fr h hy) _ (fun α => (isSize_and_sz_eq_pick hτ α).2.symm) fun α j hj => .inl ?_
  rw [wt_eq_ordWt hn]
  exact ite_eq_right hj.ne'

theorem inner_point_eq_zero (s t : Blk R.n → ℝ≥0) : ip (pnt W Z y s 0) (pnt W Z y 0 t) = 0 := by
  rw [pnt, pnt, W.toLimData.inner_cone_cone (.of_config (config_fr h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem top_weightPoint {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (hd : 𝔭.depth R = 1) : W.toLimData.Top 𝔭 (ww W τ Z y) := by
  let e : Blk R.n ↪ BlockName₂ R.n := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have fam := LimData.Fam.of_config (config_fr h hy)
  have off : ∀ p, p.1 ∉ Set.range e → wt (fun β => τ β.l) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [ww, pnt, W.K_sub _ e _ fam.1 fam.2 off, wt_eq_ordWt hn]
  exact W.top_ord hn h𝔭 hd ((config_fr h hy).comp e) (ord hn) (t := fun β => τ β.l)
    fun β => ⟨(hτ β.l).1, (isSize_and_sz_eq_pick hτ (β, false)).2.symm⟩

omit hτ in
theorem ray_point {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (hd : 0 < 𝔭.depth R) (s s' t t' : Blk R.n → ℝ≥0) :
    W.toLimData.Ray 𝔭 (pnt W Z y s t) (pnt W Z y s' t') :=
  W.toLimData.ray_of_clean h𝔭 (.of_config (config_fr h hy))
    (W.height_K_eq' hn h𝔭 hd _ _ (config_fr h hy) fun _ => trivial) _ _

theorem nu_point_eq_nu_point_zero_frame {u : ℕ → ℕ} (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hd : 0 < (LimitPlaceIndex.fin u).depth R)
    (h2 : 2 * (LimitPlaceIndex.fin u).depth R < τ 6) (e : y 6 = cst u) {s : Blk R.n → ℝ≥0}
    (hs : ∀ β, s β = if Blk.l β = 6 then 1 else 0) :
    W.ν (.fin u) (pnt W Z y s 0) = W.ν (.fin u) (pnt W Z 0 s 0) := by
  have small : R.Small (Z (none, true)) := by simpa using small_smul (h.hasSize (none, true)) 1
  have indep := negl_pair_smul_prod_of_config h (α := (none, false)) (γ := (none, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.ν_con hu hd (o := ord hn none) rfl (h.hasSize (none, false))
    (h2.trans_eq (isSize_and_sz_eq_pick hτ (none, false)).2.symm) (h.1 (none, true)) indep small
  rw [pnt, pnt, fr_zero, wt_six hn hs, W.toLimData.K_single (.of_config (config_fr h hy)),
    W.toLimData.K_single (.of_config h)]
  rw [← e] at this
  exact this

end

theorem nu_frame_const_eq_zero_point (hs : W.toLimData.Scale) {u : ℕ → ℕ} (hu : (LimitPlaceIndex.inf u).IsAdmissiblePlace R) (hd : (LimitPlaceIndex.inf u).depth R = 1)
    (y : Pt ℤ) : W.ν (.inf u) (ww W τ Z fun l => (y l : IntegerSeq)) = W.ν (.inf u) (ww W τ Z 0) := by
  have hy := adm_intCast (R := R) (fun l => (hτ l).1) y
  rw [ww, ww, pnt, pnt, fr_zero]
  set w := wt (fun β : Blk R.n => τ β.l) 0 with hw
  refine (fr_induction (P := fun V => R.Config V (siz R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨config_step hy hV β, ?_⟩).2
  have one := W.ν_small hn hs hu hd (ord hn β) (hV.hasSize (β, false)) (hτ β.l).1
    (isSize_and_sz_eq_pick hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y β.l * ·))
    (negl_pair_smul_prod_of_config hV (γ := (β, true)) (by simp) (y β.l)) (small_smul (hV.hasSize (β, true)) _)
  have all := W.toLimData.dist_ν_update hu (W.height_K_eq' hn hu (hd ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (config_step hy hV β) w (wt_false hn _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, ShearWords.shear]
  simpa using all

end AbcFoundations.WittJets
