import AbcConjecture.NumberFields.LiouvilleRule.FrameBasic
import AbcConjecture.Foundations.WittJets.LiouvillePoints.Frame

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.G
open AbcFoundations AbcFoundations.Heights
open AbcFoundations.WittJets.BlockFrames (tendsto_posLog_div tendsto_posLog_const_div mul_exp_logScaleSq_le isSize_logScaleSq isSize_mul_J
  negl_pair_smul_prod_of_config small_smul)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def frameSizes (R : Regime) (τ : ι → ℝ≥0) : BlockVariableName dep → ℕ → ℝ
  | (β, false) => fun i => τ (Blk.l β) * R.J i
  | (_, true) => R.LogScaleSq

variable {dep} {R : Regime} {τ : ι → ℝ≥0} {Z : BlockVariableName dep → IntVariableSeq} {y : ι → IntegerSeq}

theorem isSize_frameSizes (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : BlockVariableName dep) :
    R.IsSize (frameSizes dep R τ α) ∧ R.sz (frameSizes dep R τ α) = pickWeight (fun β => τ (Blk.l β)) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [isSize_mul_J (hτ (Blk.l β)).1 (hτ (Blk.l β)).2, isSize_logScaleSq]

variable (dep) in
theorem exists_config_frameSizes (R : Regime) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z : BlockVariableName dep → IntVariableSeq, R.Config Z (frameSizes dep R τ) := by
  obtain ⟨Z, hZ, -⟩ := Regime.fresh_config (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (isSize_frameSizes (dep := dep) (R := R) hτ α).1
  exact ⟨Z, hZ⟩

theorem adm_intCast (hτ : ∀ l, 0 < τ l) (y : ι → ℤ) : Admissible R τ fun l => (y l : IntegerSeq) := by
  refine fun l => ⟨Regime.exp_const _, ?_⟩
  exact (Regime.lim_eq (tendsto_posLog_const_div (y l))).trans_lt (NNReal.coe_pos.2 (hτ l))

theorem adm_zero (hτ : ∀ l, 0 < τ l) : Admissible R τ (0 : ι → IntegerSeq) := adm_intCast hτ 0

theorem adm_of_small (hτ : ∀ l, 0 < τ l) {x : ι → IntegerSeq} (h : RateZero R x) : Admissible R τ x :=
  fun l => ⟨(h l).1, (h l).2.trans_lt (NNReal.coe_pos.2 (hτ l))⟩

theorem small_intCast (y : ι → ℤ) : RateZero R fun l => (y l : IntegerSeq) :=
  fun l => ⟨Regime.exp_const _, Regime.lim_eq (tendsto_posLog_const_div (y l))⟩

theorem config_step (hy : Admissible R τ y) {V : BlockVariableName dep → IntVariableSeq} (h : R.Config V (frameSizes dep R τ)) (β : Blk dep) :
    R.Config (ShearWords.shear (β, false) (β, true) (y (Blk.l β)) V) (frameSizes dep R τ) :=
  ShearWords.config_shear h (by simp) (mul_exp_logScaleSq_le (tendsto_posLog_div (hy (Blk.l β)).1) (hy (Blk.l β)).2)

theorem config_fr (h : R.Config Z (frameSizes dep R τ)) (hy : Admissible R τ y) : R.Config (fr dep y Z) (frameSizes dep R τ) :=
  fr_induction (P := fun V => R.Config V (frameSizes dep R τ)) h fun _ β hV => config_step hy hV β

theorem hat_fr {E} (h : R.Hat Z E) :
    R.Hat (fr dep y Z) fun p => fr dep (residues p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := ShearDivision.hat_map h (Z' := fr dep y Z) (fun p => frameHom (residues p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => frHom_surjective _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [frameHom, fr, residues]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c)

variable (dep) in
def framePoint (Z : BlockVariableName dep → IntVariableSeq) (y : ι → IntegerSeq) (s t : Blk dep → ℝ≥0) : W.X := W.K (fr dep y Z) (wt dep s t)

variable (dep) in
def weightPoint (τ : ι → ℝ≥0) (Z : BlockVariableName dep → IntVariableSeq) (y : ι → IntegerSeq) : W.X := framePoint dep W Z y (fun β => τ (Blk.l β)) 0

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.Config Z (frameSizes dep R τ))
  (hy : Admissible R τ y)
include hn hd hτ h

section
include hy

theorem framePoint_add (s s' t t' : Blk dep → ℝ≥0) :
    framePoint dep W Z y (s + s') (t + t') = framePoint dep W Z y s t ⊞ framePoint dep W Z y s' t' := by
  rw [framePoint, wt_add, W.toLimData.K_add (.of_config (config_fr h hy)), framePoint, framePoint]

theorem framePoint_smul (ξ : ℝ≥0) (s t : Blk dep → ℝ≥0) : framePoint dep W Z y (ξ • s) (ξ • t) = ξ • framePoint dep W Z y s t := by
  rw [framePoint, wt_smul, W.toLimData.K_smul (.of_config (config_fr h hy)), framePoint]

theorem framePoint_eq_zero {s t : Blk dep → ℝ≥0} : framePoint dep W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← wt_eq_zero hd]
  refine ⟨WittJets.BlockFrames.K_eq_zero W.toLimData (.of_config (config_fr h hy)), fun e => ?_⟩
  rw [framePoint, e, W.toLimData.K_zero (.of_config (config_fr h hy))]

theorem framePoint_eq_framePoint_zero {s t : Blk dep → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y (Blk.l β) = 0) :
    framePoint dep W Z y s t = framePoint dep W Z 0 s t := by
  rw [framePoint, framePoint, fr_zero]
  refine (fr_induction (P := fun V => R.Config V (frameSizes dep R τ) ∧ W.K V (wt dep s t) = W.K Z (wt dep s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨config_step hy hV β, ?_⟩).2
  rw [← e, ShearWords.shear]
  rcases hst β with le | zero
  · have size := (config_step hy hV β).hasSize (β, false)
    rw [ShearWords.shear, Function.update_self] at size
    have := W.K_shear V (β, false) (β, true) 1 (y (Blk.l β)) (wt dep s t) (by simp) (LimData.Fam.of_config hV).1
      hV.indepRes' (Regime.exp_const 1) (hy (Blk.l β)).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [wt_false hd, wt_true hd] using lev_sing_mono _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem height_framePoint_eq_inner (s t : Blk dep → ℝ≥0) : W.D (framePoint dep W Z y s t) = ip (framePoint dep W Z y s t) (weightPoint dep W τ Z y) := by
  rw [weightPoint, framePoint, framePoint, wt_eq_ordWt hd (fun β => τ (Blk.l β)) 0]
  refine W.height_eq_innerProduct hn (config_fr h hy) _ (fun α => (isSize_frameSizes hτ α).2.symm) fun α j hj => .inl ?_
  rw [wt_eq_ordWt hd]
  exact ite_eq_right hj.ne'

theorem inner_framePoint_eq_zero (s t : Blk dep → ℝ≥0) : ip (framePoint dep W Z y s 0) (framePoint dep W Z y 0 t) = 0 := by
  rw [framePoint, framePoint, W.toLimData.inner_cone_cone (.of_config (config_fr h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem top_weightPoint {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (hdp : 𝔭.depth R = 1) : W.toLimData.Top 𝔭 (weightPoint dep W τ Z y) := by
  let e : Blk dep ↪ BlockVariableName dep := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have fam := LimData.Fam.of_config (config_fr h hy)
  have off : ∀ p : BlockVariableName dep × Fin R.n, p.1 ∉ Set.range e → wt dep (fun β => τ (Blk.l β)) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [weightPoint, framePoint, W.K_sub _ e _ fam.1 fam.2 off, wt_eq_ordWt hd]
  exact W.top_ord hn h𝔭 hdp ((config_fr h hy).comp e) (levelOf hd) (t := fun β => τ (Blk.l β))
    fun β => ⟨(hτ (Blk.l β)).1, (isSize_frameSizes hτ (β, false)).2.symm⟩

omit hτ in
theorem ray_framePoint {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (hdp : 0 < 𝔭.depth R) (s s' t t' : Blk dep → ℝ≥0) :
    W.toLimData.Ray 𝔭 (framePoint dep W Z y s t) (framePoint dep W Z y s' t') :=
  W.toLimData.ray_of_clean h𝔭 (.of_config (config_fr h hy))
    (W.height_K_eq' hn h𝔭 hdp _ _ (config_fr h hy) fun _ => trivial) _ _

theorem nu_framePoint_eq_nu_framePoint_zero {ϖ : ι} (h1 : dep ϖ = 1) {u : ℕ → ℕ} (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hdu : 0 < (LimitPlaceIndex.fin u).depth R)
    (h2 : 2 * (LimitPlaceIndex.fin u).depth R < τ ϖ) (e : y ϖ = cst u) {s : Blk dep → ℝ≥0}
    (hs : ∀ β, s β = if Blk.l β = ϖ then 1 else 0) :
    W.ν (.fin u) (framePoint dep W Z y s 0) = W.ν (.fin u) (framePoint dep W Z 0 s 0) := by
  have small : R.Small (Z (baseBlock ϖ h1, true)) := by simpa using small_smul (h.hasSize (baseBlock ϖ h1, true)) 1
  have indep := negl_pair_smul_prod_of_config h (α := (baseBlock ϖ h1, false)) (γ := (baseBlock ϖ h1, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.ν_con hu hdu (o := levelOf hd (baseBlock ϖ h1)) rfl (h.hasSize (baseBlock ϖ h1, false))
    (h2.trans_eq (isSize_frameSizes hτ (baseBlock ϖ h1, false)).2.symm) (h.1 (baseBlock ϖ h1, true)) indep small
  rw [framePoint, framePoint, fr_zero, wt_one hd h1 hs, W.toLimData.K_single (.of_config (config_fr h hy)),
    W.toLimData.K_single (.of_config h)]
  rw [← e] at this
  exact this

end

theorem ν_small (hs : W.toLimData.Scale) {u : ℕ → ℕ} (hu : (LimitPlaceIndex.inf u).IsAdmissiblePlace R) (hdu : (LimitPlaceIndex.inf u).depth R = 1)
    (hy : RateZero R y) : W.ν (.inf u) (weightPoint dep W τ Z y) = W.ν (.inf u) (weightPoint dep W τ Z 0) := by
  have hy' : Admissible R τ y := adm_of_small (fun l => (hτ l).1) hy
  rw [weightPoint, weightPoint, framePoint, framePoint, fr_zero]
  set w := wt dep (n := R.n) (fun β : Blk dep => τ (Blk.l β)) 0 with hw
  refine (fr_induction (P := fun V => R.Config V (frameSizes dep R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨config_step hy' hV β, ?_⟩).2
  have one := W.ν_small hn hs hu hdu (levelOf hd β) (hV.hasSize (β, false)) (hτ (Blk.l β)).1
    (isSize_frameSizes hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y (Blk.l β) i * ·))
    (negl_pair_smul_prod_of_config hV (γ := (β, true)) (by simp) (y (Blk.l β)))
    (small_mul (hV.hasSize (β, true)) (hy (Blk.l β)).1 (hy (Blk.l β)).2)
  have all := W.toLimData.dist_ν_update hu (W.height_K_eq' hn hu (hdu ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (config_step hy' hV β) w (wt_false hd _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, ShearWords.shear]
  simpa using all

end AbcNumberFields.G
