import PCurvature.Hull.Descent.Defs
import GaussianModel.RationalPoints.ProfileCalculus.SlopeAdditivityPrice
import GaussianModel.QuaternionForms.Complements.Completions.Constants.Flow

noncomputable section

namespace PCurvatureTheory.Hull
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology NumberField GaussianVarieties RankTwoForms.Planes Setting Ground
open GaussianFoundations.Motives (GalQ)
open GaussianVarieties.Pascal (translate)
open GaussianVarieties.Pascal (field translate_mem translate_translate translate_zero translate_neutral numberFields)
open GaussianFoundations.Rules Real

variable [Ground] {F κ : Type} [Field F] [NumberField F] [Algebra F Qbar] [Finite κ] {Y : L.Sub κ} {ε : ℝ}

namespace Descent

theorem continuous_translate (y : field matrices Y) : Continuous fun z : ℝ × GalQ => translate matrices z.1 z.2 Y := by
  have e t g : translate matrices t g Y = flow t (translate matrices 0 g Y) := by
    have := GaussianVarieties.Pascal.act_eq (.ofAdd t, 1) (translate_mem y 0 g)
    rw [GaussianVarieties.Pascal.galOf_flow, translate_translate y, act_apply] at this
    simpa [galExt.one_apply (GaussianVarieties.Pascal.field_le (translate_mem y 0 g))] using this.symm
  have k g := GaussianVarieties.Pascal.field_le (translate_mem y 0 g)
  refine .congr (f := fun z => flow z.1 (translate matrices 0 z.2 Y)) (continuous_iff_continuousAt.2 fun z => ?_) fun _ => (e ..).symm
  refine (((flow_spec (k z.2)).2.1.comp continuous_fst).tendsto z).congr_dist ?_
  simpa [k] using (tendsto_const_nhds (x := translate matrices 0 z.2 Y)).dist (((GaussianVarieties.Pascal.continuous_translate y).comp continuous_snd).tendsto z)

def cover : Cover Θ (.prod GalQ) where
  field := field matrices
  act :=
    { toFun u := translate matrices (Flow.pos _ u) (Flow.snd GalQ u)⁻¹
      constants_le := GaussianVarieties.Pascal.le_invariants
      mem _ _ x := translate_mem x _ _
      one_apply x := by simpa using translate_zero x
      mul_apply _ _ _ x := by simp [translate_translate x]
      continuous x := (continuous_translate x).comp ((Flow.continuous_pos _).prodMk (map_continuous (Flow.snd GalQ)).inv)
      const _ _ := translate_neutral _ _ }
  le := numberFields.le
  act_theta _ _ := GaussianVarieties.Pascal.theta_le_invariants.2 ..
  faithful g p h := Flow.prod_ext (by simpa) (by simpa using GaussianVarieties.Pascal.translate_faithful (σ := (Flow.snd GalQ g)⁻¹) (by simpa [p] using h Unit))
  fixed x h := numberFields.fixed_iff.2 ⟨x, fun g => h (Flow.inr GalQ g) rfl⟩

theorem ht_translate (y : field matrices Y) (b : Bdl Y) (t g) : Bdl (translate matrices t g Y) ∧ ht (translate matrices t g Y) = exp t * ht Y :=
  inv_inv g ▸ QuaternionForms.Text.Completions.Constants.cover_ht cover ((.ofAdd t, g⁻¹) : Multiplicative ℝ × GalQ) y b

theorem field_smoothing (y : field matrices Y) (b w) : field matrices (smoothing b Y w) := by
  obtain ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out cover
  have := R.curve.alg_smoothing' (R.alg y) b w
  rw [QuaternionForms.Text.Completions.Constants.smoothing_map R.keeps] at this
  exact R.ext.mem_of_above R.keeps R.swaps (R.alg_le_above this)

theorem translate_smoothing (y : field matrices Y) (t g b w) : hp (exp t * b) (translate matrices t g Y) (exp t * w) = exp t * hp b Y w ∧
    translate matrices t g (smoothing b Y w) = smoothing (exp t * b) (translate matrices t g Y) (exp t * w) := by
  have key {Y : L.Sub κ} (y : field matrices Y) t g b w : letI X := translate matrices t g (smoothing b Y w)
      Bdl X ∧ exp t * hp b Y w = -ht X - |exp t * b| * exc X (translate matrices t g Y) + exp t * w * rk X := by
    have s := field_smoothing y b w
    refine (ht_translate s (subbundle_smoothing ..) t g).imp_right fun h => ?_
    rw [h, (translate matrices t g).exc_apply_apply s y, (translate matrices t g).rk_eq s, hp_eq, abs_mul, abs_exp]; ring
  obtain ⟨x, e⟩ := key y t g b w
  obtain ⟨x', e'⟩ := key (translate_mem y t g) (-t) g⁻¹ (exp t * b) (exp t * w)
  simp only [translate_translate y, add_neg_cancel, inv_mul_cancel, translate_zero y, exp_neg, inv_mul_cancel_left₀ (exp_pos t).ne'] at e'
  have eq := ((inv_mul_le_iff₀ (exp_pos t)).1 (e'.trans_le (le_hp x' ..))).antisymm (e.trans_le (le_hp x ..))
  refine ⟨eq, eq_of_le_of_rk_le (le_smoothing x (eq.trans e).le) ?_⟩
  rw [eq, inv_mul_cancel_left₀ (exp_pos t).ne'] at e'
  simpa [field_smoothing y, field_smoothing (translate_mem y t g)] using rk_mono (le_smoothing x' e'.le)

theorem mem_smoothing (y : KF F Y) (b w) : KF F (smoothing b Y w) :=
  ⟨field_smoothing y.1 b w, fun g m => by simp [(translate_smoothing y.1 ..).2, y.2 g m]⟩

theorem exists_near (y : field matrices Y) (h : ∀ g ∈ fixing F, dist Y (translate matrices 0 g Y) ≤ ε) : ∃ X, KF F X ∧ dist Y X ≤ 2 * ε := by
  let H := ⨅ x, MulAction.stabilizer GalQ (algebraMap F Qbar x)
  have mem {g} : g ∈ H ↔ g ∈ fixing F := Subgroup.mem_iInf
  have : CompactSpace H := isCompact_iff_compactSpace.1 <| IsClosed.isCompact <| by
    rw [Subgroup.coe_iInf]; exact isClosed_iInter fun _ => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral _)
  obtain ⟨Y, rfl⟩ := (field matrices).exists_incl y
  let ρ : Galois.Action H (field matrices).lin :=
    { toFun g := numberFields.action g.1
      one_apply := numberFields.action.one_apply
      mul_apply _ _ := numberFields.action.mul_apply _ _
      continuous X := (numberFields.action.continuous X).comp continuous_subtype_val }
  obtain ⟨X, fix, d⟩ := Galois.Action.near_fixed (ρ := ρ) (X := Y) (ε := ε) fun g => by
    rw [← (field matrices).incl.dist_eq]; exact (h _ (mem.1 (inv_mem g.2))).trans_eq' (congrArg _ (numberFields.incl_action ..).symm)
  refine ⟨(field matrices).incl X, ⟨SubField.incl_mem _ _, fun g m => ?_⟩, by simpa⟩
  have := (numberFields.incl_action ..).symm.trans (congrArg ((field matrices).incl ·) ((by simpa using fix : ∀ g, ρ g X = X) ⟨g⁻¹, inv_mem (mem.2 m)⟩))
  simpa [numberFields] using this

end Descent

omit [Ground] in
theorem exists_lift (φ : F ≃ₐ[ℚ] F) : ∃ g : GalQ, ∀ x, g (algebraMap F Qbar x) = algebraMap F Qbar (φ x) := ⟨_, φ.liftNormal_commutes Qbar⟩

theorem mem_translate [IsGalois ℚ F] (y : KF F Y) (t g) : KF F (translate matrices t g Y) := ⟨translate_mem y.1 _ _, fun f m => by
  conv_rhs => rw [← y.2 (g⁻¹ * (f * g)) fun x => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← g.restrictNormal_commutes F, m, g.restrictNormal_commutes]; exact g.symm_apply_apply _]
  simp [translate_translate y.1]⟩

theorem ht_translate (y : KF F Y) (b : Bdl Y) (t g) : Bdl (translate matrices t g Y) ∧ ht (translate matrices t g Y) = exp t * ht Y :=
  Descent.ht_translate y.1 b t g

end PCurvatureTheory.Hull
