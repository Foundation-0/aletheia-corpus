module

public import AbcConjecture.Foundations.Places.ClosedSubobjects
import AbcConjecture.Foundations.Places.PureIndexFunction.BoundedPoints

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard BSub
namespace Closed
variable (T : Closed) {ι κ : Type} [Fintype ι] [Fintype κ]

def bSub (S : T.toPP.Sub ι) (n : T.toPP.Sub Unit) : ℝ :=
  limUnder atTop fun φ : ℝ => T.idx (n.pow ι ⊓ T.pw (-φ) S) S

def Bounded (n : T.toPP.Sub Unit) (φ : ℝ) : Prop := T.pw φ T.o ≤ n ∧ n ≤ T.pw (-φ) T.o

variable {T} {S S' : T.toPP.Sub ι} {n n' : T.toPP.Sub Unit}

theorem monotone_idx_bSub (hS : T.Pure S) (hn : n ∈ T.L Unit) :
    Monotone fun φ : ℝ => T.idx (n.pow ι ⊓ T.pw (-φ) S) S := fun _ _ h =>
  idx_mono (inf_le_inf_left _ (uniformizerPow_anti (neg_le_neg h) hS.1)) (rel_self_cut_ne_top hS hn _)
    (rel_ne_top_of_le_uniformizerPow hS inf_le_right)

theorem tendsto_bSub (hS : T.Pure S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => T.idx (n.pow ι ⊓ T.pw (-φ) S) S) atTop (𝓝 (T.bSub S n)) := by
  refine tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciSup (monotone_idx_bSub hS hn)
    ⟨(T.rel (n.pow ι) (T.o.pow ι)).toReal, ?_⟩⟩
  rintro _ ⟨φ, rfl⟩
  exact (monotone_idx_bSub hS hn (le_max_left φ 0)).trans (idx_cut_le hS hn (le_max_right φ 0))

private theorem tendsto_bSub' (hS : T.Pure S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => φ * T.rk S - (T.rel (T.pw (-φ) S) (n.pow ι)).toReal) atTop (𝓝 (T.bSub S n)) :=
  (tendsto_bSub hS hn).congr (idx_cut hS hn)

theorem index_inf_uniformizerPow (hS : T.Pure S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    n.pow ι ⊔ T.pw (-φ) S ∈ T.L ι ∧ T.idx (n.pow ι ⊓ T.pw (-φ) S) S =
      T.toNormSys.vol (n.pow ι) - T.toNormSys.vol (n.pow ι ⊔ T.pw (-φ) S) + φ * T.rk S := by
  have hL : n.pow ι ⊔ T.pw (-φ) S ∈ T.L ι :=
    (mem_L_iff ((T.C ι).sup_mem (pow_mem (T.L_le _ hn)) (T.power_mem_aux _ _ hS.1))).2
      (ne_top_of_le_ne_top (T.fin _ (pow_mem_L hn)).2 (T.rel_anti_right _ le_sup_left))
  refine ⟨hL, ?_⟩
  rw [← idx_eq_vol (pow_mem_L hn) hL, idx_of_le le_sup_left, T.rel_sup_left', idx_cut hS hn]
  ring

theorem bSub_eq_idx (hS : T.Pure S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : n ≤ T.pw (-φ) T.o) :
    T.bSub S n = T.idx (n.pow ι ⊓ T.pw (-φ) S) S :=
  tendsto_nhds_unique (tendsto_bSub hS hn) <| tendsto_const_nhds.congr' <|
    (eventually_ge_atTop φ).mono fun _ hψ => by simp only [cut_eq hS h hψ]

theorem idx_le_bSub (hS : T.Pure S) (hn : n ∈ T.L Unit) {φ : ℝ} {X : T.toPP.Sub ι} (h₁ : X ≤ n.pow ι)
    (h₂ : X ≤ T.pw (-φ) S) (hX : T.rel S X ≠ ∞) : T.idx X S ≤ T.bSub S n :=
  (idx_mono (le_inf h₁ h₂) hX (rel_ne_top_of_le_uniformizerPow hS inf_le_right)).trans
    ((monotone_idx_bSub hS hn).ge_of_tendsto (tendsto_bSub hS hn) φ)

theorem bSub_o (hS : T.Pure S) : T.bSub S T.o = 0 := by
  rw [bSub_eq_idx hS o_mem_L (φ := 0) (by rw [neg_zero, uniformizerPow_zero (T.L_le _ o_mem_L)]), neg_zero, uniformizerPow_zero hS.1,
    inf_eq_right.2 hS.2.1, idx_self]

theorem bSub_bot (hn : n ∈ T.L Unit) : T.bSub (⊥ : T.toPP.Sub ι) n = 0 :=
  tendsto_nhds_unique (tendsto_bSub pure_bot.1 hn) <| by
    simpa only [uniformizerPow_bot, inf_bot_eq, idx_self] using tendsto_const_nhds

theorem bSub_top (hn : n ∈ T.L Unit) : T.bSub (T.o.pow ι) n = Fintype.card ι * T.toNormSys.vol n := by
  have hN : n.pow ι ∈ T.L ι := pow_mem_L hn
  have hvol : T.toNormSys.vol (n.pow ι) = Fintype.card ι * T.toNormSys.vol n := by
    simp only [NormSys.vol, T.rel_pow_pow, ENNReal.toReal_mul, ENNReal.toReal_natCast, PP.Sub.pow_unit]
    ring
  have htail : Tendsto (fun φ : ℝ => T.rel (n.pow ι) (T.pw (-φ) (T.o.pow ι))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hN) (fun _ => zero_le)
      fun _ => le_self_add
  have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail).const_sub (T.toNormSys.vol (n.pow ι))
  rw [ENNReal.toReal_zero, sub_zero] at hlim
  refine tendsto_nhds_unique (tendsto_bSub pure_o.1 hn) (hvol ▸ hlim.congr fun φ => ?_)
  have hcut : n.pow ι ⊓ T.pw (-φ) (T.o.pow ι) ∈ T.L ι := (T.L ι).inf_mem hN (uniformizerPow_mem_L _ (T.o_mem ι))
  rw [idx_eq_vol hcut (T.o_mem ι), NormSys.vol_o, Function.comp, ← T.rel_inf, ← idx_of_ge inf_le_left,
    idx_eq_vol hN hcut]
  ring

theorem bSub_uniformizerPow (hS : T.Pure S) (hn : n ∈ T.L Unit) (ϑ : ℝ) :
    T.bSub S (T.pw (-ϑ) n) = T.bSub S n + ϑ * T.rk S := by
  have h := ((tendsto_bSub' hS hn).comp (tendsto_atTop_add_const_right _ (-ϑ) tendsto_id)).add_const (ϑ * T.rk S)
  refine tendsto_nhds_unique (tendsto_bSub' hS (uniformizerPow_mem_L _ hn)) (h.congr fun φ => ?_)
  rw [← uniformizerPow_pow _ (T.L_le _ hn), show -φ = -ϑ + -(φ + -ϑ) by ring, uniformizerPow_add _ _ hS.1,
    rel_uniformizerPow_eq_rel _ (T.power_mem_aux _ _ hS.1) (pow_mem (T.L_le _ hn))]
  simp only [Function.comp, id]
  ring

theorem bSub_oplus {S' : T.toPP.Sub κ} (hS : T.Pure S) (hS' : T.Pure S') (hn : n ∈ T.L Unit) :
    T.bSub (S.oplus S') n = T.bSub S n + T.bSub S' n := by
  refine tendsto_nhds_unique (tendsto_bSub' (hS.oplus hS').1 hn)
    (((tendsto_bSub' hS hn).add (tendsto_bSub' hS' hn)).congr fun φ => ?_)
  rw [(hS.oplus hS').2, piPow_oplus _ hS.1 hS'.1, PP.Sub.pow_sum, T.rel_oplus,
    ENNReal.toReal_add (rel_uniformizerPow_pow_ne_top hS hn _) (rel_uniformizerPow_pow_ne_top hS' hn _)]
  ring

theorem bSub_sub_le (hS : T.Pure S) (hn : n ∈ T.L Unit) (hn' : n' ∈ T.L Unit) :
    T.bSub S n - T.bSub S n' ≤ Fintype.card ι * (T.rel n n').toReal := by
  refine le_of_tendsto' ((tendsto_bSub' hS hn).sub (tendsto_bSub' hS hn')) fun φ => ?_
  have h := ENNReal.toReal_le_add' (T.rel_triangle (T.pw (-φ) S) (n.pow ι) (n'.pow ι))
    (fun e => absurd e (rel_uniformizerPow_pow_ne_top hS hn _))
    (fun e => absurd e (rel_ne_top (pow_mem (T.L_le _ hn)) (pow_mem_L hn')))
  rw [T.rel_pow_pow, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith

theorem abs_bSub_sub_le (hS : T.Pure S) (hS' : T.Pure S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.Bounded n φ) : |T.bSub S' n - T.bSub S n| ≤ φ * (T.rk S' - T.rk S) := by
  have hφ := nonneg_of_uniformizerPow_le (hb.1.trans hb.2)
  have h₁ : (T.rel (T.pw (-φ) S) (n.pow ι)).toReal ≤ (T.rel (T.pw (-φ) S') (n.pow ι)).toReal :=
    ENNReal.toReal_mono (rel_uniformizerPow_pow_ne_top hS' hn _) (T.rel_mono_left ((uniformizerPow_le_uniformizerPow_iff _ hS.1 hS'.1).2 h) _)
  have h₂ := ENNReal.toReal_le_add (rel_uniformizerPow_le_add hS hS' h hφ hb.1) ENNReal.ofReal_ne_top
    (rel_uniformizerPow_pow_ne_top hS hn _)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 (rk_mono hS' h)))] at h₂
  rw [bSub_eq_idx hS hn hb.2, bSub_eq_idx hS' hn hb.2, idx_cut hS hn, idx_cut hS' hn, abs_le]
  constructor <;> linarith

theorem bSub_sup_inf {S'' : T.toPP.Sub ι} (hS : T.Pure S) (hS' : T.Pure S') (hS'' : T.Pure S'') (h : S ⊔ S' ≤ S'')
    (hfin : T.rel S'' (S ⊔ S') ≠ ∞) (hn : n ∈ T.L Unit) :
    T.bSub S n + T.bSub S' n - (T.rel S'' (S ⊔ S')).toReal ≤ T.bSub S'' n + T.bSub (S ⊓ S') n := by
  refine le_of_tendsto_of_tendsto (((tendsto_bSub' hS hn).add (tendsto_bSub' hS' hn)).sub_const _)
    ((tendsto_bSub' hS'' hn).add (tendsto_bSub' (hS.inf hS') hn)) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hsup : S ⊔ S' ∈ T.C ι := (T.C ι).sup_mem hS.1 hS'.1
  have hfin' := rel_ne_top (T.power_mem_aux (-φ) _ hsup) (pow_mem_L (ι := ι) hn)
  have h₁ := T.rel_triangle (T.pw (-φ) S'') (T.pw (-φ) (S ⊔ S')) (n.pow ι)
  rw [rel_uniformizerPow_eq_rel _ hS''.1 hsup] at h₁
  have h₂ := T.rel_sup_add_rel_inf_le (T.pw (-φ) S) (T.pw (-φ) S') (n.pow ι)
  rw [← uniformizerPow_sup _ hS.1 hS'.1, ← uniformizerPow_inf _ hS.1 hS'.1] at h₂
  have h₃ := ENNReal.toReal_le_add h₂ (rel_uniformizerPow_pow_ne_top hS hn _) (rel_uniformizerPow_pow_ne_top hS' hn _)
  rw [ENNReal.toReal_add hfin' (rel_uniformizerPow_pow_ne_top (hS.inf hS') hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (rk_add_le hS hS' hS'' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin hfin'
  simp only
  linarith

theorem bSub_le_map (t : Matrix κ ι ℤ) {S' : T.toPP.Sub κ} (hS : T.Pure S) (hK : T.Pure (S ⊓ PP.Sub.comap t ⊥))
    (hS' : T.Pure S') (h : S.map t ≤ S') (hfin : T.rel S' (S.map t) ≠ ∞) (hn : n ∈ T.L Unit) :
    T.bSub S n ≤ T.bSub (S ⊓ PP.Sub.comap t ⊥) n + T.bSub S' n + (T.rel S' (S.map t)).toReal := by
  refine le_of_tendsto_of_tendsto (tendsto_bSub' hS hn)
    (((tendsto_bSub' hK hn).add (tendsto_bSub' hS' hn)).add_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hmap : S.map t ∈ T.C κ := T.map_mem'' t S hS.1
  have hfin' := rel_ne_top (T.power_mem_aux (-φ) _ hmap) (pow_mem_L (ι := κ) hn)
  have h₁ := T.rel_triangle (T.pw (-φ) S') (T.pw (-φ) (S.map t)) (n.pow κ)
  rw [rel_uniformizerPow_eq_rel _ hS'.1 hmap] at h₁
  have h₂ := T.rel_map_add_rel_ker_le t (T.pw (-φ) S) (PP.Sub.map_pow_le t n)
  rw [← uniformizerPow_map _ _ hS.1, ← uniformizerPow_bot (-φ), ← piPow_inf_comap _ _ hS.1 (T.bot_mem' κ)] at h₂
  have h₃ := ENNReal.toReal_mono (rel_uniformizerPow_pow_ne_top hS hn _) h₂
  rw [ENNReal.toReal_add hfin' (rel_uniformizerPow_pow_ne_top hK hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (rk_le_ker_add t hS hK hS' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin hfin'
  simp only
  linarith

theorem bSub_map_split [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : T.Pure S)
    (hn : n ∈ T.L Unit) : T.bSub (S.map t) n = T.bSub S n := by
  refine ((tendsto_bSub hS hn).congr fun φ => ?_).limUnder_eq
  rw [uniformizerPow_map _ _ hS.1, inf_comm (n.pow κ), ← PP.Sub.map_inf_comap, PP.Sub.comap_pow_split h, idx, idx,
    T.rel_map_split h, T.rel_map_split h, inf_comm]

theorem exists_trunc (x : T.toNormSys.X) : ∃ tr : ℕ → T.toNormSys.X,
    (∀ φ : ℕ, (tr φ).pt.1 = x.pt.1 ⊓ T.pw (-(φ : ℝ)) T.o ⊔ T.pw φ T.o) ∧ Tendsto tr atTop (𝓝 x) ∧
    Tendsto (fun φ => T.rel (tr φ).pt.1 x.pt.1 + T.rel x.pt.1 (tr φ).pt.1) atTop (𝓝 0) :=
  ⟨trunc x, trunc_pt x, tendsto_trunc x, tendsto_rel_trunc x⟩

theorem exists_point (hn : n ∈ T.L Unit) {φ : ℝ} (hb : T.Bounded n φ) : ∃ x : T.toNormSys.X, x.pt.1 = n :=
  ⟨point hn hb.1 hb.2, rfl⟩

theorem rel_le_dist (x x' : T.toNormSys.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := BSub.rel_le_dist x x'

theorem dist_sq_le_rel (x x' : T.toNormSys.X) {φ : ℝ} (h : T.Bounded x.pt.1 φ) (h' : T.Bounded x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  dist_sq_le x x' h.1 h.2 h'.1 h'.2

end Closed
end AbcFoundations
