module

public import AbcConjecture.Foundations.Places.ClosedSubobjects.Truncations
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthModular
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower
import AbcConjecture.Foundations.Preliminaries.Real.Increments

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcFoundations.Purity
open Closed
variable {T : Closed} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' B : T.Sub ι}

theorem piPow_o_mem_closed (φ : ℝ) : T.pw φ (T.o.pow ι) ∈ T.C ι := T.power_mem_aux φ _ o_mem_C

theorem uniformizerPow_uniformizerPow_integers (s t : ℝ) : T.pw s (T.pw t (T.o.pow ι)) = T.pw (s + t) (T.o.pow ι) := (uniformizerPow_add s t o_mem_C).symm

theorem rel_integers_uniformizerPow {φ : ℝ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.pw φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  rw [← rel_uniformizerPow_eq_rel (-φ) o_mem_C (piPow_o_mem_closed φ), uniformizerPow_uniformizerPow_integers, neg_add_cancel, uniformizerPow_zero o_mem_C,
    T.power_eq_shift (-φ) ⟨_, T.o_mem ι⟩, neg_neg]
  exact (T.shift_o φ ι h).2

theorem rel_uniformizerPow_integers_le (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel S (T.pw φ (T.o.pow ι)) ≤ ENNReal.ofReal (φ * Fintype.card ι) :=
  (T.rel_mono_left ho _).trans (rel_integers_uniformizerPow h).le

theorem rel_uniformizerPow_integers_ne_top (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) : T.rel S (T.pw φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rel_uniformizerPow_integers_le ho h)

theorem ofReal_ell (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    ENNReal.ofReal (T.ell S φ) = T.rel S (T.pw φ (T.o.pow ι)) := ENNReal.ofReal_toReal (rel_uniformizerPow_integers_ne_top ho h)

theorem ell_nonneg (S : T.Sub ι) (φ : ℝ) : 0 ≤ T.ell S φ := ENNReal.toReal_nonneg

theorem ell_mono (ho : S' ≤ T.o.pow ι) (le : S ≤ S') {φ : ℝ} (h : 0 ≤ φ) : T.ell S φ ≤ T.ell S' φ :=
  ENNReal.toReal_mono (rel_uniformizerPow_integers_ne_top ho h) (T.rel_mono_left le _)

theorem rel_piPow_o_eq_rel_window_add (le : B ≤ S) (φ : ℝ) :
    T.rel S (T.pw φ (T.o.pow ι)) = T.rel S (T.win φ B) + T.rel B (T.pw φ (T.o.pow ι)) := by
  rw [← T.rel_sup_left S, T.rel_add (le_sup_right : _ ≤ T.win φ B) (sup_le_sup_right le _), win, T.rel_sup_left,
    sup_comm S, T.rel_sup_of_le le_sup_right]

def inc (S : T.Sub ι) (φ ϑ : ℝ) : ℝ≥0∞ := T.rel (S ⊓ T.pw φ (T.o.pow ι)) (T.pw (φ + ϑ) (T.o.pow ι))

theorem rel_uniformizerPow_integers_add (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    T.rel S (T.pw (φ + ϑ) (T.o.pow ι)) = T.rel S (T.pw φ (T.o.pow ι)) + inc S φ ϑ := by
  have le : T.pw (φ + ϑ) (T.o.pow ι) ≤ T.pw φ (T.o.pow ι) := uniformizerPow_anti (le_add_of_nonneg_right h) o_mem_C
  rw [← T.rel_inf, T.rel_add (inf_le_inf_left S le) inf_le_left, T.rel_inf, inc]
  congr 1
  exact T.rel_congr (by rw [← inf_assoc, inf_right_comm S _ S, inf_idem])

theorem inc_le (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : inc S φ ϑ ≤ ENNReal.ofReal (ϑ * Fintype.card ι) := by
  refine (T.rel_mono_left inf_le_right _).trans_eq ?_
  rw [← uniformizerPow_uniformizerPow_integers, rel_uniformizerPow_eq_rel φ o_mem_C (piPow_o_mem_closed ϑ), rel_integers_uniformizerPow h]

theorem inc_ne_top (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : inc S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (inc_le S φ h)

theorem ell_add_sub (ho : S ≤ T.o.pow ι) {φ ϑ : ℝ} (hφ : 0 ≤ φ) (hϑ : 0 ≤ ϑ) :
    T.ell S (φ + ϑ) - T.ell S φ = (inc S φ ϑ).toReal := by
  rw [ell, rel_uniformizerPow_integers_add S φ hϑ, ENNReal.toReal_add (rel_uniformizerPow_integers_ne_top ho hφ) (inc_ne_top S φ hϑ), ell,
    add_sub_cancel_left]

theorem inc_mono (hS : S ∈ T.C ι) (φ ϑ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : inc S φ ϑ ≤ inc S (δ + φ) ϑ := by
  rw [inc, inc, ← rel_uniformizerPow_eq_rel δ ((T.C ι).inf_mem hS (piPow_o_mem_closed φ)) (piPow_o_mem_closed _), uniformizerPow_inf δ hS (piPow_o_mem_closed φ),
    uniformizerPow_uniformizerPow_integers, uniformizerPow_uniformizerPow_integers, add_assoc]
  exact T.rel_mono_left (inf_le_inf_right _ (T.powUniformizerLe δ hδ S hS)) _

theorem inc_eq (hS : S ∈ T.C ι) (φ ϑ : ℝ) :
    inc S φ ϑ = T.rel (T.o.pow ι ⊓ T.pw (-φ) S) (T.pw ϑ (T.o.pow ι)) := by
  have hφ := T.power_mem_aux (-φ) S hS
  rw [← rel_uniformizerPow_eq_rel φ ((T.C ι).inf_mem o_mem_C hφ) (piPow_o_mem_closed _), uniformizerPow_inf φ o_mem_C hφ, ← uniformizerPow_add _ _ hS,
    add_neg_cancel, uniformizerPow_zero hS, uniformizerPow_uniformizerPow_integers, inf_comm, inc]

theorem continuousOn_ell (ho : S ≤ T.o.pow ι) : ContinuousOn (T.ell S) (Set.Ici 0) := by
  refine (LipschitzOnWith.of_le_add_mul (Fintype.card ι) fun x hx y hy => ?_).continuousOn
  rcases le_total x y with h | h
  · have := ell_add_sub ho hx (sub_nonneg.2 h)
    rw [add_sub_cancel] at this
    have h₁ : 0 ≤ ((Fintype.card ι : NNReal) : ℝ) * dist x y := by positivity
    linarith [ENNReal.toReal_nonneg (a := inc S x (y - x))]
  · have := ell_add_sub ho hy (sub_nonneg.2 h)
    have h₁ := ENNReal.toReal_le_of_le_ofReal (by positivity [sub_nonneg.2 h]) (inc_le S y (sub_nonneg.2 h))
    rw [add_sub_cancel] at this
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h), NNReal.coe_natCast]
    linarith

theorem convexOn_ell (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.ell S) := by
  refine convexOn_of_midpoint (continuousOn_ell ho) fun c h h₀ hc => ?_
  have h₁ := ell_add_sub ho hc h₀
  have h₂ := ell_add_sub ho (show 0 ≤ c by linarith) h₀
  have h₃ := ENNReal.toReal_mono (inc_ne_top S _ h₀) (inc_mono hS (c - h) h h₀)
  rw [add_sub_cancel] at h₃
  rw [sub_add_cancel] at h₁
  linarith

theorem tendsto_inc (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => inc S φ t) atTop (𝓝 (T.rel S (T.pw t S))) := by
  have lim := (tendsto_rel_window_of_closed hS (T.power_mem_aux t S hS)).comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  refine lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have e := rel_piPow_o_eq_rel_window_add (T.powUniformizerLe t ht S hS) (φ + t)
  rw [rel_uniformizerPow_integers_add S φ ht, add_comm φ t, ← uniformizerPow_uniformizerPow_integers, rel_uniformizerPow_eq_rel t hS (piPow_o_mem_closed φ), add_comm] at e
  change T.rel (T.win (φ + t) S) (T.win (φ + t) (T.pw t S)) = inc S φ t
  rw [(ENNReal.add_left_inj (rel_uniformizerPow_integers_ne_top ho hφ)).1 e, add_comm φ t, win, sup_comm, win,
    T.rel_sup_of_le le_sup_right]

theorem rel_uniformizerPow_self_ne_top (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.pw t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (tendsto_inc hS ho ht) fun φ => inc_le S φ ht)

variable (T) in
def rho (S : T.Sub ι) : ℝ := (T.rel S (T.pw 1 S)).toReal

theorem rho_nonneg (S : T.Sub ι) : 0 ≤ rho T S := ENNReal.toReal_nonneg

theorem rel_uniformizerPow_self (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.pw t S) = ENNReal.ofReal (t * rho T S) := by
  have lin := eq_mul_of_additive (l := fun a => (T.rel S (T.pw a S)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) ht
  · rw [rho, ← lin, ENNReal.ofReal_toReal (rel_uniformizerPow_self_ne_top hS ho ht)]
  · rw [← ENNReal.toReal_add (rel_uniformizerPow_self_ne_top hS ho ha) (rel_uniformizerPow_self_ne_top hS ho hb),
      T.rel_add (uniformizerPow_anti (le_add_of_nonneg_right hb) hS) (T.powUniformizerLe a ha S hS), uniformizerPow_add a b hS,
      rel_uniformizerPow_eq_rel a hS (T.power_mem_aux b S hS)]

theorem tendsto_ell_add_sub (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => T.ell S (φ + t) - T.ell S φ) atTop (𝓝 (t * rho T S)) := by
  have lim := (ENNReal.tendsto_toReal (rel_uniformizerPow_self_ne_top hS ho ht)).comp (tendsto_inc hS ho ht)
  rw [rel_uniformizerPow_self hS ho ht, ENNReal.toReal_ofReal (mul_nonneg ht (rho_nonneg S))] at lim
  exact lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => (ell_add_sub ho hφ ht).symm)

theorem tendsto_ell_div (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    Tendsto (fun φ => T.ell S φ / φ) atTop (𝓝 (rho T S)) := by
  refine tendsto_div_of_convexOn (convexOn_ell hS ho) (ell_nonneg S) (fun φ hφ => ?_)
    (by simpa using tendsto_ell_add_sub hS ho zero_le_one)
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hφ (rho_nonneg S)) ?_
  rw [← rel_uniformizerPow_self hS ho hφ]
  exact T.rel_anti_right S ((uniformizerPow_le_uniformizerPow_iff φ hS o_mem_C).2 ho)

theorem rho_mono (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (ho : S' ≤ T.o.pow ι) (le : S ≤ S') : rho T S ≤ rho T S' :=
  le_of_tendsto_of_tendsto (tendsto_ell_div hS (le.trans ho)) (tendsto_ell_div hS' ho)
    ((eventually_ge_atTop 0).mono fun _ hφ => div_le_div_of_nonneg_right (ell_mono ho le hφ) hφ)

theorem rho_sup_add_inf (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    rho T (S ⊔ S') + rho T (S ⊓ S') = rho T S + rho T S' := by
  have e := T.rel_modular (T.powUniformizerLe 1 zero_le_one S hS) (T.powUniformizerLe 1 zero_le_one S' hS')
  rw [← uniformizerPow_sup 1 hS hS', ← uniformizerPow_inf 1 hS hS'] at e
  rw [rho, rho, rho, rho, ← ENNReal.toReal_add (rel_uniformizerPow_self_ne_top hS ho zero_le_one)
    (rel_uniformizerPow_self_ne_top hS' ho' zero_le_one), e, ENNReal.toReal_add
    (rel_uniformizerPow_self_ne_top ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (rel_uniformizerPow_self_ne_top ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one)]

theorem map_le_o (g : Matrix κ ι ℤ) (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ :=
  (PP.Sub.map_mono g ho).trans (PP.Sub.map_pow_le g _)

theorem inf_ker_mem_C (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : S ⊓ PP.Sub.comap g ⊥ ∈ T.C ι :=
  T.inf_comap g S hS ⊥ (T.bot_mem' κ)

theorem rho_eq_map_add_ker (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    rho T S = rho T (S.map g) + rho T (S ⊓ PP.Sub.comap g ⊥) := by
  have e : T.rel (S ⊓ PP.Sub.comap g ⊥) (T.pw 1 S) =
      T.rel (S ⊓ PP.Sub.comap g ⊥) (T.pw 1 (S ⊓ PP.Sub.comap g ⊥)) := by
    rw [piPow_inf_comap 1 g hS (T.bot_mem' κ), uniformizerPow_bot]
    exact T.rel_congr (by rw [inf_comm (T.pw 1 S), ← inf_assoc, inf_right_idem])
  rw [rho, T.rel_eq_map_add_ker g (T.powUniformizerLe 1 zero_le_one S hS), e, ← uniformizerPow_map 1 g hS, ENNReal.toReal_add
    (rel_uniformizerPow_self_ne_top (T.map_mem'' g S hS) (map_le_o g ho) zero_le_one)
    (rel_uniformizerPow_self_ne_top (inf_ker_mem_C g hS) (inf_le_left.trans ho) zero_le_one), rho, rho]

theorem rel_uniformizerPow_integers_of_pure (h : T.Pure S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.pw t (T.o.pow ι)) = T.rel S (T.pw t S) := by rw [← h.2.2 t ht, T.rel_inf]

theorem rk_eq_rho (h : T.Pure S) : T.rk S = rho T S := by rw [rk, rel_uniformizerPow_integers_of_pure h zero_le_one, rho]

theorem rel_uniformizerPow_of_pure (h : T.Pure S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.pw t S) = ENNReal.ofReal (t * T.rk S) := by rw [rel_uniformizerPow_self h.1 h.2.1 ht, rk_eq_rho h]

end AbcFoundations.Purity
