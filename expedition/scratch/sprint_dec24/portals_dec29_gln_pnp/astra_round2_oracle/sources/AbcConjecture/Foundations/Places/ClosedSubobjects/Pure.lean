module

public import AbcConjecture.Foundations.Places.ClosedSubobjects.Truncations
import AbcConjecture.Foundations.Places.ClosedSubobjects.Pure.ChainJoin
import AbcConjecture.Foundations.Places.ClosedSubobjects.Pure.IndexFunction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard Purity
set_option warn.classDefReducibility false
universe u

namespace Closed
variable {T : Closed} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem convexOn_ell (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.ell S) :=
  Purity.convexOn_ell hS ho
private theorem Pure.rel_uniformizerPow_integers_eq_mul_rank (h : T.Pure S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.pw φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.rk S) :=
  (rel_uniformizerPow_integers_of_pure h hφ).trans (rel_uniformizerPow_of_pure h hφ)
private theorem rk_nonneg (S : T.Sub ι) : 0 ≤ T.rk S := ENNReal.toReal_nonneg
private theorem pure_of_ell (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ} (h : ∀ φ, 0 ≤ φ → T.ell S φ = φ * r) :
    T.Pure S := by
  have hr : rho T S = r := tendsto_nhds_unique (tendsto_ell_div hS ho)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun φ hφ => by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht => ?_⟩
  have le : T.pw t S ≤ S ⊓ T.pw t (T.o.pow ι) := le_inf (T.powUniformizerLe t ht S hS) ((uniformizerPow_le_uniformizerPow_iff t hS o_mem_C).2 ho)
  have e := T.rel_add le inf_le_left
  rw [T.rel_inf, rel_uniformizerPow_self hS ho ht, ← ofReal_ell ho ht, h t ht, hr] at e
  exact le_antisymm (T.strict ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (by rw [← e, add_zero]))) le
theorem pure_iff_ell (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.Pure S ↔ ∀ φ, 0 ≤ φ → T.ell S φ = φ * T.rk S :=
  ⟨fun h φ hφ => by rw [ell, h.rel_uniformizerPow_integers_eq_mul_rank hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (rk_nonneg S))],
    pure_of_ell hS ho⟩
theorem pure_o : T.Pure (T.o.pow ι) ∧ T.rk (T.o.pow ι) = Fintype.card ι :=
  ⟨⟨o_mem_C, le_rfl, fun t ht => inf_eq_right.2 (T.powUniformizerLe t ht _ o_mem_C)⟩, by
    rw [rk, rel_integers_uniformizerPow zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]⟩
theorem pure_bot : T.Pure (⊥ : T.Sub ι) ∧ T.rk (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun t _ => by rw [bot_inf_eq, uniformizerPow_bot]⟩, by
    rw [rk, T.rel_of_le bot_le, ENNReal.toReal_zero]⟩
theorem Pure.inf (h : T.Pure S) (h' : T.Pure S') : T.Pure (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht => by
    rw [uniformizerPow_inf t h.1 h'.1, ← h.2.2 t ht, ← h'.2.2 t ht, inf_inf_distrib_right]⟩
theorem Pure.inf_comap (h : T.Pure S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.Pure B) :
    T.Pure (S ⊓ B.comap g) := by
  refine ⟨T.inf_comap g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht => ?_⟩
  have le : T.pw t (T.o.pow ι) ≤ (T.pw t (T.o.pow κ)).comap g := by
    rw [← PP.Sub.map_le_iff, ← uniformizerPow_map t g o_mem_C]
    exact (uniformizerPow_le_uniformizerPow_iff t (T.map_mem'' g _ o_mem_C) o_mem_C).2 (map_le_o g le_rfl)
  rw [piPow_inf_comap t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, PP.Sub.comap_inf, ← inf_assoc, inf_right_comm S,
    inf_eq_left.2 (inf_le_left.trans (inf_le_right.trans le))]
theorem Pure.oplus (h : T.Pure S) {B : T.Sub κ} (hB : T.Pure B) :
    T.Pure (S.oplus B) ∧ T.rk (S.oplus B) = T.rk S + T.rk B := by
  have e : ∀ t, T.pw t (T.o.pow (ι ⊕ κ)) = (T.pw t (T.o.pow ι)).oplus (T.pw t (T.o.pow κ)) := fun t => by
    rw [PP.Sub.pow_sum, piPow_oplus t o_mem_C o_mem_C]
  refine ⟨⟨T.oplus_mem'' S h.1 B hB.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [PP.Sub.pow_sum]
    exact PP.Sub.oplus_mono h.2.1 hB.2.1
  · rw [e, PP.Sub.oplus_inf, h.2.2 t ht, hB.2.2 t ht, piPow_oplus t h.1 hB.1]
  · rw [rk, e, T.rel_oplus, ENNReal.toReal_add (rel_uniformizerPow_integers_ne_top h.2.1 zero_le_one)
      (rel_uniformizerPow_integers_ne_top hB.2.1 zero_le_one), rk, rk]
private theorem Pure.rel_window_of_pure (h : T.Pure S) (h' : T.Pure S') (le : S' ≤ S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.win φ S') = ENNReal.ofReal (φ * (T.rk S - T.rk S')) := by
  have e := rel_piPow_o_eq_rel_window_add le φ
  rw [h.rel_uniformizerPow_integers_eq_mul_rank hφ, h'.rel_uniformizerPow_integers_eq_mul_rank hφ] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (rk_nonneg S')), e,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem Pure.eq_of_le (h : T.Pure S) (h' : T.Pure S') (le : S ≤ S') (e : T.rk S' ≤ T.rk S) : S = S' :=
  le_antisymm le <| le_of_le_window h'.1 h.1 fun φ => T.strict <| by
    rw [h'.rel_window_of_pure h le φ.cast_nonneg]
    exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos φ.cast_nonneg (sub_nonpos.2 e))
theorem Pure.rel_uniformizerPow_eq_mul_rank (h : T.Pure S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.pw t S) = ENNReal.ofReal (t * T.rk S) := rel_uniformizerPow_of_pure h ht
theorem Pure.rel_window_le_rank (h : T.Pure S) (h' : T.Pure S') {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.win φ S') ≤ ENNReal.ofReal (φ * (T.rk S - T.rk (S ⊓ S'))) :=
  (T.rel_anti_right S (sup_le_sup_right inf_le_right _)).trans_eq (h.rel_window_of_pure (h.inf h') inf_le_left hφ)

private theorem sat_spec (hS : S ∈ T.C ι) :
    T.IsCSup (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.pw (-t) S) (T.sat S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 => T.rel (T.sat S) (T.win φ (T.o.pow ι ⊓ T.pw (-t) S))) atTop (𝓝 0) :=
  exists_closedSup (fun _ => (T.C ι).inf_mem o_mem_C (T.power_mem_aux _ S hS))
    (fun _ _ h => inf_le_inf_left _ (uniformizerPow_anti (neg_le_neg (NNReal.coe_le_coe.2 h)) hS)) o_mem_C fun _ => inf_le_left
private theorem rel_sat_uniformizerPow_integers (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (T.sat S) (T.pw φ (T.o.pow ι)) = T.rel S (T.pw φ S) := by
  have lim := ((sat_spec hS).2 φ).add ((tendsto_inc hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) lim
  rw [Function.comp_apply, inc_eq hS]
  exact rel_piPow_o_eq_rel_window_add ((sat_spec hS).1.2.1 _ ⟨t, rfl⟩) φ
private theorem rk_sat (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.rk (T.sat S) = rho T S := by
  rw [rk, rel_sat_uniformizerPow_integers hS ho zero_le_one, rho]
theorem pure_sat (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.Pure (T.sat S) ∧ S ≤ T.sat S ∧
    Tendsto (fun φ => T.ell S φ / φ) atTop (𝓝 (T.rk (T.sat S))) := by
  obtain ⟨mem, up, least⟩ := (sat_spec hS).1
  refine ⟨pure_of_ell mem (least _ o_mem_C (Set.forall_mem_range.2 fun _ => inf_le_left)) (r := rho T S)
    fun φ hφ => ?_, le_trans ?_ (up _ ⟨0, rfl⟩), rk_sat hS ho ▸ tendsto_ell_div hS ho⟩
  · rw [ell, rel_sat_uniformizerPow_integers hS ho hφ, rel_uniformizerPow_self hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (rho_nonneg S))]
  · simpa only [NNReal.coe_zero, neg_zero, uniformizerPow_zero hS, le_inf_iff, le_refl, and_true] using ho
theorem sat_le (hS : S ∈ T.C ι) (h' : T.Pure S') (le : S ≤ S') : T.sat S ≤ S' := by
  refine (sat_spec hS).1.2.2 S' h'.1 (Set.forall_mem_range.2 fun t => ?_)
  have ht := T.power_mem_aux (-t) S hS
  rw [← uniformizerPow_le_uniformizerPow_iff t ((T.C ι).inf_mem o_mem_C ht) h'.1, uniformizerPow_inf t o_mem_C ht, ← uniformizerPow_add _ _ hS, add_neg_cancel,
    uniformizerPow_zero hS, ← h'.2.2 t t.2, inf_comm]
  exact inf_le_inf_right _ le
theorem sat_inf (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.sat (S ⊓ S') = T.sat S ⊓ T.sat S' := by
  obtain ⟨p, le, -⟩ := pure_sat hS ho
  obtain ⟨p', le', -⟩ := pure_sat hS' ho'
  have hi := (T.C ι).inf_mem hS hS'
  refine (pure_sat hi (inf_le_left.trans ho)).1.eq_of_le (p.inf p') (sat_le hi (p.inf p') (inf_le_inf le le')) ?_
  have e := rho_sup_add_inf p.1 p.2.1 p'.1 p'.2.1
  rw [← rk_eq_rho p, ← rk_eq_rho p', rk_sat hS ho, rk_sat hS' ho', ← rho_sup_add_inf hS ho hS' ho'] at e
  rw [rk_sat hi (inf_le_left.trans ho), rk_eq_rho (p.inf p')]
  linarith [rho_mono ((T.C ι).sup_mem hS hS') ((T.C ι).sup_mem p.1 p'.1) (sup_le p.2.1 p'.2.1) (sup_le_sup le le')]
theorem sat_map_sat (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.sat ((T.sat S).map g) = T.sat (S.map g) := by
  obtain ⟨p, le, -⟩ := pure_sat hS ho
  obtain ⟨q, le', -⟩ := pure_sat (T.map_mem'' g _ p.1) (map_le_o g p.2.1)
  have hg := T.map_mem'' g S hS
  refine ((pure_sat hg (map_le_o g ho)).1.eq_of_le q (sat_le hg q ((PP.Sub.map_mono g le).trans le')) ?_).symm
  have e := rho_eq_map_add_ker g p.1 p.2.1
  rw [← rk_eq_rho p, rk_sat hS ho, rho_eq_map_add_ker g hS ho] at e
  rw [rk_sat hg (map_le_o g ho), rk_sat (T.map_mem'' g _ p.1) (map_le_o g p.2.1)]
  linarith [rho_mono (inf_ker_mem_C g hS) (inf_ker_mem_C g p.1) (inf_le_left.trans p.2.1) (inf_le_inf_right _ le)]
theorem rk_sat_map (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.rk (T.sat S) = T.rk (T.sat (S.map g)) + T.rk (T.sat (S ⊓ PP.Sub.comap g ⊥)) := by
  rw [rk_sat hS ho, rk_sat (T.map_mem'' g S hS) (map_le_o g ho), rk_sat (inf_ker_mem_C g hS) (inf_le_left.trans ho),
    rho_eq_map_add_ker g hS ho]
theorem rk_sat_sup (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.rk (T.sat (S ⊔ S')) + T.rk (T.sat (S ⊓ S')) = T.rk (T.sat S) + T.rk (T.sat S') := by
  rw [rk_sat hS ho, rk_sat hS' ho', rk_sat ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    rk_sat ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho), rho_sup_add_inf hS ho hS' ho']

theorem exists_chainJoin {A : ℝ → T.Sub ι} (hA : ∀ b, T.Pure (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.rk (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.IsCSup (Set.range fun b => T.pw (-b) (A b)) n ∧
      T.toNormSys.vol n = ∫ b, (T.rk (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :=
  Purity.exists_chainJoin hA anti int
set_option linter.unusedVariables false in
theorem isLUB_of_isCSup {A : ℝ → T.Sub ι} (hA : ∀ b, T.Pure (A b)) (anti : Antitone A)
    (top : ∃ b, A b = T.o.pow ι) {n : T.Sub ι} (h : T.IsCSup (Set.range fun b => T.pw (-b) (A b)) n)
    (hn : n ∈ T.L ι) : IsLUB (Set.range fun b => T.pw (-b) (A b)) n := by
  obtain ⟨b, hb⟩ := top
  obtain ⟨N, hN, lub⟩ := exists_isLUB (Set.forall_mem_range.2 fun b => T.power_mem_aux (-b) _ (hA b).1)
    (φ := -b) ⟨b, by rw [← hb]⟩ hn h.2.1
  exact ⟨h.2.1, fun U hU => (h.2.2 N (T.L_le ι hN) lub.1).trans (lub.2 hU)⟩
end Closed

end AbcFoundations
