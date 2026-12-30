module

public import AbcConjecture.Foundations.HarderNarasimhan.Subbundle
import AbcConjecture.Foundations.HarderNarasimhan.SaturatedFamilies.LagrangeBound

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

namespace Subbundle₂
variable (𝔟 𝔟' : Subbundle₂ M)
theorem length_eval₂ {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteLengthSystem.lg (M := M) ((𝔟.b (e + 1)).map (evRow p (e + 1))) = FiniteLengthSystem.lg (𝔟.b (e + 1)) - FiniteLengthSystem.lg (𝔟.b e) := by
  rw [SaturatedFamilies.length_eq_eval_add hp (𝔟.b (e + 1)), 𝔟.sat _ _ e (SaturatedFamilies.lin_ne_zero hp), add_sub_cancel_right]

theorem ev_mono {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (evRow p e) := SaturatedFamilies.ev_mono 𝔟.sat.mul hp

private theorem ev_le_fib (p : K × K) (e : ℕ) : (𝔟.b e).map (evRow p e) ≤ 𝔟.fib p :=
  le_iSup (α := M.Sub Unit) (fun e => (𝔟.b e).map (evRow p e)) e

private theorem tendsto_length_sub_fiber {p : K × K} (hp : p ≠ 0) :
    Tendsto (fun e => FiniteLengthSystem.lg (𝔟.b (e + 1)) - FiniteLengthSystem.lg (𝔟.b e)) atTop (𝓝 (FiniteLengthSystem.lg (𝔟.fib p))) := by
  simp only [← 𝔟.length_eval₂ hp]
  exact (RkLat.tendsto_val_iSup (L := M.Sub Unit) (𝔟.ev_mono hp)).comp (tendsto_add_atTop_nat 1)

private theorem incr_mono : Monotone fun e => FiniteLengthSystem.lg (𝔟.b (e + 1)) - FiniteLengthSystem.lg (𝔟.b e) := fun e e' h => by
  simp only [← 𝔟.length_eval₂ (pt_ne_zero OnePoint.infty)]
  exact FiniteLengthSystem.length_mono₂ (𝔟.ev_mono (pt_ne_zero _) (Nat.succ_le_succ h))

theorem tendsto_rk : Tendsto (fun e => FiniteLengthSystem.lg (𝔟.b (e + 1)) - FiniteLengthSystem.lg (𝔟.b e)) atTop (𝓝 𝔟.rk) :=
  tendsto_atTop_ciSup 𝔟.incr_mono
    ⟨_, Set.forall_mem_range.2 (𝔟.incr_mono.ge_of_tendsto (𝔟.tendsto_length_sub_fiber (pt_ne_zero OnePoint.infty)))⟩

theorem length_fiber_eq_rank {p : K × K} (hp : p ≠ 0) : FiniteLengthSystem.lg (𝔟.fib p) = 𝔟.rk :=
  tendsto_nhds_unique (𝔟.tendsto_length_sub_fiber hp) 𝔟.tendsto_rk

theorem fib_smul (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.fib (c • p) = 𝔟.fib p :=
  iSup_congr fun e => by rw [SaturatedFamilies.evRow_smul, PP.Sub.map_smul_of_isUnit (pow_ne_zero _ hc).isUnit]

theorem fib_mono {𝔟 𝔟' : Subbundle₂ M} (h : 𝔟 ≤ 𝔟') (p : K × K) : 𝔟.fib p ≤ 𝔟'.fib p :=
  iSup_mono fun e => PP.Sub.map_mono _ (le_def.1 h e)

theorem monotone_mul_rank_sub_length : Monotone fun e : ℕ => e * 𝔟.rk - FiniteLengthSystem.lg (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by
    have := 𝔟.incr_mono.ge_of_tendsto 𝔟.tendsto_rk e
    push_cast
    linarith

private theorem length_le_mul_rank (e : ℕ) : FiniteLengthSystem.lg (𝔟.b e) ≤ e * 𝔟.rk := by
  simpa [SaturatedFamilies.length_fin_zero] using 𝔟.monotone_mul_rank_sub_length e.zero_le

theorem subbundle_degree_nonneg : 0 ≤ 𝔟.dg := Real.iSup_nonneg fun e => sub_nonneg.2 (𝔟.length_le_mul_rank e)

theorem FinDeg.tendsto {𝔟 : Subbundle₂ M} (h : 𝔟.FinDeg) :
    Tendsto (fun e : ℕ => e * 𝔟.rk - FiniteLengthSystem.lg (𝔟.b e)) atTop (𝓝 𝔟.dg) := tendsto_atTop_ciSup 𝔟.monotone_mul_rank_sub_length h

private theorem FinDeg.mul_rank_sub_length_le_degree {𝔟 : Subbundle₂ M} (h : 𝔟.FinDeg) (e : ℕ) : e * 𝔟.rk - FiniteLengthSystem.lg (𝔟.b e) ≤ 𝔟.dg := le_ciSup h e

private theorem finDeg_of_le {𝔟 : Subbundle₂ M} {C : ℝ} (h : ∀ e : ℕ, e * 𝔟.rk - FiniteLengthSystem.lg (𝔟.b e) ≤ C) :
    𝔟.FinDeg ∧ 𝔟.dg ≤ C := ⟨⟨C, Set.forall_mem_range.2 h⟩, ciSup_le h⟩

private theorem rk_eq_of_bounds {𝔟 : Subbundle₂ M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ FiniteLengthSystem.lg (𝔟.b e))
    (high : ∀ e : ℕ, FiniteLengthSystem.lg (𝔟.b e) ≤ e * ρ) : 𝔟.rk = ρ := by
  have h₁ : Tendsto (fun e : ℕ => (e : ℝ)⁻¹ * FiniteLengthSystem.lg (𝔟.b e)) atTop (𝓝 𝔟.rk) := by
    simpa only [Finset.sum_range_sub fun e => FiniteLengthSystem.lg (𝔟.b e), SaturatedFamilies.length_fin_zero, sub_zero] using 𝔟.tendsto_rk.cesaro
  have h₂ : Tendsto (fun e : ℕ => ρ - (e : ℝ)⁻¹ * C) atTop (𝓝 ρ) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat.mul_const C).const_sub ρ
  refine tendsto_nhds_unique h₁ (tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds ?_ ?_)
  all_goals filter_upwards [eventually_gt_atTop 0] with e he
  all_goals have he' : (0 : ℝ) < e := Nat.cast_pos.2 he
  · rw [le_inv_mul_iff₀ he', mul_sub, mul_inv_cancel_left₀ he'.ne']
    exact low e
  · exact (inv_mul_le_iff₀ he').2 (high e)

theorem const_fib (S : M.Sub Unit) (p : K × K) : (const S).fib p = S := by
  have hb : ∀ e, (const S).b e = S.pow (Fin e) := fun e => SaturatedFamilies.directSumSub_const S
  refine le_antisymm (iSup_le fun e => ?_) (((const S).ev_le_fib p 1).trans_eq' ?_)
  · rw [hb]
    exact (PP.Sub.map_pow_le _ S).trans_eq (PP.Sub.pow_unit S)
  · rw [hb, PP.Sub.map_pow (s := Matrix.of fun _ _ => 1), PP.Sub.pow_unit]
    ext
    simp [Matrix.mul_apply, evRow]

theorem const_rk (S : M.Sub Unit) : (const S).rk = FiniteLengthSystem.lg S := by
  rw [← (const S).length_fiber_eq_rank (pt_ne_zero OnePoint.infty), const_fib]

theorem const_finDeg (S : M.Sub Unit) : (const S).FinDeg ∧ (const S).dg = 0 := by
  have h := finDeg_of_le (𝔟 := const S) (C := 0) fun e => by
    rw [const_rk, show (const S).b e = directSumSub fun _ => S from rfl, length_directSumSub]
    simp
  exact ⟨h.1, h.2.antisymm (subbundle_degree_nonneg _)⟩

theorem const_top (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := directSumSub_top
theorem const_bot (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := directSumSub_bot

section
variable [Infinite K] {𝔟 𝔟'}
set_option linter.unusedSectionVars false
omit [Infinite K] in
private theorem length_sup_subbundle_eq (𝔟 𝔟' : Subbundle₂ M) (e : ℕ) : FiniteLengthSystem.lg (M := M) (𝔟.b e ⊔ 𝔟'.b e) =
    FiniteLengthSystem.lg (𝔟.b e) + FiniteLengthSystem.lg (𝔟'.b e) - FiniteLengthSystem.lg ((𝔟.inf 𝔟').b e) :=
  eq_sub_of_add_eq (FiniteLengthSystem.length_modular₂ _ _)

omit [Infinite K] in
private theorem length_eval_sup_le (𝔟 𝔟' : Subbundle₂ M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteLengthSystem.lg (M := M) ((𝔟.b e ⊔ 𝔟'.b e).map (evRow p e)) ≤ 𝔟.rk + 𝔟'.rk - FiniteLengthSystem.lg (M := M) (𝔟.fib p ⊓ 𝔟'.fib p) := by
  rw [← 𝔟.length_fiber_eq_rank hp, ← 𝔟'.length_fiber_eq_rank hp, ← FiniteLengthSystem.length_modular₂, add_sub_cancel_right, PP.Sub.map_sup]
  exact FiniteLengthSystem.length_mono₂ (sup_le_sup (𝔟.ev_le_fib p e) (𝔟'.ev_le_fib p e))

theorem rk_inf_le (𝔟 𝔟' : Subbundle₂ M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.inf 𝔟').rk ≤ FiniteLengthSystem.lg (M := M) (𝔟.fib p ⊓ 𝔟'.fib p) := by
  rw [← length_fiber_eq_rank _ hp]
  exact FiniteLengthSystem.length_mono₂ (le_inf (fib_mono (le_def.2 fun _ => inf_le_left) p) (fib_mono (le_def.2 fun _ => inf_le_right) p))

private theorem length_eval_sup_le_rank (𝔟 𝔟' : Subbundle₂ M) (s : OnePoint K) (e : ℕ) :
    FiniteLengthSystem.lg (M := M) ((𝔟.b e ⊔ 𝔟'.b e).map (evRow (pt s) e)) ≤ 𝔟.rk + 𝔟'.rk - (𝔟.inf 𝔟').rk :=
  (length_eval_sup_le 𝔟 𝔟' (pt_ne_zero s) e).trans (sub_le_sub_left (rk_inf_le 𝔟 𝔟' (pt_ne_zero s)) _)

theorem FinDeg.inf (h : 𝔟.FinDeg) (h' : 𝔟'.FinDeg) : (𝔟.inf 𝔟').FinDeg :=
  (finDeg_of_le (C := 𝔟.dg + 𝔟'.dg) fun e => by
    have := SaturatedFamilies.length_le_of_eventually (.of_forall fun s => length_eval_sup_le_rank 𝔟 𝔟' s e)
    rw [length_sup_subbundle_eq] at this
    linarith [h.mul_rank_sub_length_le_degree e, h'.mul_rank_sub_length_le_degree e]).1

theorem gen_spec {a : Fam M} (h : a.Mul) (ρ C : ℝ) (hev : ∀ s e, FiniteLengthSystem.lg (M := M) ((a e).map (evRow (pt s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ FiniteLengthSystem.lg (a e)) :
    (gen a h).FinDeg ∧ (gen a h).rk = ρ ∧ (gen a h).dg ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => FiniteLengthSystem.lg (M := M) (⨆ e, (a e).map (evRow (pt s) e))) cofinite (𝓝 ρ) := by
  have low : ∀ e : ℕ, e * ρ - C ≤ FiniteLengthSystem.lg ((gen a h).b e) := fun e => (hlg e).trans (FiniteLengthSystem.length_mono₂ (SaturatedFamilies.le_satur a e))
  have hrk : (gen a h).rk = ρ := rk_eq_of_bounds low (SaturatedFamilies.length_saturation_le h hev)
  have hdg := finDeg_of_le (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨hdg.1, hrk, hdg.2, SaturatedFamilies.le_satur a, SaturatedFamilies.tendsto_length_iSup_eval h hev hlg⟩

private theorem join_spec (h : 𝔟.FinDeg) (h' : 𝔟'.FinDeg) :
    (𝔟.join 𝔟').FinDeg ∧ (𝔟.join 𝔟').rk = 𝔟.rk + 𝔟'.rk - (𝔟.inf 𝔟').rk :=
  (gen_spec (𝔟.sat.mul.sup 𝔟'.sat.mul) _ (𝔟.dg + 𝔟'.dg) (length_eval_sup_le_rank 𝔟 𝔟') fun e => by
    rw [length_sup_subbundle_eq]
    linarith [h.mul_rank_sub_length_le_degree e, h'.mul_rank_sub_length_le_degree e, (𝔟.inf 𝔟').length_le_mul_rank e]).imp_right And.left

theorem FinDeg.join (h : 𝔟.FinDeg) (h' : 𝔟'.FinDeg) : (𝔟.join 𝔟').FinDeg := (join_spec h h').1
theorem rk_join (h : 𝔟.FinDeg) (h' : 𝔟'.FinDeg) : (𝔟.join 𝔟').rk + (𝔟.inf 𝔟').rk = 𝔟.rk + 𝔟'.rk :=
  eq_sub_iff_add_eq.1 (join_spec h h').2
theorem le_join_left : 𝔟 ≤ 𝔟.join 𝔟' :=
  le_def.2 fun e => le_sup_left.trans (SaturatedFamilies.le_satur (fun e => 𝔟.b e ⊔ 𝔟'.b e) e)
theorem le_join_right : 𝔟' ≤ 𝔟.join 𝔟' :=
  le_def.2 fun e => le_sup_right.trans (SaturatedFamilies.le_satur (fun e => 𝔟.b e ⊔ 𝔟'.b e) e)

theorem drop (h : 𝔟.FinDeg) (h' : 𝔟'.FinDeg) (T : Finset (OnePoint K)) :
    (𝔟.join 𝔟').dg + (𝔟.inf 𝔟').dg + ∑ s ∈ T, (FiniteLengthSystem.lg (M := M) (𝔟.fib (pt s) ⊓ 𝔟'.fib (pt s)) - (𝔟.inf 𝔟').rk)
      ≤ 𝔟.dg + 𝔟'.dg := by
  obtain ⟨q, hq, lag⟩ := SaturatedFamilies.lagrange (M := M) T
  refine le_of_tendsto' (((h.join h').tendsto.add
    ((h.inf h').tendsto.comp (tendsto_add_atTop_nat T.card))).add_const _) fun e => ?_
  have h₁ := lag e _ rfl (𝔟.b (e + T.card) ⊔ 𝔟'.b (e + T.card))
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) => length_eval_sup_le 𝔟 𝔟' (pt_ne_zero s) (e + T.card)
  have h₃ : FiniteLengthSystem.lg (M := M) ((𝔟.b (e + T.card) ⊔ 𝔟'.b (e + T.card)).comap (mulBy q e (e + T.card))) ≤
      FiniteLengthSystem.lg ((𝔟.join 𝔟').b e) := FiniteLengthSystem.length_mono₂ (SaturatedFamilies.comap_le_satur (a := fun e => 𝔟.b e ⊔ 𝔟'.b e) hq rfl)
  have h₄ := h.mul_rank_sub_length_le_degree (e + T.card)
  have h₅ := h'.mul_rank_sub_length_le_degree (e + T.card)
  rw [length_sup_subbundle_eq] at h₁
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply, (join_spec h h').2,
    Nat.cast_add] at *
  linarith

theorem tendsto_inf (h : 𝔟.FinDeg) (h' : 𝔟'.FinDeg) :
    Tendsto (fun s : OnePoint K => FiniteLengthSystem.lg (M := M) (𝔟.fib (pt s) ⊓ 𝔟'.fib (pt s))) cofinite (𝓝 (𝔟.inf 𝔟').rk) := by
  have := SaturatedFamilies.tendsto_cofinite_zero (c := 𝔟.dg + 𝔟'.dg) (fun s => sub_nonneg.2 (rk_inf_le 𝔟 𝔟' (pt_ne_zero s)))
    fun T => by linarith [drop h h' T, (𝔟.join 𝔟').subbundle_degree_nonneg, (𝔟.inf 𝔟').subbundle_degree_nonneg]
  simpa using this.add_const (𝔟.inf 𝔟').rk
end

theorem degen_spec [Infinite K] {N : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M N) (h : 𝔟.FinDeg) :
    (𝔟.degen d).FinDeg ∧ (𝔟.degen d).rk = 𝔟.rk ∧ (𝔟.degen d).dg ≤ 𝔟.dg ∧
      Tendsto (fun s => ValLat.d1 ((𝔟.degen d).fib (pt s)) (d.gr Unit (𝔟.fib (pt s)))) cofinite (𝓝 0) := by
  have hev : ∀ s e, (d.gr (Fin e) (𝔟.b e)).map (evRow (pt s) e) ≤ d.gr Unit (𝔟.fib (pt s)) := fun s e =>
    (d.map_le _ _).trans ((d.gr Unit).monotone (𝔟.ev_le_fib _ e))
  have hgr : ∀ s, FiniteLengthSystem.lg (d.gr Unit (𝔟.fib (pt s))) = 𝔟.rk := fun s => by rw [d.lengthGr, 𝔟.length_fiber_eq_rank (pt_ne_zero s)]
  obtain ⟨fin, hrk, hdg, le, lim⟩ := gen_spec (𝔟.sat.mul.degen d) 𝔟.rk 𝔟.dg
    (fun s e => (FiniteLengthSystem.length_mono₂ (hev s e)).trans_eq (hgr s)) fun e => by rw [d.lengthGr]; linarith [h.mul_rank_sub_length_le_degree e]
  refine ⟨fin, hrk, hdg, squeeze_zero (fun s => ValLat.d1_nonneg _ _) (fun s => ?_)
    (by simpa using (lim.const_sub 𝔟.rk).const_mul 2)⟩
  have h₁ := FiniteLengthSystem.length_modular₂ ((𝔟.degen d).fib (pt s)) (d.gr Unit (𝔟.fib (pt s)))
  have h₂ : FiniteLengthSystem.lg (M := N) (⨆ e, (d.gr (Fin e) (𝔟.b e)).map (evRow (pt s) e)) ≤
      FiniteLengthSystem.lg (M := N) ((𝔟.degen d).fib (pt s) ⊓ d.gr Unit (𝔟.fib (pt s))) :=
    FiniteLengthSystem.length_mono₂ (le_inf (iSup_mono fun e => PP.Sub.map_mono _ (le e)) (iSup_le (hev s)))
  rw [hgr, length_fiber_eq_rank _ (pt_ne_zero s), show (𝔟.degen d).rk = 𝔟.rk from hrk] at h₁
  simp only [ValLat.d1, FiniteLengthSystem.val_eq_length]
  linarith
end Subbundle₂
end HarderNarasimhan
end AbcFoundations
