module

public import AbcConjecture.Foundations.Places.ModelTags.SpansAndVolumes
public import AbcConjecture.Foundations.Places.JoinDegree.Defs
import AbcConjecture.Foundations.Places.ClosedSubobjects.Pure.IndexFunction
import AbcConjecture.Foundations.Places.EnfloCube.Span

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace AbcFoundations.SlabBounds
open Closed PP.Sub

variable {T : Closed} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem o_mem : T.o ∈ T.C Unit := PP.Sub.pow_unit T.o ▸ o_mem_C

omit [Fintype ρ] in
theorem onto_of_hasUnits [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : HasUnits v) : Onto v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]

theorem piPow_col_eq (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.pw t (U.col v) = (T.pw t U).col v := uniformizerPow_map t _ hU

theorem sat_mono (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') : T.sat S ≤ T.sat S' :=
  sat_le hS (pure_sat hS' ho).1 (le.trans (pure_sat hS' ho).2.1)

theorem sat_eq_of_pure (h : T.Pure S) : T.sat S = S := le_antisymm (sat_le h.1 h le_rfl) (pure_sat h.1 h.2.1).2.1

theorem ell_div_le_rk (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.ell S φ / φ ≤ T.rk (T.sat S) := by
  obtain ⟨pure, le, -⟩ := pure_sat hS ho
  rw [div_le_iff₀' hφ, ← (pure_iff_ell pure.1 pure.2.1).1 pure φ hφ.le]
  exact Purity.ell_mono pure.2.1 le hφ.le

theorem rk_le_card (ho : S ≤ T.o.pow ρ) : T.rk S ≤ Fintype.card ρ :=
  (Purity.ell_mono le_rfl ho zero_le_one).trans_eq pure_o.2

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.Pure (U i))
include hU

theorem span_le_o : span v U ≤ T.o.pow ρ := EnfloCube.span_le_pow v fun i => (hU i).2.1.trans (PP.Sub.pow_unit _).le

theorem rk_span_le : T.rk (T.sat (span v U)) ≤ ∑ i, T.rk (U i) := by
  have h := EnfloCube.rk_span_sub_le v hU (fun _ => pure_bot.1) fun _ => bot_le
  have e : span v (fun _ => (⊥ : T.Sub Unit)) = ⊥ :=
    le_bot_iff.1 ((EnfloCube.span_le_pow v fun _ => le_rfl).trans PP.Sub.pow_bot.le)
  simpa only [e, sat_eq_of_pure pure_bot.1, pure_bot.2, sub_zero] using h

theorem sum_rk_le [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.rk (U (c j)) ≤ T.ell (span v U) φ / φ := by
  have nonneg : ∀ i, 0 ≤ φ * (1 - T.rk (U i)) := fun i =>
    mul_nonneg hφ.le (sub_nonneg.2 (by simpa using rk_le_card (hU i).2.1))
  have win : T.rel (T.o.pow ρ) (T.win φ (span v U)) ≤ ENNReal.ofReal (∑ j, φ * (1 - T.rk (U (c j)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => nonneg _, ← span_one]
    refine (EnfloCube.rel_span_le T.toPreLen 1 _ (V := fun j => T.win φ (U (c j))) fun j => ?_).trans
      (Finset.sum_le_sum fun j _ => ?_)
    · simp only [Closed.win, uniformizerPow_pow φ o_mem, PP.Sub.pow_unit]
      refine (PP.Sub.map_sup _ _ _).trans_le (sup_le_sup ?_ (EnfloCube.col_le_pow _ _))
      simpa only [hc, Matrix.one_apply, col] using EnfloCube.col_le_span v U (c j)
    · have h := pure_o.1.rel_window_le_rank (hU (c j)) hφ.le
      rwa [inf_eq_right.2 (hU _).2.1, pure_o.2, PP.Sub.pow_unit, Fintype.card_unit, Nat.cast_one] at h
  have split := Purity.rel_piPow_o_eq_rel_window_add (span_le_o (v := v) hU) φ
  rw [Purity.rel_integers_uniformizerPow hφ.le, ← Purity.ofReal_ell (span_le_o hU) hφ.le] at split
  have real := split.le.trans (add_le_add win le_rfl)
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => nonneg _) (Purity.ell_nonneg _ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun j _ => nonneg _) (Purity.ell_nonneg _ _)),
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one] at real
  rw [le_div_iff₀' hφ]
  linarith

omit hU in
theorem col_le_of_isCSup {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.IsCSup (Set.range fun b => T.pw (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.pw (-b) ((A b).col w) ≤ S) : U.col w ≤ S := by
  refine map_le_iff.2 ((h.2.2 _ (T.inf_comap _ U h.1 S hS) (Set.forall_mem_range.2 fun b => ?_)).trans inf_le_right)
  exact le_inf (h.2.1 _ ⟨b, rfl⟩) (map_le_iff.1 ((piPow_col_eq (-b) w (hA b)).ge.trans (le b)))

end AbcFoundations.SlabBounds
