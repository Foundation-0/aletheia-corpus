module

public import AbcConjecture.Foundations.Places.ClosedSubobjects
public import AbcConjecture.Foundations.Places.JoinDegree.Defs
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace AbcFoundations.EnfloCube
open PP PP.Sub
universe u

section PP
variable {R : Type} [CommRing R] {M : PP.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem col_le_span (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) : (U i).col (fun j => v j i) ≤ span v U :=
  Finset.le_sup (f := fun i => (U i).col fun j => v j i) (Finset.mem_univ i)

theorem span_mono (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : span v U ≤ span v V :=
  Finset.sup_mono_fun fun i _ => col_mono _ (h i)

theorem col_le_pow (v : ρ → R) (U : M.Sub Unit) : U.col v ≤ U.pow ρ :=
  (Sub.map_mono _ (pow_unit U).ge).trans (map_pow_le _ U)

theorem span_le_pow (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    span v U ≤ V.pow ρ := Finset.sup_le fun i _ => (col_mono _ (h i)).trans (col_le_pow _ V)

theorem span_fromCols_one [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : span (Matrix.fromCols v 1) U = span v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (Finset.sup_le fun i _ => ?_) fun x hx => ?_)
  · rintro (i | j) -
    · exact (col_le_span v (fun i => U (.inl i)) i).trans le_sup_left
    · exact h j ▸ (col_le_pow _ _).trans le_sup_right
  · exact col_le_span (Matrix.fromCols v 1) U (.inl i)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun j _ => col_le_span (Matrix.fromCols v 1) U (.inr j)
      (mem_col.2 ⟨x j, h j ▸ mem_pow.1 hx j, funext fun j' => ?_⟩)
    simp [Matrix.one_apply, Pi.single_apply]
end PP

theorem rel_span_le {R : Type} [CommRing R] (M : PreLen.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.toPP.Sub Unit) {V : κ → M.toPP.Sub Unit} {B : M.toPP.Sub ρ}
    (h : ∀ i, (V i).col (fun j => v j i) ≤ B) : M.rel (span v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  unfold span
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.rel_of_le bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (le_self_add.trans (M.rel_sup_add_rel_inf_le _ _ B)).trans
      (add_le_add ((M.rel_anti_right _ (h i)).trans (M.rel_map_le _ _ _)) ih)

theorem length_span_sub_le {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    FiniteLengthSystem.lg (M := M) (span v U) - FiniteLengthSystem.lg (M := M) (span v V) ≤ ∑ i, (FiniteLengthSystem.lg (U i) - FiniteLengthSystem.lg (V i)) := by
  simp only [← FiniteLengthSystem.toReal_rel_of_le (h _), ← FiniteLengthSystem.toReal_rel_of_le (span_mono v h)]
  rw [← ENNReal.toReal_sum fun i _ => FiniteLengthSystem.rel_ne_top _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => FiniteLengthSystem.rel_ne_top _ _)
    (rel_span_le M.toPreLen v U (col_le_span v V))

section Closed
variable {T : Closed} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem rel_uniformizerPow_ne_top_of_le_integers (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.pw φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (Closed.uniformizerPow_mem_L φ (T.o_mem ρ))).2 (T.rel_mono_left ho _)

theorem ell_mono (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.ell S φ ≤ T.ell S' φ :=
  ENNReal.toReal_mono (rel_uniformizerPow_ne_top_of_le_integers ho φ) (T.rel_mono_left le _)

theorem rk_sat_mono (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.rk (T.sat S) ≤ T.rk (T.sat S') := by
  refine le_of_tendsto_of_tendsto (Closed.pure_sat hS (le.trans ho)).2.2 (Closed.pure_sat hS' ho).2.2 ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ using div_le_div_of_nonneg_right (ell_mono ho le φ) hφ

theorem rk_sat_o : T.rk (T.sat (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (Closed.sat_le Closed.o_mem_C Closed.pure_o.1 le_rfl) (Closed.pure_sat Closed.o_mem_C le_rfl).2.1,
    Closed.pure_o.2]

theorem monotoneOn_ell_div (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.ell S φ / φ) (Set.Ioi 0) := fun φ hφ φ' hφ' h => by
  have zero : T.ell S 0 = 0 := by
    rw [Closed.ell, Closed.uniformizerPow_zero Closed.o_mem_C, T.rel_of_le ho, ENNReal.toReal_zero]
  simpa only [zero, sub_zero] using (Closed.convexOn_ell hS ho).secant_mono Set.self_mem_Ici (le_of_lt hφ)
    (le_of_lt hφ') (ne_of_gt hφ) (ne_of_gt hφ') h

theorem rk_span_sub_le (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.Pure (U i)) (hV : ∀ i, T.Pure (V i))
    (h : ∀ i, V i ≤ U i) :
    T.rk (T.sat (span v U)) - T.rk (T.sat (span v V)) ≤ ∑ i, (T.rk (U i) - T.rk (V i)) := by
  have o : ∀ {U : κ → T.Sub Unit}, (∀ i, T.Pure (U i)) → span v U ≤ T.o.pow ρ :=
    fun hU => span_le_pow v fun i => (hU i).2.1.trans (pow_unit _).le
  have lim : ∀ {U : κ → T.Sub Unit}, (∀ i, T.Pure (U i)) →
      Tendsto (fun φ => T.ell (span v U) φ / φ) atTop (𝓝 (T.rk (T.sat (span v U)))) :=
    fun hU => (Closed.pure_sat (Closed.span_mem_C v fun i => (hU i).1) (o hU)).2.2
  refine le_of_tendsto ((lim hU).sub (lim hV)) ?_
  filter_upwards [eventually_gt_atTop 0] with φ hφ
  have nonneg : ∀ i, 0 ≤ φ * (T.rk (U i) - T.rk (V i)) := fun i => mul_nonneg hφ.le (sub_nonneg.2
    (ENNReal.toReal_mono (rel_uniformizerPow_ne_top_of_le_integers (hU i).2.1 1) (T.rel_mono_left (h i) _)))
  have win : T.rel (span v U) (T.win φ (span v V)) ≤ ENNReal.ofReal (∑ i, φ * (T.rk (U i) - T.rk (V i))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => nonneg i]
    refine (rel_span_le T.toPreLen v U (V := fun i => T.win φ (V i)) fun i => ?_).trans
      (Finset.sum_le_sum fun i _ => ?_)
    · have hC : T.o ∈ T.C Unit := pow_unit T.o ▸ Closed.o_mem_C
      simp only [Closed.win, Closed.uniformizerPow_pow φ hC, pow_unit]
      exact (PP.Sub.map_sup _ _ _).trans_le (sup_le_sup (col_le_span v V i) (col_le_pow _ _))
    · simpa only [inf_eq_right.2 (h i)] using (hU i).rel_window_le_rank (hV i) hφ.le
  have tri := T.rel_triangle (span v U) (T.win φ (span v V)) (T.pw φ (T.o.pow ρ))
  rw [Closed.win, T.rel_sup_left] at tri
  have real := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, rel_uniformizerPow_ne_top_of_le_integers (o hV) φ⟩)
    (tri.trans (add_le_add win le_rfl))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (rel_uniformizerPow_ne_top_of_le_integers (o hV) φ),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => nonneg i), ← Finset.mul_sum] at real
  rw [← sub_div, div_le_iff₀' hφ, sub_le_iff_le_add]
  exact real
end Closed

end AbcFoundations.EnfloCube
