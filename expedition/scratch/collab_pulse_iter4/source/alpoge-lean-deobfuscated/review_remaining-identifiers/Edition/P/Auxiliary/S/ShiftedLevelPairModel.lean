/- Reading edition
Builds a model from shift data by pairing shifted elements with levels, computes relative
sizes between levels and spans, and verifies the required isometry, chain, and tail
properties.
-/

module
public import P.Auxiliary.S.ShiftDataRealizationNonempty
public import P.Auxiliary.S.ShiftGeneratorPairModel

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub BlockExpr

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem span_fromCols_eq_sup (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit)
    (U' : κ' → M.Sub Unit) :
    columnImageSpan (Matrix.fromCols v v') (Sum.elim U U') = columnImageSpan v U ⊔ columnImageSpan v' U' := by
  simp only [columnImageSpan, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem span_pointwise_sup (v : Matrix ρ κ R) (U U' : κ → M.Sub Unit) :
    columnImageSpan v (fun i => U i ⊔ U' i) = columnImageSpan v U ⊔ columnImageSpan v U' := by
  simp only [columnImageSpan, mapVector, map_sup2]
  rw [← Finset.sup_sup]
  rfl

theorem span_const_eq_pow {v : Matrix ρ κ R} (h : IsRightInvertible v) (V : M.Sub Unit) : columnImageSpan v (fun _ => V) =
    V.pow ρ := by
  have e : Sub.stack (fun _ : κ => V) = V.pow (Unit × κ) := ext2 fun x => by
    rw [mem_pi2, mem_step_iff_fixed, Prod.forall]
    exact ⟨fun hx _ j => hx j, fun hx j => hx () j⟩
  obtain ⟨s, hs⟩ := h
  rw [combine_eq_stack_map, e]
  refine map_pow_of_isRightInvertible ⟨fun q j => s q.2 j, fun j j' => ?_⟩ V
  simp [← hs j j', Fintype.sum_prod_type, HMul.hMul, dotProduct]

private theorem span_const_le_pow (v : Matrix ρ κ R) (V : M.Sub Unit) : columnImageSpan v (fun _ => V) ≤ V.pow ρ :=
  Finset.sup_le fun i _ => by
    have h := map_pow_le (M := M) (Matrix.of fun j (_ : Unit) => v j i) V
    rwa [pow_unit] at h

private theorem comp_sum_elim {α β γ δ : Type} (f : γ → δ) (g : α → γ) (h : β → γ) :
    (fun i => f (Sum.elim g h i)) = Sum.elim (fun i => f (g i)) fun i => f (h i) := by
  funext i
  cases i <;> rfl

private theorem one_isRightInvertible [DecidableEq ρ] : IsRightInvertible (1 : Matrix ρ ρ R) :=
  ⟨1, fun j j' => by by_cases h : j = j' <;> simp [h]⟩
end SubmoduleModel.Sub

namespace ShiftData
variable {T : Type} [Preorder T] {τ : ShiftData T}

def shiftPair (τ : ShiftData T) (ϑ : ℝ) (p : T × ℝ) : T × ℝ := (τ.sh ϑ p.1, p.2 - ϑ)

namespace Realization2
variable (R : τ.Realization2) {ρ κ : Type} [Fintype ρ] [Fintype κ]

def CoordPolynomial (φ : ℝ) : R.N.toSubmoduleModel.Sub Unit := R.U (τ.sh (-φ) τ.o)
def pairSub (p : T × ℝ) : R.N.toSubmoduleModel.Sub Unit := R.U p.1 ⊔ R.CoordPolynomial p.2

theorem U_shift_shift (ϑ outerShift : ℝ) (l : T) : R.U (τ.sh outerShift (τ.sh ϑ l)) = R.U (τ.sh (ϑ + outerShift) l) :=
  le_antisymm (R.mono (τ.shift_shift_equiv_shift_add ϑ outerShift l).1) (R.mono (τ.shift_shift_equiv_shift_add ϑ outerShift l).2)

theorem U_shift_zero (l : T) : R.U (τ.sh 0 l) = R.U l :=
  le_antisymm (R.mono (τ.shift_zero_le l)) (R.mono (τ.le_shift_of_nonneg 0 le_rfl l))

theorem level_sub_eq_U_shift (φ ϑ : ℝ) : R.CoordPolynomial (φ - ϑ) = R.U (τ.sh ϑ (τ.sh (-φ) τ.o)) := by
  rw [R.U_shift_shift, neg_add_eq_sub, ← neg_sub φ ϑ]; rfl

theorem level_antitone : Antitone R.CoordPolynomial := fun φ φ' h => by
  rw [← sub_sub_cancel φ' φ, R.level_sub_eq_U_shift]
  exact R.mono (τ.le_shift_of_nonneg _ (sub_nonneg.2 h) _)

theorem pairSub_shiftPair (ϑ : ℝ) (p : T × ℝ) : R.pairSub (τ.shiftPair ϑ p) =
    R.U (τ.sh ϑ p.1) ⊔ R.CoordPolynomial (p.2 - ϑ) := rfl

theorem pairSub_shiftPair_origin (ϑ : ℝ) : R.pairSub (τ.shiftPair ϑ (τ.o, 0)) = R.CoordPolynomial (-ϑ) := by
  simp [pairSub, shiftPair, CoordPolynomial]

theorem pairSub_origin_zero : R.pairSub (τ.o, 0) = R.CoordPolynomial 0 := by
  simp [pairSub, CoordPolynomial, U_shift_zero]

theorem rel_span_sup_level_pow {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (columnImageSpan v (fun i => R.U (l i)) ⊔ (R.CoordPolynomial φ).pow ρ) ((R.CoordPolynomial φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  have hWitness := R.value φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => τ.sh (-φ) τ.o)
  rwa [τ.rank_append_shifted_identity φ φ' h v l, comp_sum_elim, span_fromCols_eq_sup, span_const_eq_pow one_isRightInvertible] at hWitness

theorem rel_level_pow {φ φ' : ℝ} (h : φ ≤ φ') :
    R.N.rel ((R.CoordPolynomial φ).pow ρ) ((R.CoordPolynomial φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ * (φ' - φ)) := by
  have h' := R.rel_span_sup_level_pow h (0 : Matrix ρ Empty ℤ) Empty.elim
  rwa [τ.rank_empty_columns, zero_add, columnImageSpan, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq] at h'

theorem rel_level {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.CoordPolynomial φ) (R.CoordPolynomial φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [pow_unit] using R.rel_level_pow (ρ := Unit) h

theorem rel_level_ne_top (φ φ' : ℝ) : R.N.rel (R.CoordPolynomial φ) (R.CoordPolynomial φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · simp [R.rel_level h]
  · simp [R.N.rel_eq_zero_of_le (R.level_antitone h)]

theorem rel_U_level (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.CoordPolynomial φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h := R.value φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l
  have ho : IsRightInvertible (fun _ _ : Unit => (1 : ℤ)) := ⟨1, fun _ _ => by
    simp [HMul.hMul, dotProduct]
    rfl⟩
  rwa [span_const_eq_pow ho, pow_unit, pow_unit] at h

theorem rel_span_pairSub_shift (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (columnImageSpan v fun i => R.pairSub (τ.shiftPair ϑ (a i))) ((R.CoordPolynomial (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v)
          (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  have hWitness := R.value (φ - ϑ) (Matrix.fromCols v v)
    fun i => τ.sh ϑ (Sum.elim (fun i => (a i).1) (fun i => τ.sh (-(a i).2) τ.o) i)
  rw [τ.rank_sub_shift, comp_sum_elim (fun x => R.U (τ.sh ϑ x)), span_fromCols_eq_sup, ← span_pointwise_sup] at hWitness
  simp only [← R.level_sub_eq_U_shift] at hWitness
  exact hWitness

theorem eventually_level_le_pairSub (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.CoordPolynomial (φ - ϑ) ≤ R.pairSub (τ.shiftPair ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => le_sup_of_le_right
      (R.level_antitone (sub_le_sub_right h ϑ))

private theorem rel_stack_map_level_pow (ϑ φ : ℝ) {μ ν : Type} [Fintype μ] [Fintype ν]
    (t : Matrix μ (Unit × ν) ℤ)
    (a : ν → T × ℝ) :
        R.N.rel ((Sub.stack fun j => R.pairSub (τ.shiftPair ϑ (a j))).map t) ((R.CoordPolynomial (φ - ϑ)).pow μ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols (fun j i => t j ((), i)) fun j i => t j ((), i))
        (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) :=
  combine_eq_stack_map (M := R.N.toSubmoduleModel) (fun j i => t j ((), i)) _ ▸ R.rel_span_pairSub_shift ϑ φ _ a

theorem exists_eventual_rel_eval (e : BlockExpr ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.pairSub ∘ τ.shiftPair ϑ)) ((R.CoordPolynomial (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, hkp, he⟩ := e.exists_gaussian_dim
  constructor
  intro ϑ
  filter_upwards [eventually_all.2 fun j => R.eventually_level_le_pairSub ϑ (a j)] with φ hφ
  have hV : (R.CoordPolynomial (φ - ϑ)).pow (Unit × Fin n) ≤ Sub.stack fun j => R.pairSub (τ.shiftPair ϑ (a j)) :=
    fun x hx => mem_pi2.2 fun j => hφ j (mem_step_iff_fixed.1 hx ((), j))
  have h := R.N.rel_map_fromRows_eq_add hkp hV
  rw [rel_stack_map_level_pow R, rel_stack_map_level_pow R] at h
  rw [he]
  exact ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top,
    ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (h.trans (add_comm _ _)).symm⟩

theorem rel_eval_shift_invariant (ϑ outerShift : ℝ) (e e' : BlockExpr ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.pairSub ∘ τ.shiftPair ϑ)) (e'.eval (R.pairSub ∘ τ.shiftPair ϑ)) =
      R.N.rel (e.eval (R.pairSub ∘ τ.shiftPair outerShift)) (e'.eval (R.pairSub ∘ τ.shiftPair outerShift)) := by
  classical
  obtain ⟨c, hc⟩ := R.exists_eventual_rel_eval e
  obtain ⟨d, hd⟩ := R.exists_eventual_rel_eval (.infComap 1 e e')
  have key : ∀ s, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.pairSub ∘ τ.shiftPair s)) (e'.eval (R.pairSub ∘ τ.shiftPair s)) = c φ - d φ :=
          fun s => by
    filter_upwards [hc s, hd s, BlockExpr.eventually_pow_le_eval (V := fun φ => R.CoordPolynomial (φ - s))
      (U := fun _ => R.pairSub ∘ τ.shiftPair s) (fun p => R.eventually_level_le_pairSub s p) (.infComap 1 e e')]
      with φ hc' hd' hle
    simp only [BlockExpr.eval, comap_one] at hd' hle
    have h := R.N.rel_add hle inf_le_left
    rw [hc'.2, hd'.2] at h
    rw [← R.N.rel_refl, ENNReal.eq_sub_of_add_eq hd'.1 h.symm]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key outerShift)).exists
  rw [h, h']

theorem pairSub_shiftPair_zero (p : T × ℝ) : R.pairSub (τ.shiftPair 0 p) = R.pairSub p := by
  rw [R.pairSub_shiftPair, R.U_shift_zero, sub_zero]
  rfl

def pairModel : ShiftGeneratorData R.N (T × ℝ) where
  U := R.pairSub
  o := (τ.o, 0)
  σ := τ.shiftPair
  isom s _ _ e e' := by
    simpa only [Function.comp_def, R.pairSub_shiftPair_zero] using R.rel_eval_shift_invariant s 0 e e'
  shift_add3 s t p := by
    simp only [pairSub, shiftPair, R.U_shift_shift, sub_sub, add_comm t s]
  shift_zero6 := R.pairSub_shiftPair_zero
  fin p := by
    rw [R.pairSub_origin_zero, pairSub]
    refine ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, R.rel_level_ne_top p.2 0⟩)
      (by simpa only [sup_idem] using R.N.rel_sup_le_add (R.U p.1) (R.CoordPolynomial 0) (R.CoordPolynomial p.2) (R.CoordPolynomial 0)),
      ne_top_of_le_ne_top (R.rel_level_ne_top 0 p.2) (R.N.rel_anti_right _ le_sup_right)⟩
    rw [R.rel_U_level]; exact ENNReal.ofReal_ne_top
  chain s hs p := sup_le_sup (R.mono (τ.le_shift_of_nonneg s hs p.1)) (R.level_antitone (sub_le_self _ hs))
  rel_shift_of_nonneg s hs := by
    rw [R.pairSub_shiftPair_origin, R.pairSub_origin_zero, R.rel_level (neg_nonpos.2 hs), zero_sub, neg_neg]

theorem pairSub_tendsto_level (p : T × ℝ) : R.N.ControlledApprox atTop (fun _ => R.pairSub p) fun φ : ℝ => R.CoordPolynomial (-φ) := by
  refine MeasuredSystem.ControlledApprox.of_eventually_le_tendsto_zero
      (f := fun φ => ENNReal.ofReal (τ.r (-φ) (fun _ _ : Unit => 1) fun _ => p.1)) ?_ ?_
  · simpa [Function.comp_def] using (ENNReal.tendsto_ofReal (τ.tendsto_unit_rank_atBot p.1)).comp
      tendsto_neg_atTop_atBot
  · filter_upwards [eventually_ge_atTop (-p.2)] with φ h
    have h' := R.N.rel_sup_le_add (R.U p.1) (R.CoordPolynomial (-φ)) (R.CoordPolynomial p.2) (R.CoordPolynomial (-φ))
    rwa [sup_idem, R.N.rel_eq_zero_of_le (R.level_antitone (show -φ ≤ p.2 by linarith)), add_zero, R.rel_U_level] at h'

theorem pairModel_property : R.pairModel.pairModel2.ShiftChainCondition := by
  refine R.pairModel.pairModel_property (fun p => (R.pairSub_tendsto_level p).mono (.of_forall fun _ => le_rfl)
    (.of_forall fun φ => (R.pairSub_shiftPair_origin φ).ge)) fun p => MeasuredSystem.ControlledApprox.of_le2 ?_
  filter_upwards [eventually_ge_atTop p.2] with φ h
  exact (R.pairSub_shiftPair_origin _).trans_le (le_sup_of_le_right ((neg_neg φ).symm ▸ R.level_antitone h))

theorem pairModel_level_pow (φ : ℝ) (ρ : Type) [Fintype ρ] : R.pairModel.pairModel2.shiftedBase φ ρ = (R.CoordPolynomial φ).pow ρ := by
  rw [ShiftGeneratorData.pairModel_level_pow]
  exact congrArg _ ((R.pairSub_shiftPair_origin _).trans (by rw [neg_neg]))

theorem volume_span_sup_level (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.pairModel.pairModel2.volume3 (columnImageSpan v (fun i => R.U (l i)) ⊔ (R.CoordPolynomial φ).pow ρ) =
        τ.r φ v l - Fintype.card ρ * φ := by
  classical
  have hO : R.pairSub (τ.sh (-φ) τ.o, φ) = R.CoordPolynomial φ := sup_idem _
  have hA : columnImageSpan v (fun i => R.U (l i)) ⊔ (R.CoordPolynomial φ).pow ρ ∈ R.pairModel.pairModel2.L ρ := by
    have e := span_fromCols_eq_sup (M := R.N.toSubmoduleModel) v (1 : Matrix ρ ρ ℤ) (fun i => R.U (l i) ⊔ R.CoordPolynomial φ)
        fun _ => R.CoordPolynomial φ
    rw [span_const_eq_pow one_isRightInvertible, span_pointwise_sup, sup_assoc, sup_eq_right.2 (span_const_le_pow v _)]
        at e
    rw [← e]
    exact R.pairModel.pairModel2.combine_mem (isRightInvertible_fromCols_one v)
      (Sum.rec (fun i => R.pairModel.gen.1 (l i, φ)) fun _ => hO ▸ R.pairModel.gen.1 _)
  have hB : (R.CoordPolynomial φ).pow ρ ∈ R.pairModel.pairModel2.L ρ := by
    rw [← R.pairModel_level_pow]; exact (R.pairModel.pairModel2.shift (-φ) ρ ⟨_, R.pairModel.pairModel2.base_mem_closed ρ⟩).2
  have hPowValueEq : R.pairModel.pairModel2.volume3 ((R.CoordPolynomial φ).pow ρ) = -φ * Fintype.card ρ := by
    rw [← R.pairModel_level_pow, MeasuredLattice.shiftedBase, MeasuredLattice.volume_shift2, MeasuredLattice.height_origin, zero_add]
  have h := MeasuredLattice.volume_sub_volume ⟨_, hA⟩ ⟨_, hB⟩
  dsimp only at h
  erw [R.rel_span_sup_level_pow le_rfl, R.N.rel_eq_zero_of_le le_sup_right, sub_self, mul_zero, add_zero,
    ENNReal.toReal_ofReal (τ.r_nonneg φ v l), ENNReal.toReal_zero, hPowValueEq] at h
  linear_combination (norm := ring1!) h
end Realization2
end ShiftData

end AuxiliaryTheory
