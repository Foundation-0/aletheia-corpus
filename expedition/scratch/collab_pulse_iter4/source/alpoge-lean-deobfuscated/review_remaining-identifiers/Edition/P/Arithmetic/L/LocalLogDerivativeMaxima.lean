/- Reading edition
Filters candidates by finite-place unit conditions and constructs positive local bounds
for evaluated logarithmic derivatives with controlled total logarithmic size.
-/

module
public import P.Arithmetic.E.EvaluationRatioHeightInputs

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves.heightBound29
open NumberField ArithmeticCore.V

variable {k L F : Type} [Field k] [Field L] [Algebra k L] [Field F] [NumberField F]

open Classical in
private def conditionalUnitFilter (z : RationalPoint2 L F) (S Ξ : Finset L) (w : FinitePlace F) : Finset L :=
  Ξ.filter fun u => (∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1

private lemma mem_unit_candidates_iff {z : RationalPoint2 L F} {S Ξ : Finset L} {w : FinitePlace F} {u : L} :
    u ∈ conditionalUnitFilter z S Ξ w ↔ u ∈ Ξ ∧ ((∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1) := by
  classical
  unfold conditionalUnitFilter
  rw [Finset.mem_filter]

private lemma unit_candidates_nonempty {z : RationalPoint2 L F} {S Ξ : Finset L} {w : FinitePlace F} (hFiltrationRelation : Ξ.Nonempty)
    (hunit : (∀ c ∈ S, w (z.val c) = 1) → ∃ u ∈ Ξ, w (z.val u) = 1) : (conditionalUnitFilter z S Ξ w).Nonempty := by
  by_cases hS : ∀ c ∈ S, w (z.val c) = 1
  · obtain ⟨u, hu, hw⟩ := hunit hS
    exact ⟨u, mem_unit_candidates_iff.2 ⟨hu, fun _ => hw⟩⟩
  · obtain ⟨u, hu⟩ := hFiltrationRelation
    exact ⟨u, mem_unit_candidates_iff.2 ⟨hu, fun h => absurd h hS⟩⟩

theorem local_log_derivative_bounds : LocalLogDerivativeBounds := by
  intro k L F _ _ _ _ _ M _ D z S Ξ E hFiltrationRelation hHouseZero hunit hUpper
  classical
  choose a ha using fun i (v : InfinitePlace F) =>
    Finset.exists_mem_eq_sup' (hFiltrationRelation i) (fun u => v (z.val (D i u / u)))
  choose b hb using fun i (w : FinitePlace F) =>
    Finset.exists_mem_eq_sup' (unit_candidates_nonempty (z := z) (S := S) (w := w) (hFiltrationRelation i) (hunit w i))
      (fun u => w (z.val (D i u / u)))
  have haMem : ∀ i v, a i v ∈ Ξ i := fun i v => (ha i v).1
  have hbMem : ∀ i w, b i w ∈ Ξ i := fun i w => (mem_unit_candidates_iff.1 (hb i w).1).1
  refine ⟨fun i v => v (z.val (D i (a i v) / a i v)), fun i w => w (z.val (D i (b i w) / b i w)),
    fun i v => ?_, fun i w => ?_, fun i => ?_, fun i v u hu => ?_, fun i w u hu hadm => ?_,
    fun i v => ⟨a i v, haMem i v, rfl⟩, ?_⟩
  · exact (AbsoluteValue.pos_iff _).2 (hHouseZero i _ (haMem i v))
  · exact (AbsoluteValue.pos_iff _).2 (hHouseZero i _ (hbMem i w))
  · refine ((Ξ i).finite_toSet.biUnion fun u hu =>
      FinitePlace.hasFiniteMulSupport (hHouseZero i u hu)).subset fun w hw => ?_
    exact Set.mem_biUnion (hbMem i w) hw
  · exact (Finset.le_sup' (fun u => v (z.val (D i u / u))) hu).trans_eq (ha i v).2
  · exact (Finset.le_sup' (fun u => w (z.val (D i u / u))) (mem_unit_candidates_iff.2 ⟨hu, hadm⟩)).trans_eq (hb i w).2
  · exact hUpper a b haMem hbMem fun w hS i => (mem_unit_candidates_iff.1 (hb i w).1).2 hS

end ArithmeticCore.HankelDeterminantsAndCurves.heightBound29
