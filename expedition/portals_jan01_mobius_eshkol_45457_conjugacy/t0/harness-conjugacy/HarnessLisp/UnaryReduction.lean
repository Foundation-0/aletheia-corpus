import HarnessLisp.UnaryPresentation
import HarnessLisp.UnaryNumerical

/-! The unary existence statement is an explicit premise. Its proof
    and the stateful matching construction are not used here. -/
namespace HarnessLisp.Unary.Reduction
open UniversalHarness DataInternal Unmarked Recovery RichTree

variable {H K : System}

/-- Recover the effective conclusion with the original numberings held
    fixed, including both directions of the value permutation. -/
theorem effective (vs : Theorem30) (a : DataModel.Format H) (b : DataModel.Format K)
    (ha : Computed a.run ∧ Covers a.run ∧ Binds a.run)
    (hb : Computed b.run ∧ Covers b.run ∧ Binds b.run) :
    ∃ f : Iso H K,
      DataFlow.Total (fun z => b.val (f.toHom.code (a.obj z))) ∧
      DataFlow.Total (fun z => a.val (f.invHom.code (b.obj z))) ∧
      (∀ s, b.put (f.toHom.state s) = a.put s) := by
  obtain ⟨q⟩ := Stream.reduction vs ((UniversalIso.conditions ha.1).mp ha.2)
    ((UniversalIso.conditions hb.1).mp hb.2)
  refine ⟨DataModel.toIso a b q, ?_, ?_, ?_⟩
  · simpa only [DataModel.toIso, a.val_obj, b.val_obj] using q.encode
  · simpa only [DataModel.toIso, a.val_obj, b.val_obj] using q.decode
  · exact fun s => b.put_get (a.put s)

theorem categorical (vs : Theorem30) (h : Complete H) (k : Complete K) : Nonempty (Iso H K) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  obtain ⟨f, _⟩ := effective vs a b ha hb
  exact ⟨f⟩

/-- The reverse implication only pulls back the reference numberings. -/
theorem characterization (vs : Theorem30) :
    Complete H ↔ Nonempty (Iso H T) :=
  ⟨fun h => categorical vs h UniversalIso.reference,
   fun ⟨f⟩ => UniversalIso.invariant f UniversalIso.reference⟩

/-- Start with the natural-number version using recursive circuits
    for the partial computable functions. -/
theorem from_naturals (vs : Numerical.Theorem30) :
    Complete H ↔ Nonempty (Iso H T) :=
  characterization (Numerical.theorem30_iff.mp vs)

end HarnessLisp.Unary.Reduction
