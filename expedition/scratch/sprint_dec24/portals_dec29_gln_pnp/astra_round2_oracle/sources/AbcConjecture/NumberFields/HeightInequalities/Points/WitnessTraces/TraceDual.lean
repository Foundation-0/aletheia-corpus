import AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.AlgebraicStatements

noncomputable section
namespace AbcNumberFields.Extra.Points.TraceWitnessOf

namespace TraceDual

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]

def traceVec (A : Subalgebra F E) (Ω : Finset E) : A →ₗ[F] (Ω → F) :=
  LinearMap.pi fun i : Ω => (Algebra.trace F E).comp ((LinearMap.mulLeft F (i : E)).comp A.val.toLinearMap)

theorem traceVec_injective (A : Subalgebra F E) (Ω : Finset E)
    (hspan : Subalgebra.toSubmodule A ≤ Submodule.span F (Ω : Set E)) :
    Function.Injective (traceVec A Ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  by_contra hne
  have ha0 : (a : E) ≠ 0 := fun h => hne (Subtype.ext h)
  have hzero : ∀ b ∈ Submodule.span F (Ω : Set E), Algebra.trace F E (b * a) = 0 := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      have := congrFun ha ⟨x, hx⟩
      simpa [traceVec] using this
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_mul_assoc, map_smul, hx, smul_zero]
  have hinv : (a : E)⁻¹ ∈ A :=
    Subalgebra.inv_mem_of_algebraic A (Algebra.IsAlgebraic.isAlgebraic (R := F) (a : E))
  have h1 := hzero _ (hspan hinv)
  rw [inv_mul_cancel₀ ha0, ← map_one (algebraMap F E), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one] at h1
  exact (Module.finrank_pos (R := F) (M := E)).ne' (by exact_mod_cast h1)

end TraceDual

open TraceDual in
theorem traceDual : TraceDual := by
  intro F E γ _ _ _ _ _ A Ω _ hspan
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (traceVec A Ω)
    (LinearMap.ker_eq_bot.mpr (traceVec_injective A Ω hspan))
  classical
  refine ⟨fun ω => if h : ω ∈ Ω then (L (Pi.single ⟨ω, h⟩ 1) : E) else 0, fun z hz => ?_⟩
  funext k
  have hk : (⟨z k, hz k⟩ : A) = L (traceVec A Ω ⟨z k, hz k⟩) := by
    rw [← LinearMap.comp_apply, hL, LinearMap.id_apply]
  have hE := congrArg (fun a : A => (a : E)) hk
  simp only at hE
  have hsum : traceVec A Ω ⟨z k, hz k⟩ = ∑ i, traceVec A Ω ⟨z k, hz k⟩ i • Pi.single i (1 : F) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hE, hsum, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rw [← Finset.sum_coe_sort Ω]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, SetLike.val_smul, Pi.smul_apply]
  beta_reduce
  simp only [i.2, ↓reduceDIte]
  rw [Algebra.smul_def, smul_eq_mul, mul_comm]
  rfl

end AbcNumberFields.Extra.Points.TraceWitnessOf
