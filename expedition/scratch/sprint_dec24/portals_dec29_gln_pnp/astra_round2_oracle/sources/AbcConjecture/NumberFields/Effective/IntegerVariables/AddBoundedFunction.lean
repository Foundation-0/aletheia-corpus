import AbcConjecture.NumberFields.Effective.IntegerVariables.Statement
import AbcConjecture.NumberFields.Effective.IntegerVariables.Basic
import AbcConjecture.Foundations.JetTheory.FiniteVariables.Probability

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Var
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E

namespace ShearLaw
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def addAt (α : σ) (f : (σ → ℤ) → ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + f v)
def splitAt (α : σ) (x : σ → ℤ) : ℤ × ({b // b ≠ α} → ℤ) := (x α, fun b => x b)
def joinAt (α : σ) (c : ℤ × ({b // b ≠ α} → ℤ)) : σ → ℤ := fun β => if hβ : β = α then c.1 else c.2 ⟨β, hβ⟩
def shearAt (α : σ) (f : (σ → ℤ) → ℤ) (c : ℤ × ({b // b ≠ α} → ℤ)) : ℤ × ({b // b ≠ α} → ℤ) :=
  (c.1 + f (joinAt α (0, c.2)), c.2)

theorem joinAt_splitAt (α : σ) (x : σ → ℤ) : joinAt α (splitAt α x) = x := by
  funext β
  by_cases hβ : β = α
  · subst hβ
    simp [joinAt, splitAt]
  · simp [joinAt, splitAt, hβ]

theorem splitAt_addAt (α : σ) (f : (σ → ℤ) → ℤ) (hf : DependsOn f ({α}ᶜ : Set σ)) (x : σ → ℤ) :
    splitAt α (addAt α f x) = shearAt α f (splitAt α x) := by
  refine Prod.ext ?_ ?_
  · show addAt α f x α = x α + f (joinAt α (0, fun b => x b))
    rw [addAt, Function.update_self]
    congr 1
    refine hf fun i hi => ?_
    have hi' : i ≠ α := by simpa using hi
    simp [joinAt, hi']
  · funext b
    show addAt α f x b = x b
    rw [addAt, Function.update_of_ne b.2]

theorem totalVariation_le_map_splitAt (α : σ) (μ ν : Measure (σ → ℤ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tv μ ν ≤ tv (μ.map (splitAt α)) (ν.map (splitAt α)) := by
  haveI : IsProbabilityMeasure (μ.map (splitAt α)) := isProbabilityMeasure_map_of_measurable Measurable.of_discrete
  haveI : IsProbabilityMeasure (ν.map (splitAt α)) := isProbabilityMeasure_map_of_measurable Measurable.of_discrete
  have h := totalVariation_map_le (μ.map (splitAt α)) (ν.map (splitAt α)) (joinAt α)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  have e : joinAt α ∘ splitAt α = id := funext fun x => joinAt_splitAt α x
  rwa [e, Measure.map_id, Measure.map_id] at h

theorem pi_map_splitAt (z : σ → ℝ) (α : σ) :
    (Measure.pi fun β => boxLaw (z β)).map (splitAt α) =
      (boxLaw (z α)).prod (Measure.pi fun b : {b // b ≠ α} => boxLaw (z b)) := by
  have h := ProductLaws.pi_map_pair (fun β => boxLaw (z β)) α (Subtype.val : {b // b ≠ α} → σ) fun b => b.2
  have h1 : (Measure.pi fun β => boxLaw (z β)).map (fun x => x α) = boxLaw (z α) :=
    (measurePreserving_eval (fun β => boxLaw (z β)) α).map_eq
  have h2 : (Measure.pi fun β => boxLaw (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => boxLaw (z b) :=
    ProductLaws.pi_map_comp (fun β => boxLaw (z β)) (Function.Embedding.subtype _)
  rw [h1, h2] at h
  exact h

theorem measureReal_pi_boxLaw_outside {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => boxLaw (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => boxLaw (w b)) (ProductLaws.boxLaw_outside (w b))]
  simp

end ShearLaw
open ShearLaw

theorem confAdd : ConfigurationAdd := by
  intro σ _ _ Z z π h α f hf N hN
  have hl := tuple_measurable h.1
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  refine ⟨fun β => ?_, ?_⟩
  · by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact (JetTheory.Loc.pi h.1).comp fun v : σ → ℤ => v α + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hlaw : law (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) = (law Z).map (addAt α f) := by
    unfold law
    rw [Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    by_cases hβ : β = α
    · subst hβ
      simp [addAt]
    · simp [addAt, Function.update_of_ne hβ]
  haveI : IsProbabilityMeasure (law Z) := isProbabilityMeasure_map_of_measurable hl
  haveI : IsProbabilityMeasure ((law Z).map (addAt α f)) :=
    isProbabilityMeasure_map_of_measurable Measurable.of_discrete
  haveI : IsProbabilityMeasure ((Measure.pi fun β => boxLaw (z β)).map (addAt α f)) :=
    isProbabilityMeasure_map_of_measurable Measurable.of_discrete
  rw [hlaw]
  have h1 : tv ((law Z).map (addAt α f)) ((Measure.pi fun β => boxLaw (z β)).map (addAt α f)) ≤ π :=
    (totalVariation_map_le _ _ _).trans h.2
  have h2 : tv ((Measure.pi fun β => boxLaw (z β)).map (addAt α f)) (Measure.pi fun β => boxLaw (z β)) ≤
      2 * N / Real.exp (z α) := by
    refine (totalVariation_le_map_splitAt α _ _).trans ?_
    have e : ((Measure.pi fun β => boxLaw (z β)).map (addAt α f)).map (splitAt α) =
        ((Measure.pi fun β => boxLaw (z β)).map (splitAt α)).map (shearAt α f) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      exact funext (splitAt_addAt α f hf)
    rw [e, pi_map_splitAt]
    have hb : (Measure.pi fun b : {b // b ≠ α} => boxLaw (z b)).real
        {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|} = 0 := measureReal_pi_boxLaw_outside _
    have hs := totalVariation_shear_le (boxLaw (z α)) (boxLaw (z α)) (Measure.pi fun b : {b // b ≠ α} => boxLaw (z b))
      (fun w x => x + f (joinAt α (0, w))) {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) (by
        intro w hw
        have hw' : ∀ b : {b // b ≠ α}, |(w b : ℝ)| ≤ Real.exp (z b) := fun b => not_lt.1 fun hb => hw ⟨b, hb⟩
        have hfw := hN (joinAt α (0, w)) fun β => by
          by_cases hβ : β = α
          · subst hβ
            simp [joinAt, (Real.exp_pos _).le]
          · simpa [joinAt, hβ] using hw' ⟨β, hβ⟩
        refine (totalVariation_boxLaw_shift_le (z α) (f (joinAt α (0, w)))).trans ?_
        gcongr)
    rw [hb, add_zero] at hs
    exact hs
  exact (totalVariation_triangle _ _ _).trans (add_le_add h1 h2)

end AbcNumberFields.E.Var
