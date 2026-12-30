import PCurvature.Hull.Use.Main

namespace PCurvatureTheory.Monodromy
open Hull Filter Polynomial
variable {F m : Type} [Field F] [NumberField F] [Fintype m]

theorem exists_boxed (ι : F →+* ℂ) (B : Box m Unit) (A : B.I → B.J → ℤ) : ∃ S : ℕ → Set (m → ℂ[X]),
    (∀ (𝒰 : Filter ℕ) (top : 𝒰 ≤ atTop), Boxed₁ (.small ι top) S) ∧ ∀ W N (b : m → Fin W → ℂ),
      (fun k => b k.1 (k.2 ())) ∈ B.body (fun i j => A i j) W N ↔ ∃ f ∈ S N, b = fun x (k : Fin W) => (f x).coeff k := by
  refine ⟨fun N => Use.toMv ⁻¹' ((· ∘ B.out) '' B.tuples (fun i j => A i j) N), fun 𝒰 top => ?_, fun W N b => ?_⟩
  · exact .of_boxed ((B.boxed (𝓢 := .small ι top) (fun _ i j => A i j) fun i j => intCast_mem _ (A i j)).comp B.out)
  have e (f : m → ℂ[X]) : jet W (Use.toMv f) = fun k => (f k.1).coeff (k.2 ()) := funext fun k => Use.coeff_toMv ..
  rw [B.body_eq_jet, Set.mem_image, Use.toMv.surjective.exists]
  simp only [e]
  exact exists_congr fun f => and_congr_right' ⟨fun h => funext₂ fun x k => (congrFun h (x, fun _ => k)).symm, fun h => h ▸ rfl⟩

end PCurvatureTheory.Monodromy
