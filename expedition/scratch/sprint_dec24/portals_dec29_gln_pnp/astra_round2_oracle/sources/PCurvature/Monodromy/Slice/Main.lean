import PCurvature.Monodromy.Slice.Coordinates
import PCurvature.Monodromy.Slice.DenseConjugation
namespace PCurvatureTheory.Monodromy.Slice
open Function LinearMap
variable {G r : Type} [Fintype G] [Fintype r] [DecidableEq r] {D : Set ℂ}

structure IsSlice (M : G → G → Matrix r r ℂ) (s : Set (G × G × r × r)) : Prop where
  onto : Surjective fun x (q : s) => entry (cob M x) q
  inj (x) : (∀ q ∈ s, entry (cob M x) q = 0) → ∀ i j, cob M x i j = 0

theorem exists_slice (hD : Dense D) (M : G → G → Matrix r r ℂ) : ∃ u s, IsSlice (twist u M) s ∧ ∀ q ∈ s, entry (twist u M) q ∈ D := by
  classical
  obtain ⟨ad, had⟩ : ∃ ad : (G → G → Matrix r r ℂ) → (G → Matrix r r ℂ) →ₗ[ℂ] G × G × r × r → ℂ, ∀ M x, entry (cob M x) = ad M x :=
    ⟨fun M => ⟨⟨fun x => entry (cob M x), fun _ _ => by ext; simp [entry, cob, add_mul, mul_add, add_sub_add_comm]⟩,
      fun _ _ => by ext; simp [entry, cob, mul_sub]⟩, fun _ _ => rfl⟩
  obtain ⟨s, e, he⟩ := exists_coords (range (ad M))
  obtain ⟨p, hp⟩ : ∃ p : (G → G → Matrix r r ℂ) → (G → Matrix r r ℂ) →ₗ[ℂ] s → ℂ, ∀ M, ⇑(p M) = fun x (q : s) => entry (cob M x) q :=
    ⟨fun M => funLeft ℂ ℂ Subtype.val ∘ₗ ad M, fun M => by ext; simp [had]⟩
  replace he x : e ((ad M).rangeRestrict x) = p M x := by ext; simp [he, hp, had]
  have onto : Surjective (p M) := fun v => by simpa [he] using e.surjective.comp (ad M).surjective_rangeRestrict v
  obtain ⟨u, rat, onto'⟩ := exists_dense (s := s) hD Subtype.val M (hp M ▸ onto)
  refine ⟨u, s, ⟨onto', fun x hx => ?_⟩, fun q h => rat ⟨q, h⟩⟩
  obtain ⟨c, hc⟩ : ∃ c : (G → Matrix r r ℂ) ≃ₗ[ℂ] G → Matrix r r ℂ, ∀ x i, c x i = (u i).val * x i * (u i)⁻¹.val :=
    ⟨.piCongrRight fun i => ((u i).mulLeftLinearEquiv ℂ (Matrix r r ℂ)).trans ((u i)⁻¹.mulRightLinearEquiv ℂ), fun _ _ => rfl⟩
  have zero x (h : p M x = 0) i j : cob (twist u M) (c x) i j = 0 := by
    have := (had M x).trans (congrArg Subtype.val (e.map_eq_zero_iff.1 ((he x).trans h)))
    have : cob M x i j = 0 := Matrix.ext fun a b => congrFun this (i, j, a, b)
    simpa only [cob, twist, hc, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left, mul_zero, zero_mul] using congr((u i).val * $this * (u j)⁻¹.val)
  have : (ker (p M)).map c.toLinearMap = ker (p (twist u M)) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 fun x h => by simp [hp, entry, zero x h, funext_iff]) ?_
    have a := (p M).finrank_range_add_finrank_ker
    have b := (p (twist u M)).finrank_range_add_finrank_ker
    rw [← hp] at onto'
    rw [range_eq_top.2 onto] at a; rw [range_eq_top.2 onto'] at b
    rw [c.finrank_map_eq]; omega
  obtain ⟨x, h, rfl⟩ := this.ge (x := x) (by rw [mem_ker, hp]; exact funext fun q => hx q q.2)
  exact zero x h

end PCurvatureTheory.Monodromy.Slice
