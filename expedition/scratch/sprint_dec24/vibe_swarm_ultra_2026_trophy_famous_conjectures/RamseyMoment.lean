import Mathlib

namespace OAI.EuclideanRamsey
noncomputable section

abbrev Charges (G : Type) [AddCommGroup G] := AddMonoidAlgebra ℚ G

variable {G : Type} [AddCommGroup G]

def gap (x : G) : Charges G := AddMonoidAlgebra.single x (1 : ℚ) - 1

def augIdeal (G : Type) [AddCommGroup G] : Ideal (Charges G) :=
  Ideal.span (Set.range (gap (G := G)))

def chargeTest (f : G → ℝ) : Charges G →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ f ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem chargeTest_apply (f : G → ℝ) (x : Charges G) :
    chargeTest f x = ∑ a ∈ x.coeff.support, (x.coeff a : ℝ) * f a := by
  change Finsupp.linearCombination ℚ f x.coeff = _
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def]

theorem chargeTest_single (f : G → ℝ) (x : G) :
    chargeTest f (AddMonoidAlgebra.single x 1) = f x := by
  change Finsupp.linearCombination ℚ f (Finsupp.single x 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

def moment (u v : G →+ ℝ) : Charges G →ₗ[ℚ] ℝ :=
  chargeTest fun x => u x * v x

private theorem vanish_on_span (f : Charges G →ₗ[ℚ] ℝ) {S : Set (Charges G)}
    (h : ∀ x ∈ S, ∀ a : G, f (AddMonoidAlgebra.single a 1 * x) = 0)
    {x : Charges G} (hx : x ∈ Ideal.span S) : f x = 0 := by
  suffices ∀ z : Charges G, f (z * x) = 0 by simpa only [one_mul] using this 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    intro z
    induction z using AddMonoidAlgebra.induction_on with
    | of a => exact h x hx a
    | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
    | smul r a ha => rw [smul_mul_assoc, map_smul, ha, smul_zero]
  | zero => intro z; rw [mul_zero, map_zero]
  | add x y _ _ hx hy =>
    intro z
    rw [mul_add, map_add, hx z, hy z, add_zero]
  | smul a x _ hx =>
    intro z
    rw [smul_eq_mul, ← mul_assoc, hx]

private theorem shift_pair (f : G → ℝ) (a x y : G) :
    chargeTest f (AddMonoidAlgebra.single a 1 * (gap x * gap y)) =
      f (a + x + y) - f (a + x) - (f (a + y) - f a) := by
  simp only [gap, ← mul_assoc, mul_sub, sub_mul, mul_one,
    AddMonoidAlgebra.single_mul_single, map_sub, chargeTest_single, add_assoc]
  ring

private theorem vanish_square (f : G → ℝ)
    (h : ∀ a x y : G, f (a + x + y) - f (a + x) - (f (a + y) - f a) = 0)
    {w : Charges G} (hw : w ∈ augIdeal G ^ 2) : chargeTest f w = 0 := by
  rw [sq, augIdeal, Ideal.span_mul_span] at hw
  apply vanish_on_span _ _ hw
  rintro _ ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ a
  rw [shift_pair, h]

theorem mass_eq_zero_of_square {w : Charges G} (hw : w ∈ augIdeal G ^ 2) :
    chargeTest (fun _ => 1) w = 0 :=
  vanish_square _ (by intros; ring) hw

theorem first_eq_zero_of_square (u : G →+ ℝ) {w : Charges G} (hw : w ∈ augIdeal G ^ 2) :
    chargeTest u w = 0 :=
  vanish_square _ (by intros; simp only [map_add]; ring) hw

private theorem shift_moment (u v : G →+ ℝ) (a x y : G) :
    moment u v (AddMonoidAlgebra.single a 1 * (gap x * gap y)) =
      u x * v y + u y * v x := by
  rw [moment, shift_pair]
  simp only [map_add]
  ring

theorem moment_gap_mul_gap (u v : G →+ ℝ) (x y : G) :
    moment u v (gap x * gap y) = u x * v y + u y * v x := by
  simpa only [← AddMonoidAlgebra.one_def, one_mul] using shift_moment u v 0 x y

theorem moment_eq_zero_of_cube (u v : G →+ ℝ) {x : Charges G} (hx : x ∈ augIdeal G ^ 3) :
    moment u v x = 0 := by
  rw [pow_succ', sq, augIdeal, Ideal.span_mul_span, Ideal.span_mul_span] at hx
  apply vanish_on_span _ _ hx
  rintro _ ⟨_,⟨z,rfl⟩,_,⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,rfl⟩,rfl⟩ a
  rw [← mul_assoc, show gap z = AddMonoidAlgebra.single z 1 - 1 from rfl,
    mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, one_mul,
    sub_mul, map_sub, shift_moment, shift_moment, sub_self]

end
end OAI.EuclideanRamsey
