import RamseyDilation
import RamseyExtension
import RamseyLifting

namespace OAI.EuclideanRamsey
open scoped TensorProduct
open AddMonoidAlgebra
noncomputable section
variable {G F ι K : Type} [AddCommGroup G] [AddCommGroup F] [Module ℚ F] [Fintype ι]

private theorem jet_approx (n : ℕ) (e : G →+ F) (x y : ι → G)
    (h : ∑ j, e (x j) ⊗ₜ[ℚ] e (y j) = 0) :
    (∑ j, jet n (x j) * jet n (y j)) ∈
      RingHom.ker (mapDomainRingHom ℚ e) ⊔ augIdeal G ^ n := by
  let I := RingHom.ker (mapDomainRingHom ℚ e) ⊔ augIdeal G ^ n
  let p := Ideal.Quotient.mk I
  let g : G →+ (Charges G ⧸ I) := AddMonoidHom.mk' (fun z => p (jet n z)) (by
    intro a b
    rw [← map_add, Ideal.Quotient.eq, ← sub_sub]
    exact le_sup_right (a := RingHom.ker (mapDomainRingHom ℚ e))
      (Ideal.pow_le_pow_right (by omega : n ≤ n+2) (jet_add n a b)))
  have hg (z : G) (hz : e z = 0) : g z = 0 := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mpr
    exact (show RingHom.ker (mapDomainRingHom ℚ e) ≤ I from le_sup_left)
      (RingHom.mem_ker.mpr (jet_kernel e n hz))
  obtain ⟨f,hf⟩ := extend_additive e g hg
  change _ ∈ I
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
  simp only [map_mul]
  have hz := tensor_zero_product (fun i => e (x i)) (fun i => e (y i)) f h
  simp only [hf] at hz
  exact hz

