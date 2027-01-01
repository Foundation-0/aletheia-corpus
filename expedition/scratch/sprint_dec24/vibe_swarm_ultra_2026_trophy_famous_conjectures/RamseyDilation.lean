import RamseyMoment

/- Iterated correction by doubling. On the degree k quotient of the
   augmentation filtration, doubling acts by the scalar 2^k. This yields
   additive lifts to every finite order without using formal logarithms. -/

namespace OAI.EuclideanRamsey
noncomputable section
variable {G : Type} [AddCommGroup G]

theorem gap_mem (x : G) : gap x ∈ augIdeal G :=
  Ideal.subset_span (Set.mem_range_self x)

private def dil : Charges G →+* Charges G :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (AddMonoidHom.id G + AddMonoidHom.id G)

private theorem map_point {F : Type} [AddCommGroup F] (e : G →+ F) (x : G) :
    AddMonoidAlgebra.mapDomainRingHom ℚ e (AddMonoidAlgebra.single x 1) =
      AddMonoidAlgebra.single (e x) 1 :=
  AddMonoidAlgebra.mapDomain_single (f := e)

private theorem dil_point (x : G) :
    dil (AddMonoidAlgebra.single x 1) = AddMonoidAlgebra.single (x+x) 1 :=
  map_point (AddMonoidHom.id G + AddMonoidHom.id G) x

private theorem gap_add (x y : G) : gap (x+y) - gap x - gap y = gap x * gap y := by
  simp only [gap, sub_mul, mul_sub, AddMonoidAlgebra.single_mul_single, one_mul, mul_one]
  ring

private theorem dil_base (x : Charges G) : dil x - x ∈ augIdeal G := by
  induction x using AddMonoidAlgebra.induction_on with
  | of a =>
    change dil (AddMonoidAlgebra.single a 1) - AddMonoidAlgebra.single a 1 ∈ augIdeal G
    rw [dil_point]
    simpa only [gap, sub_sub_sub_cancel_right] using (augIdeal G).sub_mem (gap_mem (a+a)) (gap_mem a)
  | add x y hx hy =>
    rw [map_add, add_sub_add_comm]
    exact (augIdeal G).add_mem hx hy
  | smul r a ha =>
    rw [map_rat_smul, ← smul_sub]
    exact Submodule.smul_of_tower_mem _ _ ha

private theorem dil_first {x : Charges G} (hx : x ∈ augIdeal G) :
    dil x - (2 : ℚ) • x ∈ augIdeal G ^ 2 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    have he : dil (gap a) = gap (a+a) := by rw [gap, map_sub, map_one, dil_point, gap]
    rw [he, two_smul ℚ, ← sub_sub, gap_add, sq]
    exact Ideal.mul_mem_mul (gap_mem _) (gap_mem _)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, smul_add, add_sub_add_comm]
    exact (augIdeal G ^ 2).add_mem hx hy
  | smul a x hx ih =>
    have h : (dil a - a) * ((2 : ℚ) • x) ∈ augIdeal G ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul (dil_base a) ((augIdeal G).smul_of_tower_mem _ hx)
    rw [smul_eq_mul, map_mul, ← mul_smul_comm,
        show dil a * dil x - a * ((2 : ℚ) • x) =
          dil a * (dil x - (2 : ℚ) • x) + (dil a - a) * ((2 : ℚ) • x) by ring]
    exact (augIdeal G ^ 2).add_mem (Ideal.mul_mem_left _ _ ih) h

private theorem dil_order (k : ℕ) {x : Charges G} (hx : x ∈ augIdeal G ^ k) :
    dil x - ((2 : ℚ) ^ k) • x ∈ augIdeal G ^ (k+1) := by
  induction k generalizing x with
  | zero => simpa only [pow_zero, one_smul, Nat.zero_add, pow_one] using dil_base x
  | succ k ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have hdb : dil b ∈ augIdeal G := by
        simpa only [sub_add_cancel] using (augIdeal G).add_mem (dil_base b) hb
      have h₁ := Ideal.mul_mem_mul (ih ha) hdb
      have h₂ := Ideal.mul_mem_mul ((augIdeal G ^ k).smul_of_tower_mem ((2 : ℚ) ^ k) ha)
        (dil_first hb)
      rw [← pow_succ] at h₁
      rw [← pow_add] at h₂
      rw [map_mul, pow_succ (2 : ℚ), mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
      convert (augIdeal G ^ (k+2)).add_mem h₁ h₂ using 1
      ring
    · intro a b ha hb
      rw [map_add, smul_add, add_sub_add_comm]
      exact (augIdeal G ^ (k+2)).add_mem ha hb

def jet : ℕ → G → Charges G
  | 0, x => gap x
  | n+1, x => jet n x - ((2 : ℚ) ^ (n+2) - 2)⁻¹ • (jet n (x+x) - jet n x - jet n x)

private theorem dil_jet (n : ℕ) (x : G) : dil (jet n x) = jet n (x+x) := by
  induction n generalizing x with
  | zero => rw [jet, jet, gap, map_sub, map_one, dil_point, gap]
  | succ n ih => simp only [jet, map_sub, map_rat_smul, ih]

theorem jet_kernel {F : Type} [AddCommGroup F] (e : G →+ F) (n : ℕ)
    {x : G} (h : e x = 0) : AddMonoidAlgebra.mapDomainRingHom ℚ e (jet n x) = 0 := by
  induction n generalizing x with
  | zero => rw [jet, gap, map_sub, map_one, map_point, h, ← AddMonoidAlgebra.one_def, sub_self]
  | succ n ih =>
    rw [jet, map_sub, map_rat_smul, map_sub, map_sub, ih h, ih (show e (x+x) = 0 by
      rw [map_add, h, zero_add]), sub_zero, sub_zero, smul_zero, sub_zero]

theorem jet_add (n : ℕ) (x y : G) :
    jet n (x+y) - jet n x - jet n y ∈ augIdeal G ^ (n+2) := by
  induction n with
  | zero =>
    rw [jet, jet, jet, gap_add, show 0 + 2 = 2 from rfl, sq]
    exact Ideal.mul_mem_mul (gap_mem x) (gap_mem y)
  | succ n ih =>
    have hp : (2 : ℚ) < 2 ^ (n+2) := by
      simpa using pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) (by omega : 1 < n+2)
    have hn := sub_ne_zero.mpr hp.ne'
    let w := jet n (x+y) - jet n x - jet n y
    have h := (augIdeal G ^ (n+2+1)).smul_of_tower_mem (-((2 : ℚ) ^ (n+2) - 2)⁻¹)
      (dil_order (n+2) ih)
    have he : jet (n+1) (x+y) - jet (n+1) x - jet (n+1) y =
        -((2 : ℚ) ^ (n+2) - 2)⁻¹ • (dil w - ((2 : ℚ) ^ (n+2)) • w) := by
      simp only [jet]
      rw [neg_smul, ← smul_neg, eq_comm, inv_smul_eq_iff₀ hn]
      simp only [w, map_sub, dil_jet, smul_sub, smul_inv_smul₀ hn]
      module
    rw [he]
    exact h

theorem jet_linear (n : ℕ) (x : G) : jet n x - gap x ∈ augIdeal G ^ 2 := by
  induction n with
  | zero => rw [jet, sub_self]; exact Ideal.zero_mem _
  | succ n ih =>
    rw [jet, sub_right_comm]
    exact (augIdeal G ^ 2).sub_mem ih (Submodule.smul_of_tower_mem _ _
      (Ideal.pow_le_pow_right (by omega : 2 ≤ n+2) (jet_add n x x)))

end
end OAI.EuclideanRamsey
