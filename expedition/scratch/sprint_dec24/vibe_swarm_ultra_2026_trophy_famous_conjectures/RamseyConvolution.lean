import RamseyMoment
import RamseySigned

namespace OAI.EuclideanRamsey
noncomputable section

variable {G : Type} [AddCommGroup G] {s d : ℕ}

/-- Evaluation of affine rows indexed additively by a group. -/
def rowEvalHom (u : Fin d → G →+ ℝ) (b : G →+ ℝ) (x : Space d) : G →+ ℝ where
  toFun r := rowValue (fun k => u k r) (b r) x
  map_zero' := by simp [rowValue]
  map_add' r t := by
    simp only [rowValue, map_add, add_mul, Finset.sum_add_distrib]
    ring

/-- We aggregate the coefficients at each output point before taking
    negative parts. This permits cancellation between translates. -/
def negativeTrace (u : Fin d → G →+ ℝ) (w : Charges G) : ℝ :=
  ∑ r ∈ w.coeff.support, max (-(w.coeff r : ℝ)) 0 * (∑ k, u k r ^ 2)

theorem chargeTest_push (e : G →+ ℝ) (f : ℝ → ℝ) (w : Charges G) :
    chargeTest f (AddMonoidAlgebra.mapDomainRingHom ℚ e w) =
      chargeTest (fun r => f (e r)) w := by
  rw [chargeTest_apply, chargeTest_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.coeff_mapDomain]
  exact Finsupp.sum_mapDomain_index (h := fun x (q : ℚ) => (q : ℝ) * f x)
    (by simp) (by intros; simp [add_mul])

private theorem shift_formula (u v : G →+ ℝ) (σ : Charges G) (t : G) :
    moment u v (σ * AddMonoidAlgebra.single t 1) =
      moment u v σ + chargeTest u σ * v t + chargeTest v σ * u t +
        chargeTest (fun _ => 1) σ * (u t * v t) := by
  induction σ using AddMonoidAlgebra.induction_on with
  | of a =>
    simp only [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.single_mul_single,
      one_mul, moment, chargeTest_single, map_add]
    ring
  | add x y hx hy =>
    rw [add_mul, map_add, hx, hy]
    simp only [map_add]
    ring
  | smul r x hx =>
    rw [smul_mul_assoc, map_smul, hx]
    simp only [map_smul, Rat.smul_def]
    ring

/-- When mass and first moments vanish, the second moment of a convolution
    is the original second moment times the mass of the smoothing measure. -/
theorem moment_convolution (u v : G →+ ℝ) (σ w : Charges G)
    (hm : chargeTest (fun _ => 1) σ = 0)
    (hu : chargeTest u σ = 0) (hv : chargeTest v σ = 0) :
    moment u v (σ * w) = moment u v σ * chargeTest (fun _ => 1) w := by
  induction w using AddMonoidAlgebra.induction_on with
  | of a =>
    simp only [AddMonoidAlgebra.of_apply, shift_formula, chargeTest_single, hm, hu, hv,
      zero_mul, add_zero, mul_one]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | smul r x hx =>
    rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm]

private theorem supported_chargeTest (w : Charges G) (f : G → ℝ) :
    (∑ r : w.coeff.support, (w.coeff r : ℝ) * f r) = chargeTest f w := by
  rw [chargeTest_apply]
  exact (Finset.sum_subtype w.coeff.support (fun _ => Iff.rfl)
    (fun r => (w.coeff r : ℝ) * f r)).symm

/-- Any rational smoothing with sufficiently small relative negative trace
    yields rational signed rows. All evaluation tests and the exact spatial
    second moment follow from the unsmoothed charge. -/
theorem signedRows_of_convolution (a : Fin s → Space d) (u : Fin d → G →+ ℝ)
    (b : G →+ ℝ) (σ : Charges G)
    (he : ∀ i, AddMonoidAlgebra.mapDomainRingHom ℚ (rowEvalHom u b (a i)) σ = 0)
    (hm : chargeTest (fun _ => 1) σ = 0) (hu : ∀ k, chargeTest (u k) σ = 0)
    (hg : ∀ k l, moment (u k) (u l) σ = if k = l then 2 else 0)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ w : Charges G, 0 < chargeTest (fun _ => 1) w ∧
      negativeTrace u (σ * w) < 2 * ε * chargeTest (fun _ => 1) w) :
    SignedRows a := by
  intro ε hε
  obtain ⟨w,hw,ht⟩ := hs ε hε
  let μ := σ * w
  refine ⟨μ.coeff.support, inferInstance, fun r k => u k r, fun r => b r,
    fun r => μ.coeff r, 2 * chargeTest (fun _ => 1) w, by positivity, ?_, ?_, ?_⟩
  · intro i f
    refine (supported_chargeTest μ (fun r => f (rowEvalHom u b (a i) r))).trans ?_
    rw [← chargeTest_push, show μ = σ * w from rfl, map_mul, he, zero_mul, map_zero]
  · intro k l
    rw [supported_chargeTest μ (fun r => u k r * u l r)]
    change moment (u k) (u l) (σ * w) = _
    rw [moment_convolution _ _ _ _ hm (hu k) (hu l), hg, ite_mul, zero_mul]
  · have hsup := Finset.sum_subtype (F := inferInstanceAs (Fintype ↥μ.coeff.support)) μ.coeff.support (fun _ => Iff.rfl)
      (fun r => max (-(μ.coeff r : ℝ)) 0 * (∑ k, u k r ^ 2))
    exact hsup.symm.trans_lt (ht.trans_eq (by ring))

end
end OAI.EuclideanRamsey
