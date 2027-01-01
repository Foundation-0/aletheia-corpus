import Ising.Shared.Lattice.SiteFields.FKG
import Ising.Shared.Lattice.SiteFields.Single

/-!
# Conditioning one spin of the site-field Ising model

* `siteField_condPlus Vs J g v A`, `siteField_condMinus Vs J g v A`: the conditional
  expectations `⟨A | σ_v = +⟩_g` and `⟨A | σ_v = -⟩_g`.
* `siteField_condPlus_eq`, `siteField_condMinus_eq` (**A2, exact identity**): conditioning on
  `σ_v = ±` is the model on `Vs.erase v` with fields `g u ± (J v u + J u v)`.
* `siteField_condMinus_le_condPlus` (**A2**): `⟨f | σ_v = -⟩_g ≤ ⟨f | σ_v = +⟩_g` for `f`
  increasing in the spins, in particular for `f = σ_o`.
-/

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- The conditional expectation `⟨A | σ_v = +⟩_g = ⟨A 1[σ_v = +]⟩_g / ⟨1[σ_v = +]⟩_g`. -/
def siteField_condPlus (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (v : V)
    (A : Finset V → ℝ) : ℝ :=
  siteField_gibbs Vs J g (fun S ↦ if v ∈ S then 0 else A S) /
    siteField_gibbs Vs J g fun S ↦ if v ∈ S then 0 else 1

/-- The conditional expectation `⟨A | σ_v = -⟩_g = ⟨A 1[σ_v = -]⟩_g / ⟨1[σ_v = -]⟩_g`. -/
def siteField_condMinus (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (v : V)
    (A : Finset V → ℝ) : ℝ :=
  siteField_gibbs Vs J g (fun S ↦ if v ∈ S then A S else 0) /
    siteField_gibbs Vs J g fun S ↦ if v ∈ S then 1 else 0

/-- `⟨A 1[σ_v = +]⟩_g = p ⟨A⟩_{g + J_v}`, the second expectation on `Vs.erase v`. -/
theorem siteField_gibbs_plus_part (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ)
    (A : Finset V → ℝ) {v : V} (hv : v ∈ Vs) :
    siteField_gibbs Vs J g (fun S ↦ if v ∈ S then 0 else A S) =
      siteField_plusProb Vs J g v *
        siteField_gibbs (Vs.erase v) J (g + siteField_link J v) A := by
  rw [siteField_gibbs_removal Vs J g _ hv,
    siteField_gibbs_obs_congr (Vs.erase v) J _ (B := A) fun S hS ↦
      ite_eq_right fun h ↦ Finset.notMem_erase v Vs (hS h),
    siteField_gibbs_obs_congr (Vs.erase v) J _ (B := fun _ ↦ 0) fun S _ ↦
      ite_eq_left (Finset.mem_insert_self v S),
    siteField_gibbs_const, mul_zero, add_zero]

/-- `⟨A 1[σ_v = -]⟩_g = (1 - p) ⟨A(· ∪ {v})⟩_{g - J_v}`, the second expectation on
`Vs.erase v`. -/
theorem siteField_gibbs_minus_part (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ)
    (A : Finset V → ℝ) {v : V} (hv : v ∈ Vs) :
    siteField_gibbs Vs J g (fun S ↦ if v ∈ S then A S else 0) =
      (1 - siteField_plusProb Vs J g v) *
        siteField_gibbs (Vs.erase v) J (g - siteField_link J v) fun S ↦ A (insert v S) := by
  rw [siteField_gibbs_removal Vs J g _ hv,
    siteField_gibbs_obs_congr (Vs.erase v) J (g + siteField_link J v) (B := fun _ ↦ 0)
      fun S hS ↦ ite_eq_right fun h ↦ Finset.notMem_erase v Vs (hS h),
    siteField_gibbs_obs_congr (Vs.erase v) J (g - siteField_link J v)
      (B := fun S ↦ A (insert v S)) fun S _ ↦ ite_eq_left (Finset.mem_insert_self v S),
    siteField_gibbs_const, mul_zero, zero_add]

/-- `siteField_plusProb` is the probability of the event `σ_v = +`. -/
theorem siteField_plusProb_eq_gibbs (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) {v : V}
    (hv : v ∈ Vs) :
    siteField_gibbs Vs J g (fun S ↦ if v ∈ S then 0 else 1) = siteField_plusProb Vs J g v := by
  rw [siteField_gibbs_plus_part Vs J g (fun _ ↦ 1) hv, siteField_gibbs_const, mul_one]

/-- `1 - siteField_plusProb` is the probability of the event `σ_v = -`. -/
theorem siteField_minusProb_eq_gibbs (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) {v : V}
    (hv : v ∈ Vs) :
    siteField_gibbs Vs J g (fun S ↦ if v ∈ S then 1 else 0) =
      1 - siteField_plusProb Vs J g v := by
  rw [siteField_gibbs_minus_part Vs J g (fun _ ↦ 1) hv, siteField_gibbs_const, mul_one]

/-- **A2, exact identity (`+`).** Conditioning on `σ_v = +` is the model on `Vs.erase v` with
field `g u + (J v u + J u v)`. -/
theorem siteField_condPlus_eq (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ)
    (A : Finset V → ℝ) {v : V} (hv : v ∈ Vs) :
    siteField_condPlus Vs J g v A =
      siteField_gibbs (Vs.erase v) J (g + siteField_link J v) A := by
  rw [siteField_condPlus, siteField_plusProb_eq_gibbs Vs J g hv,
    siteField_gibbs_plus_part Vs J g A hv,
    mul_div_cancel_left₀ _ (siteField_plusProb_pos Vs J g v).ne']

/-- **A2, exact identity (`-`).** Conditioning on `σ_v = -` is the model on `Vs.erase v` with
field `g u - (J v u + J u v)`; the observable is evaluated with a minus spin at `v`. -/
theorem siteField_condMinus_eq (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ)
    (A : Finset V → ℝ) {v : V} (hv : v ∈ Vs) :
    siteField_condMinus Vs J g v A =
      siteField_gibbs (Vs.erase v) J (g - siteField_link J v) fun S ↦ A (insert v S) := by
  rw [siteField_condMinus, siteField_minusProb_eq_gibbs Vs J g hv,
    siteField_gibbs_minus_part Vs J g A hv,
    mul_div_cancel_left₀ _ (sub_pos.2 (siteField_plusProb_lt_one Vs J g v)).ne']

/-- **A2.** For nonnegative couplings and `f` increasing in the spins,
`⟨f | σ_v = -⟩_g ≤ ⟨f | σ_v = +⟩_g`. -/
theorem siteField_condMinus_le_condPlus (Vs : Finset V) (J : V → V → ℝ)
    (hJ : ∀ x y, 0 ≤ J x y) (g : V → ℝ) {f : Finset V → ℝ} (hf : siteField_increasing Vs f)
    {v : V} (hv : v ∈ Vs) :
    siteField_condMinus Vs J g v f ≤ siteField_condPlus Vs J g v f := by
  rw [siteField_condMinus_eq Vs J g f hv, siteField_condPlus_eq Vs J g f hv]
  have hsub : Vs.erase v ⊆ Vs := Finset.erase_subset v Vs
  have hf' : siteField_increasing (Vs.erase v) f := fun S T hST hT ↦ hf S T hST (hT.trans hsub)
  refine (siteField_gibbs_mono (Vs.erase v) J _ fun S hS ↦ ?_).trans
    (siteField_gibbs_le_of_field_le (Vs.erase v) J hJ (fun x _ ↦ ?_) hf')
  · exact hf S (insert v S) (Finset.subset_insert v S)
      (Finset.insert_subset hv (hS.trans hsub))
  · have := siteField_link_nonneg hJ v x
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith

/-- **A2 for a spin**: `⟨σ_o | σ_v = -⟩_g ≤ ⟨σ_o | σ_v = +⟩_g`. -/
theorem siteField_condMinus_spin_le_condPlus_spin (Vs : Finset V) (J : V → V → ℝ)
    (hJ : ∀ x y, 0 ≤ J x y) (g : V → ℝ) {v : V} (hv : v ∈ Vs) (o : V) :
    siteField_condMinus Vs J g v (fun S ↦ spin S o) ≤
      siteField_condPlus Vs J g v fun S ↦ spin S o :=
  siteField_condMinus_le_condPlus Vs J hJ g (siteField_increasing_spin Vs o) hv

end

end Ising3D
