import GaussianModel.Arakelov.Places.OperatorExponents
import PCurvature.Hull.Statement
noncomputable section
namespace PCurvatureTheory.Hull
open GaussianFoundations GaussianFoundations.Places Filter Topology MeasureTheory GaussianVarieties Setting Ground RankTwoForms.Planes NumberField
open Arakelov.Places (Over powers numbers spot)
open GaussianVarieties.Pascal (num)
open Maass.Reduction.ValuationRanks.Valuations (pol pol_eq pol_neutral)
open Maass.Adic (Scalars)
variable [Ground] {ι κ μ E : Type} [Finite ι] [Finite κ] [Finite μ] [Field E] [NumberField E] {v : L.Place} {s t r : ℝ}

def rkBelow (v : L.Place) (s : ℝ) (a : L.Map ι κ) : ℝ := pol (val v) (((numbers none).toFun s)⁻¹ • a)

theorem rkBelow_eq (o : Over none v) (s) (a : L.Map ι κ) : rkBelow v s a = (powers o).r s a := rfl

@[simp] theorem rkBelow_nonneg (v s) (a : L.Map ι κ) : 0 ≤ rkBelow v s a := by simp [rkBelow]

theorem rkBelow_le_card (v s) (a : L.Map ι κ) : rkBelow v s a ≤ Nat.card ι := by simp [rkBelow, pol_eq]

@[fun_prop] theorem continuous_rkBelow (s) (a : L.Map ι κ) : Continuous (rkBelow · s a) := by simp only [rkBelow, pol_eq]; fun_prop

open Classical in
def scal (x : τ → Qbar) : Scalars L := if h : ∃ z : Scalars L, Scalars.val z = num matrices x then h.choose else 0

structure Above (e : E →+* Qbar) (w : InfinitePlace E) (v : L.Place) : Prop where
  infinite : Over none v
  num {x : τ → E} {s : ℝ} : Adm (fun i => e (x i)) → (∀ c < s, ∀ᶠ i in τ.𝒰, w (x i) ≤ Real.exp (-c * τ.N i)) →
    rkBelow v s (num matrices fun i => e (x i)) ≤ 0

structure Unrelated {Λ : Type} [Fintype Λ] (w : InfinitePlace E) (t : ℝ) (x : Λ → τ → E) : Prop where
  le (l) : ∀ c < t, ∀ᶠ i in τ.𝒰, w (x l i) ≤ Real.exp (-c * τ.N i)
  ge : ∀ c > t, ∃ δ > 0, ∀ᶠ i in τ.𝒰, ∀ a : Λ → E, a ≠ 0 → Low (Real.exp (δ * τ.N i)) a → Real.exp (-c * τ.N i) ≤ w (∑ l, a l * x l i)

def arch : Measure L.Place := volume.withDensity fun v => .ofReal (order matrices.infty v)

instance : IsProbabilityMeasure arch := ⟨by
  rw [arch, withDensity_apply _ .univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_order _) (.of_forall (order_nonneg _)),
    integral_order matrices.infty_nonneg]; simp⟩

theorem ae_arch {P : L.Place → Prop} : (∀ᵐ v ∂arch, P v) ↔ ∀ᵐ v, 0 < order matrices.infty v → P v := by
  rw [arch, ae_withDensity_iff (measurable_order _).ennreal_ofReal]; simp

theorem ae_arch_over : ∀ᵐ v ∂arch, Over none v := ae_arch.2 (Arakelov.Places.ae_over.mono fun _ h => (h none).2)

theorem integral_arch (f : L.Place → ℝ) : ∫ v, f v ∂arch = ∫ v, order matrices.infty v * f v := by
  rw [arch, integral_withDensity_eq_integral_toReal_smul (measurable_order _).ennreal_ofReal (by simp)]; simp [order_nonneg]

theorem integrable_rkBelow (ν : Measure L.Place) [IsFiniteMeasure ν] (s) (a : L.Map ι κ) : Integrable (rkBelow · s a) ν :=
  .of_bound (continuous_rkBelow s a).aestronglyMeasurable (Nat.card ι) (.of_forall fun v => by simpa [abs_of_nonneg] using rkBelow_le_card v s a)

variable (e : E →+* Qbar) (w : InfinitePlace E)

def placesOver : Measure L.Place := ProbabilityTheory.cond arch {v | Above e w v}

instance : IsFiniteMeasure (placesOver e w) := by unfold placesOver; infer_instance

def meanRk (s : ℝ) (a : L.Map ι κ) : ℝ := ∫ v, rkBelow v s a ∂placesOver e w
end PCurvatureTheory.Hull
