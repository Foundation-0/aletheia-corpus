import PCurvature.Hull.Unit.World.Defs
import GaussianModel.Foundations.ChargedBits.LargeMatrices

noncomputable section
namespace PCurvatureTheory.Hull.AnyWorld
variable [AnyUnit]

section
open GaussianFoundations NumberField IsDedekindDomain Filter Nat
variable (K : Type) [Field K] [NumberField K]
variable {K} {ι κ μ : ℕ → Type}

def Admissible (a : ∀ n, Matrix (ι n) (κ n) K) : Prop := ∃ D : Spot K →₀ ℝ, ∀ v n i j, Spot.abs v (a n i j) ≤ Real.exp (D v * (AnyUnit.N n))

def SizeLe (a : ∀ n, Matrix (ι n) (κ n) K) (D : Spot K →₀ ℝ) : Prop :=
  ∀ v, ∀ c > D v, ∀ᶠ n in atTop, ∀ i j, Spot.abs v (a n i j) ≤ Real.exp (c * (AnyUnit.N n))

namespace Admissible
variable {a b : ∀ n, Matrix (ι n) (κ n) K}

theorem of_zero_one (h : ∀ n i j, a n i j = 0 ∨ a n i j = 1) : Admissible a :=
  ⟨0, fun v n i j => by obtain h | h := h n i j <;> simp [h]⟩

theorem neg (h : Admissible a) : Admissible (-a) := by simpa [Admissible] using h

theorem add (ha : Admissible a) (hb : Admissible b) : Admissible (a + b) := by
  obtain ⟨⟨D, hD⟩, E, hE⟩ := And.intro ha hb
  refine ⟨.single none (Module.finrank ℚ K) + D ⊔ E, fun v n i j => ?_⟩
  have : (1 : ℝ) ≤ (AnyUnit.N n) := mod_cast (AnyUnit.pos n)
  simpa [add_mul] using v.abs_sum_le .univ ![a n i j, b n i j] (c := (AnyUnit.N n)) (d := (D ⊔ E) v * (AnyUnit.N n))
    (by simp; linarith [Real.add_one_le_exp (AnyUnit.N n)])
    (by simpa using ⟨(hD v n i j).trans (by gcongr; simp), (hE v n i j).trans (by gcongr; simp)⟩)

theorem mul [∀ n, Fintype (κ n)] {b : ∀ n, Matrix (κ n) (μ n) K} (ha : Admissible a) (hb : Admissible b) (c : ℝ)
    (h : ∀ n, Fintype.card (κ n) ≤ Real.exp (c * (AnyUnit.N n))) : Admissible fun n => a n * b n := by
  obtain ⟨⟨D, hD⟩, E, hE⟩ := And.intro ha hb
  refine ⟨c • .single none (Module.finrank ℚ K) + (D + E), fun v n i j => ?_⟩
  refine (v.abs_sum_le .univ _ (h n) (d := D v * (AnyUnit.N n) + E v * (AnyUnit.N n)) fun k _ => (v.abs_mul_le _ _).trans ?_).trans (le_of_eq ?_)
  · rw [Real.exp_add]; exact mul_le_mul (hD ..) (hE ..) (v.abs_nonneg _) (Real.exp_nonneg _)
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring_nf

end Admissible
variable (K)

def Large : Subring (∀ n, Matrix (Fin (AnyUnit.N n)) (Fin (AnyUnit.N n)) K) where
  carrier := {a | Admissible a}
  zero_mem' := .of_zero_one (by simp)
  one_mem' := .of_zero_one fun n i j => by rw [Pi.one_apply, Matrix.one_apply]; split <;> simp
  neg_mem' := .neg
  add_mem' := .add
  mul_mem' ha hb := ha.mul hb 1 fun n => by simp; linarith [Real.add_one_le_exp (AnyUnit.N n)]

structure LargeMatrices (L : Lin) [Sited L] [Degrees L] extends PrimeDivisors L (Spot K) where
  site : Site
  act : Large K →+* AddMonoid.End L.M
  graph : Large K → L.Sub (Unit ⊕ Unit)
  mem_graph (a x) : x ∈ graph a ↔ act a (x (.inl ())) = x (.inr ())
  on_graph (a) : On {site} (graph a)
  bdl_graph (a) : Bdl (graph a)
  act_congr {a b : Large K} : (∀ᶠ n in atTop, a.1 n = b.1 n) → act a = act b
  deg_graph {a : Large K} {D : Spot K →₀ ℝ} : SizeLe a.1 D →
    deg (Sum.elim (fun _ => 0) fun _ => Finsupp.linearCombination ℝ div D) (graph a) = 0

end

end PCurvatureTheory.Hull.AnyWorld
