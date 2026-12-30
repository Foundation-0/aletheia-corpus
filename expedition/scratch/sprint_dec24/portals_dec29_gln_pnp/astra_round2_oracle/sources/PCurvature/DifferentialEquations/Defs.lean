import PCurvature.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.LinearAlgebra.Matrix.Action

noncomputable section
namespace PCurvatureTheory
open Complex Matrix Polynomial
open scoped PowerSeries
variable {P : Finset ℂ} {G V R ι : Type*}

abbrev Chart (P : Finset ℂ) := P → Fin 4

def Chart.set (i : Chart P) : Set ℂ := {z | ∀ s : P, 0 < ((z - s) / I ^ (i s : ℕ)).re}

theorem Chart.exists_side (z : ℂ) : ∃ k : Fin 4, ‖z‖ / 2 ≤ (z / I ^ (k : ℕ)).re := by
  by_contra! h
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp [pow_succ, div_neg] at h0 h1 h2 h3
  have := norm_le_abs_re_add_abs_im z
  rcases abs_cases z.re with a | a <;> rcases abs_cases z.im with b | b <;> linarith [a.1, b.1]

def Chart.at (P : Finset ℂ) (z : ℂ) : Chart P := fun s => (exists_side (z - s)).choose

def Chart.loop : Option P → Fin 4 → Chart P
  | none, k => fun _ => k
  | some s, k => Function.update (Chart.at P s) s k

abbrev Cochain (P : Finset ℂ) (G : Type*) := Chart P → Chart P → G

section
variable [Monoid G] (e : ℕ) (M : Cochain P G)

structure IsCocycle : Prop where
  refl (i) : M i i = 1
  trans {i j k : Chart P} {z} : z ∈ i.set → z ∈ j.set → z ∈ k.set → M i j * M j k = M i k

def holonomy (γ : List (Chart P × Chart P)) : G := (γ.map fun p => M p.1 p.2).prod

def Chart.turn (c : Option P) : List (Chart P × Chart P) := [0, 1, 2, 3].map fun k => (loop c k, loop c (k + 1))

structure IsRep : Prop extends IsCocycle M where
  turn (c) : holonomy M (Chart.turn c) ^ e = 1

end

def Glued [SMul G V] (M : Cochain P G) (f : Chart P → ℂ → V) : Prop :=
  ∀ ⦃i j : Chart P⦄ ⦃z⦄, z ∈ i.set → z ∈ j.set → f i z = M i j • f j z

structure IsSection [NormedAddCommGroup V] [NormedSpace ℂ V] [SMul G V] (M : Cochain P G) (f : Chart P → ℂ → V) : Prop where
  glued : Glued M f
  holo (i) : DifferentiableOn ℂ (f i) i.set

def AtMost [Norm V] (f : Chart P → ℂ → V) (w : ℂ → ℝ) : Prop := ∀ i : Chart P, ∀ z ∈ i.set, ‖f i z‖ ≤ w z

def NormLE (V : Type*) [Norm V] [SMul G V] (M : Cochain P G) (Λ : ℝ) : Prop := ∀ i j (v : V), ‖M i j • v‖ ≤ Λ * ‖v‖

def far (z : ℂ) : ℝ := 2 + ‖z‖

def pole (P : Finset ℂ) (z : ℂ) : ℝ := far z * ∏ s ∈ P, (1 + ‖z - s‖⁻¹)

def punctures (P : Finset ℂ) : ℂ[X] := ∏ s ∈ P, (X - C s)

def series [NormedRing R] [NormedAlgebra ℂ R] (f : ℂ → R) : R⟦X⟧ := .mk fun n => (n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0

variable [Fintype ι] [DecidableEq ι]

def germs (M : Cochain P (Matrix ι ι ℂ)) (w : ℂ → ℝ) : Set (ι → ℂ⟦X⟧) :=
  {y | ∃ f : Chart P → ℂ → ι → ℂ, IsSection M f ∧ AtMost f w ∧ ∀ a, y a = series (f (.at P 0) · a)}

structure Sys.Frames [NormedCommRing R] [NormedAlgebra ℂ R] (S : Sys R ι) (M : Cochain P (Matrix ι ι R))
    (Y : Chart P → ℂ → Matrix ι ι R) : Prop extends IsCocycle M where
  regular : ∀ z ∉ P, IsUnit (S.q.eval (algebraMap ℂ R z))
  unit (i : Chart P) : ∀ z ∈ i.set, IsUnit (Y i z)
  deriv (i : Chart P) : ∀ z ∈ i.set, ∀ a b,
    HasDerivAt (Y i · a b) (Ring.inverse (S.q.eval (algebraMap ℂ R z)) * (S.A.map (eval (algebraMap ℂ R z)) * Y i z) a b) z
  glued (a) : Glued M fun i z => (Y i z a : ι → R)

def Sys.HasMonodromy [NormedCommRing R] [NormedAlgebra ℂ R] (S : Sys R ι) (M : Cochain P (Matrix ι ι R)) : Prop := ∃ Y, S.Frames M Y

end PCurvatureTheory
