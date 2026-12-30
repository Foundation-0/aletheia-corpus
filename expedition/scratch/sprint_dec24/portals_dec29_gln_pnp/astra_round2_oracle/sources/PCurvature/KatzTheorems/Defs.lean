import PCurvature.Defs

noncomputable section
namespace PCurvatureTheory
open Polynomial Matrix Topology
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

def Regular (u : K[X]) (B : Matrix ι ι K[X]) : Prop :=
  ∃ (G B' : Matrix ι ι K[X]) (u' : K[X]), G.det ≠ 0 ∧ u'.coeff 0 ≠ 0 ∧ u • ((u' * X) • G.map derivative + G * B') = u' • (B * G)

def FiniteLocal (u : ℂ[X]) (B : Matrix ι ι ℂ[X]) : Prop :=
  ∃ (m : ℕ) (Y : ℂ → Matrix ι ι ℂ), 0 < m ∧ ∀ᶠ t in 𝓝[≠] 0, IsUnit (Y t) ∧
    ∀ i j, HasDerivAt (Y · i j) (m / (t * u.eval (t ^ m)) * (B.map (eval (t ^ m)) * Y t) i j) t

def Sys.Locally (S : Sys K ι) (P : K[X] → Matrix ι ι K[X] → Prop) : Prop :=
  (∀ s, S.q.eval s = 0 → P (taylor s S.q) (S.A.map fun a => X * taylor s a)) ∧ P (reflect S.deg S.q) (S.A.map fun a => -reflect S.deg (X * a))

end PCurvatureTheory
