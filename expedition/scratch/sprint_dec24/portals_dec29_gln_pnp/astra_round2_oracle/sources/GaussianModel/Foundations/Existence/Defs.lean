import GaussianModel.Foundations.Existence.VonNeumannAlgebra.Subspace
import GaussianModel.Foundations.Existence.WeakDerivatives
import GaussianModel.Foundations.Galois.Label.JointLabel

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology MeasureTheory Galois Equiv
open scoped ENNReal
variable {N N' G T : Type}

def IsPoly {V : Type*} [AddCommGroup V] [Module ℂ V] (D : ℕ) (f : ℂ → V) : Prop := ∃ a : ℕ → V, ∀ t, f t = ∑ i ∈ Finset.range (D + 1), t ^ i • a i

section
variable [TracialVonNeumannAlgebra N]

def IsFraction (D : ℕ) (f : ℂ → N) : Prop := ∃ (p : ℂ → N) (q : Polynomial ℂ), IsPoly D p ∧ q ≠ 0 ∧ ∀ t, f t = (q.eval t)⁻¹ • p t

structure IsTrivialisation (U : Flat ℂ (unitary N)) (f : ℂ → N) : Prop where
  analytic : ∀ᶠ x in cofinite, AnalyticAt ℂ (fun t => U x t * f t) x
  growth : ∃ (C : ℝ) (D : ℕ), ∀ t, ‖f t‖ ≤ C * (1 + ‖t‖) ^ D
  invertible : ∀ᵍ t, rank (f t) = tr (1 : N)

def WeaklyHolo (U : Set ℂ) (κ : ℂ → ℝ) (P : ℂ → N) : Prop :=
  ∃ D, HasWeakDeriv U (fun t => toL2 (P t)) D ∧ ∀ᵐ t ∂volume.restrict U, ‖D t‖ ≤ κ t ∧ lmul (1 - P t) (D t 1 + Complex.I • D t .I) = 0

end

variable [Hermitian N] [Hermitian N']

variable (N N') in
structure Embeds extends N →⋆ₐ[ℂ] N' where
  τ_map' (x) : τ (toFun x) = τ x
  map_move' (g x) : toFun (move g x) = move g (toFun x)

instance : CoeFun (Embeds N N') fun _ => N → N' := ⟨fun j => j.toStarAlgHom⟩

@[simp] theorem Embeds.τ_map (j : Embeds N N') (x) : τ (j x) = τ x := j.τ_map' x
@[simp] theorem Embeds.map_move (j : Embeds N N') (g x) : j (move g x) = move g (j x) := j.map_move' g x

variable [Constants N]

def IsOrthogonal [MeasurableSpace T] (a : Label (k N) T) : Prop := ∀ V, MeasurableSet V → a Vᶜ = perp (a V)

def idemDist (x : N) (A B : Sp N) : ℝ := rk ((1 - x) • A) + rk (x • B)

namespace FunctionField
variable (K : Line N)

def Spanned (D : ℕ) (A : K.Sub Unit) : Prop := ∃ F : Finset (ℂ → N), (∀ f ∈ F, IsPoly D f) ∧ ∀ᵍ t, K.val A t = F.sup fun f => im (f t)

def part (n : ℕ) (A : K.Sub Unit) : K.Sub Unit := Classical.epsilon (IsGreatest {B | B ≤ A ∧ K.Spanned n B})

def height (A : K.Sub Unit) : ℝ≥0∞ := ∑' n, .ofReal (rk A - rk (K.part n A))

end FunctionField

variable (K : Line N) (G) [Gleason G]

structure Sheets where
  S : Set Site
  countable : S.Countable
  π : ℕ → Perm Site
  copies : Copies ∅ S π
  ℓ : ℂ → Label (k N) G
  on (t) : (ℓ t).In (On S)
  law (t) : (ℓ t).law = Measure.haarMeasure ⊤
  c : ℕ → ℕ → Label K G
  val_c (i j V) : ∀ᵍ t, K.val (c i j V) t = ((ℓ t).image (perm (π i)) * ((ℓ t).image (perm (π j)))⁻¹) V
  G₀ : Subgroup G
  countable_G₀ : (G₀ : Set G).Countable
  dense : Dense (G₀ : Set G)
  U : G → N
  unitary (g) : U g ∈ unitary N
  mem_alg (g) : U g ∈ alg S
  turn (t) {g V} : g ∈ G₀ → MeasurableSet V → U g • ℓ t V = ℓ t ((g * ·) ⁻¹' V)

variable {K G} [Constants N']

structure Sheets.IsMonodromy (s : Sheets G K) (ρ : Flat ℂ G) (j : Embeds N N') (A : ℂ → G → Sp N') : Prop where
  on : ∃ R : Set Site, R.Countable ∧ ∀ t g, On R (A t g)
  lipschitz : ∃ C, ∀ t, LipschitzWith C (A t)
  points : ∃ a > 0, ∀ᵐ t, ∀ g, rk (A t g) = a ∧ 0.9 * a ≤ rk (A t g ⊓ im (j (pr (s.ℓ t {x | dist (x * g) 1 ≤ 4 / 20}))))
  holo : ∃ κ, MemLp κ 2 ∧ ∀ᶠ x in cofinite, ∃ r > 0, ∀ g, WeaklyHolo (Metric.ball x r) κ fun t => pr (A t ((ρ x t)⁻¹ * g))

end GaussianFoundations.Existence
