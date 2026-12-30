import ZilberPink.Shimura.Statement
import ZilberPink.Siegel.CommutativeAlgebraStatements

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink
open Matrix Complex MvPolynomial
open SiegelZilberPink (Par Lev RkLe ent ex)

abbrev CoordVector (n : ℕ) (R : Type) := Fin n → R
abbrev SquareMatrix₁₁ (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev RationalSubspace₃ (n : ℕ) := Submodule ℚ (CoordVector n ℚ)
abbrev IntegralGL₃ (n : ℕ) := GL (Fin n) ℤ
structure LieLatticeDatum where
  n : ℕ
  L : LieLat n
  y₀ : CoordVector n ℝ
  mem : y₀ ∈ pts L
section
variable {n n' : ℕ}
def cq (x : CoordVector n ℚ) : CoordVector n ℝ := fun i => x i
def cz (x : CoordVector n ℤ) : CoordVector n ℚ := fun i => x i
def cc (y : CoordVector n ℝ) : CoordVector n ℂ := fun i => y i
def rs (U : RationalSubspace₃ n) : Submodule ℝ (CoordVector n ℝ) := Submodule.span ℝ (cq '' (U : Set (CoordVector n ℚ)))
def MatrixCongruentMod₂ (N : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
def orb (Γ : Subgroup (IntegralGL₃ n)) (S : Set (CoordVector n ℝ)) : Set (CoordVector n ℝ) := {y | ∃ γ ∈ Γ, ∃ y' ∈ S, y = act γ y'}
def Link (u₁ : ℕ → SquareMatrix₁₁ n ℤ) (u₂ : ℕ → SquareMatrix₁₁ n' ℤ) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N, 0 < N → MatrixCongruentMod₂ N (u₂ N * A) (B * u₁ N)
def Carry (u : ℕ → SquareMatrix₁₁ n ℤ) (U U' : RationalSubspace₃ n) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ a, cz a ∈ U → ∃ b, cz b ∈ U' ∧ ∀ i, (N : ℤ) ∣ (u N *ᵥ a - b) i
end

namespace LieLatticeDatum
variable (D : LieLatticeDatum)
abbrev X : Set (CoordVector D.n ℝ) := dom D.L D.y₀
def Sub (U : RationalSubspace₃ D.n) : Prop := ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ U
def Nor (U : RationalSubspace₃ D.n) (y : CoordVector D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ ∀ x ∈ U, ad D.L ℝ y *ᵥ cq x ∈ rs U
def Adm (U : RationalSubspace₃ D.n) (y : CoordVector D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ y ∈ rs U
def ws (U : RationalSubspace₃ D.n) (y : CoordVector D.n ℝ) : Set (CoordVector D.n ℝ) := {y' ∈ D.X | y' - y ∈ rs U}
def pp (y : CoordVector D.n ℝ) : Submodule ℝ (CoordVector D.n ℝ) := LinearMap.range (ad D.L ℝ y).mulVecLin
def md (U : RationalSubspace₃ D.n) (y : CoordVector D.n ℝ) : ℕ := Module.finrank ℝ ↥(rs U ⊓ D.pp y) / 2
def Tight (U : RationalSubspace₃ D.n) (y : CoordVector D.n ℝ) : Prop := D.Nor U y ∧ ∀ U', D.Sub U' → rs U ⊓ D.pp y ≤ rs U' → U ≤ U'
def mt (y : CoordVector D.n ℝ) : RationalSubspace₃ D.n := sInf {U | D.Sub U ∧ y ∈ rs U}
def sd (y : CoordVector D.n ℝ) : ℕ := D.md (D.mt y) y
def Den (U : RationalSubspace₃ D.n) (N : ℕ) : Prop := 0 < N ∧ ∀ a, ∃ b, cz b ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • cz a - cz b) ⬝ᵥ killingFormMatrix D.L ℚ *ᵥ x = 0
def lev (M : ℕ) : Subgroup (IntegralGL₃ D.n) := Subgroup.closure {γ | IsAut D.L D.y₀ γ ∧ MatrixCongruentMod₂ M γ.1 1}
def maj (y : CoordVector D.n ℝ) : SquareMatrix₁₁ D.n ℝ := -(killingFormMatrix D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))
def aC (y : CoordVector D.n ℝ) : SquareMatrix₁₁ D.n ℂ := ad D.L ℂ (cc y)
def pm (y : CoordVector D.n ℝ) : SquareMatrix₁₁ D.n ℂ := (2 : ℂ)⁻¹ • (I • D.aC y - D.aC y ^ 2)
def pl (y : CoordVector D.n ℝ) : SquareMatrix₁₁ D.n ℂ := -((2 : ℂ)⁻¹ • (I • D.aC y + D.aC y ^ 2))
def co (y₁ y : CoordVector D.n ℝ) : CoordVector D.n ℂ :=
  I • ((D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁))⁻¹ *ᵥ (D.pm y *ᵥ cc y₁))
def e2 (Z : CoordVector D.n ℂ) : SquareMatrix₁₁ D.n ℂ := 1 + ad D.L ℂ Z + (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2
def Tr (Z : CoordVector D.n ℂ) (x y : CoordVector D.n ℝ) : Prop :=
  y ∈ D.X ∧ D.pl y *ᵥ (cc y - D.e2 Z *ᵥ cc x) = cc y - D.e2 Z *ᵥ cc x
def Hol (f : CoordVector D.n ℝ → ℂ) : Prop :=
  ∃ φ : CoordVector D.n ℂ → ℂ, DifferentiableOn ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)
def Arc (y : ℂ → CoordVector D.n ℝ) : Prop := SiegelZilberPink.Hol (fun t => D.co D.y₀ (y t)) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.X) ∧
  ∃ t ∈ Metric.ball (0 : ℂ) 1, y t ≠ y 0
def Keeps (v : SquareMatrix₁₁ D.n ℂ) (y : CoordVector D.n ℝ) : Prop := D.pm y * v * (1 - D.pm y) = 0 ∧ (1 - D.pl y) * v * D.pl y = 0
def mods : Set (CoordVector D.n ℝ → ℂ) := {f | D.Hol f ∧ ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k}
def canonicalAutomorphyFactor (g : SquareMatrix₁₁ D.n ℂ) (y : CoordVector D.n ℝ) : ℂ := (D.pl D.y₀ * g * D.e2 (D.co D.y₀ y) * D.pl D.y₀ + (1 - D.pl D.y₀)).det
def IsAutomorphicFormOfLevel (M k : ℕ) (f : CoordVector D.n ℝ → ℂ) : Prop := f ∈ D.mods ∧
  ∀ γ ∈ D.lev M, ∀ y ∈ D.X, f (act γ y) = D.canonicalAutomorphyFactor (γ.1.map (Int.cast : ℤ → ℂ)) y ^ k * f y
def Hom (D' : LieLatticeDatum) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) ∧ ∀ y ∈ D.X, α.map (Rat.cast : ℚ → ℝ) *ᵥ y ∈ D'.X
def Iso (D' : LieLatticeDatum) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := α.rank = D.n ∧ D.n = D'.n ∧ D.Hom D' α

structure Cusp where
  m : ℕ
  N : Fin m → CoordVector D.n ℤ
  K : Set (CoordVector D.n ℝ)
  cpt : IsCompact K ∧ K ⊆ D.X
  ind : LinearIndependent ℤ N
  adCommuteAndTripleEqZero : ∀ i j k, ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0
  pos : ∀ z : Fin m → ℂ, (∀ j, 0 ≤ (z j).im) → ∀ x ∈ D.X, ∃ y, D.Tr (∑ j, z j • fun i => (N j i : ℂ)) x y
  bd : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) → ∀ x ∈ K, ∀ y,
    D.Tr (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B
variable {D}
def Cusp.zN (c : D.Cusp) (z : Fin c.m → ℂ) : CoordVector D.n ℂ := ∑ j, z j • fun i => (c.N j i : ℂ)
def Cusp.set (c : D.Cusp) : Set (CoordVector D.n ℝ) :=
  {y | ∃ t : Fin c.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ c.K, D.Tr (c.zN fun j => I * t j) x y}
def Cusp.Ext (c : D.Cusp) (M : ℕ) {κ : Type} [Fintype κ] (θ : CoordVector D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ))
    (Θ : (Fin c.m → ℂ) × CoordVector D.n ℂ → κ → ℂ) : Prop :=
  AnalyticOnNhd ℂ Θ (Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K)) ∧
    (∀ p ∈ Metric.closedBall (0 : Fin c.m → ℂ) 1 ×ˢ (D.co D.y₀ '' c.K), ∀ T ∈ 𝒯, (∃ j, p.1 j = 0) → ∏ i ∈ T, Θ p i = 0) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ x₀ ∈ c.K, ∀ᶠ x in nhdsWithin x₀ D.X, ∀ z y, (∀ j, -η < (z j).im) → D.Tr (c.zN z) x y →
      Par (Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
variable (D)
structure Base (M : ℕ) {κ : Type} [Fintype κ] (θ : CoordVector D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ)) : Prop where
  hol : ∀ i, (fun y => θ y i) ∈ D.mods
  full : ∃ k, 0 < k ∧ ∀ j f, D.IsAutomorphicFormOfLevel M (k * j) f ↔
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
  model : SiegelZilberPink.F.Model D.X θ 𝒯
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, Par (θ y) (θ y') ↔ ∃ γ ∈ D.lev M, y' = act γ y
  baseImmersion : ∀ y, D.Arc y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  ext : ∀ c : D.Cusp, ∃ Θ, c.Ext M θ 𝒯 Θ
  low : ∃ 𝒞 : Set D.Cusp, 𝒞.Finite ∧ (∀ y ∈ D.X, ∃ γ ∈ D.lev M, ∃ c ∈ 𝒞, act γ y ∈ c.set) ∧
    ∀ c ∈ 𝒞, ∃ Θ, c.Ext M θ 𝒯 Θ ∧ ∀ p ∈ Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K), Θ p ≠ 0
abbrev MarkingRelation := (ℂ ≃+* ℂ) → CoordVector D.n ℝ → CoordVector D.n ℝ → (ℕ → SquareMatrix₁₁ D.n ℤ) → Prop
structure Canon where
  r : ℕ → ℕ
  θ : ∀ M, CoordVector D.n ℝ → Fin (r M) → ℂ
  𝒯 : ∀ M, Finset (Finset (Fin (r M)))
  ζ : ℕ → ℂ
  Mark : D.MarkingRelation
  base : ∀ M, 0 < M → 3 ∣ M → D.Base M (θ M) (𝒯 M) ∧ IsAlgebraic ℚ (ζ M)
  wf : ∀ σ y y' u, Mark σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ MatrixCongruentMod₂ 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → MatrixCongruentMod₂ N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      MatrixCongruentMod₂ N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ cq (cz a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  ex : ∀ M σ, 0 < M → 3 ∣ M → σ (ζ M) = ζ M → (∀ y ∈ D.X, ∃ y' u, Mark σ y y' u ∧ MatrixCongruentMod₂ M (u M) 1) ∧
    ∀ y y' u, Mark σ y y' u → MatrixCongruentMod₂ M (u M) 1 → SiegelZilberPink.F.Conj D.X (θ M) σ y y'
  one : ∀ y ∈ D.X, ∀ y' u, Mark (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.lev 3, y' = act γ y ∧ ∀ N, 0 < N → MatrixCongruentMod₂ N (u N) γ.1
  inv : ∀ σ y y' u, Mark σ y y' u → ∃ u', Mark σ.symm y' y u' ∧ ∀ N, 0 < N → MatrixCongruentMod₂ N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', Mark σ y y' u → Mark σ' y' y'' u' → Mark (σ.trans σ') y y'' fun N => u' N * u N
  lin : ∀ M σ y y' u, 0 < M → 3 ∣ M → Mark σ y y' u → ∃ A : Matrix (Fin (r M)) (Fin (r M)) ℂ, A.det ≠ 0 ∧
    ∀ x ∈ D.X, (∃ x' v, Mark σ x x' v ∧ MatrixCongruentMod₂ M (v M) (u M)) ∧
      ∀ x' v, Mark σ x x' v → MatrixCongruentMod₂ M (v M) (u M) → Par (fun i => σ (θ M x i)) (A *ᵥ θ M x')
end LieLatticeDatum

structure Sys where
  C : ∀ D : LieLatticeDatum, D.Canon

end ShimuraZilberPink
