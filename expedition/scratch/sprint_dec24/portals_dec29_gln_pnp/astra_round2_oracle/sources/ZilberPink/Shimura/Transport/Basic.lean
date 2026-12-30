import ZilberPink.Siegel.AxSchanuel.Statements.Part06
import ZilberPink.UniversalFamily.CoversAndMonodromy.Covers
set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.As
open Matrix Complex Filter Topology Metric SiegelZilberPink.AxSchanuelOnArc HypothesesPart1.AS

structure Geo where
  κ : Type
  n : Type
  Γ : Type
  [fκ : Fintype κ]
  [dκ : DecidableEq κ]
  [fn : Fintype n]
  [dn : DecidableEq n]
  [gr : Group Γ]
  X : Set (κ → ℂ)
  a : Γ → (κ → ℂ) → κ → ℂ
  ρ : Γ →* Matrix n n ℤ
  Tp : Matrix n n (MvPolynomial κ ℂ)
  Tm : Matrix n n (MvPolynomial κ ℂ)
  E : Matrix n n ℂ
  op : IsOpen X
  law : ∀ v ∈ X, a 1 v = v ∧ ∀ γ, a γ v ∈ X ∧ AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)
  inv : Tm * Tp = 1 ∧ E * E = E
attribute [instance] Geo.fκ Geo.dκ Geo.fn Geo.dn Geo.gr
abbrev SI (g : Geo) := g.κ
abbrev NN (g : Geo) := g.n
abbrev Sp (g : Geo) := g.Γ
abbrev Vg (g : Geo) := SI g → ℂ
abbrev Mat (g : Geo) (R : Type) := Matrix (NN g) (NN g) R
variable {g : Geo}
open Classical in
def actV (γ : Sp g) (v : Vg g) : Vg g := if v ∈ g.X then g.a γ v else v
theorem actV_eq (γ : Sp g) {v : Vg g} (h : v ∈ g.X) : actV γ v = g.a γ v := if_pos h
def ok (_ : Sp g) (v : Vg g) : Prop := v ∈ g.X
def spR (R : Type) [CommRing R] (γ : Sp g) : Mat g R := (g.ρ γ).map (Int.cast : ℤ → R)
def AdR (R : Type) [CommRing R] (γ : Sp g) (b : Mat g R) : Mat g R := spR R γ * b * spR R γ⁻¹
def Flag (v : Vg g) (y : Mat g ℂ) : Prop := (1 - g.E) * g.Tm.map (MvPolynomial.eval v) * y * g.E = 0
def ev (v : Vg g) (a : Mat g ℂ) : Mat g ℂ :=
  (1 - g.E) * g.Tm.map (MvPolynomial.eval v) * a * g.Tp.map (MvPolynomial.eval v) * g.E
def J2g : Prop := ∀ (g : Geo) (v : Vg g), actV 1 v = v ∧ ∀ γ : Sp g, ok γ v → AnalyticAt ℂ (actV γ) v ∧ True ∧ True ∧
  ∀ γ' : Sp g, ok γ' (actV γ v) ∧ actV (γ' * γ) v = actV γ' (actV γ v)
theorem j2g : J2g := fun g v => ⟨by
  by_cases h : v ∈ g.X
  exacts [(actV_eq 1 h).trans (g.law v h).1, if_neg h], fun γ h => by
  obtain ⟨h1, h2, h3⟩ := (g.law v h).2 γ
  exact ⟨h2.congr ((g.op.eventually_mem h).mono fun _ hy => (actV_eq γ hy).symm), trivial, trivial,
    fun δ => by rw [actV_eq γ h, actV_eq _ h, actV_eq δ h1]; exact ⟨h1, h3 δ⟩⟩⟩
structure Unif (g : Geo) (m : Type) [Fintype m] where
  Γ : Subgroup (Sp g)
  Ω : Set (Vg g)
  x : Vg g → m → ℂ
  isOpen : IsOpen Ω
  dne : ∀ γ ∈ Γ, ∀ v ∈ Ω, ok γ v
  stable : ∀ γ ∈ Γ, ∀ v ∈ Ω, actV γ v ∈ Ω ∧ x (actV γ v) = x v
  an : AnalyticOnNhd ℂ x Ω
  imm : ∀ v ∈ Ω, ∃ f : SI g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, actV γ v ∈ K'
structure Conn {m : Type} [Fintype m] (U : Unif g m) (v1 : Vg g) where
  Gt : Vg g → Mat g ℂ
  μ : Vg g → ℂ
  f : SI g → m
  W : Set (Vg g)
  B : SI g → Vg g → Mat g ℂ
  anG : MatrixAnalyticOnNhd ℂ Gt U.Ω
  equi : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ Gt (actV γ v) = κ • (spR ℂ γ * Gt v)
  flag : ∀ v ∈ U.Ω, Flag v (Gt v)
  isOpen : IsOpen W
  mem : v1 ∈ W
  sub : W ⊆ U.Ω
  chart : ∀ v ∈ W, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)
  anμ : AnalyticOnNhd ℂ μ W
  ne : ∀ v ∈ W, μ v ≠ 0 ∧ (Gt v).det ≠ 0
  anB : ∀ k, MatrixAnalyticOnNhd ℂ (B k) W
  conn : ∀ v ∈ W, ∀ w, entrywiseDirectionalDeriv ℂ (fun y => (μ y)⁻¹ • Gt y) v w =
    ((μ v)⁻¹ • Gt v) * ∑ k, fderiv ℂ (fun y => U.x y (f k)) v w • B k v
  algx : ∀ j, AlgOn W (fun v p => U.x v (f p)) (fun v => U.x v j)
  algB : ∀ k i j, AlgOn W (fun v p => U.x v (f p)) (fun v => B k v i j)
abbrev Fib (g : Geo) (e : Type) := Vg g × (e → ℂ)
abbrev Tot (g : Geo) (d e : Type) := (d → ℂ) × Fib g e
def actF {e : Type} (γ : Sp g) (q : Fib g e) : Fib g e := (actV γ q.1, q.2)
section
variable {G : Geo} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
def Sol (U : Unif g m) (Q : SeparableEquationSystem d (m ⊕ e)) (w : d → ℂ) (q : Fib g e) : Prop :=
  MvPolynomial.eval w Q.h ≠ 0 ∧ q.1 ∈ U.Ω ∧ ∀ j, evP (Q.P j) w (Sum.elim (U.x q.1) q.2 j) = 0
def sheets (U : Unif g m) (Q : SeparableEquationSystem d (m ⊕ e)) : Set (Tot g d e) :=
  {p | ∃ σ : (d → ℂ) → Fib g e, AnalyticAt ℂ σ p.1 ∧ σ p.1 = p.2 ∧ ∀ᶠ w in 𝓝 p.1, Sol U Q w (σ w)}
structure IsCov (h : MvPolynomial d ℂ) (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, ok γ p.2.1
  stable : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, actF γ p.2) ∈ S
  loc : ∀ w0, MvPolynomial.eval w0 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → Fib g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball w0 r) ∧ ∀ w ∈ Metric.ball w0 r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball w0 r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = actF γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
def XL (U : Unif G m) (β : ℂ → Vg G) : Prop := AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ ∧ Set.MapsTo β UpperHalfPlaneSet₃ U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ UpperHalfPlaneSet₃, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def Tame (U : Unif G m) (φ : Vg G → ℂ) : Prop := ∀ β, XL U β → Expo fun u => φ (β u)
def Zcl (U : Unif G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def Sep (U : Unif G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = actV γ v
end
structure Lift {G : Geo} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
    (β : ℂ → Tot G d e) : Prop where
  an : AnalyticOnNhd ℂ β UpperHalfPlaneSet₃
  mem : ∀ u ∈ UpperHalfPlaneSet₃, β u ∈ S
  tame : ∃ C : ℝ, ∀ u ∈ UpperHalfPlaneSet₃, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
section
variable {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : Unif g m} {v1 : Vg g}
def Conn.G (C : Conn U v1) (v : Vg g) : Mat g ℂ := (C.μ v)⁻¹ • C.Gt v
structure Pre (C : Conn U v1) (α : ℂ → Vg g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) : Prop where
  pos : 0 < ρ
  anα : AnalyticOnNhd ℂ α (ball 0 ρ)
  mem : Set.MapsTo α (ball 0 ρ) C.W
  ana : AnalyticOnNhd ℂ a (ball 0 ρ)
  ind : IndOn (ball 0 ρ) a
  ne : Nonempty d1
  algα : ∀ p, AlgOn (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => α u p)
  algx : ∀ j, AlgOn (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => U.x (α u) j)
  algG : ∀ i j, AlgOn (ball 0 ρ) a (fun u => C.G (α u) i j)
structure Root (C : Conn U v1) (α : ℂ → Vg g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) where
  Δ : Set ℂ
  D : Set (d1 ⊕ d2 → ℂ)
  Q : SeparableEquationSystem (d1 ⊕ d2) (m ⊕ NN g × NN g)
  σ : (d1 ⊕ d2 → ℂ) → Vg g
  ξ : (d1 ⊕ d2 → ℂ) → m → ℂ
  gm : (d1 ⊕ d2 → ℂ) → Mat g ℂ
  arc : ArcIn a Δ D
  sub : Δ ⊆ ball 0 ρ
  mov : ∀ u ∈ Δ, ∃ i, deriv (fun t => a t (.inl i)) u ≠ 0
  anσ : AnalyticOnNhd ℂ σ D
  anξ : AnalyticOnNhd ℂ ξ D
  ang : MatrixAnalyticOnNhd ℂ gm D
  nashσ : ∀ p, Nash D fun w => σ w p
  eqs : ∀ w ∈ D, MvPolynomial.eval w Q.h ≠ 0 ∧
    ∀ j, evP (Q.P j) w (Sum.elim (ξ w) (fun e : NN g × NN g => gm w e.1 e.2) j) = 0
  val : ∀ u ∈ Δ, σ (a u) = α u ∧ ξ (a u) = U.x (α u) ∧ gm (a u) = C.G (α u)
structure Chart (C : Conn U v1) (α : ℂ → Vg g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) extends Root C α ρ a where
  s : (d1 ⊕ d2 → ℂ) → Vg g
  ans : AnalyticOnNhd ℂ s D
  mems : ∀ w ∈ D, s w ∈ C.W ∧ (gm w).det ≠ 0 ∧ ∀ p, U.x (s w) (C.f p) = ξ w (C.f p)
  vals : ∀ u ∈ Δ, s (a u) = α u
def Chart.c {C : Conn U v1} {α : ℂ → Vg g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ} (X : Chart C α ρ a)
    (w : d1 ⊕ d2 → ℂ) : Mat g ℂ := X.gm w * (C.G (X.s w))⁻¹
end
def C1a : Prop := ∀ (g : Geo) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Unif g m)
  (Q : SeparableEquationSystem d (m ⊕ e)) (w0 : d → ℂ) (q0 : Fib g e), Sol U Q w0 q0 → ∃ σ : (d → ℂ) → Fib g e,
    AnalyticAt ℂ σ w0 ∧ σ w0 = q0 ∧ ∀ᶠ p in 𝓝 (w0, q0), Sol U Q p.1 p.2 → p.2 = σ p.1
def C1a_of : Prop := C0 → C0i → C1a
def C1b : Prop := ∀ (g : Geo) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Unif g m)
  (Q : SeparableEquationSystem d (m ⊕ e)) (w0 : d → ℂ), MvPolynomial.eval w0 Q.h ≠ 0 → ∃ K : Set (Fib g e), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ U.Ω) ∧ ∀ᶠ w in 𝓝 w0, ∀ q, Sol U Q w q → ∃ γ ∈ U.Γ, actF γ q ∈ K
def C1c : Prop := ∀ (g : Geo) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Unif g m)
  (Q : SeparableEquationSystem d (m ⊕ e)) (w0 : d → ℂ), MvPolynomial.eval w0 Q.h ≠ 0 → ∃ r > 0,
    ∃ 𝓑 : Set (((d → ℂ) → Fib g e) × Set (Fib g e)), 𝓑.Finite ∧
      (∀ w ∈ ball w0 r, MvPolynomial.eval w Q.h ≠ 0) ∧
      (∀ b ∈ 𝓑, AnalyticOnNhd ℂ b.1 (ball w0 r) ∧ IsOpen b.2 ∧
        ∀ w ∈ ball w0 r, (b.1 w).1 ∈ U.Ω ∧ ∀ q ∈ b.2, Sol U Q w q → q = b.1 w) ∧
      ∀ w ∈ ball w0 r, ∀ q, Sol U Q w q → ∃ γ ∈ U.Γ, ∃ b ∈ 𝓑, actF γ q ∈ b.2
def C1c_of : Prop := C1a → C1b → C1c
def C1 : Prop := ∀ (g : Geo) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Unif g m)
  (Q : SeparableEquationSystem d (m ⊕ e)), IsCov Q.h (sheets U Q) U.Γ
def C1_of : Prop := J2g → C1a → C1c → C1
def C2a : Prop := ∀ (g : Geo) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ → ∀ p ∈ S,
    ∃ Γ0 ≤ Γ, IsCov h (connectedComponentIn S p) Γ0
def C2a_of : Prop := J2g → C2a
def C2b : Prop := ∀ (g : Geo) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ → S.Nonempty →
    ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S
def C2b_of : Prop := C2o → C2b
def C2c : Prop := ∀ (g : Geo) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ → IsPreconnected S → ∀ F : Tot g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℝ F p) →
    (∃ w0 σ, ContinuousAt σ w0 ∧ ∀ᶠ w in 𝓝 w0, (w, σ w) ∈ S ∧ F (w, σ w) = 0) → ∀ p ∈ S, F p = 0
def C2c_of : Prop := J2g → C2c
def C2d : Prop := ∀ (g : Geo) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ →
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def C2d_of : Prop := J2g → C2d
def C2e : Prop := ∀ (g : Geo) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f UpperHalfPlaneSet₃ →
    (∀ u ∈ UpperHalfPlaneSet₃, MvPolynomial.eval (f u) h ≠ 0) → ∀ u0 ∈ UpperHalfPlaneSet₃, ∀ q, (f u0, q) ∈ S →
      ∃ β : ℂ → Fib g e, AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ ∧ β u0 = q ∧ ∀ u ∈ UpperHalfPlaneSet₃, (f u, β u) ∈ S
def C2e_of : Prop := J2g → C2d → C2e
def C2f : Prop := ∀ (g : Geo) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ → IsPreconnected S → ∀ F F' : Tot g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p ∧ F p * F' p = 0) → (∀ p ∈ S, F p = 0) ∨ ∀ p ∈ S, F' p = 0
def C2f_of : Prop := C2c → C2f
def F3 : Prop := ∀ (g : Geo) (m d : Type) [Fintype m] [Fintype d] (U : Unif g m) (Q : SeparableEquationSystem d (m ⊕ Empty))
  (Z : Set (m → ℂ)) (i : d → m), IsClosed Z → Z ⊆ U.x '' U.Ω →
    (∀ z ∈ Z, ∀ j, evP (Q.P (.inl j)) (z ∘ i) (z j) = 0) →
    (∀ w, MvPolynomial.eval w Q.h ≠ 0 → ∃ z ∈ Z, z ∘ i = w) →
    ∃ (w0 : d → ℂ) (σ : (d → ℂ) → Fib g Empty), AnalyticAt ℂ σ w0 ∧
      ∀ᶠ w in 𝓝 w0, Sol U Q w (σ w) ∧ U.x (σ w).1 ∈ Z ∧ U.x (σ w).1 ∘ i = w
def F3_of : Prop := C2o → C1c → F3
def F4 : Prop := ∀ (g : Geo) (m : Type) [Fintype m] (U : Unif g m) (n : ℕ) (P : Ideal (MvPolynomial m ℂ))
  (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ) (S : Set (Tot g (Fin n) Empty)) (Γ : Subgroup (Sp g)), P.IsPrime →
    IndOn (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, AlgOn (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) → Γ ≤ U.Γ → IsCov h S Γ → S.Nonempty →
    (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) →
    ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def F4_of : Prop := SiegelZilberPink.ImmersedSubsetFillsVariety → F2 → F4
def FPS : Prop := ∀ (G : Geo) (m : Type) [Fintype m] (U : Unif G m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (Q : SeparableEquationSystem (Fin n) (m ⊕ Empty))
    (S : Set (Tot G (Fin n) Empty)) (Γ : Subgroup (Sp G)), Γ ≤ U.Γ ∧ IsCov Q.h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, Sol U Q p.1 p.2 ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) Q.h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def TransportDef3 : Prop := N3a → N3b → C1 → C2a → C2c → F1 → F3 → F4 → FPS
def N5 : Prop := ∀ (g : Geo) (m : Type) [Fintype m] (U : Unif g m) (α : ℂ → Vg g) (C : Conn U (α 0)),
  AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) →
    ∃ (s : Finset (SI g ⊕ SI g)) (t : Finset (NN g × NN g)) (ρ : ℝ) (a : ℂ → s ⊕ t → ℂ), Pre C α ρ a ∧
      GermAlgebraicallyIndependent 0 fun u (i : s) => Sum.elim (α u) (fun p => U.x (α u) (C.f p)) i.1
def N5_of : Prop := N1 → N2a → N2b → N3a → N5
def N6a : Prop := ∀ (g : Geo) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : Unif g m) (v1 : Vg g)
  (C : Conn U v1) (α : ℂ → Vg g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), Pre C α ρ a → Nonempty (Root C α ρ a)
def N6a_of : Prop := C0 → N1 → N3b → N6a
def N6b : Prop := ∀ (g : Geo) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : Unif g m) (v1 : Vg g)
  (C : Conn U v1) (α : ℂ → Vg g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), Pre C α ρ a → Root C α ρ a → Nonempty (Chart C α ρ a)
def N6b_of : Prop := U1 → C0i → N6b
def N6c : Prop := ∀ (g : Geo) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : Unif g m) (v1 : Vg g)
  (C : Conn U v1) (α : ℂ → Vg g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), Pre C α ρ a → ∀ X : Chart C α ρ a, ∀ w ∈ X.D,
    U.x (X.s w) = X.ξ w ∧ Flag (X.σ w) (X.gm w) ∧
    ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ X.σ w z = 0 ∧ fderiv ℂ X.s w z = 0
def N6c_of : Prop := N0 → N1 → N2a → N2b → N4 → N6c
def N7 : Prop := ∀ (g : Geo) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : Unif g m) (v1 : Vg g) (C : Conn U v1) (α : ℂ → Vg g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) (X : Chart C α ρ a),
    MatrixAnalyticOnNhd ℂ X.c X.D ∧ (∀ w ∈ X.D, (X.c w).det ≠ 0) ∧ (∀ u ∈ X.Δ, X.c (a u) = 1) ∧
    (∀ i p q, Nash X.D fun w => om X.c i w p q) ∧ ∀ w ∈ X.D, ∀ i, fderiv ℂ X.s w (Pi.single i 1) = 0 →
      om X.c i w = entrywiseDirectionalDeriv ℂ X.gm w (Pi.single i 1) * (X.gm w)⁻¹
def N7_of : Prop := U1 → U2 → N0 → N2a → N2b → N4 → N7
def B3a : Prop := ∀ (g : Geo) (d : Type) [Fintype d] (gm : (d → ℂ) → Mat g ℂ) (σ : (d → ℂ) → Vg g) (w z : d → ℂ),
  MatrixAnalyticOnNhd ℂ gm {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, Flag (σ y) (gm y)) →
    (gm w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (σ w) (entrywiseDirectionalDeriv ℂ gm w z * (gm w)⁻¹) = 0
def B3a_of : Prop := U1 → B3a
def B3b : Prop := ∀ (g : Geo) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : Vg g) (ω : d1 ⊕ d2 → Mat g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (Mat g ℂ), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def T1 : Prop := ∀ (g : Geo) (m d : Type) [Fintype m] [Fintype d] (U : Unif g m) (v1 : Vg g) (C : Conn U v1)
  (h : MvPolynomial d ℂ) (S : Set (Tot g d (NN g × NN g))) (Γ : Subgroup (Sp g)) (𝔥 : Submodule ℂ (Mat g ℂ))
  (s : (d → ℂ) → Vg g) (gm : (d → ℂ) → Mat g ℂ) (w0 : d → ℂ), IsCov h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s w0 → MatrixAnalyticOnNhd ℂ gm {w0} → gm w0 = C.G (s w0) →
    (∀ᶠ w in 𝓝 w0, (w, s w, fun e : NN g × NN g => gm w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ gm w * (C.G (s w))⁻¹ ∈ ConjugatingMatrices 𝔥) →
    ∀ γ ∈ Γ, Mov 𝔥 (AdR ℂ γ)
def T1_of : Prop := U1 → C2c → T1
def CORE : Prop := ∀ (g : Geo) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : Unif g m) (v1 : Vg g) (C : Conn U v1) (α : ℂ → Vg g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    Pre C α ρ a → ∀ X : Chart C α ρ a, ∃ u2 ∈ X.Δ, ∃ (S : Set (Tot g (d1 ⊕ d2) (NN g × NN g)))
      (Γ : Subgroup (Sp g)) (𝔥 : Submodule ℂ (Mat g ℂ)) (E : Submodule ℂ (Mat g ℂ)),
      Γ ≤ U.Γ ∧ IsCov X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : NN g × NN g => X.gm w e.1 e.2) ∈ S ∧ ∀ j, om X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => om X.c i (a u2)) ∧ LieCl 𝔥 ∧ (∀ γ ∈ Γ, Mov 𝔥 (AdR ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (α u2) b ∈ E
def CORE_of : Prop := C1 → C2a → N6c → N7 → B1 → B2 → B3a → B3b → T1 → CORE
def FINL : Prop := ∀ (G : Geo) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
  (Γ : Subgroup (Sp G)), IsCov h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f UpperHalfPlaneSet₃ →
    (∀ u ∈ UpperHalfPlaneSet₃, MvPolynomial.eval (f u) h ≠ 0) → ∃ 𝓑 : Set (ℂ → Fib G e), 𝓑.Finite ∧
      (∀ β ∈ 𝓑, AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ ∧ ∀ u ∈ UpperHalfPlaneSet₃, (f u, β u) ∈ S) ∧
      ∀ u ∈ UpperHalfPlaneSet₃, ∀ q, (f u, q) ∈ S → ∃ γ ∈ Γ, ∃ β ∈ 𝓑, q = actF γ (β u)
def CoversAndMonodromyDef8 : Prop := J2g → C2e → FINL
def CoversAndMonodromyDef23 : Prop := ∀ (G : Geo) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
  (Γ : Subgroup (Sp G)), IsCov h S Γ → IsPreconnected S → ∀ φ : Tot G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, φ (p.1, actF γ p.2) = φ p) →
    (∀ (β : ℂ → Tot G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → 0 ≤ lap (fun t => φ (β t)) u) →
    (∀ β, Lift h S β → Little fun u => φ (β u)) → ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def CoversAndMonodromyDef24 : Prop := C2b → C2c → K2 → FINL → CoversAndMonodromyDef23
def DZ : Prop := ∀ (G : Geo) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
  (Γ : Subgroup (Sp G)), IsCov h S Γ → IsPreconnected S → ∀ φ : Tot G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ β : ℂ → Tot G d e, AnalyticAt ℂ β 0 → (∀ᶠ t in 𝓝 0, β t ∈ S) → fderiv ℝ (fun t => φ (β t)) 0 1 = 0) →
    ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def CoversAndMonodromyDef7 : Prop := C2c → DZ
def ROOT : Prop := ∀ (G : Geo) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : Unif G m) (Q : SeparableEquationSystem d (m ⊕ e))
  (S : Set (Tot G d e)) β, (∀ p ∈ S, Sol U Q p.1 p.2) → Lift Q.h S β →
    XL U (fun u => (β u).2.1) ∧ ∀ j, Expo fun u => (β u).2.2 j

end ShimuraZilberPink.As
