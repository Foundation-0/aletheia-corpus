import ZilberPink.Shimura.Transport.Basic
import ZilberPink.Shimura.Analysis.Statements
import ZilberPink.Shimura.LieTheory.Statements
import ZilberPink.UniversalFamily.CoversAndMonodromy.Connectedness
set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.As
open Matrix Complex Filter Topology Metric SiegelZilberPink.AxSchanuelOnArc HypothesesPart1.AS
open ShimuraZilberPink.Analysis₂ (zc)

structure Hod (g : Geo) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : Sp g →* Matrix p p ℤ
  K : Vg g → Matrix p p ℝ
  H : Vg g → Matrix p p ℝ
  an : MatrixAnalyticOnNhd ℝ K g.X ∧ MatrixAnalyticOnNhd ℝ H g.X
  pos : ∀ v ∈ g.X, (H v).PosDef ∧ ∀ w, entrywiseDirectionalDeriv ℝ H v w = H v * entrywiseDirectionalDeriv ℝ K v (I • w)
  inv : ∀ γ, ∀ v ∈ g.X, (zr (ρ γ))ᵀ * H (actV γ v) * zr (ρ γ) = H v
  grow : ∀ β, AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ → Set.MapsTo β UpperHalfPlaneSet₃ g.X → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ UpperHalfPlaneSet₃, ∀ i j,
    |H (β u) i j| ≤ C * kap u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * kap u ^ c
structure Cht (D : LieLatticeDatum) where
  N : ℕ
  B : Matrix (Fin D.n) (Fin N) ℂ
  Ω : Set (Fin N → ℂ)
  pt : (Fin N → ℂ) → CoordVector D.n ℝ
  cd : CoordVector D.n ℝ → Fin N → ℂ
  op : IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Function.Injective B.mulVec ∧ D.pm D.y₀ * B = B
  bij : (∀ v ∈ Ω, pt v ∈ D.X ∧ cd (pt v) = v) ∧ ∀ y ∈ D.X, cd y ∈ Ω ∧ pt (cd y) = y ∧ B *ᵥ cd y = D.co D.y₀ y
  an : AnalyticOnNhd ℝ pt Ω ∧ ContinuousOn cd D.X
  cr : ∀ v ∈ Ω, ∀ w, fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w)
  hol : ∀ γ, IsAut D.L D.y₀ γ → AnalyticOnNhd ℂ (fun v => cd (act γ (pt v))) Ω
def IsGeo {D : LieLatticeDatum} (c : Cht D) (M : ℕ) (a : D.lev M → (Fin c.N → ℂ) → Fin c.N → ℂ) (ρ : D.lev M →* SquareMatrix₁₁ D.n ℤ)
    (Tp Tm : SquareMatrix₁₁ D.n (MvPolynomial (Fin c.N) ℂ)) : Prop := (∀ γ v, a γ v = c.cd (act γ.1 (c.pt v)) ∧ ρ γ = γ.1.1) ∧
  ∀ v, Tp.map (MvPolynomial.eval v) = D.e2 (c.B *ᵥ v) ∧ Tm.map (MvPolynomial.eval v) = D.e2 (-(c.B *ᵥ v))
def OnG (P : ∀ (D : LieLatticeDatum) (M : ℕ) (g : Geo), (Vg g → CoordVector D.n ℝ) → (Sp g → D.lev M) → (SquareMatrix₁₁ D.n ℂ → Mat g ℂ) → Prop) : Prop :=
  ∀ (D : LieLatticeDatum) (c : Cht D) (M : ℕ) a ρ Tp Tm h₁ h₂, IsGeo c M a ρ Tp Tm →
    P D M ⟨Fin c.N, Fin D.n, D.lev M, c.Ω, a, ρ, Tp, Tm, D.pl D.y₀, c.op.1, h₁, h₂⟩ c.pt id id
structure Mon (D : LieLatticeDatum) (B : Set (CoordVector D.n ℝ)) (Γ : Set (IntegralGL₃ D.n)) (U : RationalSubspace₃ D.n) : Prop where
  tight : ∀ y ∈ B, D.Tight U y ∧ B ⊆ D.ws U y
  span : ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → IntegralGL₃ D.n), (∀ i, γ i ∈ Γ) ∧ ∀ b : SquareMatrix₁₁ D.n ℚ,
    ad D.L ℚ x * b - b * ad D.L ℚ x = ∑ i, c i • ((γ i).1.map Int.cast * b * (γ i)⁻¹.1.map Int.cast - b)

def CHT : Prop := ∀ D : LieLatticeDatum, ∃ c : Cht D, ∀ M, ∃ a ρ Tp Tm, IsGeo c M a ρ Tp Tm ∧ (∀ v ∈ c.Ω, a 1 v = v ∧ ∀ γ, a γ v ∈ c.Ω ∧
  AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)) ∧ Tm * Tp = 1 ∧ D.pl D.y₀ * D.pl D.y₀ = D.pl D.y₀
def CHT_of : Prop := U1 → Lie.HarishChandraEmbedding → Lie.DomainChartAgreement → CHT
def KEY : Prop := ∀ (g : Geo) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot g d e)) Γ,
  IsCov h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : Hod g p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ ∈ Γ, ∀ b ∈ Λ, R.ρ γ *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ, (R.K q.2.1 - R.K q'.2.1) *ᵥ (fun i => (b i : ℝ)) ∈
      Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def KEY_of : Prop := U1 → K1 → K4a → CoversAndMonodromyDef23 → DZ → KEY
def KAD : Prop := ∀ (g : Geo) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot g d e)) Γ,
  IsCov h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : Hod g p), ∀ q ∈ S, ∀ q' ∈ S,
    ∃ (s : Finset (Sp g)) (c : Sp g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b, (R.K q.2.1 - R.K q'.2.1) * b - b * (R.K q.2.1 - R.K q'.2.1) =
      ∑ γ ∈ s, c γ • (zr (R.ρ γ) * b * zr (R.ρ γ⁻¹) - b)
def TransportDef5 : Prop := U1 → U2 → KEY → KAD
def HOD : Prop := OnG fun D _ g pt π _ => ∃ R : Hod g (Fin D.n), (∀ γ, R.ρ γ = (π γ).1.1) ∧ ∀ v, R.K v = (2 : ℝ) • ad D.L ℝ (pt v)
def TransportDef4 : Prop := Analysis₂.SchwarzChartBound → HOD
def MON : Prop := OnG fun D _ g pt π _ => ∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) Γ, IsCov h S Γ → IsConnected S → ∃ U, Mon D ((fun p => pt p.2.1) '' S) ((fun γ => (π γ).1) '' Γ) U
def MON_of : Prop := DZ → KAD → HOD → MON
def TOP : Prop := OnG fun D _ g pt π ι => ∀ B (Γ : Subgroup (Sp g)) U 𝔥 (E : Submodule ℂ (Mat g ℂ)), ∀ v ∈ g.X, pt v ∈ B →
  Mon D B ((fun γ => (π γ).1) '' Γ) U → LieCl 𝔥 → (∀ γ ∈ Γ, Mov 𝔥 (AdR ℂ γ)) → (∀ b ∈ 𝔥, ev v b ∈ E) → ι 1 = 1 →
    D.md U (pt v) ≤ Module.finrank ℂ E
def GRM : Prop := ∀ (D : LieLatticeDatum) U y t₀, D.Arc y → t₀ ∈ ball (0 : ℂ) 1 → D.Nor U (y t₀) → (∀ᶠ t in 𝓝 t₀, y t ∈ D.ws U (y t₀)) →
  D.Nor U (y 0) ∧ D.md U (y 0) = D.md U (y t₀) ∧ ∀ t ∈ ball (0 : ℂ) 1, y t ∈ D.ws U (y 0)
def MOD : Prop := ∀ (D : LieLatticeDatum) (c : Cht D), ∃ 𝓗 : Subalgebra ℂ ((Fin c.N → ℂ) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ (fun y => F (c.cd y)) ∈ D.mods) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
    ∀ f, D.Hol f ↔ AnalyticOnNhd ℂ (fun v => f (c.pt v)) c.Ω
def MOD_of : Prop := OSG → Lie.HarishChandraEmbedding → Analysis₂.AutomorphyFactorProperties → MOD
def WRO : Prop := ∀ (D : LieLatticeDatum) (c : Cht D) (M k : ℕ) (f : Fin (c.N + 1) → CoordVector D.n ℝ → ℂ), (∀ i, D.IsAutomorphicFormOfLevel M k (f i)) →
  D.IsAutomorphicFormOfLevel M ((c.N + 1) * k + 1) fun y => (Matrix.of fun i => Fin.cons (f i y) fun p =>
    fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def TransportDef6 : Prop := N.ChartAndRealFlows → N.ExponentialAutomorphisms → N.AnalyticOrbitMap → F.LevelCharacterisation → Analysis₂.AutomorphyFactorProperties → MOD → WRO
def UB : Prop := OnG fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : CoordVector D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ T ∈ 𝒯, ∀ 𝒰, T ⊆ 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : Unif g (Option κ), U.Γ = ⊤ ∧ U.Ω = g.X ∩ pt ⁻¹' Omx D.X θ 𝒰 ∧
    (U.x = fun v => xco θ c₀ 𝒰 (pt v)) ∧ Sep U ∧ IsPreconnected U.Ω ∧ (U.Ω.Nonempty → ∃ P, Zcl U P) ∧
    ∀ v ∈ U.Ω, ∃ f : SI g → κ, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v)
def UB_of : Prop := CoversAndMonodromyDef5 → F6g → MOD → UB
def TransportDef1 : Prop := ∀ (g : Geo) (m : Type) [Fintype m] (U : Unif g m) P (f : SI g → m), Zcl U P →
  ∀ j, AlgOn U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
def TransportDef2 : Prop := FPS → ROOT → TransportDef1
def CONN : Prop := OnG fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : CoordVector D.n ℝ → κ → ℂ) 𝒯 (U : Unif g (Option κ)) P c₀
  (f : SI g → κ), 0 < M → 3 ∣ M → D.Base M θ 𝒯 → Zcl U P →
    (∀ v ∈ U.Ω, θ (pt v) c₀ ≠ 0 ∧ ∀ k, U.x v (some k) = SiegelZilberPink.F.rat θ c₀ (pt v) k) → ∀ v1 ∈ U.Ω,
      Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v1) → ∃ C : Conn U v1, C.f = fun p => some (f p)
def CONN_of : Prop := U1 → U2 → N0 → N.ChartAndRealFlows → N.ExponentialAutomorphisms → Analysis₂.PoincareSeriesFrame → MOD → WRO → TransportDef1 → CONN
def AS_of : Prop := CHT → N5 → N6a → N6b → CORE → MON → TOP → GRM → UB → CONN → AxSchanuelForArcs
def FP_of : Prop := CHT → MOD → F6g → C2f → FPS → MON → UB → SubvarietyGenericStructure
def ZER_of : Prop := F.LevelCharacterisation → Analysis₂.PS → ClosedIffZeroSetModerateGrowth

end ShimuraZilberPink.As
