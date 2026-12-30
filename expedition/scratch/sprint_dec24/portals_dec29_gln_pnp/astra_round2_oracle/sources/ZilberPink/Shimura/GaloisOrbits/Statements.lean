import ZilberPink.Shimura.SpecialSubdomains.Algebraicity
import ZilberPink.Shimura.Structure.Statements
import ZilberPink.Shimura.Transport.Iface
import ZilberPink.Siegel.AlgebraicityStatements
import ZilberPink.MumfordTateComplexity.DescentStatements

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.GaloisOrbits
open Matrix Complex MvPolynomial ShimuraZilberPink.LieLatticeDatum
open SiegelZilberPink (Par)
open SiegelZilberPink.F (fm img)
open ShimuraZilberPink.As (Cht)

structure Mks (D : LieLatticeDatum) where
  Mark : D.MarkingRelation
  wf : ∀ σ y y' u, Mark σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ MatrixCongruentMod₂ 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → MatrixCongruentMod₂ N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      MatrixCongruentMod₂ N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ cq (cz a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  one : ∀ y ∈ D.X, ∀ y' u, Mark (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.lev 3, y' = act γ y ∧ ∀ N, 0 < N → MatrixCongruentMod₂ N (u N) γ.1
  inv : ∀ σ y y' u, Mark σ y y' u → ∃ u', Mark σ.symm y' y u' ∧ ∀ N, 0 < N → MatrixCongruentMod₂ N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', Mark σ y y' u → Mark σ' y' y'' u' → Mark (σ.trans σ') y y'' fun N => u' N * u N
  tot : ∀ M σ y y' u, 0 < M → 3 ∣ M → Mark σ y y' u → ∀ x ∈ D.X, ∃ x' v, Mark σ x x' v ∧ MatrixCongruentMod₂ M (v M) (u M)
section
variable {D D' E : LieLatticeDatum} {n n' : ℕ}
def mks (C : D.Canon) : Mks D := ⟨C.Mark, C.wf, C.one, C.inv, C.mul, fun M σ y y' u a b h x hx =>
  ((C.lin M σ y y' u a b h).choose_spec.2 x hx).1⟩
def Mks.MarkingModLevel (T : Mks D) (σ : ℂ ≃+* ℂ) (u : ℕ → SquareMatrix₁₁ D.n ℤ) (N : ℕ) (x x' : CoordVector D.n ℝ) : Prop :=
  ∃ v, T.Mark σ x x' v ∧ MatrixCongruentMod₂ N (v N) (u N)
def Mks.Into (T : Mks D) (σ : ℂ ≃+* ℂ) (u : ℕ → SquareMatrix₁₁ D.n ℤ) (B S : Set (CoordVector D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, T.MarkingModLevel σ u N x x'
def IsClosedLevelInvariant (D : LieLatticeDatum) (M : ℕ) (W : Set (CoordVector D.n ℝ)) : Prop := SiegelZilberPink.F.Closed D.X D.mods W ∧ orb (D.lev M) W = W
def Cor (T : Mks D) : Prop := ∀ M σ y y' u, 0 < M → 3 ∣ M → T.Mark σ y y' u → ∀ W, IsClosedLevelInvariant D M W → IsClosedLevelInvariant D M (img (T.MarkingModLevel σ u M) W)
structure IsProfiniteAutomorphism (D : LieLatticeDatum) (u u' : ℕ → SquareMatrix₁₁ D.n ℤ) : Prop where
  coh : ∀ N N', 0 < N' → N ∣ N' → MatrixCongruentMod₂ N (u N) (u N') ∧ MatrixCongruentMod₂ N (u' N) (u' N')
  br : ∀ N, 0 < N → ∀ a, MatrixCongruentMod₂ N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
    MatrixCongruentMod₂ N (u' N * ad D.L ℤ a) (ad D.L ℤ (u' N *ᵥ a) * u' N)
  inv : ∀ N, 0 < N → MatrixCongruentMod₂ N (u' N * u N) 1 ∧ MatrixCongruentMod₂ N (u N * u' N) 1
def IsProfiniteImage (u : ℕ → SquareMatrix₁₁ n ℤ) (a a' : CoordVector n ℚ) : Prop := ∃ (d : ℕ) (A A' : CoordVector n ℤ), 0 < d ∧ cz A = (d : ℚ) • a ∧
  cz A' = (d : ℚ) • a' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i
def IntertwinesOn (u : ℕ → SquareMatrix₁₁ n ℤ) (u₁ : ℕ → SquareMatrix₁₁ n' ℤ) (U : RationalSubspace₃ n) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N : ℕ, 0 < N → ∀ a, cz a ∈ U → ∀ i, (N : ℤ) ∣ ((u₁ N * A - B * u N) *ᵥ a) i
def kf (D : LieLatticeDatum) {R : Type} [CommRing R] (a b : CoordVector D.n R) : R := a ⬝ᵥ killingFormMatrix D.L R *ᵥ b
def IsHodgeVector (D : LieLatticeDatum) (y : CoordVector D.n ℝ) (a : CoordVector D.n ℚ) : Prop := ad D.L ℝ y *ᵥ cq a = 0
def IsLieHom (D D' : LieLatticeDatum) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
def IsEquivariantLieMapOn (D D' : LieLatticeDatum) (U : RationalSubspace₃ D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : CoordVector D.n ℝ) (y₁ : CoordVector D'.n ℝ) : Prop :=
  D.Tight U y ∧ y₁ ∈ D'.X ∧ ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
    ad D'.L ℝ y₁ *ᵥ cq (α *ᵥ x) = qr α *ᵥ (ad D.L ℝ y *ᵥ cq x)
variable (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
def pr {R : Type} (x : CoordVector D.n R) (x' : CoordVector D'.n R) : CoordVector E.n R := Sum.elim x x' ∘ e.symm
def bl {R : Type} [Zero R] (A : SquareMatrix₁₁ D.n R) (B : SquareMatrix₁₁ D'.n R) : SquareMatrix₁₁ E.n R := reindex e e (fromBlocks A 0 0 B)
def IsProductDatum : Prop := (∀ (R : Type) [CommRing R] x x', ad E.L R (pr e x x') = bl e (ad D.L R x) (ad D'.L R x')) ∧
  (∀ x x', pr e x x' ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ E.y₀ = pr e D.y₀ D'.y₀
def IsProductMarking (T : Mks D) (T' : Mks D') (P : Mks E) : Prop := ∀ σ z z' w, P.Mark σ z z' w ↔ ∃ x y u x' y' u',
  T.Mark σ x y u ∧ T'.Mark σ x' y' u' ∧ z = pr e x x' ∧ z' = pr e y y' ∧ ∀ N, 0 < N → MatrixCongruentMod₂ N (w N) (bl e (u N) (u' N))
def seg {κ κ' : Type} (θ : CoordVector D.n ℝ → κ → ℂ) (θ' : CoordVector D'.n ℝ → κ' → ℂ) (z : CoordVector E.n ℝ) (p : κ × κ') : ℂ :=
  θ (fun i => z (e (.inl i))) p.1 * θ' (fun i => z (e (.inr i))) p.2
def IsGraphOn (U : RationalSubspace₃ D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (G : RationalSubspace₃ E.n) : Prop := ∀ z, z ∈ G ↔ ∃ x ∈ U, z = pr e x (α *ᵥ x)
def Pair (T : Mks D) (T' : Mks D') : Prop :=
  ∃ (E : LieLatticeDatum) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) (P : Mks E), IsProductDatum e ∧ IsProductMarking e T T' P ∧ Cor P
end

def F3 : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 3 • y) → ∀ x, ρ x = x
def K : Prop := ∀ (D : LieLatticeDatum) u u', IsProfiniteAutomorphism D u u' → ∀ U U', Carry u U U' → Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
  (∀ V V', Carry u V V' → Carry u (U ⊓ V) (U' ⊓ V') ∧ Carry u (U ⊔ V) (U' ⊔ V')) ∧ Carry u (D.der U) (D.der U') ∧
  Carry u' (D.cen U') (D.cen U) ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → Carry u' U' U ∧
    ∀ N v N', D.IsProj U N v → D.Den U' N' → ∃ v', D.IsProj U' N v' ∧ ∀ M, 0 < M → MatrixCongruentMod₂ M (u M * v) (v' * u M))
def ProfiniteImageProperties : Prop := ∀ (D : LieLatticeDatum) u u', IsProfiniteAutomorphism D u u' → (∀ a a', IsProfiniteImage u a a' → IsProfiniteImage u' a' a ∧ (∀ c : ℚ, IsProfiniteImage u (c • a) (c • a')) ∧
    (∀ b b', IsProfiniteImage u b b' → IsProfiniteImage u (a + b) (a' + b') ∧ IsProfiniteImage u (ad D.L ℚ a *ᵥ b) (ad D.L ℚ a' *ᵥ b') ∧ kf D a b = kf D a' b' ∧
      (a = b → a' = b')) ∧ (∀ U U', Carry u U U' → a ∈ U → a' ∈ U') ∧ Link u u (ad D.L ℚ a) (ad D.L ℚ a') ∧
    ∀ A, a = cz A → ∃ A', a' = cz A' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i) ∧
  (∀ U U' : RationalSubspace₃ D.n, (∀ a ∈ U, ∃ a' ∈ U', IsProfiniteImage u a a') → Carry u U U') ∧
  (∀ a B, Link u u (ad D.L ℚ a) B → ∃ a', IsProfiniteImage u a a' ∧ B = ad D.L ℚ a') ∧
  ∀ α β (Q : Polynomial ℚ), Link u u α β → Link u u (Polynomial.aeval α Q) (Polynomial.aeval β Q)
def LinkPreservesRankAndLieHom : Prop := ∀ (D D' : LieLatticeDatum) u u' v v' α, IsProfiniteAutomorphism D u u' → IsProfiniteAutomorphism D' v v' →
  (∀ β, Link u v α β → β.rank = α.rank ∧ (IsLieHom D D' α → IsLieHom D D' β)) ∧ ∀ U U' β, IntertwinesOn u v U α β → Carry u U U' →
    (Carry u' U' U → Carry v (U.map α.mulVecLin) (U'.map β.mulVecLin) ∧ Carry v' (U'.map β.mulVecLin) (U.map α.mulVecLin)) ∧
    ∀ V, IsCompl U V → IsCompl U' V → (∀ a ∈ V, IsProfiniteImage u a a ∧ ∃ b, IsProfiniteImage v (α *ᵥ a) b) →
      ∃ β₁, Link u v α β₁ ∧ ∀ a ∈ U', β₁ *ᵥ a = β *ᵥ a
def M0 : Prop := ∀ (D : LieLatticeDatum) (T : Mks D) σ y y' u, T.Mark σ y y' u → (∃ u', IsProfiniteAutomorphism D u u' ∧ T.Mark σ.symm y' y u' ∧
    ∀ N, 0 < N → ∀ x x', T.MarkingModLevel σ u N x x' ↔ T.MarkingModLevel σ.symm u' N x' x) ∧
  (∀ γ ∈ D.lev 3, ∀ y'' u'', T.Mark σ (act γ y) y'' u'' → ∃ β ∈ D.lev 3, y'' = act β y' ∧
    ∀ N, 0 < N → MatrixCongruentMod₂ N (u'' N * γ.1) (β.1 * u N)) ∧
  (∀ γ ∈ D.lev 3, T.Mark σ y (act γ y') (fun N => γ.1 * u N) ∧ T.Mark σ (act γ y) y' fun N => u N * γ⁻¹.1) ∧
  ∀ M x x', 0 < M → 3 ∣ M → T.MarkingModLevel σ u M x x' → (∀ N, N ∣ M → T.MarkingModLevel σ u N x x') ∧
    ∀ z z', T.MarkingModLevel σ u M z z' → (z ∈ orb (D.lev M) {x} ↔ z' ∈ orb (D.lev M) {x'})

def TRc : Prop := ForAllBases₂ fun D M _ _ θ => ∀ (T : Mks D) σ y y' u, Cor T → T.Mark σ y y' u → ∀ W, SiegelZilberPink.F.Closed D.X (fm θ) W →
  SiegelZilberPink.F.Closed D.X (fm θ) (img (T.MarkingModLevel σ u M) W) ∧ (∀ x x', T.MarkingModLevel σ u M x x' → (x ∈ W ↔ x' ∈ img (T.MarkingModLevel σ u M) W)) ∧
    (SiegelZilberPink.F.Subvariety D.X (fm θ) W → SiegelZilberPink.F.Subvariety D.X (fm θ) (img (T.MarkingModLevel σ u M) W)) ∧
    SiegelZilberPink.F.chains D.X (fm θ) (img (T.MarkingModLevel σ u M) W) = SiegelZilberPink.F.chains D.X (fm θ) W
def C1 : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon), Cor (mks C)
def C4 : Prop := ∀ (D : LieLatticeDatum) (T : Mks D) σ x' x u U y B, Cor T → T.Mark σ x' x u → D.Nor U y → x' ∈ B → B ⊆ D.X → D.Irr B →
  (∀ b ∈ B, ∃ z ∈ orb (D.lev 3) (D.ws U y), T.MarkingModLevel σ u 3 b z) →
    ∃ γ ∈ D.lev 3, x ∈ act γ '' D.ws U y ∧ T.Into σ u B (act γ '' D.ws U y)
def C5 : Prop := ∀ (D : LieLatticeDatum) (T : Mks D) σ x' x u U U' B, T.Mark σ x' x u → D.Tight U x → D.Gen (D.ws U x) x →
  x' ∈ B → T.Into σ u B (D.ws U x) → D.Tight U' x' → D.Mono B U' → Carry u U' U
def C6 : Prop := ∀ (D : LieLatticeDatum) (T : Mks D) σ y' y u₀ U y₀, Cor T → T.Mark σ y' y u₀ → D.Tight U y₀ → ∃ U' x' x u,
  D.Tight U' x' ∧ D.Gen (D.ws U y₀) x ∧ T.Mark σ x' x u ∧ Carry u U' U ∧
    img (flip (T.MarkingModLevel σ u₀ 3)) (orb (D.lev 3) (D.ws U y₀)) ⊆ orb (D.lev 3) (D.ws U' x')
def MarkingConjugateTightSubspace : Prop := ∀ (D : LieLatticeDatum) (T : Mks D) σ y y' u U, Cor T → T.Mark σ y y' u → D.Tight U y → ∃ U', D.Tight U' y' ∧
  Carry u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.md U' y' = D.md U y ∧
    ∀ x ∈ D.ws U y, ∃ x' ∈ D.ws U' y', ∃ v, T.Mark σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.lev 3,
      act γ '' D.ws U' y' = D.ws U' y' ∧ MatrixCongruentMod₂ N (v N) (γ.1 * u N)

def ExistsProductDatum : Prop := ∀ D D' : LieLatticeDatum, ∃ (E : LieLatticeDatum) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n), IsProductDatum e
def OnP (P : ∀ D D' E : LieLatticeDatum, (Fin D.n ⊕ Fin D'.n ≃ Fin E.n) → Prop) : Prop := ∀ D D' E e, IsProductDatum e → P D D' E e
def LevelProductDecomposition : Prop := OnP fun D D' E e => (∀ M γ, 3 ∣ M → (γ ∈ E.lev M ↔ ∃ a ∈ D.lev M, ∃ b ∈ D'.lev M, γ.1 = bl e a.1 b.1)) ∧
  (∀ (a : IntegralGL₃ D.n) (b : IntegralGL₃ D'.n), ∃ γ : IntegralGL₃ E.n, γ.1 = bl e a.1 b.1) ∧ ∀ x ∈ D.X, ∀ x' ∈ D'.X,
    E.co E.y₀ (pr e x x') = pr e (D.co D.y₀ x) (D'.co D'.y₀ x') ∧ ∀ g g', E.canonicalAutomorphyFactor (bl e g g') (pr e x x') = D.canonicalAutomorphyFactor g x * D'.canonicalAutomorphyFactor g' x'
def ExistsProductMarking : Prop := OnP fun D D' E e => ∀ (T : Mks D) (T' : Mks D'), ∃ P : Mks E, IsProductMarking e T T' P
def KunnethProductForms : Prop := OnP fun D D' E e => ∀ (M : ℕ) (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : CoordVector D.n ℝ → κ → ℂ) 𝒯
  (θ' : CoordVector D'.n ℝ → κ' → ℂ) 𝒯', 0 < M → 3 ∣ M → D.Base M θ 𝒯 → D'.Base M θ' 𝒯' → ∀ W, IsClosedLevelInvariant E M W ↔ SiegelZilberPink.F.Closed E.X (fm (seg e θ θ')) W
def CanonicalMarkingsPair : Prop := ∀ (D D' : LieLatticeDatum) (C : D.Canon) (C' : D'.Canon), Pair (mks C) (mks C')
def WeaklySpecialExponential : Prop := ∀ (D : LieLatticeDatum) U y, D.Nor U y → ∀ x, x ∈ D.ws U y ↔ ∃ Y ∈ rs U, x = NormedSpace.exp (ad D.L ℝ Y) *ᵥ y
def EquivariantLieMapPreservesDomain : Prop := ∀ (D D' : LieLatticeDatum) U α y y₁, IsEquivariantLieMapOn D D' U α y y₁ → ∀ x ∈ D.ws U y, y₁ + qr α *ᵥ (x - y) ∈ D'.X
def GraphSubspaceExists : Prop := OnP fun D D' E e => (∀ U α, ∃ G, IsGraphOn e U α G) ∧
  (∀ G : RationalSubspace₃ E.n, (∀ x', pr e 0 x' ∈ G → x' = 0) → ∃ U α, IsGraphOn e U α G) ∧ ∀ U α G, IsGraphOn e U α G →
    Module.finrank ℚ G = Module.finrank ℚ U ∧ (∀ x x', pr e x x' ∈ rs G ↔ x ∈ rs U ∧ x' = qr α *ᵥ x) ∧
    ∀ y y₁, E.Tight G (pr e y y₁) ↔ IsEquivariantLieMapOn D D' U α y y₁
def GraphConjugation : Prop := ∀ (D D' : LieLatticeDatum) (T : Mks D) (T' : Mks D') σ U α y y' u y₁ y₁' v, Pair T T' → IsEquivariantLieMapOn D D' U α y y₁ →
  T.Mark σ y y' u → T'.Mark σ y₁ y₁' v → ∃ U' β, IsEquivariantLieMapOn D D' U' β y' y₁' ∧ Carry u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ IntertwinesOn u v U α β ∧ ∀ N, 0 < N → ∀ x ∈ D.ws U y, ∃ x' ∈ D.ws U' y',
      T.MarkingModLevel σ u N x x' ∧ T'.MarkingModLevel σ v N (y₁ + qr α *ᵥ (x - y)) (y₁' + qr β *ᵥ (x' - y'))
def NoncompactSplitting : Prop := ∀ D : LieLatticeDatum, (∃ U, IsCompl U (D.cen U) ∧ (∀ a, a ∈ D.cen U ↔ ∀ x ∈ D.X, IsHodgeVector D x a) ∧
    ∀ y ∈ D.X, D.Tight U y ∧ y ∈ rs U ∧ ∀ V, D.Tight V y → V ≤ U) ∧ ∀ y ∈ D.X, (∀ a, a ∈ D.cen (D.mt y) ↔ IsHodgeVector D y a) ∧
  (∀ z, ad D.L ℝ y *ᵥ z = 0 → 0 ≤ kf D z z → z = 0) ∧ ∀ U, D.der U = U → ∀ a ∈ rs U, ∀ z ∈ rs (D.cen U), kf D a z = 0
def IsoLevelCommensurability : Prop := ∀ (D D' : LieLatticeDatum) β, D.Iso D' β → (qr β).mulVec '' D.X = D'.X ∧ ∀ M, 0 < M → ∃ M', 0 < M' ∧ M ∣ M' ∧
  ∀ γ ∈ D.lev M', ∃ γ' ∈ D'.lev M, gq γ' * β = β * gq γ
def Unif {D D' : LieLatticeDatum} (T : Mks D) (T' : Mks D') (σ : ℂ ≃+* ℂ) (u : ℕ → SquareMatrix₁₁ D.n ℤ) (v : ℕ → SquareMatrix₁₁ D'.n ℤ)
    (α β : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  ∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ x x', T.MarkingModLevel σ u M' x x' → T'.MarkingModLevel σ v M (qr α *ᵥ x) (qr β *ᵥ x')
def PairedMarkingIsoCompatibility : Prop := ∀ (D D' : LieLatticeDatum) (T : Mks D) (T' : Mks D') σ α y y' y'' u v, Pair T T' → D.Iso D' α → T.Mark σ y y' u →
  T'.Mark σ (qr α *ᵥ y) y'' v → ∃ β, D.Iso D' β ∧ Link u v α β ∧ y'' = qr β *ᵥ y' ∧ Unif T T' σ u v α β

def ExistsInterpolatingPolynomial : Prop := ∀ f : Polynomial ℚ, f ≠ 0 → ∃ P : Polynomial ℚ, Set.InjOn (Polynomial.aeval · P) (f.rootSet ℂ) ∧
  ∀ a ∈ f.rootSet ℂ, Polynomial.aeval a P ≠ 0 ∧ ∀ b ∈ f.rootSet ℂ, a + b ∈ f.rootSet ℂ →
    Polynomial.aeval (a + b) P = Polynomial.aeval a P * Polynomial.aeval b P
def ExistsPolynomialInAdjoint : Prop := ∀ (D : LieLatticeDatum), ∀ y ∈ D.X, ∀ a, IsHodgeVector D y a → ∃ (α : SquareMatrix₁₁ D.n ℚ) (Q : Polynomial ℚ), D.Iso D α ∧ qr α *ᵥ y = y ∧
  Q.eval 1 = 0 ∧ ad D.L ℚ a = Polynomial.aeval α Q
def HodgeVectorTransport : Prop := ∀ (D : LieLatticeDatum) (T : Mks D) σ y y' u a, Pair T T → T.Mark σ y y' u → IsHodgeVector D y a → ∃ a', IsHodgeVector D y' a' ∧ IsProfiniteImage u a a'
def wr {D : LieLatticeDatum} (c : Cht D) (f : Fin (c.N + 1) → CoordVector D.n ℝ → ℂ) (y : CoordVector D.n ℝ) : ℂ := (Matrix.of fun i => Fin.cons (f i y)
  fun p => fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def WronskianNeZero : Prop := ForAllBases₂ fun D _ κ _ θ => ∀ c : Cht D, ∀ y ∈ D.X, c.N = D.md ⊤ y ∧
  ∃ I : Fin (c.N + 1) → κ, wr c (fun i x => θ x (I i)) y ≠ 0
def WronskianConjugation : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) (c : Cht D) σ y y' u (M w : ℕ) (ι : Type) (F F' : ι → CoordVector D.n ℝ → ℂ), 0 < M →
  3 ∣ M → C.Mark σ y y' u → (∀ i, D.IsAutomorphicFormOfLevel M w (F i) ∧ D.IsAutomorphicFormOfLevel M w (F' i)) →
  (∀ x x', C.CanonicalMarkingModLevel σ u M x x' → Par (fun i => σ (F i x)) fun i => F' i x') → ∀ I J : Fin (c.N + 1) → ι,
    σ (wr c (F ∘ I) y) * wr c (F' ∘ J) y' = σ (wr c (F ∘ J) y) * wr c (F' ∘ I) y'
def SL : Prop := ∀ (D : LieLatticeDatum) α, D.Iso D α → (∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ k f, D.IsAutomorphicFormOfLevel M k f →
    D.IsAutomorphicFormOfLevel M' k fun x => f (qr α *ᵥ x) / D.canonicalAutomorphyFactor (α.map (Rat.cast : ℚ → ℂ)) x ^ k) ∧ ∀ c : Cht D, ∀ y ∈ D.X,
  D.canonicalAutomorphyFactor (α.map (Rat.cast : ℚ → ℂ)) y ≠ 0 ∧ AnalyticAt ℂ (fun v => c.cd (qr α *ᵥ c.pt v)) (c.cd y) ∧ (qr α *ᵥ y = y →
    ∑ p, fderiv ℂ (fun v => c.cd (qr α *ᵥ c.pt v)) (c.cd y) (Pi.single p 1) p = (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace)
def TangentCompatibility : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) σ α β y y' u, D.Iso D α → D.Iso D β → qr α *ᵥ y = y → qr β *ᵥ y' = y' →
  C.Mark σ y y' u → Unif (mks C) (mks C) σ u u α β →
    σ (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace = (β.map (Rat.cast : ℚ → ℂ) * D.pm y').trace
def HodgeVectorReciprocity : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) σ y y' u a a', C.Mark σ y y' u → IsHodgeVector D y a → IsProfiniteImage u a a' →
  σ (I * (kf D y (cq a) : ℝ)) = I * (kf D y' (cq a') : ℝ)
def C9_of : Prop := M0 → K → ProfiniteImageProperties → NoncompactSplitting → CanonicalMarkingsPair → HodgeVectorTransport → HodgeVectorReciprocity → F.C9
def ConjugateOfParts : Prop := F.L5 → F.L9 → F.ExistsTightSubspace → F.AdmissibleSubspaceDimension → F.CMPointsCountableDense → F.C2 → M0 → K → C1 → MarkingConjugateTightSubspace → F.C9 → ConjugateSpecialSubvariety
def MarkingFunctorialityImplication : Prop := F.ExistsTightSubspace → M0 → K → ProfiniteImageProperties → LinkPreservesRankAndLieHom → NoncompactSplitting → EquivariantLieMapPreservesDomain → CanonicalMarkingsPair → GraphConjugation → HodgeVectorTransport → HodgeVectorReciprocity → MarkingFunctoriality
def SelfMarkingFixesHodgeVectorsImplication : Prop := F3 → M0 → ProfiniteImageProperties → NoncompactSplitting → CanonicalMarkingsPair → HodgeVectorTransport → SelfMarkingFixesHodgeVectors
def MarkingPreservesTightSubspace : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) σ y u U, C.Mark σ y y u → D.Tight U y → Carry u U U
def MarkingOnCentroid : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) σ y y' u, C.Mark σ y y' u → ∀ z : SquareMatrix₁₁ D.n ℤ,
  (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) → ∀ N, 0 < N → MatrixCongruentMod₂ N (u N * z) (z * u N)
def SpecImplication : Prop := SiegelZilberPink.F.ComplexAutOfAlgIndependent → SiegelZilberPink.F.K3 → F.LevelCharacterisation → F.AdmissibleSubspaceDimension → F.WeaklySpecialIsoInvariance → F.CMPointsCountableDense → F.FiniteBoundedDenominatorSubspaces → F.T0s → ShimuraVarietyStructure.HolomorphyOnDomain → ReductionTheory₂ → WeaklySpecialAlgebraic₂ → ConjugateSpecialSubvariety → SpecialProperty
def LeafAlgebraic : Prop := OnP fun D D' E e => ∀ (C : D.Canon) (C' : D'.Canon) M U α G y y₁, 0 < M → 3 ∣ M → IsEquivariantLieMapOn D D' U α y y₁ →
  IsGraphOn e U α G → SiegelZilberPink.F.Subvariety E.X (fm (seg e (C.θ M) (C'.θ M))) (orb (E.lev M) (E.ws G (pr e y y₁))) ∧ (D.IsComplexMultiplicationPoint₂ y → D'.IsComplexMultiplicationPoint₂ y₁ →
    SiegelZilberPink.F.DefOver (seg e (C.θ M) (C'.θ M)) SiegelZilberPink.F.Qb (orb (E.lev M) (E.ws G (pr e y y₁))))

def Spn {n : ℕ} (U : RationalSubspace₃ n) (X : ℕ) : Prop := U ≤ Submodule.span ℚ {x ∈ U | ∃ a, x = cz a ∧ ∀ i, |a i| ≤ X}
def lieTransporter (D : LieLatticeDatum) (U V : RationalSubspace₃ D.n) : RationalSubspace₃ D.n := ⨅ x ∈ U, V.comap (ad D.L ℚ x).mulVecLin
def Pin (D : LieLatticeDatum) (U : RationalSubspace₃ D.n) (t : CoordVector D.n ℤ) (y : CoordVector D.n ℝ) : Prop := cz t ∈ U ∧ ∀ a ∈ U, ad D.L ℚ a *ᵥ cz t = 0 → IsHodgeVector D y a
def ExistsIntegralKillingNormBound : Prop := ∀ D : LieLatticeDatum, ∃ t : CoordVector D.n ℤ, ∀ x ∈ D.X, ‖x‖ ≤ -kf D (cq (cz t)) x
def T1 : Prop := ∀ (D : LieLatticeDatum) t U y N v, (∀ x ∈ D.X, ‖x‖ ≤ -kf D (cq (cz t)) x) → D.Nor U y → D.IsProj U N v →
  ∃ y₁ ∈ D.ws U y, Pin D U (v *ᵥ t) y₁
def RationalSubspaceSizeBound : Prop := ∀ D : LieLatticeDatum, ∃ c : ℕ, ∀ U X, Spn U X → (∀ y, D.Nor U y → ∃ N ≤ (X + 2) ^ c, D.Den U N) ∧
  ∀ V, Spn V X → Spn (U ⊓ V) ((X + 2) ^ c) ∧ Spn (lieTransporter D U V) ((X + 2) ^ c)
def ReducedIntegralMatrixBound : Prop := ∀ (D : LieLatticeDatum) P P' (c : ℝ), 0 < c → ∃ C : ℝ, ∀ x x' (A B : SquareMatrix₁₁ D.n ℤ) (ν : ℝ), D.Red P c x → D.Red P' c x' →
  (SiegelZilberPink.intMatrixToReal A)ᵀ * D.maj x' = D.maj x * SiegelZilberPink.intMatrixToReal B → 0 < ν → (B * A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def T2 : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) σ y u U t y₁, C.Mark σ y y u → D.Tight U y → y₁ ∈ D.ws U y → Pin D U t y₁ →
  ∃ t' x v, x ∈ D.ws U y ∧ C.Mark σ y₁ x v ∧ Pin D U t' x ∧ kf D t' t' = kf D t t
def T3 : Prop := ∀ (D : LieLatticeDatum) P P' (c : ℝ), 0 < c → ∃ k : ℕ, ∀ y U (X Y : ℕ), D.Red P c y → D.Tight U y → D.Den U X →
  ∃ S : Finset (CoordVector D.n ℝ), S.card ≤ (X + Y + 2) ^ k ∧ ∀ t, ∀ x ∈ D.ws U y, ∀ γ ∈ D.lev 3, Pin D U t x → |kf D t t| ≤ Y →
    D.Red P' c (act γ x) → act γ x ∈ S
def T4 : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) k y, C.IsPointDefinedOver k y → (∀ γ ∈ D.lev 3, C.IsPointDefinedOver k (act γ y)) ∧
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ u, C.Mark σ y y u) ∧ ∀ x (S : Finset (CoordVector D.n ℝ)),
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ x' ∈ S, ∃ v, C.Mark σ x x' v) →
      ∃ k₁, C.IsPointDefinedOver k₁ x ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * S.card
def T5 : Prop := ∀ D : LieLatticeDatum, (∀ U t y x, D.Tight U y → U ≤ D.mt y → U ≠ ⊥ → x ∈ D.ws U y → Pin D U t x → D.mt x < D.mt y) ∧
  ∀ y ∈ D.X, (∃ N, D.HasPointComplexity y N) ∧ ∀ N, D.HasPointComplexity y N → (∀ γ ∈ D.lev 3, D.HasPointComplexity (act γ y) N) ∧
    ∃ U, D.Adm U y ∧ D.md U y = D.sd y ∧ D.Den U N
def T6 : Prop := ∀ D : LieLatticeDatum, ∃ k : ℕ, ∀ U y x X N₁, D.Nor U y → U ≤ D.mt y → x ∈ D.ws U y → D.Den U X → D.HasPointComplexity x N₁ →
  ∃ N, D.HasPointComplexity y N ∧ N ≤ (X + N₁ + 2) ^ k
def PointOfTightSubspaceReduction : Prop := ReductionTheory₂ → BoundedIntegralMatrixOfReduced → F.LevelCharacterisation → F.WeaklySpecialIsoInvariance → M0 → ExistsIntegralKillingNormBound → T1 → T2 → T3 → T4 → T5 → T6 → ∀ S, ExistsPointOfTightSubspace S
def ComplexityBoundReduction : Prop := SiegelZilberPink.MumfordTateComplexityBound.G9 → F.T0s → T5 → ComplexityBoundOfHeightBound

def Sgl {g : ℕ} (D : LieLatticeDatum) (ρ : CoordVector D.n ℚ →ₗ[ℚ] SiegelZilberPink.Mat g ℚ) (π : SiegelZilberPink.Pt g → CoordVector D.n ℝ) : Prop := Function.Injective ρ ∧
  (∀ A, SiegelZilberPink.IsSymplecticLie A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = cz b) ↔ ∃ B, ρ a = SiegelZilberPink.toQ B) ∧
  (∀ x x', ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ Set.BijOn π (SiegelZilberPink.siegel g) D.X ∧
  ∀ τ ∈ SiegelZilberPink.siegel g, SiegelZilberPink.cx τ = (2 : ℝ) • ∑ i, π τ i • SiegelZilberPink.toR (ρ (Pi.single i 1))
def ForallSiegelData₂ (P : ∀ (g : ℕ) (D : LieLatticeDatum), (CoordVector D.n ℚ →ₗ[ℚ] SiegelZilberPink.Mat g ℚ) → (SiegelZilberPink.Pt g → CoordVector D.n ℝ) → Prop) : Prop :=
  ∀ g D ρ π, Sgl D ρ π → P g D ρ π
def ExistsSiegelDatum : Prop := ∀ g, ∃ (D : LieLatticeDatum) (ρ : CoordVector D.n ℚ →ₗ[ℚ] SiegelZilberPink.Mat g ℚ), ∃ π, Sgl D ρ π
def SiegelAutomorphismSymplectic : Prop := ForallSiegelData₂ fun g D ρ _ => ∀ γ, IsAut D.L D.y₀ γ → ∃ β : SiegelZilberPink.Sp g, ∀ a, ρ (gq γ *ᵥ a) * SiegelZilberPink.toQ β.1 = SiegelZilberPink.toQ β.1 * ρ a
def IsSiegelMarking {g : ℕ} {D : LieLatticeDatum} (ρ : CoordVector D.n ℚ →ₗ[ℚ] SiegelZilberPink.Mat g ℚ) (π : SiegelZilberPink.Pt g → CoordVector D.n ℝ) (T : Mks D) : Prop := ∀ σ x x' u,
  T.Mark σ x x' u ↔ MatrixCongruentMod₂ 3 (u 3) 1 ∧ ∃ τ τ' v, ∃ β : SiegelZilberPink.Sp g, SiegelZilberPink.Mark σ τ τ' v ∧ x = π τ ∧ x' = π (SiegelZilberPink.act β.1 τ') ∧
    ∀ N, 0 < N → ∀ a A B, SiegelZilberPink.toQ A = ρ (cz a) → SiegelZilberPink.toQ B = ρ (cz (u N *ᵥ a)) → SiegelZilberPink.Cong N (β.1 * v N * A) (B * (β.1 * v N))
def ExistsSiegelMarking : Prop := ForallSiegelData₂ fun _ D ρ π => ∃ T : Mks D, IsSiegelMarking ρ π T ∧ ∀ σ τ τ' v, SiegelZilberPink.Mark σ τ τ' v → SiegelZilberPink.Cong 3 (v 3) 1 →
  ∃ u, T.Mark σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, SiegelZilberPink.toQ A = ρ (cz a) → SiegelZilberPink.toQ B = ρ (cz (u N *ᵥ a)) →
    SiegelZilberPink.Cong N (v N * A) (B * v N)
structure IsWeakFormBasis (D : LieLatticeDatum) (M M' k : ℕ) {κ : Type} [Fintype κ] (θ : CoordVector D.n ℝ → κ → ℂ) : Prop where
  fm : 0 < k ∧ 0 < M' ∧ 3 ∣ M ∧ M ∣ M' ∧ ∀ i, D.IsAutomorphicFormOfLevel M' k fun y => θ y i
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, Par (θ y) (θ y') → y' ∈ orb (D.lev M) {y}
  weakBasisImmersion : ∀ y, D.Arc y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  existsHomogeneousEvalNeZero : ∀ x ∈ D.X, ∃ (j : ℕ) (h : MvPolynomial κ ℂ), 0 < j ∧ h.IsHomogeneous j ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ orb (D.lev M') K
def WronskianProperty : Prop := ∀ (D : LieLatticeDatum) M M' k (κ : Type) [Fintype κ] (θ : CoordVector D.n ℝ → κ → ℂ), IsWeakFormBasis D M M' k θ →
  ∀ W, IsClosedLevelInvariant D M W → SiegelZilberPink.F.Closed D.X (fm θ) W
def WeakFormBasisProduct : Prop := OnP fun D D' E e => ∀ M M' k k' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : CoordVector D.n ℝ → κ → ℂ)
  (θ' : CoordVector D'.n ℝ → κ' → ℂ), IsWeakFormBasis D M M' k θ → IsWeakFormBasis D' M M' k' θ' → IsWeakFormBasis E M M' (k * k')
    (seg e (fun x (I : Fin k' → κ) => ∏ j, θ x (I j)) fun x (I : Fin k → κ') => ∏ j, θ' x (I j))
def SiegelWeakFormBasis : Prop := ForallSiegelData₂ fun _ D ρ π => ∀ T, IsSiegelMarking ρ π T → ∀ M, 0 < M → 3 ∣ M → ∃ (M' k r : ℕ) (θ : CoordVector D.n ℝ → Fin r → ℂ),
  IsWeakFormBasis D M M' k θ ∧ ∀ σ y y' u, T.Mark σ y y' u → ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x x', T.MarkingModLevel σ u M' x x' → Par (fun i => σ (θ x i)) (A *ᵥ θ x')
def PS : Prop := ForallSiegelData₂ fun _ _ ρ π => ∀ T, IsSiegelMarking ρ π T → ∀ (D : LieLatticeDatum) (C : D.Canon), Pair (mks C) T
def MarkingRigidityImplication : Prop := M0 → K → LinkPreservesRankAndLieHom → GraphConjugation → ExistsSiegelDatum → ExistsSiegelMarking → PS → MarkingRigidity
end ShimuraZilberPink.GaloisOrbits
