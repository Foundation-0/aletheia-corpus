import ZilberPink.Shimura.Reduction
import ZilberPink.Siegel.ModularFormStatements

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink
open Matrix Complex MvPolynomial
open SiegelZilberPink (Par Lev RkLe ent ex)
open LieLatticeDatum

def gq {n : ℕ} (γ : IntegralGL₃ n) : SquareMatrix₁₁ n ℚ := γ.1.map (Int.cast : ℤ → ℚ)
def cs {n : ℕ} (U : RationalSubspace₃ n) : Submodule ℂ (CoordVector n ℂ) := Submodule.span ℂ ((fun x => cc (cq x)) '' (U : Set (CoordVector n ℚ)))
def qr {n n' : ℕ} (α : Matrix (Fin n') (Fin n) ℚ) : Matrix (Fin n') (Fin n) ℝ := α.map (Rat.cast : ℚ → ℝ)
namespace LieLatticeDatum
variable (D : LieLatticeDatum)
def cen (U : RationalSubspace₃ D.n) : RationalSubspace₃ D.n := ⨅ x ∈ U, LinearMap.ker (ad D.L ℚ x).mulVecLin
def der (U : RationalSubspace₃ D.n) : RationalSubspace₃ D.n := Submodule.span ℚ {z | ∃ x ∈ U, ∃ x' ∈ U, z = ad D.L ℚ x *ᵥ x'}
def slice (U : RationalSubspace₃ D.n) (y : CoordVector D.n ℝ) : Submodule ℂ (CoordVector D.n ℂ) := cs U ⊓ LinearMap.range (D.pm y).mulVecLin
def IsProj (U : RationalSubspace₃ D.n) (N : ℕ) (v : SquareMatrix₁₁ D.n ℤ) : Prop := 0 < N ∧ ∀ a, cz (v *ᵥ a) ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • cz a - cz (v *ᵥ a)) ⬝ᵥ killingFormMatrix D.L ℚ *ᵥ x = 0
def IsComplexMultiplicationPoint₂ (y : CoordVector D.n ℝ) : Prop := y ∈ D.X ∧ D.der (D.mt y) = ⊥
def meets (S K : Set (CoordVector D.n ℝ)) : Set (Set (CoordVector D.n ℝ)) :=
  {Y | (∃ γ, IsAut D.L D.y₀ γ ∧ Y = act γ '' S) ∧ (Y ∩ K).Nonempty}
def Gen (S : Set (CoordVector D.n ℝ)) (x : CoordVector D.n ℝ) : Prop := x ∈ S ∧ ∀ γ ∈ D.lev 3, act γ x ∈ S → act γ '' S = S
def Irr (B : Set (CoordVector D.n ℝ)) : Prop :=
  ∀ f f', D.Hol f → D.Hol f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0
def Mono (B : Set (CoordVector D.n ℝ)) (U : RationalSubspace₃ D.n) : Prop := ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → IntegralGL₃ D.n),
  (∀ i, γ i ∈ D.lev 3 ∧ ∀ y ∈ B, act (γ i) y ∈ B) ∧ ad D.L ℚ x = ∑ i, c i • (gq (γ i) - 1)
variable {D} (C : D.Canon)
def Canon.CanonicalMarkingModLevel (σ : ℂ ≃+* ℂ) (u : ℕ → SquareMatrix₁₁ D.n ℤ) (N : ℕ) (x x' : CoordVector D.n ℝ) : Prop := ∃ v, C.Mark σ x x' v ∧ MatrixCongruentMod₂ N (v N) (u N)
def Canon.Into (σ : ℂ ≃+* ℂ) (u : ℕ → SquareMatrix₁₁ D.n ℤ) (B S : Set (CoordVector D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, C.CanonicalMarkingModLevel σ u N x x'
end LieLatticeDatum
namespace F
def LevelCharacterisation : Prop := ∀ (D : LieLatticeDatum) (M : ℕ), (∀ γ, γ ∈ D.lev M ↔ IsAut D.L D.y₀ γ ∧ MatrixCongruentMod₂ M γ.1 1) ∧
  ∀ γ, IsAut D.L D.y₀ γ → D.Iso D (gq γ)
def L5 : Prop := ∀ (D : LieLatticeDatum) U y, D.Nor U y → (∃ N, D.Den U N) ∧ (∀ N, D.Den U N ↔ ∃ v, D.IsProj U N v) ∧
  (∃ a ∈ rs U, y - a ∈ rs (D.cen U)) ∧ D.Nor (D.cen U) y ∧ D.Adm (D.mt y) y ∧
  (∀ x ∈ D.X, x ∈ D.ws U y ↔ D.co y x ∈ D.slice U y) ∧ Module.finrank ℂ (D.slice U y) = D.md U y ∧ D.Irr (D.ws U y) ∧
  ∀ N v, D.IsProj U N v → ∀ x ∈ D.X, D.Keeps (v.map (Int.cast : ℤ → ℂ)) x ↔ D.Nor U x
def L9 : Prop := ∀ (D : LieLatticeDatum) U y, D.Nor U y → (∀ x ∈ D.ws U y, D.Nor U x ∧ D.md U x = D.md U y) ∧
  (∀ U', D.Nor U' y → D.ws U y ⊆ D.ws U' y → D.md U y ≤ D.md U' y ∧ (D.md U' y ≤ D.md U y → D.ws U y = D.ws U' y)) ∧
  ∀ (O : Set (CoordVector D.n ℝ)) (𝒳 : Set (Set (CoordVector D.n ℝ))), IsOpen O → y ∈ O → 𝒳.Finite →
    (∀ S ∈ 𝒳, ∃ U' y', D.Nor U' y' ∧ S = D.ws U' y') → O ∩ D.ws U y ⊆ ⋃₀ 𝒳 → ∃ S ∈ 𝒳, D.ws U y ⊆ S
def ExistsTightSubspace : Prop := ∀ (D : LieLatticeDatum) U y, (D.Nor U y → ∃ U₀ ≤ U, D.Tight U₀ y ∧ D.ws U₀ y = D.ws U y) ∧
  (D.Tight U y → (∀ x ∈ D.ws U y, D.Tight U x) ∧ D.der U = U ∧
    ∀ U' y', D.Nor U' y' → D.ws U y ⊆ D.ws U' y' → U ≤ U')
def AdmissibleSubspaceDimension : Prop := ∀ (D : LieLatticeDatum) U y, (D.Adm U y → (∀ x, x ∈ D.ws U y → D.Adm U x) ∧ D.sd y ≤ D.md U y ∧
    ∀ x, D.Nor U x → D.md U x = D.md U y → x ∈ D.ws U y) ∧
  (D.Nor U y → D.Adm (U ⊔ D.mt y) y ∧
    D.md (U ⊔ D.mt y) y + Module.finrank ℂ ↥(D.slice U y ⊓ D.slice (D.mt y) y) = D.sd y + D.md U y)
def WeaklySpecialIsoInvariance : Prop := ∀ (D D' : LieLatticeDatum) α U y, D.Iso D' α → D.Nor U y → D'.Nor (U.map α.mulVecLin) (qr α *ᵥ y) ∧
  (qr α).mulVec '' D.ws U y = D'.ws (U.map α.mulVecLin) (qr α *ᵥ y) ∧
  D'.md (U.map α.mulVecLin) (qr α *ᵥ y) = D.md U y ∧ D'.mt (qr α *ᵥ y) = (D.mt y).map α.mulVecLin ∧
  (D.Tight U y → D'.Tight (U.map α.mulVecLin) (qr α *ᵥ y))
def CMPointsCountableDense : Prop := ∀ D : LieLatticeDatum, {y | D.IsComplexMultiplicationPoint₂ y}.Countable ∧ (∀ y ∈ D.X, D.IsComplexMultiplicationPoint₂ y ↔ D.sd y = 0) ∧
  ∀ U y, D.Adm U y → y ∈ closure {x ∈ D.ws U y | D.IsComplexMultiplicationPoint₂ x}
def FiniteBoundedDenominatorSubspaces : Prop := ∀ (D : LieLatticeDatum) P (c : ℝ) N, 0 < c → {U | D.Den U N ∧ ∃ y, D.Red P c y ∧ D.Nor U y}.Finite
def FiniteMeetsReducedSet : Prop := ∀ (D : LieLatticeDatum) P (c : ℝ) U y, 0 < c → D.Nor U y → (D.meets (D.ws U y) {x | D.Red P c x}).Finite
def FiniteMeetsCompact : Prop := ∀ (D : LieLatticeDatum) U y, D.Nor U y → (∀ K ⊆ D.X, IsCompact K → (D.meets (D.ws U y) K).Finite) ∧
  ∀ M U' y', D.Nor U' y' → D.ws U' y' ⊆ orb (D.lev M) (D.ws U y) → ∃ γ ∈ D.lev M, D.ws U' y' ⊆ act γ '' D.ws U y
def ExistsGenericPointInOpen : Prop := ∀ (D : LieLatticeDatum) U y (O : Set (CoordVector D.n ℝ)), D.Nor U y → IsOpen O → (O ∩ D.ws U y).Nonempty →
  ∃ x ∈ O, D.Gen (D.ws U y) x
def C0 : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) σ y y' u, C.Mark σ y y' u → ∀ γ ∈ D.lev 3, ∀ y'' u'',
  C.Mark σ (act γ y) y'' u'' → ∃ β ∈ D.lev 3, y'' = act β y' ∧ ∀ N, 0 < N → MatrixCongruentMod₂ N (u'' N * γ.1) (β.1 * u N)
def C1 : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) σ y y' u M, C.Mark σ y y' u → 0 < M → 3 ∣ M →
  SiegelZilberPink.F.ZeroSetCorrespondence D.X (SiegelZilberPink.F.fm (C.θ M)) (C.CanonicalMarkingModLevel σ u M)
def C2 : Prop := ∀ (D : LieLatticeDatum) U y, ∀ β ∈ D.lev 3, D.Tight U y → act β '' D.ws U y = D.ws U y →
  U.map (gq β).mulVecLin = U ∧ ∀ z ∈ D.cen U, gq β *ᵥ z = z
def C3 : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) σ y y' u U U', C.Mark σ y y' u → Carry u U U' →
  Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧ (∀ U'', Carry u U U'' → Carry u U (U' ⊓ U'')) ∧
  Carry u (D.der U) (D.der U') ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → Carry u (D.cen U) (D.cen U'))
def C4 : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) σ x' x u U y B, C.Mark σ x' x u → D.Nor U y → x' ∈ B → B ⊆ D.X → D.Irr B →
  (∀ b ∈ B, ∃ z ∈ orb (D.lev 3) (D.ws U y), C.CanonicalMarkingModLevel σ u 3 b z) →
    ∃ γ ∈ D.lev 3, x ∈ act γ '' D.ws U y ∧ C.Into σ u B (act γ '' D.ws U y)
def C5 : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) σ x' x u U U' B, C.Mark σ x' x u → D.Tight U x → D.Gen (D.ws U x) x →
  x' ∈ B → C.Into σ u B (D.ws U x) → D.Tight U' x' → D.Mono B U' → Carry u U' U
def ConjugateTightSubspace : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) σ y y' u U, C.Mark σ y y' u → D.Tight U y → ∃ U', D.Tight U' y' ∧
  Carry u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.md U' y' = D.md U y ∧ C.Into σ u (D.ws U y) (D.ws U' y')
def ProductDatumModels : Prop := ∀ (D D' : LieLatticeDatum), ∃ (E : LieLatticeDatum) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n),
  (∀ (R : Type) [CommRing R] x x', ad E.L R (Sum.elim x x' ∘ e.symm) =
    reindex e e (fromBlocks (ad D.L R x) 0 0 (ad D'.L R x'))) ∧
  (∀ x x', Sum.elim x x' ∘ e.symm ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ ∀ (C : D.Canon) (C' : D'.Canon), ∃ P : E.Canon,
    ∀ σ x y u x' y' u', C.Mark σ x y u → C'.Mark σ x' y' u' → P.Mark σ (Sum.elim x x' ∘ e.symm)
      (Sum.elim y y' ∘ e.symm) fun N => reindex e e (fromBlocks (u N) 0 0 (u' N))
def MarkingIsoFunctoriality : Prop := ∀ (D D' : LieLatticeDatum) (C : D.Canon) (C' : D'.Canon) σ α y y' y'' u u'', D.Iso D' α → C.Mark σ y y' u →
  C'.Mark σ (qr α *ᵥ y) y'' u'' → ∃ β, D.Iso D' β ∧ Link u u'' α β ∧ y'' = qr β *ᵥ y'
def CocharacterNorm : Prop := ∀ (D : LieLatticeDatum) y, D.IsComplexMultiplicationPoint₂ y → ∃ α, D.Iso D α ∧ qr α *ᵥ y = y ∧
  (∀ x, α *ᵥ x = x ↔ x ∈ D.cen (D.mt y)) ∧ ∃ P : Polynomial ℂ, D.aC y = Polynomial.aeval (α.map (Rat.cast : ℚ → ℂ)) P
def HeckeTangentSpaces : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) σ α β y y' u, D.Iso D α → D.Iso D β → qr α *ᵥ y = y → qr β *ᵥ y' = y' →
  C.Mark σ y y' u → Link u u α β →
    (α.map (Rat.cast : ℚ → ℂ) * D.pl y).charpoly.map (σ : ℂ →+* ℂ) = (β.map (Rat.cast : ℚ → ℂ) * D.pl y').charpoly
def C9 : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) σ y y' u, C.Mark σ y y' u → D.IsComplexMultiplicationPoint₂ y → D.IsComplexMultiplicationPoint₂ y' ∧ Carry u (D.mt y) (D.mt y')
def SiegelDatumMarked : Prop := ∀ g, ∃ (D : LieLatticeDatum) (C : D.Canon) (ρ : CoordVector D.n ℚ →ₗ[ℚ] SiegelZilberPink.Mat g ℚ) (π : SiegelZilberPink.Pt g → CoordVector D.n ℝ),
  (∀ A, SiegelZilberPink.IsSymplecticLie A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = cz b) ↔ ∃ B, ρ a = SiegelZilberPink.toQ B) ∧
  (∀ τ ∈ SiegelZilberPink.siegel g, Real D ⊤ ρ (π τ) τ) ∧ ∀ σ τ τ' v, SiegelZilberPink.Mark σ τ τ' v → SiegelZilberPink.Cong 3 (v 3) 1 →
    ∃ u, C.Mark σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, SiegelZilberPink.toQ A = ρ (cz a) → SiegelZilberPink.toQ B = ρ (cz (u N *ᵥ a)) →
      SiegelZilberPink.Cong N (v N * A) (B * v N)
def T0s : Prop := ForAllBases₂ fun D M _ _ θ => M = 3 → (∀ S, D.Spc S ↔ ∃ U y, D.Adm U y ∧ S = orb (D.lev 3) (D.ws U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | D.Spc S ∧ p ∈ S} (D.spA p) ∧ SiegelZilberPink.F.dim D.X (SiegelZilberPink.F.fm θ) (D.spA p) = D.sd p ∧
    ∀ N, D.SpecialComplexityLe (D.spA p) N ↔ ∃ U, D.Adm U p ∧ D.md U p = D.sd p ∧ D.Den U N
def T1 : Prop := ∀ (D : LieLatticeDatum) U U' N v (y : ℂ → CoordVector D.n ℝ) (w : ℂ → SquareMatrix₁₁ D.n ℂ), D.Arc y → SiegelZilberPink.Hol (ent w) → RkLe 1 (ent w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → D.IsProj U N v → D.Adm U (y 0) → D.Nor U' (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.ws U' (y 0) ∧ D.Keeps (w t) (y t)) →
    RkLe (1 + Module.finrank ℂ ↥(D.slice U' (y 0) ⊓ D.slice U (y 0))) fun t => D.co D.y₀ (y t)
def T2 : Prop := ForAllBases₂ fun D M _ _ θ => M = 3 → ∀ V U N v (y : ℂ → CoordVector D.n ℝ) (w : ℂ → SquareMatrix₁₁ D.n ℂ),
  SiegelZilberPink.F.Closed D.X (SiegelZilberPink.F.fm θ) V → D.Arc y → SiegelZilberPink.Hol (ent w) → RkLe 1 (ent w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.IsProj U N v → D.Adm U (y 0) → D.md U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.Keeps (w t) (y t)) → SiegelZilberPink.F.Jump D.X θ D.spA V (y 0)
end F

end ShimuraZilberPink
