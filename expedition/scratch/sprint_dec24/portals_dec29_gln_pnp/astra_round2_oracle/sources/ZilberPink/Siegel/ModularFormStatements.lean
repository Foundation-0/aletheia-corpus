import ZilberPink.Siegel.AlgebraicityStatements

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def GaloisMarkingExistsAtLevel (g M : ℕ) : Prop := ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ siegel g, ∃ τ' u, Mark σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def ASat (g M : ℕ) : Prop := ∀ (τ : ℂ → Pt g) (c₀ : LevelCharacteristic g M), Arc τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, thetaNull₂ M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, Nor 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ ws 𝔩 (τ 0)) ∧
    ∀ a b, RkLe a (ent τ) → RkLe b (fun t => ratio M c₀ (τ t)) → md 𝔩 (τ 0) + 1 ≤ a + b
def PointCountAtLevel (g M : ℕ) (c : ℝ) : Prop := ∀ (V : Set (Pt g)) (ε : ℝ), Closed (thForms M) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (Pt g)) (v : Pt g → MatrixTensorSquare₂ g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ Reduced c p ∧ Keeps ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → Pt g) (w : ℂ → MatrixTensorSquare₂ g ℂ),
      Arc τ ∧ Hol (ent w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ RkLe 1 (ent w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ Keeps (w t) (τ t)
def PointCountLevelAfterConstant : Prop := ∀ g (c : ℝ), 0 < c → Lev fun M => PointCountAtLevel g M c
theorem pointCountLevelAfterConstant_of (h : ThetaPointCount) : PointCountLevelAfterConstant := fun g c hc =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b V ε hV hε => h₁ M a b V c ε hV hc hε⟩
def spA (M : ℕ) (p : Pt g) : Set (Pt g) := orb (stab g M) (domain (mt p))
def SpecialOrbitOfComplexity (M : ℕ) (S : Set (Pt g)) (N : ℕ) : Prop :=
  ∃ (𝔥 : Lie g) (τ : Pt g), Adm 𝔥 τ ∧ Den (𝔥 : Set (Mat g ℚ)) N ∧ S = orb (stab g M) (domain 𝔥)
def zt (M : ℕ) : ℂ := ex (1 / (2 * M ^ 2))
def mu (τ : Pt g) : Mat g ℂ := (-I) • toC (cx τ)
def Over (Γ : Subgroup (Sp g)) (M : ℕ) : Prop := ∀ γ : Sp g, Cong M γ.1 1 → γ ∈ Γ

def T0 : Prop := ∀ g M, 0 < M → GaloisMarkingExistsAtLevel g M →
  (∀ σ : ℂ ≃+* ℂ, σ (zt M) = zt M → ∀ p ∈ siegel g, ∃ p' u, Mark σ p p' u ∧ F.Conj (siegel g) (thetaNull₂ M) σ p p') ∧
  ∀ p : Pt g, IsCMPoint₂ p → ∀ c₀ c, ratio M c₀ p c ∈ F.Qb
def T0s : Prop := ∀ g M 𝒯, Lvl g M 𝒯 →
  (∀ S, Special (stab g M) S ↔ ∃ (𝔥 : Lie g) (τ : Pt g), Adm 𝔥 τ ∧ S = orb (stab g M) (ws 𝔥 τ)) ∧
  (∀ S, Special (stab g M) S → ∀ γ : Sp g, Special (stab g M) (act γ.1 '' S)) ∧
  ∀ p ∈ siegel g, IsLeast {S | Special (stab g M) S ∧ p ∈ S} (spA M p) ∧ dim (thForms M) (spA M p) = sd p ∧
    ∀ N, SpecialOrbitOfComplexity M (spA M p) N ↔ ∃ 𝔥 : Lie g, Adm 𝔥 p ∧ md 𝔥 p = sd p ∧ Den (𝔥 : Set (Mat g ℚ)) N
def CMPointsDenseAlgebraic : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → GaloisMarkingExistsAtLevel g M →
  F.Spec (siegel g) (thetaNull₂ M) (Special (stab g M)) (spA M) (SpecialOrbitOfComplexity M) (zt M)
def JacobianCriterionAlgebraic : Prop := ∀ (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] [CharZero E] (n : ℕ) (s : Fin n → Ω)
  (P : Fin n → MvPolynomial (Fin n) E), (∀ i, aeval s (P i) = 0) →
    (Matrix.of fun i j => aeval s (pderiv j (P i))).det ≠ 0 → ∀ i, IsAlgebraic E (s i)
def HolomorphicDiscRank : Prop := ∀ (κ κ' : Type) [Fintype κ] (r : ℕ) (s : ℂ → κ → ℂ) (f : ℂ → κ' → ℂ), Hol s → Hol f → RkLe r s →
  (∀ n, (κ' ≃ Fin n) → RkLe (r + n) fun t => Sum.elim (s t) (f t)) ∧
  ((∀ j, ∃ P : Polynomial (MvPolynomial κ ℂ), (∃ t ∈ Metric.ball (0 : ℂ) 1, P.map (eval (s t)) ≠ 0) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (P.map (eval (s t))).eval (f t j) = 0) → RkLe r f)
def T1a : Prop := ∀ (κ ι : Type) [Fintype κ] (m r : ℕ) (w : ℂ → κ → ℂ) (s : ℂ → Fin m → ℂ)
  (E : ι → MvPolynomial (κ ⊕ Fin m) ℂ) (U : Submodule ℂ (Fin m → ℂ)), Hol w → Hol s → RkLe r w →
  (∀ i, ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (Sum.elim (w t) (s t)) (E i) = 0) →
  (∀ y, (∀ i, deriv (fun e : ℂ => eval (Sum.elim (w 0) (s 0 + e • y)) (E i)) 0 = 0) → y ∈ U) →
    RkLe (r + Module.finrank ℂ U) s
def T1c : Prop := ∀ g, ∀ τ₀ ∈ siegel g, (∀ s, xi τ₀ s * mu τ₀ = xi τ₀ s ∧ mu τ₀ * xi τ₀ s = -xi τ₀ s) ∧
  (∀ s ∈ disc τ₀, ∀ w, Keeps w (siegelChartInverse τ₀ s) →
    omL τ₀ * (1 - xi τ₀ s) * app w (mu τ₀ + (2 : ℂ) • xi τ₀ s) * (1 + xi τ₀ s) * omR τ₀ = 0) ∧
  ∀ (𝔥 : Lie g) N v, Adm 𝔥 τ₀ → IsProj 𝔥 N v → app (v.map (Int.cast : ℤ → ℂ)) (mu τ₀) = (N : ℂ) • mu τ₀ ∧
    ∀ s : Pt g, s.IsSymm →
      omL τ₀ * (app (v.map (Int.cast : ℤ → ℂ)) (xi τ₀ s) - (N : ℂ) • xi τ₀ s) * omR τ₀ = 0 → s ∈ slice 𝔥 τ₀
def T1 : Prop := ∀ g (𝔥 𝔩 : Lie g) N (v : MatrixTensorSquare₂ g ℤ) (τ : ℂ → Pt g) (w : ℂ → MatrixTensorSquare₂ g ℂ), Hol (ent τ) → Hol (ent w) →
  RkLe 1 (ent w) → w 0 = v.map (Int.cast : ℤ → ℂ) → IsProj 𝔥 N v → Adm 𝔥 (τ 0) → Nor 𝔩 (τ 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ ws 𝔩 (τ 0) ∧ Keeps (w t) (τ t)) →
    RkLe (1 + Module.finrank ℂ ↥(slice 𝔩 (τ 0) ⊓ slice 𝔥 (τ 0))) (ent τ)
def T2 : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ASat g M → ∀ (V : Set (Pt g)) (𝔥 : Lie g) N (v : MatrixTensorSquare₂ g ℤ) (τ : ℂ → Pt g)
  (w : ℂ → MatrixTensorSquare₂ g ℂ), Closed (thForms M) V → Arc τ → Hol (ent w) → RkLe 1 (ent w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → IsProj 𝔥 N v → Adm 𝔥 (τ 0) → md 𝔥 (τ 0) = sd (τ 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ Keeps (w t) (τ t)) → F.Jump (siegel g) (thetaNull₂ M) (spA M) V (τ 0)
def T3 : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ (γ : Sp g) (V : Set (Pt g)) p, V ⊆ siegel g → p ∈ siegel g →
  F.Jump (siegel g) (thetaNull₂ M) (spA M) (act γ.1 '' V) (act γ.1 p) → F.Jump (siegel g) (thetaNull₂ M) (spA M) V p
def T4 : Prop := ∀ g M 𝒯 (c : ℝ), Lvl g M 𝒯 → ASat g M → 0 < c →
  (∀ τ ∈ siegel g, ∃ γ : Sp g, Reduced c (act γ.1 τ)) → PointCountAtLevel g M c →
  F.Orbit (siegel g) (thetaNull₂ M) (spA M) (SpecialOrbitOfComplexity M)

def ThetaUpperBound : Prop := ∀ g (y : SymplecticIndex g → ℚ) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ siegel g,
  (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ‖th τ y‖ ≤ C
def FormPowerStabiliserInvariant : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∃ e : ℕ, 0 < e ∧
  (∀ (Γ : Subgroup (Sp g)) k f, Over Γ M → IsForm Γ k f → IsThetaLikeForm M (2 * e * k) fun τ => f τ ^ e) ∧
  ∀ k (P : MvPolynomial (LevelCharacteristic g M) ℂ), P.IsHomogeneous k →
    IsForm (stab g M) (e * k) fun τ => eval (thetaNull₂ M τ) P ^ (2 * e)
def FormZeroSetThetaClosed : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ b (u : Pt g → ℂ), IsThetaLikeForm M b u →
  Closed (thForms M) {τ ∈ siegel g | u τ = 0}
def ModularFormNorm : Prop := ∀ g (Γ Γ' : Subgroup (Sp g)) k h, Γ'.FiniteIndex → IsForm Γ' k h →
  ∃ f ∈ forms Γ, ∀ τ ∈ siegel g, f τ = 0 ↔ ∃ γ ∈ Γ, h (act γ.1 τ) = 0
def ClosedSetFormsComparison : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ Γ : Subgroup (Sp g), Over Γ M →
  ∀ W, Closed (forms Γ) W ↔ Closed (thForms M) W ∧ orb Γ W = W
def ModularFormModelSound : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ Γ : Subgroup (Sp g), Over Γ M →
  F.Sound0 (siegel g) (thForms M) (Special (stab g M)) → OptFinite (thForms M) (stab g M) →
    Sound (forms Γ) Γ ∧ OptFinite (forms Γ) Γ ∧ AtypFinite (forms Γ) Γ

theorem Lev.and {P Q : ℕ → Prop} (h : Lev P) (h' : Lev Q) : Lev fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M hM hd =>
    ⟨h₁ M hM ((Dvd.intro b rfl).trans hd), h₂ M hM ((Dvd.intro_left a rfl).trans hd)⟩⟩

theorem top_of (hR : SiegelReductionExists) (hL : GoodLevelExists) (hG : GaloisMarkingExists) (hA : AxSchanuelOnArc) (hC : PointCountLevelAfterConstant) (hX : SiegelComplexityBound) (mod : MOD) (t0s : T0s)
    (ts : CMPointsDenseAlgebraic) (t4 : T4) (p3 : F.P3) (top0 : F.FormalFinitenessTheorem) (st4 : ModularFormModelSound) : ZilberPink := by
  intro g Γ ⟨N, hN, hΓ⟩
  obtain ⟨c, hc, hred⟩ := hR g
  obtain ⟨M₀, h₀, h⟩ := ((((hL g).and (hG g)).and (hA g)).and (hC g c hc)).and (hX g)
  obtain ⟨⟨⟨⟨⟨𝒯, l⟩, ga⟩, as⟩, co⟩, cx⟩ := h (M₀ * N) (Nat.mul_pos h₀ hN) (Dvd.intro N rfl)
  have hs := ts g _ 𝒯 l ga
  have hm := mod g _ 𝒯 l
  refine st4 g _ 𝒯 l Γ (fun γ hγ => hΓ γ fun i j => dvd_trans ?_ (hγ i j)) (p3 _ _ _ _ _ _ _ _ _ hm hs).1
    (top0 _ _ _ _ _ _ _ _ _ hm hs ?_ (t4 g _ 𝒯 c l as hc hred co))
  · exact Int.natCast_dvd_natCast.2 (Dvd.intro_left M₀ rfl)
  · obtain ⟨c', k, hk⟩ := cx
    refine ⟨c', k, fun d p hp hd => ?_⟩
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hk d p hp hd
    exact ⟨n, h4, (((t0s g _ 𝒯 l).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩

end SiegelZilberPink
