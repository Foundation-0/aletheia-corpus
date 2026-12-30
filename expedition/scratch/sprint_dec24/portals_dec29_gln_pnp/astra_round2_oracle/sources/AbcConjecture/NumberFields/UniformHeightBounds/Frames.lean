import AbcConjecture.NumberFields.UniformHeightBounds.Stages
import AbcConjecture.NumberFields.Vojta.GaussMap.Statement

noncomputable section
namespace AbcNumberFields.Family
open GaussHyp AbcVojtaHyperbolicity NumberField Height MvPolynomial Module V V.Gauss

def minorHeight (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) : ℝ :=
  logHeight fun p : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} =>
    logMinor Λ x v p.1.1 p.1.2

def SystemBound (S : System) (Λ : Set (S.σ ⊕ S.ν)) (𝒟 : Set ℕ) (a b : ℕ) (ε : ℝ)
    (good : ∀ (F : Type) [Field F], (S.σ ⊕ S.ν → F) → Prop) : Prop :=
  ∃ (e : ℕ) (C : ℕ → ℝ), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    finrank ℚ F ∈ 𝒟 → (∀ l ∈ Λ, x l ≠ 0) → S.Hyp x v → good F x → S.Exceptional e x ∨
      minorHeight S Λ x v ≤ ∑ s, blockHeight S.β x (S.β (.inl s)) + ε * ∑ k, blockHeight S.β x k + poleCount S.β Λ x +
        a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|)

def SystemsWithPoles : Prop := ∀ (𝒟 : Set ℕ) (a b : ℕ),
  (∀ S Λ, ∀ ε > (0 : ℝ), SystemBound S Λ 𝒟 a b ε fun _ _ _ => True) →
    ∃ e C, GaussBound True 𝒟 e (fun n d => a + b * C n d) C

def NormalWithPoles : Prop := ∀ (S : System) Λ 𝒟 a b, ∀ ε > (0 : ℝ),
  (∀ lead, S.IsLead lead → SystemBound S Λ 𝒟 a b ε fun _ _ x => S.NormalAt lead x) →
    SystemBound S Λ 𝒟 a b ε fun _ _ _ => True

def PlacesWithPoles : Prop := ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.IsLead lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), (∀ l ∈ Λ, x l ≠ 0) →
    S.Hyp x v → S.NormalAt lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.frameJac lead x v (a w) ≠ 0 ∧ ∀ t, S.frameU lead x (a w) t ≠ 0) ∧
      (∀ w, S.frameJac lead x v (b w) ≠ 0 ∧ ∀ t, S.frameU lead x (b w) t ≠ 0) ∧
      minorHeight S Λ x v ≤ frameSum (S.frameJac lead x v) (S.frameU lead x) a b +
        ∑ s, blockHeight S.β x (S.β (.inl s)) + poleCount S.β Λ x + c * finrank ℚ F

def ComponentFrames (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (S : System) (lead : S.B → S.σ) (M : S.Model lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : Point M.P.K F), S.Hyp x v → S.NormalAt lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.frameJac lead x v (a w) ≠ 0 ∧ ∀ t, S.frameU lead x (a w) t ≠ 0) →
        (∀ w, S.frameJac lead x v (b w) ≠ 0 ∧ ∀ t, S.frameU lead x (b w) t ≠ 0) →
        frameSum (S.frameJac lead x v) (S.frameU lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + err C (Real.log |(discr F : ℝ)|)

def ComponentFramesOf : Prop := ∀ 𝒟 err, FrameVojta 𝒟 err → ComponentFrames 𝒟 err

def NormalBoundWithPoles : Prop := (∀ (S : System) (lead : S.B → S.σ), S.IsLead lead → S.Covering lead) →
  PlacesWithPoles → HeightOfBlocks → BlocksWithoutFree → ∀ (𝒟 : Set ℕ) (a b : ℕ),
    ComponentFrames 𝒟 (fun C L => a * L + C * (1 + b * L)) → ∀ (S : System) Λ, ∀ ε > (0 : ℝ), ∀ lead, S.IsLead lead →
      SystemBound S Λ 𝒟 a b ε fun _ _ x => S.NormalAt lead x

def GaussOfFrames : Prop := ∀ (𝒟 : Set ℕ) (a b : ℕ), FrameVojta 𝒟 (fun C L => a * L + C * (1 + b * L)) →
  ∃ e C, GaussBound True 𝒟 e (fun n d => a + b * C n d) C

theorem gaussOfFrames_of (systems : SystemsWithPoles) (normal : NormalWithPoles) (places : PlacesWithPoles)
    (frames : ComponentFramesOf) (bound : NormalBoundWithPoles)
    (covering : ∀ (S : System) (lead : S.B → S.σ), S.IsLead lead → S.Covering lead) (heights : HeightOfBlocks)
    (euler : BlocksWithoutFree) : GaussOfFrames := fun 𝒟 a b h =>
  systems 𝒟 a b fun S Λ ε hε => normal S Λ 𝒟 a b ε hε fun lead hl =>
    bound covering places heights euler 𝒟 a b (frames _ _ h) S Λ ε hε lead hl

def ExplicitBoundsOfGaussBound : Prop := ∀ poles 𝒟 e B C, GaussBound poles 𝒟 e B C →
  AmpleBound poles 𝒟 (slope e) (lift e B) (lift e C) ∧ PlaneBound poles 𝒟 (slope e) (lift e B) (lift e C)

theorem uniform_of (named : ExplicitBoundsOfGaussBound) (gauss : GaussOfFrames) (h : FrameVojta Set.univ fun C L => C * (1 + L)) :
    Family.Uniform := by
  obtain ⟨e, C, hG⟩ := gauss Set.univ 0 1 (by simpa using h)
  have hG' : GaussBound True Set.univ e C C := by simpa using hG
  exact ⟨_, _, named _ _ _ _ _ hG'⟩

theorem sharp_of (named : ExplicitBoundsOfGaussBound) (gauss : GaussOfFrames) (h : ∀ d, FrameVojta {d} fun C L => L + C) : Sharp := by
  intro d
  obtain ⟨e, C, hG⟩ := gauss {d} 1 0 (by simpa using h d)
  have hG' : GaussBound True {d} e (fun _ _ => 1) C := by simpa using hG
  have one : lift e (fun _ _ => 1) = fun _ _ => 1 := by
    funext n d'
    exact Finset.sup_const ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ 1
  exact ⟨_, _, one ▸ named _ _ _ _ _ hG'⟩

theorem effective_of (named : ExplicitBoundsOfGaussBound) (plain : GaussBoundOfWith) (comp : ComputableBounds) (h : GaussEff) :
    Effective :=
  let ⟨e, C, he, hC, hG⟩ := h
  ⟨_, _, (comp e C he hC).1, (comp e C he hC).2, named _ _ _ _ _ (plain e C hG)⟩

theorem degreeFree_of (named : ExplicitBoundsOfGaussBound) {e B : ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (h : GaussBound True Set.univ e (fun n _ => B n) C) : DegreeFree := by
  have free : lift e (fun n _ => B n) = fun n _ => lift e (fun n _ => B n) n 0 := by
    funext n d
    simp only [lift, supTo]
  have hN := named _ _ _ _ _ h
  rw [free] at hN
  exact ⟨slope e, fun n => lift e (fun n _ => B n) n 0, lift e C, hN⟩

end AbcNumberFields.Family
