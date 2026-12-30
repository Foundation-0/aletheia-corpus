module
public import AbcConjecture.NumberFields.Vojta.GaussMap.Main
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Gauss
open GaussHyp AbcVojtaHyperbolicity NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [fintypeσ : Fintype σ]
  [decEqσ : DecidableEq σ]
  [fintypeν : Fintype ν]
  [decEqν : DecidableEq ν]
  [fintypeB : Fintype B]
  [decEqB : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.fintypeσ System.decEqσ System.fintypeν System.decEqν System.fintypeB System.decEqB

namespace System
variable (S : System)

def Hyp {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) : Prop :=
  (∀ i, aeval x (S.ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧ ∀ s i, ∑ l, v s l * aeval x (pderiv l (S.ρ i)) = 0

def plucker {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) :
    {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} → F :=
  fun I => (Matrix.of fun s t => v s (I.1 t)).det

def rhs {F : Type} [Field F] [NumberField F] (ε : ℝ) (C : ℕ → ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, blockHeight S.β x (S.β (.inl s)) + ε * ∑ b, blockHeight S.β x b +
    C (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def Exceptional {F : Type} [Field F] (e : ℕ) (x : S.σ ⊕ S.ν → F) : Prop :=
  ∃ H : MvPolynomial S.σ ℤ, H ≠ 0 ∧ Small (S.β ∘ Sum.inl) e H ∧ aeval (x ∘ Sum.inl) H = 0

def Bound (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.Hyp x v →
    S.Exceptional e x ∨ logHeight (S.plucker v) ≤ S.rhs ε C x

def IsLead (lead : S.B → S.σ) : Prop := ∀ s, S.β (.inl (lead (S.β (.inl s)))) = S.β (.inl s)

def NormalAt {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) : Prop :=
  (∀ s, x (.inl s) ≠ 0) ∧ ∀ s, x (.inl (lead (S.β (.inl s)))) = 1

def NormalBound (lead : S.B → S.σ) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.Hyp x v →
    S.NormalAt lead x → S.Exceptional e x ∨ logHeight (S.plucker v) ≤ S.rhs ε C x

abbrev Free (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

abbrev Frame : Type := (S.B → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) × (S.σ → Fin 3)

def frameU {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (k : S.Frame) (t : S.Free lead) : F :=
  x (k.2.1 t) / x (k.1 (S.β (.inl t))) + ((k.2.2 t : ℕ) : F)

def frameJac {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (k : S.Frame) : F :=
  (Matrix.of fun s t : S.Free lead =>
    (v s.1 (k.2.1 t) * x (k.1 (S.β (.inl t.1))) - x (k.2.1 t) * v s.1 (k.1 (S.β (.inl t.1)))) /
      x (k.1 (S.β (.inl t.1))) ^ 2 / S.frameU lead x k t).det

structure Model (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  lead_eq : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  x_eq : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.Free lead
  dual : ∀ j s, P.der j (X (.inl s)) = if (free j).1 = s then 1 else 0

def Model.gen {S : System} {lead : S.B → S.σ} (M : S.Model lead) (l : S.σ ⊕ S.ν) : Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

def Covering (lead : S.B → S.σ) : Prop :=
  ∃ (k : ℕ) (M : Fin k → S.Model lead), ∀ G : (j : Fin k) → Finset (M j).P.K, ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ),
    H ≠ 0 ∧ Small (S.β ∘ Sum.inl) e H ∧ ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
      (v : S.σ → S.σ ⊕ S.ν → F), S.Hyp x v → S.NormalAt lead x → aeval (x ∘ Sum.inl) H ≠ 0 →
      ∃ (j : Fin k) (z : Point (M j).P.K F), (∀ g ∈ G j, g ∈ z.A) ∧ (∀ q : ℚ, (q : (M j).P.K) ∈ z.A) ∧
        ∀ l, ∃ h : (M j).X l ∈ z.A, z.φ ⟨_, h⟩ = x l

end System

open System

def Systems : Prop :=
  (∀ S : System, ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ), S.Bound ε e C) → Gauss

def NormalOf : Prop := ∀ (S : System) (ε : ℝ), 0 < ε →
  (∀ lead, S.IsLead lead → ∃ (e : ℕ) (C : ℕ → ℝ), S.NormalBound lead ε e C) → ∃ (e : ℕ) (C : ℕ → ℝ), S.Bound ε e C

def BlocksWithoutFree : Prop := ∀ (S : System) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
  S.Hyp x v → ∀ l, (∀ s, S.β (.inl s) ≠ S.β l) → x l = 0

def Components : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsLead lead →
  ∃ (k : ℕ) (M : Fin k → S.Model lead), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.Hyp x v → S.NormalAt lead x →
    ∃ (j : Fin k) (φ : Algebra.adjoin ℚ (Set.range (M j).X) →ₐ[ℚ] F), ∀ l, φ ((M j).gen l) = x l

def Exit : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsLead lead → ∀ (M : S.Model lead) (G : Finset M.P.K),
  ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ Small (S.β ∘ Sum.inl) e H ∧
    ∀ (F : Type) [Field F] [NumberField F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F),
      aeval (fun s => φ (M.gen (.inl s))) H ≠ 0 → ∃ z : Point M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧
        (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧ ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.gen l)

def CoveringOf : Prop := Components → Exit → ∀ (S : System) (lead : S.B → S.σ), S.IsLead lead → S.Covering lead

def PlacesBound : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsLead lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.Hyp x v →
    S.NormalAt lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.frameJac lead x v (a w) ≠ 0 ∧ ∀ t, S.frameU lead x (a w) t ≠ 0) ∧
      (∀ w, S.frameJac lead x v (b w) ≠ 0 ∧ ∀ t, S.frameU lead x (b w) t ≠ 0) ∧
      logHeight (S.plucker v) ≤ frameSum (S.frameJac lead x v) (S.frameU lead x) a b +
        ∑ s, blockHeight S.β x (S.β (.inl s)) + c * finrank ℚ F

def ModelFrames : Prop := ∀ (S : System) (lead : S.B → S.σ) (M : S.Model lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : Point M.P.K F), S.Hyp x v → S.NormalAt lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.frameJac lead x v (a w) ≠ 0 ∧ ∀ t, S.frameU lead x (a w) t ≠ 0) →
        (∀ w, S.frameJac lead x v (b w) ≠ 0 ∧ ∀ t, S.frameU lead x (b w) t ≠ 0) →
        frameSum (S.frameJac lead x v) (S.frameU lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + C * (1 + Real.log |(discr F : ℝ)|)

def ModelFramesOf : Prop := FrameVojta Set.univ (fun C L => C * (1 + L)) → ModelFrames

def HeightOfBlocks : Prop := ∀ (ι B F : Type) [Fintype ι] [Fintype B] [DecidableEq B] [Field F] [NumberField F]
  (β : ι → B) (x : ι → F) (m : ℕ) (y : Fin (m + 1) → F), y 0 = 1 → (∀ j, y j = 1 ∨ ∃ l, y j = x l) →
    (∀ l, x l ≠ 0 → ∃ l', β l' = β l ∧ x l' = 1) → logHeight y ≤ ∑ b, blockHeight β x b

def NormalBoundOf : Prop := (∀ (S : System) (lead : S.B → S.σ), S.IsLead lead → S.Covering lead) → PlacesBound →
  ModelFrames → HeightOfBlocks → BlocksWithoutFree →
    ∀ (S : System) (lead : S.B → S.σ), S.IsLead lead → ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ),
      S.NormalBound lead ε e C

theorem gauss_of (calculus : CalcOExists) (dual : DualExists) (contraction : Contraction) (gate : UniversalFrameBoundOf)
    (descent : DescentOf) (systems : Systems) (normal : NormalOf) (euler : BlocksWithoutFree)
    (components : Components) (exit : Exit) (covering : CoveringOf) (places : PlacesBound)
    (frames : ModelFramesOf) (heights : HeightOfBlocks) (bound : NormalBoundOf) : Gauss :=
  systems fun S ε hε => normal S ε hε fun lead hl =>
    bound (covering components exit) places (frames (descent dual contraction _ (gate calculus))) heights euler
      S lead hl ε hε

end AbcNumberFields.V.Gauss
