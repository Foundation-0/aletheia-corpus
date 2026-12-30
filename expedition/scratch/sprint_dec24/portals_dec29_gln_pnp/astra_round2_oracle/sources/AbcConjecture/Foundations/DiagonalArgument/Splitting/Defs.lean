module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.States

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {X Ow : Type} [Fintype X] [Fintype Ow]

def NormalizedState {D : Type} [Fintype D] (𝒜 : SplittingSetting) (c nR N : ℕ) (en : D → Bool → Ow → X) (K : ℕ) (Ψ : ℝ) : Prop :=
  ∃ (R Λ : Type) (_ : Fintype R) (_ : Fintype Λ) (cl : D → Bool → Fin 𝒜.z → Λ)
    (n : D → Ow → (R → F) → ℕ) (lab : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.Lg → 𝒜.W) → WeightRing), card R ≤ nR ∧
    Ref 𝒜.P 𝒜.k 𝒜.f lab V ∧
    IsSplittingState 𝒜 c N (Good 𝒜.σ₁ lab) V (fun ω (a : X → Λ → 𝒜.W) => ind (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (en k false o) (cl k false j) = a (en k true o) (cl k true j))) ∧
    (∀ k o, IsShortObservable 𝒜.Γ c (n k o)) ∧ (∀ k o ω, n k o ω ≤ K) ∧
    ∀ ω, Good 𝒜.σ₁ lab ω → ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ
def PS (𝒜 : SplittingSetting) (c : ℕ) (D : Type) [Fintype D] (nR N K nY s : ℕ) (nX Φ : ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (π : D → Equiv.Perm X) (Ψ : ℝ),
    card X ≤ nX ∧ Sym nY s π ∧ NormalizedState 𝒜 c nR N (pe π) K Ψ ∧ card X * card D * Ψ ≤ Φ

def crossingCorner (row side b : Bool) : Fin 4 :=
  cond side (cond b 2 (cond row 1 3)) (cond b 0 (cond row 3 1))
def crossingWordCount (row : Bool) (s : Bool ⊕ Bool) : ℕ := s.elim (fun hi => if row = hi then cond row 7 3 else 8) fun _ => 8
abbrev CrossingTable (W : Type) := ∀ (row : Bool) (s : Bool ⊕ Bool), Bool → (Bool × Fin 4 ⊕ Fin (crossingWordCount row s) → W) → WeightRing
def XId {W : Type} [Fintype W] (D j : ℕ) (p : UseSizes) (A : CrossingTable W) : Prop :=
  ∃ ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → W) → WeightRing,
    (∀ x, Tri D j p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x) ∧
    ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (crossingCorner row side p.1) p.2) θ)
def HasCrossing (𝓕 : FilteredAlphabet) (p : UseSizes) (j : ℕ) : Prop :=
  ∃ A : CrossingTable 𝓕.W, XId 𝓕.D j p A ∧ ∀ row s side, 𝓕.At (j + 1) _ (A row s side)

def routerLoad (h β ld : ℕ) (s : UseState) : ℕ := s.elim (ld + 1) fun _ => 2 * β * h
abbrev RouterTable (W H G : Type) [Fintype H] (β ld : ℕ) :=
  ∀ s : UseState, H → (Bool × Fin β ⊕ (Bool × G) × Fin (routerLoad (card H) β ld s) → W) → WeightRing
def RId {W H G : Type} [Fintype W] [Fintype H] [Fintype G] (D j : ℕ) (p : UseSizes) (fl : G → Equiv.Perm H) {β ld : ℕ}
    (π : H → H) (A : RouterTable W H G β ld) : Prop :=
  ∀ x : H → Bool × Fin β → W, Tri D j p (∀ v t, x v (true, t) = x (π v) (false, t)) fun s =>
    ∑ θ : H × G → Fin (routerLoad (card H) β ld s) → W, ∏ v, A s v (Sum.elim (x v) fun q =>
      θ (cond q.1.1 ((fl q.1.2)⁻¹ v) v, q.1.2) q.2)
def HasRouterGadget (𝓕 : FilteredAlphabet) (p : UseSizes) (j : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop := ∀ q : H, ∃ A : RouterTable 𝓕.W H G β ld, RId 𝓕.D j p fl (· + q) A ∧ ∀ s v, 𝓕.At (j + 1) _ (A s v)
def edgeEndpoint {H G : Type} (fl : G → Equiv.Perm H) (p : H × G) (b : Bool) : H := cond b (fl p.2 p.1) p.1

def VertexBlockWireRouting {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] (f₁ : G₁ → Equiv.Perm H) (d β ld lam : ℕ) : Prop :=
  ∃ c, ∀ (J : Type) [Fintype J] (a b : J → H), ∃ (r : ℕ) (n : H × G₁ → ℕ), r ≤ c * (card J + 1) ∧
    (∀ p, n p ≤ c * (card J + 1)) ∧ card G₁ * ∑ u, ∑ g, n (u, g) ^ 2 + d * (card H * (d * (r * card H * ld) ^ 2))
      ≤ lam * (∑ u, nb (a · = u) ^ 2 + ∑ u, nb (b · = u) ^ 2) + c ∧
    ∀ (𝓦 : WordAlphabet) (Λ : Type) (cl cl' : J → Λ), ∃ g : (H → Λ ⊕ (Fin r × H) × Bool × Fin β → 𝓦.W) → WeightRing,
      IsRoutedProgram (c * (card J + 1)) (edgeEndpoint f₁) n g ∧ ∀ x : H → Λ → 𝓦.W, ind (∀ j, x (a j) (cl j) = x (b j) (cl' j)) =
        ∑ y : H → (Fin r × H) × Bool × Fin β → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) *
          ∏ q : Fin r × H, ind (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t))
def Cloud : Prop := ∀ C, ∃ lam, ∀ (k a d β ld : ℕ), k ≤ a * a → 0 < β → ld * d ≤ C * β →
  ∃ f₁ : Fin (2 * 4 ^ a) → Equiv.Perm (Bits k), VertexBlockWireRouting f₁ d β ld lam

def SplittingSetting.Hyp (𝒜 : SplittingSetting) (hyp : FilteredAlphabet → UseSizes → ℕ → Prop) : Prop :=
  ∀ j, 𝒜.P.i₀ ≤ j → j < 𝒜.P.i₀ + 𝒜.km → hyp 𝒜.𝓕 𝒜.p j
def IsSplittingMove (hyp : FilteredAlphabet → UseSizes → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ) : Prop :=
  ∀ c, ∃ c' f, ∀ (𝒜 : SplittingSetting) nR N K nY s (B : ℕ) (nX Φ : ℝ), 𝒜.IsAdmissibleSplittingSetting → 𝒜.Hyp hyp → 𝒜.k + e ≤ 𝒜.km →
    c' * (K + 1) < 𝒜.z → c' * nY < 2 ^ s → nX ≤ B → Φ ≤ B ^ 2 → nR + c' * B * 𝒜.z ≤ 𝒜.nb →
    c' * B * 𝒜.Γ.sz c' ≤ 𝒜.nb → (c' * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ nX → PS 𝒜 c D nR N K nY (s + f) nX Φ →
    PS (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * nY) s (w * nX) (l * Φ + c' * nX ^ 2)
def Spl (hyp : FilteredAlphabet → UseSizes → ℕ → Prop) (D : Type) [Fintype D] (C f e : ℕ) : Prop :=
  ∀ I (𝒜 : SplittingSetting) (nR N K nY s B : ℕ), 𝒜.IsAdmissibleSplittingSetting → 𝒜.Hyp hyp → 𝒜.k + e * I ≤ 𝒜.km → C ^ I * (K + 2) ≤ 𝒜.z →
    C ^ I * nY < 2 ^ s → nR + C * I * B * 𝒜.z ≤ 𝒜.nb → C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb →
    C * 2 ^ I * (𝒜.z * 𝒜.σ₁) ≤ B → PS 𝒜 0 D nR N K nY (s + f * I) B (B ^ 2) →
    ∃ Γ : Ctx (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      PS { 𝒜.next (e * I) with Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * nY) s
        (B / 2 ^ I) ((C * B / 2 ^ I) ^ 2)
def Rounds : Prop := ∀ C, ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (Bits k))
  (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
  ∃ (D : Type) (_ : Fintype D) (c f e : ℕ), 4 ≤ card D ∧
    Spl (fun 𝓕 p j => HasCrossing 𝓕 p j ∧ HasRouterGadget 𝓕 p j fl β ld) D c f e

end
end AbcFoundations.Diagonal.Splitting
