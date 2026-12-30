module
public import AbcConjecture.NumberFields.Roth.SubspaceTheorem.GeometryOfNumbers.Defs
public import AbcConjecture.NumberFields.Roth.SubspaceTheorem.Hyperplane.SmallHeight

@[expose] public section

noncomputable section
namespace AbcNumberFields.RothSubspaceTheorem.Subspace
open NumberField Matrix

def StMinExist : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
    (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ),
      ∃ (x : Fin n → Fin n → K) (lam : Fin n → ℝ), IsSuccMin (Sys.ofForms L T fI fF) a b x lam

def StPerm : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ), ∃ π : Equiv.Perm (Fin n),
    ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
      ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • x i) (π j)‖ ≤
        2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • x l) (π i)‖ else 0

def MinkowskiSecondApprox (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IntForms L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
      (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), IsSuccMin (Sys.ofForms L T fI fF) a b x lam →
      |(d : ℝ) * Real.log (∏ j, lam j) + systemLogVolume (Sys.ofForms L T fI fF) a b| ≤ C n R d * sSize K h₁

def StCover (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ a : K, IsIntegral ℤ a ∧
        ∀ w, ‖ξ w - w.embedding a‖ ≤ Real.exp (C d * (1 + Real.log |(discr K : ℝ)|))

def EvertseReducedBasis (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IntForms L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
      (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), IsSuccMin (Sys.ofForms L T fI fF) a b x lam →
      ∃ (g : Fin n → Fin n → K) (π : InfinitePlace K → Equiv.Perm (Fin n)),
        (∀ j, g j ∈ lat (Sys.ofForms L T fI fF) a) ∧
        (∀ j, ∃ t : Fin n → K, (∀ i, IsIntegral ℤ (t i)) ∧ (∀ i, j ≤ i → t i = 0) ∧
          g j = x j + ∑ i, t i • x i) ∧
        ∀ w i j, Real.exp (-b w (π w i)) * w (((Sys.ofForms L T fI fF).inf w *ᵥ g j) (π w i)) ≤
          Real.exp (C n R d * sSize K h₁) * min (lam i) (lam j)

def StCauchyBinet : Prop :=
  ∀ (A : Type) [CommRing A] (n s : ℕ) (M N : Matrix (Fin n) (Fin n) A),
    compound s (M * N) = compound s M * compound s N ∧ compound s (1 : Matrix (Fin n) (Fin n) A) = 1 ∧
    ∀ u : Fin s → Fin n → A, wedge (fun b => M *ᵥ u b) = compound s M *ᵥ wedge u

def StDetMin : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ) (s : ℕ) (P : Matrix (Fin s) (Fin s) A)
    (α a b : Fin s → ℝ) (E : ℝ), 0 ≤ E → (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    (∀ i j, v (P i j) ≤ E * α i * min (a i) (b j)) →
    v P.det ≤ (Nat.factorial s : ℝ) * E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j)

def StDetUltra : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ), (∀ p q : A, v (p + q) ≤ max (v p) (v q)) →
    ∀ (s : ℕ) (P : Matrix (Fin s) (Fin s) A) (β : Fin s → ℝ), (∀ i j, v (P i j) ≤ β i) →
      v P.det ≤ ∏ i, β i

def StWedgeHyp : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n k : ℕ) (hk : k < n)
    (u : Fin n → Fin n → K), LinearIndependent K u →
    ∃ (ξ : Fin (n.choose (n - k)) → K) (y : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → K),
      ξ ≠ 0 ∧ absLogProjectiveHeight ξ = absLogProjectiveHeight (wedge (firstPts u k hk.le)) ∧ LinearIndependent K y ∧
      (∀ c, ξ ⬝ᵥ y c = 0) ∧
      ∀ c, ∃ J : Finset (Fin n), ∃ hJ : J.card = n - k, (∃ i ∈ J, i.val < k) ∧
        y c = wedge (fun a : Fin (n - k) => u (J.orderEmbOfFin hJ a))

def GapWith (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IntForms L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
      (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), IsSuccMin (Sys.ofForms L T fI fF) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -systemLogVolume (Sys.ofForms L T fI fF) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (sSize K h₁ + Real.log (primeNormProduct T) + S₀) ≤ h →
      absLogProjectiveHeight (wedge (firstPts x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def gapA (AH : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ Cₑ : ℕ → ℕ → ℕ → ℕ) (n R d s u : ℕ) : ℕ :=
  (C₃ n R d + Cₑ n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *
    (1 + ∑ k ∈ Finset.range n, AH (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u)

def StGapOf : Prop :=
  ∀ (AH : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ Cₑ : ℕ → ℕ → ℕ → ℕ), PropHWith AH → MinkowskiSecondApprox C₃ →
    EvertseReducedBasis Cₑ → StCauchyBinet → StDetMin → StDetUltra → StWedgeHyp → GapWith (gapA AH C₃ Cₑ)

def StRigid (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IntForms L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
      (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), IsSuccMin (Sys.ofForms L T fI fF) a b x lam →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      (R : ℝ) ^ n * absLogProjectiveHeight (wedge (firstPts x k hk.le)) + C n R d * sSize K h₁ <
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      rigidSpace L (wedge (firstPts x k hk.le)) = Submodule.span K {wedge (firstPts x k hk.le)}

def StRigidHeight : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K) (h₁ : ℝ),
    IntForms L h₁ → 0 ≤ h₁ → ∀ T : Submodule K (Fin n → K), IsRigid L T →
      hSub T ≤ (4 : ℝ) ^ n * n * (h₁ + n)

def StNormal : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)), T ≠ ⊤ →
    ∃ y : Fin n → K, y ≠ 0 ∧ (∀ z ∈ T, y ⬝ᵥ z = 0) ∧ absLogProjectiveHeight y ≤ hSub T

def StScale (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin R → Fin n → K, ∃ m : Fin R → ℕ, (∀ r, 0 < m r) ∧
      IntForms (fun r j => (m r : K) * L r j) (C n R d * (1 + hList L)) ∧
      ∀ r, Real.log (m r) ≤ C n R d * (1 + hList L)

def StScalePoint (C : ℕ → ℕ) : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin n → K, x ≠ 0 → ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧
      (∀ w : InfinitePlace K, infinitePlaceSupNorm w (μ • x) ≤ Real.exp (absLogProjectiveHeight x + C d * (1 + Real.log |(discr K : ℝ)|))) ∧
      Real.exp (-(C d * (1 + Real.log |(discr K : ℝ)|))) ≤ ∏ᶠ v : FinitePlace K, finitePlaceSupNorm v (μ • x)

def endA (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  8 * n ^ 2 * (t + 1) *
      ((C₃ n R d + C₇ n R d + Cₚ d + 1) * (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) *
      (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) +
    4 ^ n * n * (2 * Cₛ n R d + n + 1)

def StEndOf : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ), StMinExist →
    MinkowskiSecondApprox C₃ → StRigid C₇ → StRigidHeight → StNormal → StScale Cₛ → StScalePoint Cₚ →
    GapWith G → SubspaceTheoremNumberFieldWith (endA G C₃ C₇ Cₛ Cₚ)

def StGalClosure (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ σ : F →+* ℂ,
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M) (ι : F →+* M)
      (τ : M →+* ℂ), τ.comp ι = σ ∧ Module.finrank ℚ M ≤ d.factorial ∧
      Real.log |(discr M : ℝ)| ≤ C d * (1 + Real.log |(discr F : ℝ)|)

def HeightEmbeddingInvariance : Prop :=
  ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (ι : F →+* M) (n : ℕ)
    (x : Fin n → F), absLogProjectiveHeight (fun i => ι (x i)) = absLogProjectiveHeight x

def StGalHeight : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (g : M ≃+* M) (n : ℕ) (x : Fin n → M),
    absLogProjectiveHeight (fun i => g (x i)) = absLogProjectiveHeight x

def StTrace : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (n : ℕ) (x : Fin n → ℤ) (y : Fin n → M), y ≠ 0 →
    y ⬝ᵥ (fun i => (x i : M)) = 0 →
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ z ⬝ᵥ x = 0 ∧
      Real.log (intSupNorm z) ≤ (Module.finrank ℚ M : ℝ) * absLogProjectiveHeight y + Real.log (Module.finrank ℚ M)

def qA (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  d.factorial * (C d + 1) * (∑ e ∈ Finset.range (d.factorial + 1), A n (R * e) e t) + d.factorial + 1

def StBoundQOf : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ), SubspaceTheoremNumberFieldWith A → StGalClosure C → HeightEmbeddingInvariance →
    StGalHeight → StTrace → SubspaceTheoremRatWith (qA A C)

end AbcNumberFields.RothSubspaceTheorem.Subspace
