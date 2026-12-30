import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

def NullMapOfCofactor : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : O K (fun _ : ν => n) →ₐ[K] O K (fun _ : ν' => n)) (r : Pt p κ (O K fun _ : ν => n))
    (r' : Pt p κ' (O K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → O K fun _ : ν => n) (U' : ℕ → φ → O K fun _ : ν' => n),
    (weightedDegreeLE p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ weightedDegreeLE p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (weightedDegreeLE p (fun _ : ν => n) K 1 k ⊓ weightedDegreeLE p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      weightedDegreeLE p (fun _ : ν' => n) K 1 k' ⊓ weightedDegreeLE p (fun _ : ν' => n) K τ' (γ' j)) →
    (null₀ p K n k r).map ψ.toLinearMap ≤ null₀ p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (weightedDegreeLE p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ null₀ p K n k' r') * weightedDegreeLE p (fun _ : ν' => n) K 1 k') →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def RenameCuts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) →
    (weightedDegreeLE p (fun _ : ι => n) K ω γ).map (renameLetters K n f).toLinearMap ≤ weightedDegreeLE p (fun _ : ι' => n) K ω' (c * γ) ∧
    (weightedDegreeGE p (fun _ : ι => n) K ω γ).map (renameLetters K n f).toLinearMap ≤ weightedDegreeGE p (fun _ : ι' => n) K ω' (c * γ)

def MapOEv : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : Pt p ι' S) (G : O K fun _ : ι => n),
    ev K (fun _ : ι' => n) z (renameLetters K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G

def MapOBar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    renameLetters K n f (bar p (fun _ : ι => n) K (X l)) = bar p (fun _ : ι' => n) K (X (f l))

def RelPointRename : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (Witt p)),
    eval₂ (WittVector.map C) (uni p (fun _ : ι' => n) (JetTheory.Kb p)) (rename f P) =
      WittVector.map (renameLetters (JetTheory.Kb p) n f).toRingHom
        (eval₂ (WittVector.map C) (uni p (fun _ : ι => n) (JetTheory.Kb p)) P)

def RelationCuts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι') (e : κ → κ')
    (r : Pt p κ (O K fun _ : ι => n)) (r' : Pt p κ' (O K fun _ : ι' => n)), k ≤ k' →
    (∀ i, r' (e i) = WittVector.map (renameLetters K n f).toRingHom (r i)) →
    (null₀ p K n k r).map (renameLetters K n f).toLinearMap ≤ null₀ p K n k' r'

def PlaceCofactor : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ) (r : Pt p κ (O (JetTheory.Kb p) fun _ : ν => n)) (i : κ)
    (m : Witt p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (uni p (fun _ : ν => n) (JetTheory.Kb p)) (C m * X a - X b * X c) →
    Submodule.span (JetTheory.Kb p) {bar p (fun _ : ν => n) (JetTheory.Kb p) (X a) ^ g} *
        weightedDegreeLE p (fun _ : ν => n) (JetTheory.Kb p) 1 k ≤
      (Submodule.span (JetTheory.Kb p) {bar p (fun _ : ν => n) (JetTheory.Kb p) (X b) ^ g} ⊔
        null₀ p (JetTheory.Kb p) n k' r) * weightedDegreeLE p (fun _ : ν => n) (JetTheory.Kb p) 1 k'

def BalanceKills : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → Witt p),
    0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    KillsAt p n s k' (balancedLetterPoint z U V) (balancedRelation ρ u m) (balancedPlace u s) g (balancedWeight τ) (fun j => γ j / 2) →
    KillsAt p n s k z ρ u g τ γ

end AbcNumberFields.DegreeFree.Homog.Balance
