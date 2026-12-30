import Mathlib

noncomputable section
namespace MainClauses.Defs
open Filter Topology MeasureTheory

structure IsProfile {W : Type} [TopologicalSpace W] [MeasurableSpace W] (μ : Measure W) (φ : W → ℝ) : Prop where
  nonneg : 0 ≤ φ
  bdd : BddAbove (Set.range φ)
  compact : HasCompactSupport φ
  ae_continuous : ∀ᵐ x ∂μ, ContinuousAt φ x

structure TensorPowers where
  L : ℕ → Type
  [lattice : ∀ m, CompleteLattice (L m)]
  [modular : ∀ m, IsModularLattice (L m)]
  ext {m m'} : (Fin m ↪ Fin m') → CompleteLatticeHom (L m) (L m')
  ext_refl {m} (X : L m) : ext (Function.Embedding.refl _) X = X
  ext_trans {m m' m''} (e : Fin m ↪ Fin m') (e' : Fin m' ↪ Fin m'') (X : L m) : ext (e.trans e') X = ext e' (ext e X)
  T₁ : ℝ → L 1
  T₁_mono : Monotone T₁
  T₁_iSup : ⨆ w, T₁ w = ⊤
  rk : L 1 → ENNReal
  rk_mono : Monotone rk
  rk_modular (X Y) : rk (X ⊔ Y) + rk (X ⊓ Y) = rk X + rk Y
  rk_bot : rk ⊥ = 0
  rk_T₁ (w) : rk (T₁ w) = ENNReal.ofReal w

attribute [instance] TensorPowers.lattice TensorPowers.modular

def TensorPowers.T (P : TensorPowers) {m : ℕ} (i : Fin m) (w : ℝ) : P.L m := P.ext ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩ (P.T₁ w)

def TensorPowers.total (P : TensorPowers) (m : ℕ) (w : ℝ) : P.L m := ⨆ (v : Fin m → ℝ) (_ : ∑ i, v i ≤ w), ⨅ i, P.T i (v i)

structure Shtuka (F W : Type) [Field F] [AddCommGroup W] [Module F W] [TopologicalSpace W] [MeasurableSpace W] (μ : Measure W)
    (P : TensorPowers) where
  K {m} : (Fin m → F) → (W → ℝ) → P.L m
  K_ext {m m'} (e : Fin m ↪ Fin m') {l φ} : l ≠ 0 → IsProfile μ φ → K (Function.extend e l 0) φ = P.ext e (K l φ)
  K_smul {m} {l : Fin m → F} {φ} {a : F} : a ≠ 0 → l ≠ 0 → IsProfile μ φ → K (a • l) φ = K l fun x => φ (a • x)
  s1_compl {m} {l : Fin m → F} {i φ} : l i ≠ 0 → IsProfile μ φ → IsCompl (P.T i (∫ x, φ x ∂μ)) (K l φ)
  s1_degree {m} {l : Fin m → F} {i φ} (w) : l i ≠ 0 → IsProfile μ φ → P.total m w ≤ (P.T i (∫ x, φ x ∂μ) ⊓ P.total m w) ⊔ K l φ
  s1_keeps {m} {l l' : Fin m → F} {i φ χ} : l i ≠ 0 → l' i = 0 → l' ≠ 0 → IsProfile μ φ → IsProfile μ χ →
    K l' χ ≤ (P.T i (∫ x, φ x ∂μ) ⊓ K l' χ) ⊔ K l φ
  s2 {m} {l : Fin m → F} {φ ψ} : l ≠ 0 → IsProfile μ φ → IsProfile μ ψ → K l (φ ⊔ ψ) = K l φ ⊓ K l ψ
  s3 {m} {l l' : Fin m → F} {i φ φ' ψ χ} : l i ≠ 0 → l' i = 0 → l' ≠ 0 → IsProfile μ φ → IsProfile μ φ' → IsProfile μ ψ → IsProfile μ χ →
    (∀ u u', φ u ≠ 0 → φ' u' ≠ 0 → φ u + φ' u' ≤ ψ (u + u')) → K (l + l') ψ ⊓ K l' χ ≤ K l φ ⊔ K l' (φ' + χ)

def St_shtuka_rank : Prop := ∀ (F W : Type) [Field F] [AddCommGroup W] [Module F W] [TopologicalSpace W] [MeasurableSpace W] (μ : Measure W)
  (P : TensorPowers) (X : Shtuka F W μ P) (φ : W → ℝ), IsProfile μ φ →
    (∀ (m : ℕ) (l : Fin m → F) (ψ), l ≠ 0 → IsProfile μ ψ → φ ≤ ψ → X.K l ψ ≤ X.K l φ) ∧
    ∀ w, ∫ x, φ x ∂μ ≤ w → P.rk (P.T₁ w ⊓ X.K (fun _ => 1) φ) = ENNReal.ofReal (w - ∫ x, φ x ∂μ)

end MainClauses.Defs
