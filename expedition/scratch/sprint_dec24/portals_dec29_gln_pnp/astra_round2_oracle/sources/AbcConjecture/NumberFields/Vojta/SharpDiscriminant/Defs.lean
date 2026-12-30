module
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Sharp
open NumberField Module AbcVojtaHyperbolicity Filter Matrix

structure Ambient (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)] :
    Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  val : ∀ i, L → F i
  val_one : ∀ᶠ i in U, val i 1 = 1
  val_add : ∀ x y, ∀ᶠ i in U, val i (x + y) = val i x + val i y
  val_mul : ∀ x y, ∀ᶠ i in U, val i (x * y) = val i x * val i y
  bounded : ∀ x, ∃ C : ℝ, ∀ᶠ i in U, ht (val i x) ≤ C * J i
  complete : ∀ (a : ∀ i, F i) (C : ℝ), (∀ᶠ i in U, ht (a i) ≤ C * J i) → ∃ x, ∀ᶠ i in U, val i x = a i

attribute [instance] Ambient.field Ambient.charZero

def Ambient.Slow {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (𝔸 : Ambient U J F) (x : 𝔸.L) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ i in U, ht (𝔸.val i x) ≤ ε * J i

def absAt (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)

structure Setting : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : Ambient U J fun _ => ℚ
  E : ℕ → Finset Nat.Primes
  η : ℝ
  mass : ∀ᶠ i in U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * J i

structure Sheet (𝒮 : Setting) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  ι : K →+* 𝒮.𝔸.L
  κ : IntermediateField ℚ K
  mem_iff : ∀ x, x ∈ κ ↔ 𝒮.𝔸.Slow (ι x)
  onto : ∀ y, 𝒮.𝔸.Slow y → ∃ x, ι x = y
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] Sheet.field Sheet.charZero

namespace Sheet
variable {𝒮 : Setting} (X : Sheet 𝒮)

def IsLevel (Φ : Finset X.K) : Prop :=
  (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 + (X.T i)⁻¹ ∈ Φ

def Allowed (i : ℕ) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ 𝒮.E i → absAt w (𝒮.𝔸.val i (X.ι f)) = 1

def dlog {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : X.K) : Fin r → 𝒮.𝔸.L := fun a => X.ι (v a f / f)

def localVol {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) : ℝ :=
  ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.Allowed i w (f k)},
    absAt w (𝒮.𝔸.val i (Matrix.of fun a k => m (f.1 k) a).det)

def vol {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) : ℝ :=
  limsup (fun i => (∑ᶠ w, Real.log (X.localVol Φ m i w)) / 𝒮.J i) 𝒮.U

def Short {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (a : Fin r) (μ : ℝ) : Prop :=
  ∀ᶠ i in 𝒮.U, ∀ w, ∀ f ∈ Φ, X.Allowed i w f →
    absAt w (𝒮.𝔸.val i (m f a)) ≤ w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1

def HasShortBasis {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ a, X.Short Φ (fun f => e *ᵥ X.dlog v f) a μ

def IsFree {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def IsInvolutive {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.IsFree v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def excess {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.vol Φ (X.dlog X.D) - X.vol Φ (X.dlog v)

def HasIntegrals {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧ ∀ a k, v a (t k) = 0
end Sheet

def AmbientExists : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)], Tendsto J U atTop → Nonempty (Ambient U J F)

def SheetExists : Prop := ∀ 𝒮 : Setting, (∀ y : Finset 𝒮.𝔸.L, ∃ X : Sheet 𝒮,
    X.ι.fieldRange = Subfield.closure ({x | 𝒮.𝔸.Slow x} ∪ y)) ∧ ∀ X : Sheet 𝒮, X.IsInvolutive X.D

open Classical in
def FrameBoundAlongSequence : Prop := ∀ (𝒮 : Setting) (X : Sheet 𝒮) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, logJac X.D (ξ β) ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ b : Option Nat.Primes → B,
    ∑ᶠ w, (Real.log (absAt w (𝒮.𝔸.val i (X.ι (logJac X.D (ξ (b w)))))) -
      w.elim 0 fun q => if ∃ k, absAt w (𝒮.𝔸.val i (X.ι (ξ (b w) k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i

def ExcessMono : Prop := ∀ (𝒮 : Setting) (X : Sheet 𝒮) (Φ Φ' : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.IsLevel Φ → X.IsLevel Φ' → Φ ⊆ Φ' → X.IsFree v → X.excess Φ v ≤ X.excess Φ' v

def AlgebraicLeaves : Prop := ∀ (𝒮 : Setting) (X : Sheet 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ), 0 < lam → X.IsLevel Φ → X.IsInvolutive v →
    (∀ Φ', X.IsLevel Φ' → Φ ⊆ Φ' → X.HasShortBasis Φ' v (-lam)) → X.HasIntegrals v

def LeafSpace : Prop := ∀ (𝒮 : Setting) (X : Sheet 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.IsLevel Φ → X.IsFree v → X.HasIntegrals v → X.excess Φ v ≤ 𝒮.η

def FreePoints : Prop := ∀ (𝒮 : Setting) (X : Sheet 𝒮) (Φ : Finset X.K), X.IsLevel Φ →
  ∀ ε > (0 : ℝ), X.HasShortBasis Φ X.D (𝒮.η + ε)

def FrameBoundAlongSequenceOf : Prop := DualExists → Gate {1} → FrameBoundAlongSequence

end AbcNumberFields.V.Sharp
