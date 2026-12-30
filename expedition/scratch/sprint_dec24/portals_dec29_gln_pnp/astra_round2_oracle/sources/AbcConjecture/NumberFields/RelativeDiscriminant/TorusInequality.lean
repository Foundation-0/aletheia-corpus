import AbcConjecture.NumberFields.TorusDescent.PlaceClasses
import AbcConjecture.NumberFields.RelativeDiscriminant.ProductFormula

noncomputable section
namespace AbcNumberFields.Relative
open MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.TorusTowers UniformInequality
open AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.V.Taylor (IsPoint)
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcVojtaHyperbolicity (ht)
open Fintype (card)

section Defs
variable {F : Type} [Field F] [NumberField F]

def order (w : FinitePlace F) (x : F) : ℤ := -WithZero.log (w.maximalIdeal.valuation F x)

def InLattice {ι : Type} (w : FinitePlace F) (x v : ι → F) : Prop :=
  ∃ c : F, w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ ∀ l, w (v l / x l - c * order w (x l)) ≤ 1

def LatticeGain {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → F) (V : Matrix σ ι F) (G : ℝ) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ), (∀ w ∉ S, o w = 0) ∧
    finrank ℚ F * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w ∧ ∀ C : Matrix σ σ F, C.det ≠ 0 →
      (∀ w, (∀ a, InLattice w x ((C * V) a)) → o w ≤ -Real.log (w C.det)) ∧
      ∀ w : InfinitePlace F, (∀ a l, w ((C * V) a l / x l) ≤ 1) → o' w ≤ -Real.log (w C.det)

def height {γ : Type} [Fintype γ] (c : γ → F) : ℝ := 1 + ∑ k, ht (c k)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : Locus σ r) (c : 𝓛.γ → F)

def TangentTo (x v : σ ⊕ Fin r → F) : Prop := ∀ i, ∑ l, evalAt c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure At (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) : Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, evalAt c x (𝓛.ρ i) = 0
  jacobian_ne : aeval x (jacobian fun i => subst c (𝓛.ρ i)) ≠ 0
  etale : EtaleAt (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, TangentTo 𝓛 c x (V i)
  dual' : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  tangent' : ∀ k, TangentTo 𝓛 c x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, evalAt c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def Reduced {s r' : ℕ} {ι : Type} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r') ι F) (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def Normal {r' : ℕ} (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
    (Λ : ℝ) : Prop :=
  (∀ b, TangentTo 𝓛 c x (ν b)) ∧ (∀ z : σ → F, ∃ y y', ∀ i, z i = (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m : 𝓞 F, m ≠ 0 ∧ lh m ≤ Λ ∧ (∀ w : FinitePlace F, Reduced x A ν fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, Reduced x A ν fun t => w t ≤ Real.exp Λ

def HasNormalFields (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (g : ℕ) (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) F), card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) ∧ Normal 𝓛 c x A ν Λ

def columnsAt {ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → F) (V : Matrix σ ι F) (A : Matrix (Fin s') ι F)
    (ν : Matrix (Fin r') ι F) : Columns ι s s' r' F :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

def quot (u : Bool × Bool → Fˣ) (b : Bool) (y : F × F × ℤ × ℤ) : F :=
  y.1 / y.2.1 * (u (false, b) : F) ^ y.2.2.1 * (u (true, b) : F) ^ y.2.2.2
end Defs

def ChartChoice : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ]
  (r r' s K k D W l' : ℕ) (𝓛 : Locus σ r) (c : 𝓛.γ → F) (ε : Fin s ≃ σ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D →
  D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → At 𝓛 c x V A → Normal 𝓛 c x A ν Λ →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * (fieldError F + Λ) ≤ J → ∑ l, ht (x l) ≤ K * J → LatticeGain x V (J / k) →
  let z := columnsAt ε x V A ν
  ∃ (u : Bool × Bool → Fˣ) (κ₀ : InfinitePlace F → Chart σ s 𝓛.s r) (κ₁ : FinitePlace F → Chart σ s 𝓛.s r),
    (∀ b, ht (u b : F) ≤ (6 * K + 1) * J) ∧ (∀ κ ∈ Set.range κ₀ ∪ Set.range κ₁, κ.Regular z W) ∧
    (∀ (w : InfinitePlace F) i, w (quot u (κ₀ w).real ((κ₀ w).entry z i)) ≤ 1) ∧
    (∀ (w : FinitePlace F) i, w (quot u (κ₁ w).real ((κ₁ w).entry z i)) ≤ 1) ∧
    finrank ℚ F * J ≤ orderSum (fun κ : Chart σ s 𝓛.s r => quot u κ.real (κ.gain z D W l')) κ₀ κ₁

variable (a : ℕ) (G : ℕ → ℕ)

def ChartModel : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
  (s r r' δ g D W l' : ℕ) (𝓛 : Locus σ r) (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (Λ : ℝ), 0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.Size g →
  card γ' ≤ g → (∀ k, ht (c' k) ≤ Λ) → (∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → At 𝓛 c₀ x V A →
  Normal 𝓛 c₀ x A ν Λ → (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  (HasRelation (G g) (G g * (height c₀ + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : Model γ 𝓛.s Φ Unit) (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → F) (j : 𝓛.γ → γ) (𝒩 : ColumnSymbolCharts σ s 𝓛.s r r' Φ ψ) (ϑ : F) (v : Φ → F), Valid (G g) 𝓜 I ∧ 𝒩.classes.Size (G g) ∧
    Satisfies I c ∧ (∀ k, ht (c k) ≤ G g * (height c₀ + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), Satisfies I c'' → IsPoint 𝓜 c'' T Θ v' →
      𝒩.Fit 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    IsPoint 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧ (∀ f, ht (v f) ≤ G g * (height c₀ + Λ + ∑ l, ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = columnsAt ε x V A ν ∧
    ∀ κ : Chart σ s 𝓛.s r, κ.Regular (columnsAt ε x V A ν) W → κ ∈ Set.range 𝒩.chart

def TorusInequality : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : Locus σ r)
  (c : 𝓛.γ → F) (K k δ l y g Q : ℕ) (x : σ ⊕ Fin r → F) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.Size g → At 𝓛 c x V A → HasNormalFields 𝓛 c x A g Λ →
  (Q + 2) ^ G g * (height c + Λ + scaleLoss (G g) F) ≤ J → ∑ l, ht (x l) ≤ K * J → LatticeGain x V (J / k) →
    HasRelation (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def TorusWith : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L Q s r : ℕ) (𝓛 : Locus (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.s = s → 𝓛.Size (2 ^ 2 ^ L) →
  At 𝓛 c x V A → ((Q + 2) ^ 2 ^ 2 ^ nextLog K k L : ℕ) * (height c + scaleLoss (2 ^ 2 ^ nextLog K k L) F) ≤ J →
  ∑ l, ht (x l) ≤ K * J → LatticeGain x V (J / k) → HasRelation (2 ^ 2 ^ nextLog K k L) (J / (Q + 1)) (x ∘ .inl)

def ChartChoiceOf : Prop := Uniformiser → ArchimedeanScale → ChartChoice
def ChartModelOf : Prop := BoundedLaws → PolyDominatingIterateLaws → ∀ a G G', Four.Step a G G' → ModelAtPoint a G → ChartModel a G'
def TorusInequalityOf : Prop := ScaleLossLaws → PolyDominatingIterateLaws → ChartChoice → ChartSections → ∀ a G G', Four.Step a G G' →
  ChartModel a G → MonomialFormula a G → TorusInequality a G'
def TorusOf : Prop := ScaleLossLaws → PolyDominatingIterateLaws → (∀ a, TorusInequality a (level a 8)) → TorusWith

end AbcNumberFields.Relative
