module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.ProductFormulas
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.LatticeTransference
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.Rescaling

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Rat
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev Jet (ι : Type) : Type := O K fun _ : ι => n
def wittEval {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S := eval₂Hom (WittVector.map (algebraMap K S)) x
def pull {σ ι : Type} (e : σ → ι) : Jet K n σ →ₐ[K] Jet K n ι := ev K _ fun s => uni p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def rel : Pt p β (Jet K n (α ⊕ β)) := fun l =>
  wittEval p K (fun a => uni p _ K (.inl a)) den * uni p _ K (.inr l) - wittEval p K (fun a => uni p _ K (.inl a)) (num l)
def denBar : Jet K n (α ⊕ β) := (wittEval p K (fun a => uni p _ K (.inl a)) den).coeff 0 ^ p ^ (n - 1)
def Vanishes (A : Jet K n (α ⊕ β)) : Prop := ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (α ⊕ β) S),
  (wittEval p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, wittEval p K (x ∘ .inl) den * x (.inr l) = wittEval p K (x ∘ .inl) (num l)) → ev K _ x A = 0
def thick {ι κ : Type} (t : ℝ) (k : ℕ) (r : Pt p κ (Jet K n ι)) : Submodule K (Jet K n ι) :=
  (weightedDegreeGE p (fun _ : κ => n) K 1 t ⊓ weightedDegreeLE p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap

def InverseBound : Prop := ∀ {ι : Type} (c : ℕ) (Dv : WittVector p (Jet K n ι)), 0 < n → Dv.coeff 0 ≠ 0 →
  (∀ j < n, Dv.coeff j ∈ weightedDegreeLE p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (Jet K n ι)), WittVector.map (algebraMap _ _) Dv * E = 1 → ∀ j < n,
    ∃ B ∈ weightedDegreeLE p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (Dv.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
def Retraction [Fintype α] [Fintype β] : Prop := ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  denBar p K n (β := β) den ≠ 0 → ∃ T : Jet K n (α ⊕ β) →ₗ[K] Jet K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 = denBar p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ weightedDegreeLE p _ K τ γ →
      T A ∈ weightedDegreeLE p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ weightedDegreeLE p _ K 1 b → Vanishes p K n den num A →
      denBar p K n den ^ (n * (b - t)) * T A ∈ thick p K n t b (rel p K n den num) * weightedDegreeLE p _ K 1 (b + n * c * b : ℕ)
def TaylorRelationWeightBound : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : Mon fun _ : ι => n) (A : Jet K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ thick p K n t k (fun i => wittEval p K (uni p _ K) (F i)) * weightedDegreeLE p _ K 1 b →
  D p K I A ∈ thick p K n (t - deg p 1 I) k (fun i => wittEval p K (uni p _ K) (F i)) * weightedDegreeLE p _ K 1 (b + c * k)
def BarLeibniz : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ) (A : Jet K n ι)
  (I : Mon fun _ : ι => n), 0 < n → F.totalDegree ≤ c → deg p 1 I < e →
  let g := (wittEval p K (uni p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', deg p 1 I' ≤ deg p 1 I ∧ x = D p K I' (g * A)} * weightedDegreeLE p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ weightedDegreeLE p _ K 1 b → D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * weightedDegreeLE p _ K 1 (b + c * e)
def PullFacts : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ weightedDegreeLE p _ K (τ ∘ e) γ → pull p K n e A ∈ weightedDegreeLE p _ K τ γ) ∧
  (∀ I, ∃ I', deg p 1 I' = deg p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : Pt p ι S) A, ev K _ x (pull p K n e A) = ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (bar p _ K h) = bar p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : Pt p κ (Jet K n σ)) (r' : Pt p κ' (Jet K n ι)) (k : ℕ), Function.Injective e' →
    (∀ i, Eqn n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (null₀ p K n k r).map (pull p K n e).toLinearMap ≤ null₀ p K n k r'
def Clear : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : Jet K n ζ), 0 < n → R ∈ weightedDegreeLE p _ K 1 k →
  ∃ R' : Jet K n (Option ζ), R' ∈ dEq p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (Option ζ) S) (y : Pt p ζ S), (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
def xBar (a : α) : Jet K n (α ⊕ β) := (uni p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
structure Input {σ φ : Type} (e : σ → α) (u : φ → α) (k : ℕ) (P : Jet K n (α ⊕ β)) : Prop where
  deg : P ∈ weightedDegreeLE p _ K 1 k
  loc : ∀ f, ∃ R ∈ weightedDegreeLE p _ K 1 k, Vanishes p K n den num (P - xBar p K n (u f) * R)
  top : ∃ (Q : Jet K n σ) (γ : ℝ) (A : Jet K n α) (j : ℕ), j ≤ k ∧ Q ≠ 0 ∧ Q ∈ dEq p _ K 1 γ ∧ γ ≤ k ∧ A ∈ weightedDegreeLE p _ K 1 k ∧
    Vanishes p K n den num (denBar p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P)
structure Output {σ φ : Type} (e : σ → α) (u : φ → α) (a t κ E k' : ℕ) (P : Jet K n (α ⊕ β))
    (𝒳 : Submodule K (Jet K n (α ⊕ β))) : Prop where
  deg : 𝒳 ≤ weightedDegreeLE p _ K 1 k'
  tau : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ weightedDegreeLE p _ K τ γ → 𝒳 ≤ weightedDegreeLE p _ K τ (a * γ + t₀ * t)
  loc : ∀ f, ∀ X ∈ 𝒳, ∃ B ∈ weightedDegreeLE p _ K 1 k', xBar p K n (u f) ^ a * B ∈ weightedDegreeLE p _ K 1 k' ∧
    denBar p K n den ^ E * (X - xBar p K n (u f) ^ a * B) ∈ null₀ p K n k' (rel p K n den num) * weightedDegreeLE p _ K 1 k'
  top : ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    denBar p K n den ^ E * bar p _ K (rename (fun s => Sum.inl (e s)) h) ∈
      (𝒳 ⊔ null₀ p K n k' (rel p K n den num)) * weightedDegreeLE p _ K 1 k'
end

def AlgMain : Prop := ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : Jet K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    denBar p K n (β := β) den ≠ 0 → Input p K n den num e u k P → ∃ 𝒳, Output p K n den num e u a t κ E k' P 𝒳

abbrev up (p : ℕ) [Fact p.Prime] {α : Type} (F : MvPolynomial α ℤ) : MvPolynomial α (WittVector p (JetTheory.Kb p)) :=
  MvPolynomial.map (Int.castRingHom _) F
def Master : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, lp (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → Slow k Q J den → (∀ l, Slow k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, lp (z (.inl (u f))) / J → M ≠ 0 → lp M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ weightedDegreeLE p _ (JetTheory.Kb p) τ γ,
        Input p (JetTheory.Kb p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ Slow κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def RationalSystemLocalFacts : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)),
    Retraction p K n den num) ∧ TaylorRelationWeightBound p K n ∧ BarLeibniz p K n ∧ PullFacts p K n ∧ Clear p K n
def AlgMainOf : Prop := RationalSystemLocalFacts → AlgMain
def MasterOf : Prop := CalcEx → ShortMultiples → RationalSystemLocalFacts → AlgMain → Master
def ProductFormulaOfLocalFacts : Prop := RationalSystemLocalFacts → Master → JetProductFormulaOverRat

end AbcNumberFields.SharpDiscriminant.Rat
