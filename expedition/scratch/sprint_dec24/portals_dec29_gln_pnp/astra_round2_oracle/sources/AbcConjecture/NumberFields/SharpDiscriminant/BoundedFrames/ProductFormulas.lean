module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.Implications
public import AbcConjecture.NumberFields.UniformInequality.ExplicitBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.With
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField IsDedekindDomain Filter
open AbcNumberFields.SharpDiscriminant.Core AbcNumberFields.SharpDiscriminant.Rat

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def BoundedPoly (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, Bounded g (q.coeff k)
def AlgBounded (g : ℕ) {γ ι η ζ φ : Type} (𝒜 : Alg γ ι η ζ φ) : Prop :=
  Bounded g 𝒜.D ∧ BoundedPoly g 𝒜.W ∧ (∀ f, BoundedPoly g (𝒜.be f)) ∧ (∀ f i, BoundedPoly g (𝒜.y f i)) ∧
    (∀ f i, BoundedPoly g (𝒜.th f i)) ∧ (∀ f i, BoundedPoly g (𝒜.mz f i)) ∧ ∀ f i, BoundedPoly g (𝒜.zz f i)
def ModelBounded (g : ℕ) {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) : Prop :=
  Bounded g 𝓜.dl ∧ BoundedPoly g 𝓜.W ∧ (∀ f, BoundedPoly g (𝓜.el f)) ∧ (∀ f, BoundedPoly g (𝓜.mp f)) ∧
    ∀ β, Bounded g (𝓜.P β)

theorem eventually_bounded {σ : Type} (P : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, Bounded g P := by
  filter_upwards [eventually_ge_atTop P.totalDegree, eventually_ge_atTop (∑ a ∈ P.support, (P.coeff a).natAbs)]
    with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem eventually_boundedPoly {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : ∀ᶠ g in atTop, BoundedPoly g q := by
  filter_upwards [eventually_ge_atTop q.natDegree,
    (Filter.eventually_all_finset q.support).2 fun k _ => eventually_bounded (q.coeff k)] with g h₁ h₂
  refine ⟨h₁, fun k => ?_⟩
  by_cases hk : q.coeff k = 0
  · rw [hk]
    exact ⟨by simp, by simp⟩
  · exact h₂ k (Polynomial.mem_support_iff.2 hk)

theorem eventually_algBounded {γ ι η ζ φ : Type} [Finite η] [Finite ζ] [Finite φ] (𝒜 : Alg γ ι η ζ φ) :
    ∀ᶠ g in atTop, AlgBounded g 𝒜 :=
  (eventually_bounded _).and <| (eventually_boundedPoly _).and <|
    (eventually_all.2 fun _ => eventually_boundedPoly _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_boundedPoly _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_boundedPoly _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_boundedPoly _).and
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_boundedPoly _)

theorem eventually_modelBounded {γ Φ B : Type} [Finite Φ] [Finite B] {s : ℕ} (𝓜 : Model γ s Φ B) :
    ∀ᶠ g in atTop, ModelBounded g 𝓜 :=
  (eventually_bounded _).and <| (eventually_boundedPoly _).and <|
    (eventually_all.2 fun _ => eventually_boundedPoly _).and <|
    (eventually_all.2 fun _ => eventually_boundedPoly _).and (eventually_all.2 fun _ => eventually_bounded _)

def AlgMainAt (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : Jet K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    denBar p K n (β := β) den ≠ 0 → Input p K n den num e u k P → ∃ 𝒳, Output p K n den num e u a t κ E k' P 𝒳
def MasterAt (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, lp (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → Slow k Q J den → (∀ l, Slow k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, lp (z (.inl (u f))) / J → M ≠ 0 → lp M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ weightedDegreeLE p _ (JetTheory.Kb p) τ γ,
        Input p (JetTheory.Kb p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ Slow κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0
def AlgebraProductFormulaAt {γ σ ν η ζ φ : Type} (𝒜 : Alg γ (σ ⊕ ν) η ζ φ) (δ n C κ₀ k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * lp (c g) ≤ J) → 𝒜.Holds c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → evB c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.mz f i).map (evB c t)).Separable) →
      M ≠ 0 → lp M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → FinitePrime₂ L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (evB c (Alg.pt t L))).Splits →
        (∀ f i, ((𝒜.mz f i).map (evB c (Alg.pt t L))).Splits) → evP c (Alg.pt t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.bv c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.yv c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.zv c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.isCoarse₂ (cls q) = false → δ < (q : ℕ) ∧ ∀ i, Unr (w q) (𝒜.xv c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.yv c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.zv c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (normalisedOrderAt (w q) q (𝒜.bv c t ϑ (cls q)) - 1 - if 𝒜.isCoarse₂ (cls q) then (C * (κ₀ + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.bv c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : O (JetTheory.Kb p) fun _ : σ => n) (R : φ → O (JetTheory.Kb p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ weightedDegreeLE p _ _ 1 k ∧ ∀ f, R f ∈ weightedDegreeLE p _ _ 1 k ∧
              R f ∈ weightedDegreeLE p _ _ (Sum.elim 0 1) κ₀ ∧ 𝒜.Form c p n f Q₀ (R f)) →
        Rel κ m J fun l => t (.inl l)
def FrameInequalityAt {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) (k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * lp (c g) ≤ J) → 𝓜.Holds c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → evB c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (evB c t)).Separable) →
      E ≠ 0 → Q * lp E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → FinitePrime₂ L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (evB c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (evB c fun i => (t i : L))).Splits) → evP c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, Unr (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (normalisedOrderAt (w q) q (𝓜.val c t ϑ (𝓜.ph (β q))) - 𝓜.eps c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.ph βi))‖ →
        Rel κ m J t

def MasterWith (kap : ℕ → ℕ) (thr : ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card α + Fintype.card β + Fintype.card σ + Fintype.card φ ≤ g →
    MasterAt α β σ φ n k (kap g) m (thr g m) (thr g m)
def RatProductFormulaWith (kap : ℕ → ℕ) (thr : ℕ → ℕ → ℕ) : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ ≤ g →
    RatProductFormulaAt σ ν ζ φ n k (kap g) m (thr g m) (thr g m)
def AlgebraProductFormulaWith (loss : ℕ → ℕ → ℕ) (kap : ℕ → ℕ) (thr : ℕ → ℕ → ℕ) : Prop :=
  ∀ (δ n : ℕ) (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : Alg γ (σ ⊕ ν) η ζ φ) (κ₀ k g m : ℕ), 0 < n → 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.mz f i).natDegree ≤ δ) →
    δ + n + κ₀ + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ +
      Fintype.card φ ≤ g → AlgBounded g 𝒜 → AlgebraProductFormulaAt 𝒜 δ n (loss δ n) κ₀ k (kap g) m (thr g m) (thr g m)
def FrameInequalityWith (kap : ℕ → ℕ) (thr : ℕ → ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B) (k g m : ℕ), 0 < s → 0 < k →
    s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g → ModelBounded g 𝓜 →
    FrameInequalityAt 𝓜 k (kap g) m (thr g m) (thr g m)

theorem algMain_iff : AlgMain ↔ ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, AlgMainAt s n k t a κ E k' :=
  Iff.rfl

variable {loss : ℕ → ℕ → ℕ} {kap : ℕ → ℕ} {thr : ℕ → ℕ → ℕ}

theorem MasterWith.master (h : MasterWith kap thr) : Master :=
  fun α β σ φ _ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h α β σ φ n k _ m hn hk le_rfl⟩⟩

theorem RatProductFormulaWith.pf (h : RatProductFormulaWith kap thr) : JetProductFormulaOverRat :=
  fun σ ν ζ φ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h σ ν ζ φ n k _ m hn hk le_rfl⟩⟩

theorem AlgebraProductFormulaWith.pfa (h : AlgebraProductFormulaWith loss kap thr) : AlgebraProductFormula := by
  intro δ n hn
  refine ⟨loss δ n, fun γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 κ₀ k hk hW hm => ?_⟩
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (δ + n + κ₀ + k + Fintype.card γ + Fintype.card σ + Fintype.card ν +
    Fintype.card η + Fintype.card ζ + Fintype.card φ)).and (eventually_algBounded 𝒜)).exists
  exact ⟨_, fun m => ⟨_, _, h δ n γ σ ν η ζ φ 𝒜 κ₀ k g m hn hk hW hm hg hb⟩⟩

theorem FrameInequalityWith.vf (h : FrameInequalityWith kap thr) : FrameInequality := by
  intro γ Φ B _ _ _ s 𝓜 k hs hk
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B)).and
    (eventually_modelBounded 𝓜)).exists
  exact ⟨_, fun m => ⟨_, _, h γ Φ B s 𝓜 k g m hs hk hg hb⟩⟩

def liftThreshold (size : ℕ → ℕ) (thr : ℕ → ℕ → ℕ) (g m : ℕ) : ℕ := (thr (size g) m + 1) * size g
def MasterWithOf (kap : ℕ → ℕ) (size : ℕ → ℕ → ℕ) : Prop :=
  ∀ B : ℕ → ℕ, CalcWith B → MasterWith kap fun g m => (B (size g m) + 1) * size g m
def RatProductFormulaWithOf (size : ℕ → ℕ) : Prop :=
  ∀ (kap : ℕ → ℕ) (thr : ℕ → ℕ → ℕ), MasterWith kap thr → RatProductFormulaWith (kap ∘ size) (liftThreshold size thr)
def AlgebraProductFormulaWithOf (loss : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (kap : ℕ → ℕ) (thr : ℕ → ℕ → ℕ), RatProductFormulaWith kap thr → AlgebraProductFormulaWith loss (kap ∘ size) (liftThreshold size thr)
def FrameInequalityWithOf (loss : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (kap : ℕ → ℕ) (thr : ℕ → ℕ → ℕ), AlgebraProductFormulaWith loss kap thr → FrameInequalityWith (kap ∘ size) (liftThreshold size thr)

theorem frameInequalityWith_of {B : ℕ → ℕ} {size₀ : ℕ → ℕ → ℕ} {size₁ size₂ size₃ : ℕ → ℕ} (hB : CalcWith B)
    (h₀ : MasterWithOf kap size₀) (h₁ : RatProductFormulaWithOf size₁) (h₂ : AlgebraProductFormulaWithOf loss size₂) (h₃ : FrameInequalityWithOf loss size₃) :
    FrameInequalityWith (((kap ∘ size₁) ∘ size₂) ∘ size₃) (liftThreshold size₃ (liftThreshold size₂ (liftThreshold size₁
      fun g m => (B (size₀ g m) + 1) * size₀ g m))) :=
  h₃ _ _ (h₂ _ _ (h₁ _ _ (h₀ B hB)))

end AbcNumberFields.SharpDiscriminant.With
