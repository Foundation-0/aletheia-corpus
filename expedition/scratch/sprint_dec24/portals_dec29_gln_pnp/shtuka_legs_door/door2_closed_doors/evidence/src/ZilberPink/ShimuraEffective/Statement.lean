import ZilberPink.Shimura.Statement

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective
open ShimuraZilberPink MvPolynomial

def exponentialTowerBaseTwo : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ exponentialTowerBaseTwo k x

variable {n : ℕ} (L : LieLat n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s

def Index (s : ℕ) : Prop := (∀ γ ∈ Γ, IsAut L J₀ γ) ∧
  ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧ ∀ γ, IsAut L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def IsIrreducibleComponentOf (W Z : Set (Fin n → ℝ)) : Prop := Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ Z) W

def Cut (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (Fr L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, IsForm L J₀ Γ k f) ∧
    V = {J ∈ dom L J₀ | ∀ f ∈ T, ∀ B, IsFrame L J₀ J B → f B = 0}

def OptimalSubvarietyBound (C : ℕ → ℕ) : Prop := ∀ V, Closed L J₀ Γ V → (∃ δ, Cut L J₀ Γ δ V) ∧ ∀ δ, Cut L J₀ Γ δ V →
  {W | Optimal L J₀ Γ V W}.Finite ∧ {W | Optimal L J₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, Optimal L J₀ Γ V W → ∃ Z, Cut L J₀ Γ (C δ) Z ∧ IsIrreducibleComponentOf L J₀ Γ W Z

def lev (M : ℕ) : Subgroup (GL (Fin n) ℤ) :=
  Subgroup.closure {γ | IsAut L J₀ γ ∧ ∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j}

def HasDegreeAndCoeffsLe {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

variable {r : ℕ} (θ : Fin r → Fr L J₀ → ℂ)

def cone (W : Set (Fin n → ℝ)) : Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, IsFrame L J₀ J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

structure Model (M R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, IsForm L J₀ (lev L J₀ M) k (θ i)) ∧
    ∀ j f, IsForm L J₀ (lev L J₀ M) (k * j) f → ∀ x ∈ cone L J₀ θ (dom L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, IsFrame L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ cone L J₀ θ (dom L J₀)
  sep : ∀ J ∈ dom L J₀, ∀ J' ∈ dom L J₀, cone L J₀ θ {J} = cone L J₀ θ {J'} → ∃ γ ∈ lev L J₀ M, J' = act γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ HasDegreeAndCoeffsLe R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, HasDegreeAndCoeffsLe R P) ∧ cone L J₀ θ (dom L J₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def IsZeroSetOfDegreeOver (K : Set ℂ) (δ : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ dom L J₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone L J₀ θ {J}, eval x P = 0}

def HasDegreeLeOverPurelyTranscendental (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def HasComplexityAtMost (ω : ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω) ∧
    let U := Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)
    (∀ x ∈ U, ∀ y ∈ U, Matrix.mulVec (ad L ℚ x) y ∈ U) ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ domain L J₀ U, J = act γ J'}

def OptimalSubvarietiesBounded₂ (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | Optimal L J₀ Γ V W}.Finite ∧ ({W | Optimal L J₀ Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal L J₀ Γ V W → (∃ Z, IsZeroSetOfDegreeOver L J₀ θ K ω Z ∧ IsIrreducibleComponentOf L J₀ Γ W Z) ∧
      ∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S ∧ HasComplexityAtMost L J₀ Γ ω' S

def Bound (M : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), lev L J₀ M ≤ Γ → Γ ≤ lev L J₀ 1 → ∀ V, Closed L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), HasDegreeLeOverPurelyTranscendental D K ∧ ζ ∈ K ∧ IsZeroSetOfDegreeOver L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → HasDegreeLeOverPurelyTranscendental D K → ζ ∈ K → IsZeroSetOfDegreeOver L J₀ θ K δ V →
      OptimalSubvarietiesBounded₂ L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def kap (s : ℕ) : ℕ := ack 20 (s + 9)
def TowerBound₂ (n κ δ e : ℕ) : ℕ := exponentialTowerBaseTwo (n ^ 2 + 99) (δ + e + κ)

def All (P : ∀ {n : ℕ} (_ : LieLat n) (_ : Fin n → ℝ) (_ _ : ℕ), Prop) : Prop :=
  ∀ (n : ℕ) (L : LieLat n) (J₀ : Fin n → ℝ) (M s : ℕ), J₀ ∈ pts L → Small L s → 0 < M → 3 ∣ M → M ≤ s → P L J₀ M s

def Uniform : Prop := All fun L J₀ M _ => ∃ (R r : ℕ) (θ : Fin r → Fr L J₀ → ℂ), ∃ ζ C κ,
  Model L J₀ θ M R ζ ∧ Bound L J₀ θ M ζ C κ
def Written : Prop := All fun {n} L J₀ M _ => ∃ (κ r : ℕ) (θ : Fin r → Fr L J₀ → ℂ), ∃ ζ,
  Model L J₀ θ M κ ζ ∧ Bound L J₀ θ M ζ (TowerBound₂ n κ) κ
def Relative : Prop := All fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → Fr L J₀ → ℂ) ζ,
  Model L J₀ θ M s ζ → Bound L J₀ θ M ζ (TowerBound₂ n (kap s)) (kap s)
def Models : Prop := All fun L J₀ M s => ∃ (r : ℕ) (θ : Fin r → Fr L J₀ → ℂ), ∃ ζ, Model L J₀ θ M (kap s) ζ
def Effective : Prop := All fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → Fr L J₀ → ℂ), ∃ ζ,
  Model L J₀ θ M (kap s) ζ ∧ Bound L J₀ θ M ζ (TowerBound₂ n (kap (kap s))) (kap (kap s))
def EffectiveOptimalBound : Prop := ∀ (n : ℕ) (L : LieLat n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ pts L → Small L s → Index L J₀ Γ s → OptimalSubvarietyBound L J₀ Γ fun δ => ack 22 (δ + s + 1)
def UniformOptimalBound : Prop := ∀ (n : ℕ) (L : LieLat n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
  J₀ ∈ pts L → Arithmetic L J₀ Γ → ∃ C, OptimalSubvarietyBound L J₀ Γ C

theorem le_kap (s : ℕ) : s ≤ kap s := (Nat.le_add_right s 9).trans (lt_ack_right 20 _).le

theorem effective_of (a : Relative) (b : Models) : Effective := fun n L J₀ M s h₀ h₁ h₂ h₃ h₄ => by
  obtain ⟨r, θ, ζ, h⟩ := b n L J₀ M s h₀ h₁ h₂ h₃ h₄
  exact ⟨r, θ, ζ, h, a n L J₀ M (kap s) h₀ ⟨h₁.1.trans (le_kap s), fun i j k => (h₁.2 i j k).trans (by exact_mod_cast le_kap s)⟩
    h₂ h₃ (h₄.trans (le_kap s)) r θ ζ h⟩

end ShimuraEffective
