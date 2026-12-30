import AbcConjecture.NumberFields.Effective.LinearLifts.Statement
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthDefs
import AbcConjecture.NumberFields.Effective.FreeScale.Main
import AbcConjecture.NumberFields.AllDegrees.ExactJets

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.Heights NumberField AbcNumberFields.E AbcNumberFields.E.MachineQ
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

section Values
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : JetTheory.ResData p} {n : ℕ} (ξ : CombOver W n) (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : G.BlockVariableName dep → A → Witt p) (σ : ℝ)
def atomValue (x : G.Atom dep (ι → Witt p)) : W.M.Sub Unit :=
  (ξ Z (Matrix.of (G.fr dep x.y w)) (G.wt dep x.s x.t)).step (x.β * σ)
def wordValue (s : Scale) {V : Type} (y : V → ι → Witt p) (x : LatticeWord (Letter ι V)) : W.M.Sub Unit :=
  (x.bind fun a => G.Scale.S dep s (G.mapPt y a)).eval (atomValue ξ Z w σ)
def baseLength (s : Scale) : ℝ :=
  ValLat.rel ((G.Scale.M dep s (V := ι → Witt p)).eval (atomValue ξ Z w σ))
    ((G.Scale.O dep s (V := ι → Witt p)).eval (atomValue ξ Z w σ))
end Values

def WittPointDictionaryWithBound (D : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : Scale, s.A ≤ D k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ D k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (ζ : Comb W n) (ξ : CombOver W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : G.BlockVariableName dep → A → Witt p) {V : Type}
      (y : V → ι → Witt p), Continued ζ ξ (σ ^ 2) l → Unif (fun ω α => Z α ω) → IsFrame (Matrix.of w) → D k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ D k * baseLength ξ Z w σ s ∧ ∀ x x' : LatticeWord (Letter ι V), x.All (Letter.IsBoundedAdmissibleLetter k) → x'.All (Letter.IsBoundedAdmissibleLetter k) →
        wordSize₂ x + wordSize₂ x' ≤ k →
        |ValLat.rel (wordValue ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (wordValue ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          baseLength ξ Z w σ s * relDim p dep (s.N * σ) y x x'| ≤ 1 / k * baseLength ξ Z w σ s

def SlopeLawsAt (F : Type) [Field F] [NumberField F] (T : Template) (s : Scale) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → logNorm M ≤ m * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, ValuesAdic T Q J q M y e →
    ∃ L : WordSlopeLaws T s m (fun v l => logNorm (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : JetTheory.ResData p) (ζ : Comb W T.n) (ξ : CombOver W T.n) (σ : ℝ)
        (l : ℝ≥0) (τ : 𝓞 F →+* Witt p) (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Z : A → NameSampleSpace → ZMod (p ^ T.n))
        (w : G.BlockVariableName T.dep → A → Witt p), p ≠ q ∧ IsUnit (τ M) ∧ Continued ζ ξ (σ ^ 2) l ∧ Unif (fun ω α => Z α ω) ∧
        IsFrame (Matrix.of w) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
        ∀ y' : T.V → T.ι → Witt p, (∀ v l, (q : Witt p) ^ e v l * y' v l = τ (y v l)) →
          ∀ x ∈ words T s, |ValLat.val (x.eval L.val) -
            ValLat.val ((x.map (G.Atom.map fun v : PointWithRole T => y' v.1)).eval (atomValue ξ Z w σ))| ≤
              wordSize₂ x * (1 / (1200 * (m : ℝ) ^ 6))

def SlopeLawsWith (P : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : Template) (s : Scale) (m : ℕ) (J : ℝ), Hyp T s m → OnePlace T →
    threshold (P m) F ≤ J → SlopeLawsAt F T s m (P m) J

def MachineOf : Prop := ∀ D P : ℕ → ℕ, WittPointDictionaryWithBound D → SlopeLawsWith P → MachineWith (mqF D P)

open Classical in
def ExistsContinued : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → JetTheory.hi η l ≤ JetTheory.lo η l') → 7 ≤ p →
    ∃ 𝒥 : JetTheory.Jets W n η Λ, (𝒥.CurveNorms ∧ HasContinued 𝒥) ∧ ∀ l : Λ, ∃ S : JetTheory.Site W n l η,
      E.LiftsP.FromLevels S ∧ ∀ (j : Fin n) E, Unif E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.inc (S.T.G (j + 1) E)

def ExistsContinuedLevel : Prop :=
  ∀ {A : Arith} (d : Degree A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((mW 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.LiftsS.linearOrder n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : Lev d n, Num S (E.LiftsS.linearOrder n) J t ∧ Big n (E.LiftsS.linearOrder n) (E.LiftsS.linearOrder n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, CombOver (p := P) (A.res P) n, ∀ P ∈ S.W, Continued (S.ζ' P) (ξ P) S.κ' S.lam

def ContinuedLevelOf : Prop := ExistsContinued → ExistsContinuedLevel

end AbcNumberFields.DegreeFree
