module
public import AbcConjecture.Foundations.WittJets.ExactJets.StepFunctionDensity
public import AbcConjecture.Foundations.JetTheory.WindowJets.Shear
import AbcConjecture.Foundations.WittJets.ExactJets.ProfileIntegrals.RefinementLimit

@[expose] public section
open scoped NNReal
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p}

structure Sys (D : Digits W) where
  Z : (ℝ → ℝ≥0) → ∀ j, UniformVariablePoint W j
  p7 : 7 ≤ p
  zero : ∀ γ E, IsWindowProfile p γ → Unif E → Z γ 0 E = 0
  isNormalPoint₂ : ∀ γ j, IsWindowProfile p γ → IsNormalPoint (Z γ j)
  unit : ∀ γ j (β : (ZMod (p ^ j))ˣ) E, IsWindowProfile p γ → Unif E → Z γ j (fun ω => β * E ω) = Z γ j E
  sh : ∀ γ (n j j' : ℕ) (i : Fin 2), IsWindowProfile p γ → j ≤ n → j' ≤ n → j ≤ j' + i →
    WindowJets.Sh ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  near : ∀ γ j E, IsWindowProfile p γ → Unif E → Near (ResidueFiltrationSum W j E) (Z γ j E) (digitSum D j (fun _ => γ) E)
  gram : ∀ γ γ' (n j j' : ℕ) E, IsWindowProfile p γ → IsWindowProfile p γ' → j ≤ n → j' ≤ n → Unif E →
    ip ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j' : ℕ) * profileInnerProduct p γ γ'
  mass : ∀ γ j E, IsWindowProfile p γ → Unif E → ip (FZ W E) (Z γ j E) = j * profileLogIntegral p γ
  link : ∀ η l, JetTheory.Par p η l → win η l ⊆ WindowInterval p → ∀ (L : Levels D η l) j E, Unif E → Z (windowIndicator η l) j E = L.G j E

abbrev Sys.G {D : Digits W} (S : Sys D) (γ : ℝ → ℝ≥0) (n j : ℕ) : UniformVariablePoint W n := (S.Z γ j).up n

variable [W.IsDense] {D : Digits W}

theorem exists_sys (D : Digits W) (hp : 7 ≤ p) : Nonempty (Sys D) := by
  classical
  let A := fun γ (h : IsWindowProfile p γ) => (StepJets.exists_app D hp h).some
  let Z : (ℝ → ℝ≥0) → ∀ j, UniformVariablePoint W j := fun γ => if h : IsWindowProfile p γ then (A γ h).Z else fun _ _ => 0
  have eq : ∀ {γ} (h : IsWindowProfile p γ), Z γ = (A γ h).Z := fun h => dite_eq_left h
  exact ⟨{
    Z := Z
    p7 := hp
    zero γ E h hE := eq h ▸ (A γ h).zero hE
    isNormalPoint₂ γ j h := eq h ▸ (A γ h).isNormalPoint₂ j
    unit γ j β E h hE := eq h ▸ (A γ h).unit β hE
    sh γ n j j' i h := eq h ▸ (A γ h).sh i
    near γ j E h hE := eq h ▸ (A γ h).near hE
    gram γ γ' n j j' E h h' hj hj' hE := by
      rw [eq h, eq h']
      exact (A γ h).gram (A γ' h') hj hj' hE
    mass γ j E h hE := eq h ▸ (A γ h).mass hE
    link η l h hI L j E hE := eq (profile_oneA hI) ▸ (A _ (profile_oneA hI)).eq_fam (StepJets.fam_jet h hI L) hE }⟩

end AbcFoundations.WittJets
