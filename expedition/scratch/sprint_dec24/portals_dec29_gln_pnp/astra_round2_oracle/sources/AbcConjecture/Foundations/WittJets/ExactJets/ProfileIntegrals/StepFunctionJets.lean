module
public import AbcConjecture.Foundations.WittJets.ExactJets.ProfileIntegrals.JetProductsDigitSums
import AbcConjecture.Foundations.JetTheory.WindowStep.RaisingLevel

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.StepJets
open HCone JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {n j j' : ℕ}

inductive Gen (D : Digits W) (E : NameSampleSpace → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | jet {η l : ℝ} (h : JetTheory.Par p η l) (hI : win η l ⊆ WindowInterval p) (L : Levels D η l) {j : ℕ} (hj : j ≤ n) :
      Gen D E ((L.G j).up n E) (low D n (windowIndicator η l) j E)
  | top : Gen D E (FZ W E) (FZ W E)

structure Fam (D : Digits W) (γ : ℝ → ℝ≥0) (X : ∀ j, UniformVariablePoint W j) : Prop where
  familyIsBoundedBorelProfile : IsBoundedBorelProfile p γ
  span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : NameSampleSpace → ZMod (p ^ n)⦄, Unif E → Span (Gen D E) ((X j).up n E) (low D n γ j E)
  eqv : ∀ j, Eqv (X j)
  unit : ∀ j (β : (ZMod (p ^ j))ˣ) E, Unif E → X j (fun ω => β * E ω) = X j E
  sh : ∀ (n j j' : ℕ) (i : Fin 2), j ≤ n → j' ≤ n → j ≤ j' + i →
    WindowJets.Sh ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((X j).up n) ((X j').up n)

variable {D : Digits W} [W.IsDense] {E : NameSampleSpace → ZMod (p ^ n)} {γ γ' : ℝ → ℝ≥0} {X X' : ∀ j, UniformVariablePoint W j}

omit [W.IsDense] in
theorem up_self (x : UniformVariablePoint W j) : x.up j = x := funext fun _ => congrArg x (funext fun _ => red_self _)

theorem inner_FZ_low_eq_mul_profileIntegral (hp : 7 ≤ p) (hE : Unif E) (h : IsBoundedBorelProfile p γ) (hj : j ≤ n) :
    ip (FZ W E) (low D n γ j E) = j * profileLogIntegral p γ := by
  have one : FZ W E = low D n 1 n E := by
    rw [← digitSum_one (D := D) hE]
    exact WindowJets.digitSum_congr (fun i hi => by simp [profileOnLowDigits, hi]) E
  rw [one, inner_low_eq_min_mul hp hE WindowJets.isBoundedBorelProfile_one h le_rfl, min_eq_right hj]
  simp [profileInnerProduct, profileLogIntegral]

variable (D) in
theorem exists_gens (hp : 7 ≤ p) (hE : Unif E) : ∃ Ξ', Gens (ResidueFiltrationSum W n E) Ξ' (WindowJets.digitCone D E) (Gen D E) := by
  obtain ⟨Ξ', opp, keeps⟩ := exists_opp D hE
  have mass : ∀ {η l : ℝ} (h : JetTheory.Par p η l) (L : Levels D η l) {j : ℕ} (hj : j ≤ n),
      ip (FZ W E) (low D n (windowIndicator η l) j E) = ip (FZ W E) ((L.G j).up n E) := fun h L j hj => by
    rw [inner_FZ_low_eq_mul_profileIntegral hp hE (isBoundedBorelProfile_windowIndicator _ _) hj, ((L.good j).read_up h hj).2.2.2.2.1 E hE, profileLogIntegral, h.integral_windowIndicator_moments.1]
  refine ⟨Ξ', opp, WindowJets.flat_digitCone hE, keeps, fun x y hx => ?_, fun x y hx => ?_, fun x y x' y' hx hx' => ?_⟩
  · cases hx with
    | jet h hI L hj => exact low_mem (isBoundedBorelProfile_windowIndicator _ _) _
    | top => exact ⟨_, fun _ => WindowJets.isBoundedBorelProfile_one, (digitSum_one hE).symm⟩
  · cases hx with
    | jet h hI L hj => exact near_jet h L hj hE
    | top => exact Near.refl _ _
  · cases hx with
    | jet h hI L hj =>
      cases hx' with
      | jet h' hI' L' hj' =>
        rw [inner_jets h h' hI hI' L L' hj hj' hE, inner_low_eq_min_mul hp hE (isBoundedBorelProfile_windowIndicator _ _) (isBoundedBorelProfile_windowIndicator _ _) hj]
      | top => rw [coneInner_comm, mass h L hj, coneInner_comm]
    | top =>
      cases hx' with
      | jet h' hI' L' hj' => exact (mass h' L' hj').le
      | top => exact le_rfl

namespace Fam
variable (hp : 7 ≤ p) (F : Fam D γ X)
include hp F
theorem near (hj : j ≤ n) (hE : Unif E) : Near (ResidueFiltrationSum W n E) ((X j).up n E) (low D n γ j E) :=
  let ⟨_, G⟩ := exists_gens D hp hE
  G.span_near (F.span hj hE)
theorem inner_up_eq_inner_low (F' : Fam D γ' X') (hj : j ≤ n) (hj' : j' ≤ n) (hE : Unif E) :
    ip ((X j).up n E) ((X' j').up n E) = ip (low D n γ j E) (low D n γ' j' E) :=
  let ⟨_, G⟩ := exists_gens D hp hE
  G.inner_eq_of_span (F.span hj hE) (F'.span hj' hE)
theorem mass (hj : j ≤ n) (hE : Unif E) : ip (FZ W E) ((X j).up n E) = ip (FZ W E) (low D n γ j E) :=
  let ⟨_, G⟩ := exists_gens D hp hE
  G.inner_eq_of_span (.gen .top) (F.span hj hE)
theorem dist_eq (F' : Fam D γ' X') (hj : j ≤ n) (hE : Unif E) :
    dist ((X j).up n E) ((X' j).up n E) = dist (low D n γ j E) (low D n γ' j E) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, ← coneInner_self, ← coneInner_self, ← coneInner_self, ← coneInner_self,
    F.inner_up_eq_inner_low hp F hj hj hE, F'.inner_up_eq_inner_low hp F' hj hj hE, F.inner_up_eq_inner_low hp F' hj hj hE]
end Fam

theorem normal_of_near_digitSum (hp : 7 ≤ p) (hE : Unif E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, IsBoundedBorelProfile p (δ i)) {x : W.M.F}
    (h : Near (ResidueFiltrationSum W n E) x (digitSum D n δ E)) : InInvariantPolarCone x := by
  simpa using (Near.dig hE (by omega) hδ h).1 0

theorem Fam.isNormalPoint₂ (hp : 7 ≤ p) (F : Fam D γ X) (hj : j ≤ n) : IsNormalPoint ((X j).up n) :=
  ⟨(F.eqv j).comp (balanced_red hj), fun _ hE => normal_of_near_digitSum hp hE (isBoundedBorelProfile_profileOnLowDigits F.familyIsBoundedBorelProfile j) (F.near hp hj hE)⟩

theorem fam_jet {η l : ℝ} (h : JetTheory.Par p η l) (hI : win η l ⊆ WindowInterval p) (L : Levels D η l) : Fam D (windowIndicator η l) L.G where
  familyIsBoundedBorelProfile := isBoundedBorelProfile_windowIndicator η l
  span _ _ hj _ _ := .gen (.jet h hI L hj)
  eqv j := (L.good j).isNormalPoint₂.eqv
  unit j := (L.good j).unit
  sh _ _ _ i := sh_jet h L i

theorem fam_zero : Fam D 0 fun _ _ => 0 where
  familyIsBoundedBorelProfile := WindowJets.isBoundedBorelProfile_zero
  span n j _ E hE := by
    have : low D n 0 j E = 0 := by
      rw [← WindowJets.digitSum_zero₂ (D := D) hE]
      exact WindowJets.digitSum_congr (fun i _ => by simp [profileOnLowDigits]) E
    rw [this]
    exact .zero
  eqv _ g _ _ := g_zero g
  unit _ _ _ _ := rfl
  sh _ _ _ _ _ _ _ _ _ _ := rfl

theorem Fam.smul (F : Fam D γ X) (c : ℝ≥0) : Fam D (c • γ) fun j E => c • X j E where
  familyIsBoundedBorelProfile := F.familyIsBoundedBorelProfile.smul c
  span n j hj E hE := by
    have : low D n (c • γ) j E = c • low D n γ j E := by
      rw [low, low, ← WindowJets.digitSum_smul hE (isBoundedBorelProfile_profileOnLowDigits F.familyIsBoundedBorelProfile j)]
      exact WindowJets.digitSum_congr (fun i _ => by simp [profileOnLowDigits]) E
    exact this ▸ (F.span hj hE).smul c
  eqv j g E hE := by rw [smul_comm, F.eqv j g E hE]
  unit j β E hE := by rw [F.unit j β E hE]
  sh n j j' i hj hj' hi := (F.sh n j j' i hj hj' hi).smul c

theorem sh_box {κ : ZMod (p ^ n)} {x x' y y' : UniformVariablePoint W n} (hx : IsNormalPoint x) (hx' : IsNormalPoint x')
    (hxx : ∀ E, Unif E → InInvariantPolarCone (x E ⊞₂ x' E)) (hy : Eqv y) (hy' : Eqv y') (s : WindowJets.Sh κ x y) (s' : WindowJets.Sh κ x' y') :
    WindowJets.Sh κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := fun E E' hE => by
  have regroup : ∀ {L}, Unif (pair L E') →
      (x L ⊞₂ x' L) ⊞₂ (y E' ⊞₂ y' E') = (x L ⊞₂ y E') ⊞₂ (x' L ⊞₂ y' E') := fun hL => by
    obtain ⟨h₁, h₂, ind⟩ := unif_pair_iff.1 hL
    exact (N_prod_var ind (hx.inN _ h₁) (hx'.inN _ h₁) (hxx _ h₁) (hx.eqv.fix h₁) (hx'.eqv.fix h₁) (hy.fix h₂)
      (hy'.fix h₂)).2.2.symm
  beta_reduce
  rw [regroup hE, regroup (WindowJets.unif_shear_one hE κ), s E E' hE, s' E E' hE]

theorem Fam.box (hp : 7 ≤ p) (F : Fam D γ X) (F' : Fam D γ' X') : Fam D (γ + γ') fun j E => X j E ⊞₂ X' j E := by
  have span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : NameSampleSpace → ZMod (p ^ n)⦄, Unif E →
      Span (Gen D E) ((X j).up n E ⊞₂ (X' j).up n E) (low D n (γ + γ') j E) := fun n j hj E hE => by
    have : low D n (γ + γ') j E = low D n γ j E ⊞₂ low D n γ' j E := by
      rw [low, low, low, ← (digitSum_add (isBoundedBorelProfile_profileOnLowDigits F.familyIsBoundedBorelProfile j) (isBoundedBorelProfile_profileOnLowDigits F'.familyIsBoundedBorelProfile j) 1 hE).1]
      exact WindowJets.digitSum_congr (fun i _ => by by_cases hi : i < j <;> simp [profileOnLowDigits, hi]) E
    exact this ▸ (F.span hj hE).box (F'.span hj hE)
  exact {
    familyIsBoundedBorelProfile := F.familyIsBoundedBorelProfile.add F'.familyIsBoundedBorelProfile
    span := span
    eqv j g E hE := by rw [g_box, F.eqv j g E hE, F'.eqv j g E hE]
    unit j β E hE := by rw [F.unit j β E hE, F'.unit j β E hE]
    sh n j j' i hj hj' hi := sh_box (F.isNormalPoint₂ hp hj) (F'.isNormalPoint₂ hp hj)
      (fun E hE =>
        let ⟨_, G⟩ := exists_gens D hp hE
        normal_of_near_digitSum hp hE (isBoundedBorelProfile_profileOnLowDigits (F.familyIsBoundedBorelProfile.add F'.familyIsBoundedBorelProfile) j) (G.span_near (span hj hE)))
      (F.isNormalPoint₂ hp hj').eqv (F'.isNormalPoint₂ hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi) }

variable (D) in
theorem exists_fam (hp : 7 ≤ p) (h : IsWindowProfile p γ) {ε : ℝ} (hε : 0 < ε) : ∃ γ' X, Fam D γ' X ∧ profileLogSqDist p γ γ' < ε := by
  obtain ⟨k, η, l, c, par, lt⟩ := dense_steps hp h hε
  obtain ⟨X, F⟩ : ∃ X, Fam D (∑ i, c i • windowIndicator (η i) (l i)) X := by
    refine Finset.sum_induction _ (fun γ => ∃ X, Fam D γ X) (fun _ _ ⟨_, F⟩ ⟨_, F'⟩ => ⟨_, F.box hp F'⟩)
      ⟨_, fam_zero⟩ fun i _ => ?_
    obtain ⟨L⟩ := exists_levels (D := D) (par i).1
    exact ⟨_, (fam_jet (par i).1 (par i).2 L).smul (c i)⟩
  exact ⟨_, X, F, lt⟩

end AbcFoundations.WittJets.StepJets
