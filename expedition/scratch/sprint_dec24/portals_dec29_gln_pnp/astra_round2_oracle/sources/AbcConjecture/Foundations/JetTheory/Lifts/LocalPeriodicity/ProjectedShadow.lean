module

public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.Sizes

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LocalPeriod
open HCone

section Defs
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0)
  (yo : (NameSampleSpace → ZMod q) → W.M.F)

def uu (X : NameSampleSpace → ZMod q) (E : NameSampleSpace → ZMod P) : W.M.F := ρ • yo (sh X fun ω => -iv E ω) ⊞₂ l • FZ W X
open Classical in
def projectedShadow (E : NameSampleSpace → ZMod P) : W.M.F :=
  if h : ∃ X : NameSampleSpace → ZMod q, Unif (pair X E) then prZ E (uu l ρ yo h.choose E) else 0

variable {yo} (hy : Eqv yo) {X : NameSampleSpace → ZMod q} {E : NameSampleSpace → ZMod P}
theorem unif_sub (hu : Unif (pair X E)) : Unif (sh X fun ω => -iv E ω) :=
  let ⟨hX, _, hi⟩ := unif_pair_iff.1 hu
  (shift_sh hX hi (by fun_of)).1
include hy
theorem smul_shadowPoint (hu : Unif (pair X E)) (g : Ren) : g • uu l ρ yo X E = uu l ρ yo (variableMap₂ g X) (variableMap₂ g E) := by
  rw [uu, g_box, smul_comm, hy g _ (unif_sub hu), smul_comm, smul_varFiltration g (unif_pair_iff.1 hu).1.1]
  rfl
theorem fix_shadowPoint (hu : Unif (pair X E)) : Fix (pair X E) (uu l ρ yo X E) :=
  fix_box (fix_of_eqv hy (unif_sub hu) (by fun_of) ρ) (fix_of_eqv equivariant_varFiltration (unif_pair_iff.1 hu).1 (funOf_fst _ _) l)
theorem projectedShadow_eq (hu : Unif (pair X E)) : projectedShadow l ρ yo E = prZ E (uu l ρ yo X E) := by
  have ex : ∃ X : NameSampleSpace → ZMod q, Unif (pair X E) := ⟨X, hu⟩
  obtain ⟨g, hg⟩ := conj' ex.choose_spec.1 hu.1 (sameLaw_of_unif ex.choose_spec hu)
  have gX : variableMap₂ g ex.choose = X := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have gE : variableMap₂ g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  rw [projectedShadow, dite_eq_left ex, ← fixedProj_fix E _ g gE, renaming_smul_proj, smul_shadowPoint l ρ hy ex.choose_spec, gX, gE]
theorem projectedShadow_eqv : Eqv (projectedShadow l ρ yo : (NameSampleSpace → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := exists_indep (ZMod q) hE.1
  have hu := unif_pair hX hE hi
  rw [projectedShadow_eq l ρ hy hu, renaming_smul_proj, smul_shadowPoint l ρ hy hu, projectedShadow_eq l ρ hy (X := variableMap₂ g X) (E := variableMap₂ g E) (hu.variableMap₃ g)]
theorem box_projectedShadow [W.IsDense] {Γ : Type} {Z : NameSampleSpace → Γ} (hu : Unif (pair X E)) (hi : Indep Z (pair X E)) {a : W.M.F}
    (hN : InInvariantPolarCone a) (ha : Fix Z a) : a ⊞₂ projectedShadow l ρ yo E = prZ (pair Z E) (a ⊞₂ uu l ρ yo X E) := by
  rw [proj_pair_box_left hi (funOf_snd _ _) hN ha (fix_shadowPoint l ρ hy hu), projectedShadow_eq l ρ hy hu]
end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : Tower W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (NameSampleSpace → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : ShiftPeriodic T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)
include hj hP hm

omit [W.IsDense] in
theorem per_carry {Δ : Type} {X : NameSampleSpace → ZMod q} {A : NameSampleSpace → Δ} {V : NameSampleSpace → ℤ} {E : NameSampleSpace → ZMod (p ^ n)} (hX : Unif X)
    (hi : Indep X A) (hV : FunOf V A) (hE : FunOf E A) (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (sh X fun ω => V ω - iv E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (indep_right hi fun ω ω' e => by simp only [iv, hV ω ω' e, hE ω ω' e]) fun ω => ⟨?_, ?_⟩
  · refine (pow_dvd_pow _ hj).trans ?_
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res, cast_intVal, sub_self]
  · have h₁ := intValue_nonneg E ω
    have h₂ : (iv E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast intValue_le_modulus E ω
    have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
    have h₄ : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith [(size ω).1, (size ω).2]

include hy
theorem projectedShadow_up : LeUpToDist (ρ * δ) (projectedShadow l ρ yo : (NameSampleSpace → ZMod (p ^ n)) → W.M.F) fun E => l • FZ W E := fun E E₀ hu => by
  obtain ⟨uE, uE₀, iE⟩ := unif_pair_iff.1 hu
  obtain ⟨X, uX, iX⟩ := exists_indep (ZMod q) hu.1
  obtain ⟨uX', iX'⟩ := shift_sh (V := iv E₀) uX iX (by fun_of)
  obtain ⟨uE', iE'⟩ := shift uE iE (funOf_refl E₀)
  obtain ⟨uW, iW⟩ := shift_sh (V := fun ω => -iv E ω) uX iX (by fun_of)
  set E' := fun ω => E ω + E₀ ω with hE'
  have i₀ : Indep E₀ (pair X E) := indep_third iX iE
  have iX'' : Indep (sh X (iv E₀)) (pair E' E₀) := indep_right iX' (by rw [hE']; fun_of)
  have i₁ : Indep E₀ (pair (sh X (iv E₀)) E') := indep_third iX'' iE'
  have p₀ := unif_pair uX uE (indep_right iX (funOf_fst _ _))
  have p₁ := unif_pair uX' uE' (indep_right iX'' (funOf_fst _ _))
  have nF := (inInvariantPolarCone_variableFiltration (W := W) uE₀.1).smul l
  have fF : Fix E₀ (l • FZ W E₀) := fix_smul (fix_varFiltration uE₀.1) l
  have part : FunOf (pair E₀ E') (pair E₀ E) ∧ FunOf (pair E₀ E) (pair E₀ E') := by
    refine ⟨by rw [hE']; fun_of, fun ω ω' e => ?_⟩
    simp only [pair, Prod.mk.injEq, hE'] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [box_comm _ (l • FZ W E₀), box_comm _ (l • FZ W E₀), box_projectedShadow l ρ hy p₁ i₁ nF fF, box_projectedShadow l ρ hy p₀ i₀ nF fF,
    proj_congr_of_funOf part.1 part.2]
  refine (lipschitz_dist_fixedProj_fixedProj_le _ _ _).trans ?_
  have merge : ∀ {Y : NameSampleSpace → ZMod q} {L : NameSampleSpace → ZMod (p ^ n)}, Unif (pair Y L) → Indep E₀ (pair Y L) →
      l • FZ W E₀ ⊞₂ uu l ρ yo Y L = ρ • yo (sh Y fun ω => -iv L ω) ⊞₂ l • FZ W (pair E₀ Y) := fun {Y L} hY hi => by
    rw [uu, box_swap hi nF fF (fix_of_eqv hy (unif_sub hY) (by fun_of) ρ)
      (fix_of_eqv equivariant_varFiltration (unif_pair_iff.1 hY).1 (funOf_fst _ _) l), (varFiltration_pair (indep_right hi (funOf_fst _ _))).1,
      smul_box]
  have same : FZ W (pair E₀ (sh X (iv E₀))) = FZ W (pair E₀ X) := by
    refine varFiltration_congr (by fun_of) fun ω ω' e => ?_
    simp only [pair, Prod.mk.injEq, sh, iv] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [merge p₁ i₁, merge p₀ i₀, same]
  refine (dist_box_right _ _ _).trans ?_
  rw [HCone.dist_smul]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  have carry := per_carry hj hP hm (V := fun ω => iv E ω + iv E₀ ω) (E := E') uW iW (by fun_of) (by rw [hE']; fun_of)
    (fun ω => by simp [cast_intVal, hE']) fun ω => by
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
      have h₁ : (iv E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast intValue_le_modulus E ω
      have h₂ : (iv E₀ ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast intValue_le_modulus E₀ ω
      rw [Int.cast_add]
      constructor <;> linarith [intValue_nonneg E ω, intValue_nonneg E₀ ω]
  convert carry using 3
  funext ω
  simp only [sh]
  push_cast
  ring

theorem projectedShadow_per {E E' : NameSampleSpace → ZMod (p ^ n)} (hu : Unif (pair E E')) :
    dist (ρ • hiN η lam • T.G j E' ⊞₂ projectedShadow l ρ yo (ln E E' p)) (ρ • hiN η lam • T.G j E' ⊞₂ projectedShadow l ρ yo E) ≤
      2 * (ρ * δ) := by
  obtain ⟨uE, uE', iE⟩ := unif_pair_iff.1 hu
  obtain ⟨X, uX, iX⟩ := exists_indep (ZMod q) hu.1
  have fL : FunOf (ln E E' p) (pair E E') := by unfold ln; fun_of
  obtain ⟨uL, iL⟩ : Unif (ln E E' p) ∧ Indep (ln E E' p) E' := shift uE iE (by fun_of)
  have i₀ : Indep E' (pair X E) := indep_third iX iE
  have i₁ : Indep E' (pair X (ln E E' p)) := indep_third (indep_right iX (funOf_pair fL (funOf_snd _ _))) iL
  have p₀ := unif_pair uX uE (indep_right iX (funOf_fst _ _))
  have p₁ := unif_pair uX uL (indep_right iX fL)
  have isNormalPoint₂ := T.GIsNormalPoint j hj.le
  have nG := ((isNormalPoint₂.inN _ uE').smul (hiN η lam)).smul ρ
  have fG : Fix E' (ρ • hiN η lam • T.G j E') := fix_smul (fix_of_eqv isNormalPoint₂.eqv uE' (funOf_refl _) _) ρ
  have part : FunOf (pair E' E) (pair E' (ln E E' p)) := fun ω ω' e => by
    simp only [pair, Prod.mk.injEq, ln] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [box_projectedShadow l ρ hy p₁ i₁ nG fG, box_projectedShadow l ρ hy p₀ i₀ nG fG,
    proj_congr_of_funOf (Z := pair E' (ln E E' p)) (Z' := pair E' E) (by unfold ln; fun_of) part]
  refine (lipschitz_dist_fixedProj_fixedProj_le _ _ _).trans ?_
  have merge : ∀ {L : NameSampleSpace → ZMod (p ^ n)}, Unif (pair X L) → Indep E' (pair X L) →
      ρ • hiN η lam • T.G j E' ⊞₂ uu l ρ yo X L =
        ρ • (yo (sh X fun ω => -iv L ω) ⊞₂ hiN η lam • T.G j E') ⊞₂ l • FZ W X := fun {L} hL hi => by
    rw [uu, (N_cancel_var hi nG fG (fix_of_eqv hy (unif_sub hL) (by fun_of) ρ)
      (fix_of_eqv equivariant_varFiltration uX (funOf_fst _ _) l)).2, smul_box, box_comm (ρ • hiN η lam • T.G j E')]
  rw [merge p₁ i₁, merge p₀ i₀]
  refine (dist_box_right _ _ _).trans ?_
  rw [HCone.dist_smul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  obtain ⟨uW, iW⟩ := shift_sh (V := fun ω => -iv E ω) uX iX (by fun_of)
  obtain ⟨u₂, i₂⟩ := shift_sh (V := fun ω => -(p * iv E' ω)) uW iW (by fun_of)
  have two := hP.two _ E' (unif_pair uW uE' (indep_right iW (funOf_snd _ _)))
  have carry := per_carry hj hP hm (V := fun ω => iv E ω + p * iv E' ω) (E := ln E E' p) u₂ i₂ (by fun_of) fL
    (fun ω => by simp [cast_intVal, ln]) fun ω => by
      have h₀ : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ h₀ n.le_succ
      have h₁ : (iv E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast intValue_le_modulus E ω
      have h₂ : (p : ℝ) * (iv E' ω : ℝ) ≤ (p : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast intValue_le_modulus E' ω) (by positivity)
      have h₄ : 0 ≤ (p : ℝ) * (iv E' ω : ℝ) := mul_nonneg (by positivity) (intValue_nonneg E' ω)
      push_cast
      constructor <;> linarith [intValue_nonneg E ω]
  rw [show (sh (sh (sh X fun ω => -iv E ω) fun ω => -(p * iv E' ω)) fun ω => iv E ω + p * iv E' ω - iv (ln E E' p) ω) =
    sh X fun ω => -iv (ln E E' p) ω from funext fun ω => by simp only [sh]; push_cast; ring] at carry
  exact (dist_triangle _ _ _).trans ((add_le_add ((dist_box_right _ _ _).trans carry) two).trans_eq (two_mul δ).symm)

end AbcFoundations.JetTheory.LocalPeriod
