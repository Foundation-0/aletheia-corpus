import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings
import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.Cone

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense]

private theorem norm_FZ_le {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : Numbers p n l θ R t J) (hj : j ≤ n)
    {E : NameSampleSpace → ZMod (p ^ j)} (hE : Unif E) : nrm (FZ W E) ≤ t := by
  refine (nrm_le_of_le isNormalPoint_FZ varFiltration_le_self hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : (0 : ℝ) ≤ t := by linarith [hN.ent.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.ent.1)

private theorem mul_dist_FZ_le_one {n j Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : Numbers p n l θ R t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J) {U U' : NameSampleSpace → ZMod (p ^ j) × ZMod Q} (hU : Unif U) (hU' : Unif U')
    (hpr : pr (fun ω => U ω ≠ U' ω) ≤ J⁻¹ ^ 3) : l * dist (FZ W U) (FZ W U') ≤ 1 := by
  obtain ⟨hent, h4, htJ⟩ := hN.ent
  have hJ : 16 ≤ J := by nlinarith
  have hJ0 : 0 < J := by linarith
  have hτ0 : 0 ≤ J⁻¹ ^ 3 := by positivity
  have hτ : J⁻¹ ^ 3 ≤ 1 / 16 := by
    have : J⁻¹ ≤ 1 / 16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hJ
    calc J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one (by positivity) (this.trans (by norm_num)) (by norm_num)
      _ ≤ 1 / 16 := this
  have near := mod_fano (x := FZ W) equivariant_varFiltration (LocalPeriod.leUpToDist_zero_of_le varFiltration_le_self) hU hU' hpr (by linarith)
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have ent : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hτ0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have root : √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card hτ0])
  have fano := hN.fano
  have hl : (0 : ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  calc (l : ℝ) * dist (FZ W U) (FZ W U') ≤ l * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
        refine mul_le_mul_of_nonneg_left (near.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith

private theorem regroup {j : ℕ} {Δ Γ : Type} {q : UniformVariablePoint W j} (hq : IsNormalPoint q) (l : ℝ≥0) {A B : NameSampleSpace → ZMod (p ^ j)}
    {K : NameSampleSpace → Δ} {V : NameSampleSpace → Γ} (hAB : Unif (pair A B)) (hK : Indep (pair A B) K) (hV : FunOf V K) {a : W.M.F}
    (ha : Fix K a) : (q B ⊞₂ l • FZ W (fun ω => A ω + B ω)) ⊞₂ (a ⊞₂ l • FZ W V) =
      (q B ⊞₂ a) ⊞₂ l • FZ W (pair (fun ω => A ω + B ω) V) := by
  obtain ⟨uA, uB, iAB⟩ := unif_pair_iff.1 hAB
  obtain ⟨uS, iS⟩ := LocalPeriod.shift uA iAB (LocalPeriod.funOf_refl B)
  have hK' : Indep (pair (fun ω => A ω + B ω) B) K := hK.mono (by fun_of) (LocalPeriod.funOf_refl K)
  have lV : Loc V := hK.2.1.funOf hV
  rw [box_comm (q B) (l • FZ W _), box_comm a (l • FZ W V),
    box_swap iS hK' ((inInvariantPolarCone_variableFiltration uS.1).smul l) (fix_smul (fix_varFiltration uS.1) l) (hq.inN B uB) (hq.eqv.fix uB)
      (fix_smul ((fix_varFiltration lV).mono hV) l) ha, ← smul_box, ← (varFiltration_pair (hK'.mono (LocalPeriod.funOf_fst _ _) hV)).1]

theorem meetLeMeet : MeetLeMeet := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ hqn hm hH hν
  have hZ : Loc Z := hS.loc
  obtain ⟨E, uE, iE⟩ := exists_indep (ZMod (p ^ j)) hZ
  obtain ⟨U, uU, iU⟩ := exists_indep (ZMod (p ^ j) × ZMod (p ^ j)) (uE.1.pair hZ)
  obtain ⟨A, B, rfl⟩ : ∃ A B : NameSampleSpace → ZMod (p ^ j), U = pair A B := ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨uA, uB, iAB⟩ := unif_pair_iff.1 uU
  obtain ⟨uC, iCB⟩ := LocalPeriod.shift uA iAB (LocalPeriod.funOf_refl B)
  obtain ⟨iTZ, iE'⟩ := iU.assoc iE
  have iABZ : Indep (pair A B) Z := iU.mono (LocalPeriod.funOf_refl _) (LocalPeriod.funOf_snd E Z)
  obtain ⟨uF, iF⟩ := LocalPeriod.shift (f := A) uE iE' (by fun_of)
  have iABF : Indep (pair A B) (pair Z fun ω => E ω + A ω) :=
    (iF.assoc iABZ).2.mono (LocalPeriod.funOf_refl _) (by fun_of)
  have iABE : Indep (pair A B) (pair Z E) := iU.mono (LocalPeriod.funOf_refl _) (by fun_of)
  have iFZ : Indep (fun ω => E ω + A ω) Z := iF.mono (LocalPeriod.funOf_refl _) (LocalPeriod.funOf_snd _ _)
  have uEA : Unif (pair E A) :=
    unif_pair_iff.2 ⟨uE, uA, (iU.mono (LocalPeriod.funOf_fst A B) (LocalPeriod.funOf_fst E Z)).symm⟩
  have hρ' : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : (0 : ℝ) ≤ t := by linarith [hN.ent.2.1]
  set xx := q B ⊞₂ l • FZ W (fun ω => A ω + B ω)
  have fx : Fix (pair A B) xx :=
    fix_box ((hq.eqv.fix uB).mono (LocalPeriod.funOf_snd _ _)) (fix_smul ((fix_varFiltration uC.1).mono (by fun_of)) l)
  have nx : InInvariantPolarCone xx :=
    (N_box_var iCB.symm (hq.inN B uB) (hq.eqv.fix uB) (fix_smul (fix_varFiltration uC.1) l)).2 ((inInvariantPolarCone_variableFiltration uC.1).smul l)
  have hD : nrm xx ≤ 3 * ρ * l * t := by
    have h₁ := hqn B uB
    have h₂ := norm_FZ_le (W := W) hN hj uC
    have hl : (0 : ℝ) ≤ l := l.coe_nonneg
    refine (nrm_box_le _ _).trans ?_
    rw [nrm_smul]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_right hρ' (mul_nonneg hl ht)]
  have me : meet W l q A = prZ A xx := meet_eq hq.eqv l uU
  have key : ∀ {E' : NameSampleSpace → ZMod (p ^ j)}, Unif E' → Indep E' Z → Indep (pair A B) (pair Z E') →
      dist (prZ (pair A E') (xx ⊞₂ (a ⊞₂ l • FZ W (sh (x ∘ Z) (iv E'))))) (meet W l q A ⊞₂ Y E') ≤
        √(6 * ρ * l * t * ν) := by
    intro E' u' i' h'
    have fV : FunOf (sh (x ∘ Z) (iv E')) (pair Z E') := by fun_of
    have hy : Fix (pair Z E') (a ⊞₂ l • FZ W (sh (x ∘ Z) (iv E'))) :=
      fix_box (hS.fix.mono (LocalPeriod.funOf_fst _ _)) (fix_smul ((fix_varFiltration ((hZ.pair u'.1).funOf fV)).mono fV) l)
    have ye : Y E' = prZ E' (a ⊞₂ l • FZ W (sh (x ∘ Z) (iv E'))) := by
      rw [hY.2 E' u' i', meetAt, proj_congr_of_funOf (fun ω ω' e => by simp [iv, e]) (LocalPeriod.funOf_intVal E')]
    have := LocalPeriod.dist_proj_pair_box_le_sqrt h' (LocalPeriod.funOf_fst A B) (LocalPeriod.funOf_snd Z E') fx hy nx (D := 3 * ρ * l * t) (ν := ν)
      (by rw [← me]; exact hm.inN A uA) hD (by rw [← ye]; exact hν E' u')
    rwa [← me, ← ye, show 2 * (3 * (ρ : ℝ) * l * t) * ν = 6 * ρ * l * t * ν by ring] at this
  let S : (ZMod (p ^ j) × ZMod (p ^ j)) × ZMod (p ^ j) → ℤ := fun v =>
    ((v.1.1 + v.1.2).val : ℤ) + (v.2.val : ℤ) - ((v.2 + v.1.1).val : ℤ)
  have hSm : ∀ ω, |(S ((pair (pair A B) E) ω) : ℝ)| ≤ m := fun ω => by
    have h₁ := LocalPeriod.intValue_le_modulus (fun ω => A ω + B ω) ω
    have h₂ := LocalPeriod.intValue_le_modulus E ω
    have h₃ := LocalPeriod.intValue_le_modulus (fun ω => E ω + A ω) ω
    have h₄ := LocalPeriod.intValue_nonneg (fun ω => A ω + B ω) ω
    have h₅ := LocalPeriod.intValue_nonneg E ω
    have h₆ := LocalPeriod.intValue_nonneg (fun ω => E ω + A ω) ω
    have e : (S ((pair (pair A B) E) ω) : ℝ) = iv (fun ω => A ω + B ω) ω + iv E ω - iv (fun ω => E ω + A ω) ω := by
      simp [S, pair, iv]
    have hm' := hS.size.1
    push_cast at h₁ h₂ h₃
    rw [e, abs_le]
    constructor <;> linarith
  have hrs : rs (p ^ j) (S ∘ (pair (pair A B) E)) = B := funext fun ω => by
    simp only [rs, S, Function.comp_apply]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  obtain ⟨g, ⟨gT, gX⟩, gd⟩ := hH (pair (pair A B) E) S iTZ hSm (by rw [hrs]; exact uB)
  rw [hrs] at gd
  have gfun : ∀ {Γ' : Type} {V : NameSampleSpace → Γ'}, FunOf V (pair (pair A B) E) → variableMap₂ g V = V := fun hV => renameVar_eq_of_funOf gT hV
  have gA : variableMap₂ g A = A := gfun (by fun_of)
  have gB : variableMap₂ g B = B := gfun (by fun_of)
  have gE : variableMap₂ g E = E := gfun (by fun_of)
  have iXT : Indep (x ∘ Z) (pair (pair A B) E) := iTZ.symm.mono (fun ω ω' e => by simp [e]) (LocalPeriod.funOf_refl _)
  obtain ⟨u₁, i₁⟩ := LocalPeriod.shift_sh (V := iv fun ω => E ω + A ω) hS.unif iXT (by fun_of)
  obtain ⟨u₃, i₃⟩ :=
    LocalPeriod.shift_sh (V := fun ω => S ((pair (pair A B) E) ω) + iv (fun ω => E ω + A ω) ω) hS.unif iXT (by fun_of)
  have hC : FunOf (fun ω => A ω + B ω) (pair (pair A B) E) := by fun_of
  have uP₁ : Unif (pair (fun ω => A ω + B ω) (sh (x ∘ Z) (iv fun ω => E ω + A ω))) :=
    unif_pair_iff.2 ⟨uC, u₁, (i₁.mono (LocalPeriod.funOf_refl _) hC).symm⟩
  have uP₃ : Unif (pair (fun ω => A ω + B ω) (sh (x ∘ Z) fun ω => S ((pair (pair A B) E) ω) + iv (fun ω => E ω + A ω) ω)) :=
    unif_pair_iff.2 ⟨uC, u₃, (i₃.mono (LocalPeriod.funOf_refl _) hC).symm⟩
  have hg₁ : variableMap₂ g (pair (fun ω => A ω + B ω) (sh (x ∘ Z) (iv fun ω => E ω + A ω))) =
      pair (fun ω => A ω + B ω) (sh (variableMap₂ g (x ∘ Z)) (iv fun ω => E ω + A ω)) := by
    show pair (fun ω => variableMap₂ g A ω + variableMap₂ g B ω) (sh (variableMap₂ g (x ∘ Z)) (iv fun ω => variableMap₂ g E ω + variableMap₂ g A ω)) = _
    rw [gA, gB, gE]
  have far : (l : ℝ) * dist (FZ W (variableMap₂ g (pair (fun ω => A ω + B ω) (sh (x ∘ Z) (iv fun ω => E ω + A ω)))))
      (FZ W (pair (fun ω => A ω + B ω) (sh (x ∘ Z) fun ω => S ((pair (pair A B) E) ω) + iv (fun ω => E ω + A ω) ω))) ≤ 1 := by
    refine mul_dist_FZ_le_one hN hj hS.size.2.2 (uP₁.variableMap₃ g) uP₃ ?_
    rw [hg₁]
    refine (LocalPeriod.prob_mono₃ fun ω hne e => hne (Prod.ext rfl ?_)).trans gX
    show variableMap₂ g (x ∘ Z) ω + _ = (x ∘ Z) ω + _
    rw [e]
    simp only [sh, Function.comp_apply]
    push_cast
    ring
  have hV₃ : ∀ ω, sh (x ∘ Z) (fun ω => S ((pair (pair A B) E) ω) + iv (fun ω => E ω + A ω) ω) ω =
      sh (x ∘ Z) (iv E) ω + (((A ω + B ω).val : ℤ) : ZMod Q) := fun ω => by
    simp only [sh, S, pair, iv]
    push_cast
    ring
  have eF : FZ W (pair (fun ω => A ω + B ω) (sh (x ∘ Z) fun ω => S ((pair (pair A B) E) ω) + iv (fun ω => E ω + A ω) ω)) =
      FZ W (pair (fun ω => A ω + B ω) (sh (x ∘ Z) (iv E))) := by
    refine varFiltration_congr (fun ω ω' e => ?_) (fun ω ω' e => ?_)
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₂ : sh (x ∘ Z) (iv E) ω = sh (x ∘ Z) (iv E) ω' := congrArg Prod.snd e
      exact Prod.ext e₁ (by
        show sh (x ∘ Z) (fun ω => S (pair (pair A B) E ω) + iv (fun ω => E ω + A ω) ω) ω =
          sh (x ∘ Z) (fun ω => S (pair (pair A B) E ω) + iv (fun ω => E ω + A ω) ω) ω'
        rw [hV₃, hV₃, e₂, e₁])
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₃ : sh (x ∘ Z) (fun ω => S ((pair (pair A B) E) ω) + iv (fun ω => E ω + A ω) ω) ω =
          sh (x ∘ Z) (fun ω => S ((pair (pair A B) E) ω) + iv (fun ω => E ω + A ω) ω) ω' := congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have gw : g • ((q B ⊞₂ a) ⊞₂ l • FZ W (pair (fun ω => A ω + B ω) (sh (x ∘ Z) (iv fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • FZ W (variableMap₂ g (pair (fun ω => A ω + B ω) (sh (x ∘ Z) (iv fun ω => E ω + A ω)))) := by
    rw [g_box, g_box, (hq.eqv.fix uB) g gB, smul_comm, smul_varFiltration g uP₁.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • FZ W (pair (fun ω => A ω + B ω) (sh (x ∘ Z) (iv fun ω => E ω + A ω)))))
      ((q B ⊞₂ a) ⊞₂ l • FZ W (pair (fun ω => A ω + B ω) (sh (x ∘ Z) (iv E)))) ≤ d + 1 := by
    rw [gw, ← eF]
    refine (dist_box _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [box_comm (q B), box_comm (q B)]
      exact gd
    · rw [HCone.dist_smul]
      exact far
  have k₁ := key uF iFZ iABF
  have k₂ := key uE iE iABE
  rw [regroup hq l uU iABF (by fun_of) (hS.fix.mono (LocalPeriod.funOf_fst _ _)),
    proj_congr_of_funOf (Z' := pair A E) (fun ω ω' e => by
      simp only [pair, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [pair, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [regroup hq l uU iABE (by fun_of) (hS.fix.mono (LocalPeriod.funOf_fst _ _))] at k₂
  have fixP := fix_fixedProj_apply (pair A E)
    ((q B ⊞₂ a) ⊞₂ l • FZ W (pair (fun ω => A ω + B ω) (sh (x ∘ Z) (iv fun ω => E ω + A ω)))) g (gfun (by fun_of))
  rw [renaming_smul_proj, gfun (by fun_of)] at fixP
  have mid := (fixedProj_lipschitz (pair A E) _ _).trans move
  rw [fixP] at mid
  refine leUpToDist_of_one_pair hY.1 (meet_eqv hq.eqv l) uEA ?_
  rw [box_comm (Y _), box_comm (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (meet W l q A ⊞₂ Y fun ω => E ω + A ω)
    (prZ (pair A E) ((q B ⊞₂ a) ⊞₂ l • FZ W (pair (fun ω => A ω + B ω) (sh (x ∘ Z) (iv fun ω => E ω + A ω)))))
    (prZ (pair A E) ((q B ⊞₂ a) ⊞₂ l • FZ W (pair (fun ω => A ω + B ω) (sh (x ∘ Z) (iv E)))))
    (meet W l q A ⊞₂ Y E)]

end AbcNumberFields.E.LiftsP
