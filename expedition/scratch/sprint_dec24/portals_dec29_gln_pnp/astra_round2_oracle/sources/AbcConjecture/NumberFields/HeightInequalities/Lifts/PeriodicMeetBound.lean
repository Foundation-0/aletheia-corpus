import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut AbcFoundations.JetTheory.LocalPeriod HCone

namespace MeetLeFree

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {Q : ℕ} [NeZero Q] {Δ Γ Θ : Type}

omit [NeZero p] in
theorem box_pair {D : NameSampleSpace → Γ} {T : NameSampleSpace → Θ} {V : NameSampleSpace → Δ} (h : Indep D T) (hV : FunOf V T) {a : W.M.F}
    (ha : JetTheory.Fix T a) (l : ℝ≥0) : l • FZ W D ⊞₂ (a ⊞₂ l • FZ W V) = a ⊞₂ l • FZ W (pair D V) := by
  have nD := (inInvariantPolarCone_variableFiltration (W := W) h.1).smul l
  have fD : JetTheory.Fix D (l • FZ W D) := fix_smul (fix_varFiltration h.1) l
  have fV : JetTheory.Fix T (l • FZ W V) := (fix_smul (fix_varFiltration (h.2.1.funOf hV)) l).mono hV
  rw [(varFiltration_pair (indep_right h hV)).1, smul_box, box_comm a, (N_cancel_var h nD fD fV ha).2]
  exact box_comm _ _

omit [NeZero Q] in
theorem box_read {j : ℕ} {Z : NameSampleSpace → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : UniformVariablePoint W j}
    (hY : IsMeetRead Z x a l Y) (ha : JetTheory.Fix Z a) {D E : NameSampleSpace → ZMod (p ^ j)} (hu : Unif (pair D E))
    (hi : Indep (pair D E) Z) :
    l • FZ W D ⊞₂ Y E = prZ (pair D E) (a ⊞₂ l • FZ W (pair D (sh (x ∘ Z) (iv E)))) := by
  obtain ⟨-, uE, iDE⟩ := unif_pair_iff.1 hu
  have iD : Indep D (pair Z E) := indep_right (indep_rest iDE hi) (funOf_pair (funOf_snd _ _) (funOf_fst _ _))
  have fV : FunOf (sh (x ∘ Z) (iv E)) (pair Z E) := by fun_of
  have fu : JetTheory.Fix (pair Z E) (a ⊞₂ l • FZ W (sh (x ∘ Z) (iv E))) :=
    fix_box (ha.mono (funOf_fst _ _)) (fix_smul (fix_varFiltration ((iD.2.1).funOf fV)) l |>.mono fV)
  rw [hY.2 E uE (indep_left hi (funOf_snd _ _)), meetAt, proj_congr_of_funOf (by fun_of) (funOf_intVal E),
    ← proj_pair_box_left iD (funOf_snd _ _) ((inInvariantPolarCone_variableFiltration (W := W) iD.1).smul l) (fix_smul (fix_varFiltration iD.1) l) fu,
    box_pair iD fV (ha.mono (funOf_fst _ _))]

theorem fano_le {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : Numbers p n l θ R t J) (hj : j ≤ n) (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.ent
  have hJ : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have τ0 : 0 < J⁻¹ ^ 3 := by positivity
  have τ1 : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hJ
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨τ0.le, by linarith⟩ ⟨by linarith, τ1⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.fano
  have l0 : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root l0]⟩

end MeetLeFree

open MeetLeFree in
theorem meetLeFree : MeetLeFree := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, uE, iE⟩ := exists_indep (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, iD⟩ := exists_indep (ZMod (p ^ j)) (uE.1.pair hs.loc)
  have iDE : Indep D E := indep_right iD (funOf_fst _ _)
  have iT : Indep (pair D E) Z := (indep_third iD iE).symm
  set E' : NameSampleSpace → ZMod (p ^ j) := fun ω => E ω + D ω with hE'
  have fE' : FunOf E' (pair D E) := by rw [hE']; fun_of
  obtain ⟨uE', iE'D⟩ := shift uE iDE.symm (funOf_refl D)
  have part : FunOf (pair D E) (pair D E') := fun ω ω' e => by
    simp only [pair, Prod.mk.injEq, hE'] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have iT' : Indep (pair D E') Z := indep_left iT (funOf_pair (funOf_fst _ _) fE')
  refine leUpToDist_of_one_pair hY.1 (eqv_smul equivariant_varFiltration l) (unif_pair uE uD iDE.symm) ?_
  rw [box_comm (Y _), box_comm (Y E), box_read hY hs.fix (unif_pair uD uE' iE'D.symm) iT',
    box_read hY hs.fix (unif_pair uD uE iDE) iT, proj_congr_of_funOf (funOf_pair (funOf_fst _ _) fE') part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ := fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (pair D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (pair D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ := ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, pair]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, pair]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨gT, gX⟩, ga⟩ := hP (pair D E) S iT size
  have gD : variableMap₂ g D = D := renameVar_eq_of_funOf gT (funOf_fst _ _)
  have gE' : variableMap₂ g E' = E' := renameVar_eq_of_funOf gT fE'
  set V := pair D (sh (x ∘ Z) (iv E')) with hV
  have fV : FunOf V (pair Z (pair D E)) := by rw [hV, hE']; fun_of
  have lV : Loc V := (hs.loc.pair iT.1).funOf fV
  rw [← fix_fixedProj_apply (pair D E) _ g gT, renaming_smul_proj, gT]
  refine (fixedProj_lipschitz _ _ _).trans ?_
  have gV : variableMap₂ g V = pair D (sh (variableMap₂ g (x ∘ Z)) (iv E')) := by
    show pair (variableMap₂ g D) (sh (variableMap₂ g (x ∘ Z)) (iv (variableMap₂ g E'))) = _
    rw [gD, gE']
  rw [g_box, smul_comm, smul_varFiltration g lV, gV]
  refine (dist_box _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (pair D E) := indep_left iT.symm fun ω ω' e => by simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := shift_sh (V := iv E') hs.unif iX (by rw [hE']; fun_of)
  obtain ⟨u₂, i₂⟩ := shift_sh (V := iv E) hs.unif iX (by fun_of)
  obtain ⟨u₃, i₃⟩ := shift_sh (V := iv D) u₂ i₂ (by fun_of)
  have uV : Unif V := unif_pair uD u₁ (indep_right i₁ (funOf_fst _ _)).symm
  have uV' := uV.variableMap₃ g
  rw [gV] at uV'
  have uW := unif_pair uD u₃ (indep_right i₃ (funOf_fst _ _)).symm
  have same : FZ W (pair D (sh (x ∘ Z) (iv E))) = FZ W (pair D (sh (sh (x ∘ Z) (iv E)) (iv D))) := by
    refine varFiltration_congr (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simp only [pair, sh, iv, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : pr (fun ω => pair D (sh (variableMap₂ g (x ∘ Z)) (iv E')) ω ≠ pair D (sh (sh (x ∘ Z) (iv E)) (iv D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (prob_mono₃ fun ω hne => ?_).trans gX
    intro heq
    apply hne
    simp only [pair, sh, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [sh, hS, iv, hE', pair, Function.comp]
    push_cast
    ring
  obtain ⟨half, cost⟩ := fano_le hN hj hs.size.2.2
  have near := mod_fano (eqv_smul (equivariant_varFiltration (W := W)) l) (le_iff.1 ((varFiltration_le_self (W := W)).smul l)) uV' uW hpr half
  rw [same]
  linarith

end AbcNumberFields.E.LiftsP
