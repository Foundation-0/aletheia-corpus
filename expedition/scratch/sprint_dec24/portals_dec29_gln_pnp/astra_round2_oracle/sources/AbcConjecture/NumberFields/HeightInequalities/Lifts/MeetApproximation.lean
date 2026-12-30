import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

namespace MeetNear

variable {p : ℕ} [Fact p.Prime] {W : ResData p} [W.IsDense]

theorem dist_smul_FZ_le_one {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : Numbers p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : NameSampleSpace → ZMod Q} (hA : Unif A) (hB : Unif B)
    (hAB : pr (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • FZ W A) (l • FZ W B) ≤ 1 := by
  have hJ : 16 ≤ J := by nlinarith [hN.ent.2.1, hN.ent.2.2]
  have hJ3 : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hJ 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have hτ0 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := mod_fano (x := fun E : NameSampleSpace → ZMod Q => l • FZ W E) (eqv_smul equivariant_varFiltration l) (le_iff.1 (varFiltration_le_self.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.fano, mul_le_mul_of_nonneg_left hs hl]

end MeetNear

open MeetNear in
theorem meetNear_of (hExistsFresh : ExistsFresh) : MeetNear := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V iV hV E uE hat
  obtain ⟨g, gV, iT⟩ := hExistsFresh iV uE.1
  have uE' : Unif (variableMap₂ g E) := uE.variableMap₃ g
  have hat' : pr (fun ω => variableMap₂ g E ω ≠ rs _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ rs (p ^ j) V ω := (uE.1.pair iV.1).funOf (by fun_of)
    rw [← gV]
    exact (prob_renameVar g loc).trans_le hat
  have red : dist (meetAt Z x a l V) (Y E) = dist (meetAt Z x a l V) (Y (variableMap₂ g E)) := by
    have fM : g • meetAt Z x a l V = meetAt Z x a l V := fix_fixedProj_apply V _ g gV
    rw [← hY.1 g E uE, ← _root_.dist_smul g, fM]
  rw [red, hY.2 _ uE' (LocalPeriod.indep_left iT (LocalPeriod.funOf_fst _ _))]
  clear red hat
  generalize variableMap₂ g E = E' at uE' hat' iT
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 = (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = rs _ V ω → S (pair E' V ω) = V ω - iv E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, hsh⟩, ha⟩ := hP (pair E' V) S iT fun ω => by
    have hm := hS.size.1
    have hv := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = rs _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [iv]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - iv E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, LocalPeriod.cast_intVal, e, rs, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (pair E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have hE' : variableMap₂ h E' = E' := renameVar_eq_of_funOf hT (LocalPeriod.funOf_fst _ _)
  have iX : Indep (x ∘ Z) (pair E' V) := LocalPeriod.indep_left iT.symm fun _ _ e => congrArg x e
  obtain ⟨uA, -⟩ := LocalPeriod.shift_sh (V := iv E') hS.unif iX (by fun_of)
  obtain ⟨uB, -⟩ := LocalPeriod.shift_sh (V := V) hS.unif iX (by fun_of)
  have hmove : variableMap₂ h (sh (x ∘ Z) (iv E')) = sh (variableMap₂ h (x ∘ Z)) (iv E') := by
    conv_rhs => rw [← hE']
    rfl
  have far : pr (fun ω => sh (variableMap₂ h (x ∘ Z)) (iv E') ω ≠ sh (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have hJ : 1 ≤ J := by nlinarith [hN.ent.2.1, hN.ent.2.2]
    have h43 : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hJ) (by norm_num)
    refine (LocalPeriod.prob_le_add hsh hat' fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [sh] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • FZ W (sh (x ∘ Z) (iv E')))) (a ⊞₂ l • FZ W (sh (x ∘ Z) V)) ≤ d + 1 := by
    rw [g_box, smul_comm h l, equivariant_varFiltration h _ uA, hmove]
    exact (dist_box _ _ _ _).trans (add_le_add ha
      (dist_smul_FZ_le_one hN hS.size.2.2 (hmove ▸ uA.variableMap₃ h) uB far))
  have f₁ : Fix (pair Z E') (a ⊞₂ l • FZ W (sh (x ∘ Z) (iv E'))) :=
    fix_box (hS.fix.mono (LocalPeriod.funOf_fst _ _)) (fix_smul ((equivariant_varFiltration.fix uA).mono (by fun_of)) l)
  have f₂ : Fix (pair Z V) (a ⊞₂ l • FZ W (sh (x ∘ Z) V)) :=
    fix_box (hS.fix.mono (LocalPeriod.funOf_fst _ _)) (fix_smul ((equivariant_varFiltration.fix uB).mono (by fun_of)) l)
  have p₁ := fixedProj_eq_of_fix_pair iT.symm (LocalPeriod.funOf_fst _ _) f₁
  rw [proj_congr_of_funOf (LocalPeriod.funOf_intVal E') (by fun_of)] at p₁
  have p₂ := fixedProj_eq_of_fix_pair iT.symm (LocalPeriod.funOf_snd _ _) f₂
  have p₃ := renaming_smul_proj h (pair E' V) (a ⊞₂ l • FZ W (sh (x ∘ Z) (iv E')))
  rw [hT, fix_fixedProj_apply _ _ h hT] at p₃
  unfold meetAt
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (fixedProj_lipschitz _ _ _).trans hu

end AbcNumberFields.E.LiftsP
