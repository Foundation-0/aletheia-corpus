import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

theorem leMeet : LeMeet := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P, uP, iP⟩ := exists_indep (ZMod (p ^ j) × ZMod (p ^ j)) hS.loc
  set A : NameSampleSpace → ZMod (p ^ j) := fun ω => (P ω).1
  set E : NameSampleSpace → ZMod (p ^ j) := fun ω => (P ω).2
  have hP : pair A E = P := rfl
  rw [← hP] at uP iP
  refine leUpToDist_of_one_pair hr.eqv hY.1 uP ?_
  obtain ⟨uA, uE, iAE⟩ := unif_pair_iff.1 uP
  have iA : Indep A (pair E Z) := indep_rest iAE iP
  have fE : FunOf E (pair E Z) := LocalPeriod.funOf_fst _ _
  have fZ : FunOf Z (pair E Z) := LocalPeriod.funOf_snd _ _
  set X : NameSampleSpace → ZMod Q := x ∘ Z with hX
  set Wv : NameSampleSpace → ZMod Q := sh X (iv E) with hWv
  set F : W.M.F := l • FZ W Wv with hF
  have fWv : FunOf Wv (pair E Z) := fun ω ω' h => by
    simp only [pair, Prod.mk.injEq] at h
    simp [hWv, hX, sh, iv, h.1, h.2]
  have fa : Fix (pair E Z) a := hS.fix.mono fZ
  have fF : Fix (pair E Z) F := fix_smul ((fix_varFiltration ((uE.1.pair hS.loc).funOf fWv)).mono fWv) l
  have fu : Fix (pair E Z) (a ⊞₂ F) := fix_box fa fF
  have hYE : Y E = prZ E (a ⊞₂ F) := by
    rw [hY.2 E uE (LocalPeriod.indep_left iP (LocalPeriod.funOf_snd A E)), meetAt]
    refine proj_congr_of_funOf (fun ω ω' h => by simp [iv, h]) (fun ω ω' h => ?_) _
    have := congrArg (Int.cast : ℤ → ZMod (p ^ j)) h
    rwa [LocalPeriod.cast_intVal, LocalPeriod.cast_intVal] at this
  have proj : ∀ S : NameSampleSpace → ZMod (p ^ j), Unif S → Indep S (pair E Z) →
      prZ (pair S E) (r S ⊞₂ (a ⊞₂ F)) = r S ⊞₂ Y E := fun S uS iS => by
    rw [hYE]
    exact proj_pair_box_left iS fE (hr.inN S uS) (hr.eqv.fix uS) fu
  obtain ⟨-, -, -, ⟨hlog, ht, htJ⟩, hfano⟩ := hN
  have hJ : 16 ≤ J := by nlinarith
  have hJ0 : 0 < J := by linarith
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJ
  have hinv0 : 0 ≤ J⁻¹ := inv_nonneg.2 hJ0.le
  have h3 : J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one hinv0 (by linarith) (by norm_num)
  have h53 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one hinv0 (by linarith) (by norm_num)
  have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
  obtain ⟨uAE, iAE'⟩ := LocalPeriod.shift uA iA fE
  set Rx : NameSampleSpace → ZMod (p ^ j) := fun ω => ((x (Z ω)).val : ZMod (p ^ j)) with hRx
  obtain ⟨uD, iD⟩ := LocalPeriod.shift (f := fun ω => -Rx ω) uA iA fun ω ω' h => by
    simp only [pair, Prod.mk.injEq] at h
    simp [hRx, h.2]
  set D : NameSampleSpace → ZMod (p ^ j) := fun ω => A ω + -Rx ω with hD
  set κ : ZMod Q → ZMod (p ^ j) := fun w => (w.val : ZMod (p ^ j)) with hκ
  obtain ⟨uD', iD'⟩ := LocalPeriod.shift (f := fun ω => κ (Wv ω)) uD iD fun ω ω' h => congrArg κ (fWv ω ω' h)
  have wrap : pr (fun ω => A ω + E ω ≠ D ω + κ (Wv ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, iv (sh X (iv E)) ω = iv X ω + iv E ω → A ω + E ω = D ω + κ (Wv ω) := fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [iv, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, hRx, hWv, hX]
      rw [show ((sh (x ∘ Z) (iv E) ω).val : ZMod (p ^ j)) = ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (LocalPeriod.prob_mono₃ (B := fun ω => iv (sh X (iv E)) ω ≠ iv X ω + iv E ω)
      fun ω hne hw => hne (sub ω hw)).trans ?_
    have iX : Indep X (iv E) := LocalPeriod.indep_right (LocalPeriod.indep_left iP.symm fun ω ω' h => by simp [hX, h])
      fun ω ω' h => by simp [pair, iv] at h ⊢; rw [h.2]
    refine (prob_wrap_le hS.unif iX (m := m) fun ω => (LocalPeriod.abs_intVal_le E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e : J⁻¹ ^ 5 * J ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hJ0.ne', one_pow]
      have m0 : 0 ≤ m := by linarith [hS.size.1]
      nlinarith [hS.size.2.1, pow_nonneg hinv0 5, pow_nonneg hinv0 3]
  have c1 : dist (r (fun ω => A ω + E ω)) (r fun ω => D ω + κ (Wv ω)) ≤ 1 := by
    refine (mod_fano hr.eqv (le_iff.1 hle) uAE uD' wrap (by linarith)).trans ?_
    have card : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
      calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
        _ ≤ J := hlog.trans htJ
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have l0 : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have nD := hr.inN D uD
  have c2 : r (fun ω => D ω + κ (Wv ω)) ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc r (fun ω => D ω + κ (Wv ω)) ⊞₂ (a ⊞₂ F) = r (fun ω => D ω + κ (Wv ω)) ⊞₂ (F ⊞₂ a) := by rw [box_comm a F]
      _ = (r (fun ω => D ω + κ (Wv ω)) ⊞₂ F) ⊞₂ a :=
          (N_cancel_var iD' (hr.inN _ uD') (hr.eqv.fix uD') fF fa).2
      _ = (r D ⊞₂ F) ⊞₂ a := by rw [hF, shift_box_eq hr.eqv hle uD (LocalPeriod.indep_right iD fWv) κ]
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [← (N_cancel_var iD nD (hr.eqv.fix uD) fF fa).2, box_comm F a]
      _ = (r D ⊞₂ a) ⊞₂ F := (N_cancel_var iD nD (hr.eqv.fix uD) fa fF).2
  have c3 : dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [(N_cancel_var iA (hr.inN A uA) (hr.eqv.fix uA) fa fF).2]
    refine (dist_box_left _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by simp [hD, hRx]
    have := hlo D uD (LocalPeriod.indep_right iD fZ)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ uAE iAE', ← proj _ uA iA, proj_congr_of_funOf (Z' := pair A E) (fun ω ω' h => by
      simp only [pair, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [pair, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (fixedProj_lipschitz _ _ _).trans ((dist_triangle _ (r (fun ω => D ω + κ (Wv ω)) ⊞₂ (a ⊞₂ F)) _).trans ?_)
  have c1' := (dist_box_left _ _ (a ⊞₂ F)).trans c1
  rw [c2] at c1' ⊢
  linarith

end AbcNumberFields.E.LiftsP
