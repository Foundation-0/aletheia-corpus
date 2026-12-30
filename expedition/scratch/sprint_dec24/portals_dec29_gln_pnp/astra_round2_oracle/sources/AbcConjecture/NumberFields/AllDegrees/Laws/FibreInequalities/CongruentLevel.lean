import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.CongruentLevelStatement
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.FibreFinite

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace CurveLevelOf
variable {A : Host} {k : ℕ}

theorem tauAtE_Gam_ne_top (E : A.B.IntegerNodeData₂ k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.tauAtE ℓ (Contact.ev 0 e) (E.Gam e) ≠ ⊤ := by
  have sum := A.dg.summable (Contact.ev 0 e) (E.Gam e) (E.word_hFam (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem sum_lenMod_le_tauZero (hLev : CurveB.LevelStep) (E : A.B.IntegerNodeData₂ k) {s u : A.O} {G : ℕ} (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.Off (0, 1)) (h1 : E.Off ((s : A.F), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, A.B.lenMod ℓ (u ^ G) ((E.fib (0, 1)).step a) ((E.fib ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      CurveB.tauZero A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.lenMod ℓ (u ^ G) ((E.fib (0, 1)).step a)
    ((E.fib ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : HarderNarasimhan.IsIntegerLabel (E.fib (0, 1)) E.RR := E.hnCurve_fiber_of_off h0 ▸ E.intLab_fib h0.1
  have hI1 : HarderNarasimhan.IsIntegerLabel (E.fib ((s : A.F), 1)) E.RR := E.hnCurve_fiber_of_off h1 ▸ E.intLab_fib h1.1
  have hGk : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.RR)).image (fun j : ℕ => (E.RR : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.RR : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.RR : ℝ) := by exact_mod_cast h
      have e0 : (E.fib (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.fib (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.fib ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.fib ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.RR : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, ArithOver.lenMod, e0, e1]
      rw [(A.pl ℓ).T.rel_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.RR : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.RR - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.RR : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.fib (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.fib (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, ArithOver.lenMod, e0]
      rw [(A.pl ℓ).T.rel_of_le (((A.B.bar ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have hin : ∀ j ∈ Finset.range (2 * E.RR),
      f ((E.RR : ℤ) - j) ≤ (A.B.tauAtE ℓ (Contact.ev 0 (j + 1)) (E.Gam (j + 1))).toReal := by
    intro j _
    have hstep := hLev A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, ArithOver.lenMod]
    push_cast
    exact ENNReal.toReal_mono (tauAtE_Gam_ne_top E ℓ (j + 1)) hstep
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ => ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.RR), f ((E.RR : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.RR), (A.B.tauAtE ℓ (Contact.ev 0 (j + 1)) (E.Gam (j + 1))).toReal :=
        Finset.sum_le_sum hin
    _ = CurveB.tauZero A E ℓ := rfl

theorem margin_le (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤ curveMargin 2000 k R H := by
  have hlog : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold curveMargin
  push_cast at hlog hsq ⊢
  nlinarith [mul_nonneg hsq hlog]

end CurveLevelOf

open CurveLevelOf in
theorem curveLevel_of (hSum : CurveB.TorsionSum) (hLev : CurveB.LevelStep) : CurveLevel := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.Off (0, 1) := by
    have h := CurveA.FiberObject.off C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.Off ((s : A.F), 1) := CurveA.FiberObject.off C hsN
  have hfib0 : C.fib 0 = C.E.fib (0, 1) := by simp [Host.Curve.fib]
  have hRR : C.E.RR = k * R := by simp [HarderNarasimhan.Data.RR, C.range]
  set Tot : ℝ := ∑ v, A.D (z v) - A.D (C.fib 0) + curveMargin 2000 k R H with hTot
  set f : ℤ → ℝ := fun a => A.B.lenOff q (u ^ G) ((C.fib 0).step a) ((C.fib s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ Tot := by
    classical
    set S := (Heights.Setup.supp (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := hSum A C.E h0 S
    rw [hRR, C.H_eq] at hT
    simp only [C.lab] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L), A.B.lenMod ℓ (u ^ G) ((C.E.fib (0, 1)).step a)
            ((C.E.fib ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, ArithOver.lenOff, Finset.mul_sum, Host.Curve.fib, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * CurveB.tauZero A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (sum_lenMod_le_tauZero hLev C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, CurveB.tauZero A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ Tot := by
          rw [hTot, hfib0]
          linarith [margin_le k R H]
  have hne : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hne (f := fun a => (L : ℝ) * f a)
    (g := fun _ => Tot) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end AbcNumberFields.DegreeFree.Laws
