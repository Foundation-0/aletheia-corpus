import AbelianVarieties.EffectiveTheta.Equations.VanishingForms
import AbelianVarieties.EffectiveTheta.Equations.SmallKernelVectors
import AbelianVarieties.EffectiveTheta.Torsion.Sections
import ForMathlib.Computability.ComputablePredicates

namespace ThetaBound

open AnalyticThetaSeries.K MvPolynomial Height Module Equation

def equationDegree (g N : ℕ) : ℕ := (g + 1) * ((g + 1) * N ^ 2) ^ g

def equationBound (g N : ℕ) : ℕ :=
  N ^ g * N ^ g * ((g + 2) ^ equationDegree g N * ((g + 2) ^ equationDegree g N + equationDegree g N)) +
    equationDegree g N

theorem computable_equationBound : Computable₂ equationBound := by
  have hg : Computable fun x : ℕ × ℕ => x.1 + 1 := ComputabilityAndHeights.ComputableClosure.add .fst (.const 1)
  have hd : Computable fun x : ℕ × ℕ => equationDegree x.1 x.2 :=
    ComputabilityAndHeights.ComputableClosure.mul hg (ComputabilityAndHeights.ComputableClosure.pow (ComputabilityAndHeights.ComputableClosure.mul hg (ComputabilityAndHeights.ComputableClosure.pow .snd (.const 2))) .fst)
  have hn : Computable fun x : ℕ × ℕ => (x.1 + 2) ^ equationDegree x.1 x.2 := ComputabilityAndHeights.ComputableClosure.pow (ComputabilityAndHeights.ComputableClosure.add .fst (.const 2)) hd
  have hN : Computable fun x : ℕ × ℕ => x.2 ^ x.1 := ComputabilityAndHeights.ComputableClosure.pow .snd .fst
  exact ComputabilityAndHeights.ComputableClosure.add (ComputabilityAndHeights.ComputableClosure.mul (ComputabilityAndHeights.ComputableClosure.mul hN hN) (ComputabilityAndHeights.ComputableClosure.mul hn (ComputabilityAndHeights.ComputableClosure.add hn hd))) hd

namespace Equation

theorem exists_rational_relation {A Λ κ L : Type} [Fintype κ] [Field L] [NumberField L] (i : L →+* ℂ) {q : A → κ → ℂ}
    {t : Λ → A} {x : Λ → κ → L} {h : ℝ} (h0 : 0 ≤ h) (hx : ∀ l, Represents i (x l) (q (t l)))
    (hh : ∀ l, logHeight (x l) ≤ h) {d : ℕ}
    (dense : ∀ ρ : (Fin d → κ) → ℂ, (∀ l, ∑ m, ρ m * ∏ j, q (t l) (m j) = 0) → ∀ a, ∑ m, ρ m * ∏ j, q a (m j) = 0)
    {R : MvPolynomial κ ℂ} (hR : R.IsHomogeneous d) (hv : ∀ a, eval (q a) R = 0) {s : κ}
    (hd : ∃ a, eval (q a) (pderiv s R) ≠ 0) :
    ∃ v : (Fin d → κ) → L, (∀ a, eval (q a) (∑ m, C (i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (q a) (pderiv s (∑ m, C (i (v m)) * ∏ j, X (m j) : MvPolynomial κ ℂ)) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ Fintype.card κ ^ d * (Fintype.card κ ^ d * finrank ℚ L + d * h) := by
  obtain ⟨ρ, rfl⟩ := exists_tensor d R hR
  obtain ⟨a, ha⟩ := hd
  have value : ∀ (w : (Fin d → κ) → ℂ) l,
      ∑ m, w m * ∏ j, q (t l) (m j) = 0 ↔ ∑ m, w m * i (∏ j, x l (m j)) = 0 := fun w l => by
    obtain ⟨c, c0, e⟩ := hx l
    rw [← mul_eq_zero_iff_left (pow_ne_zero d c0) (b := ∑ m, w m * i _), Finset.mul_sum, e]
    simp [Finset.prod_mul_distrib, mul_left_comm]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C, eval_prod, eval_X] at hv ha ⊢
  obtain ⟨v, v1, v2, v3, v4⟩ := exists_kernel_vector i (fun l (m : Fin d → κ) => ∏ j, x l (m j))
    (mul_nonneg d.cast_nonneg h0)
    (fun l => (logHeight_prod_le fun _ => x l).trans (by simpa using mul_le_mul_of_nonneg_left (hh l) d.cast_nonneg))
    _ ρ (fun l => (value ρ l).1 (hv _)) ha
  refine ⟨v, dense _ fun l => (value _ l).2 ?_, ⟨a, v2⟩, v3, by simpa using v4⟩
  simpa only [map_sum, map_mul, map_zero] using congrArg i (v1 l)

variable {g N M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : Type}

theorem commonPoint (h : InSiegelHalfSpace₂ Ω) (hN : Even N) (f : κ → ThetaIndex (Fin g) N) : CommonPoint fun a => point N Ω a ∘ f := by
  intro τ _ H hH
  have := Fintype.ofFinite τ
  choose n hn using fun t => (hH t).1
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (IsSection.prod_ne_zero h Finset.univ
    (fun t _ => isSection_form h hN f (hn t)) fun t _ => Function.ne_iff.2 (hH t).2)
  rw [Finset.prod_apply] at ha
  exact ⟨a, fun t => Finset.prod_ne_zero_iff.1 ha t (Finset.mem_univ t)⟩

theorem exists_form (h : InSiegelHalfSpace₂ Ω) (hN : Even N) (N₀ : N ≠ 0) (f : Option (Option (Fin g)) → ThetaIndex (Fin g) N) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous (equationDegree g N) ∧ ∀ a, eval (point N Ω a ∘ f) Q = 0 := by
  obtain ⟨P, hP, hi⟩ := exists_independent_forms (κ := Option (Fin g)) (((g + 1) * N ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hP
  refine exists_vanishing_form _ hP hi fun hi => ?_
  have e := IsSection.card_le h hN N₀ (by positivity) (fun u => isSection_form h hN f (hP u)) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
    mul_pow _ (_ ^ g), ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)

theorem sum_eq_zero_of_torsion [Fintype κ] (dense : TorsionDense) (h : InSiegelHalfSpace₂ Ω) (hN : Even N) (M₀ : M ≠ 0) {d : ℕ}
    (hM : N * d.factorial ∣ M) (f : κ → ThetaIndex (Fin g) N) (ρ : (Fin d → κ) → ℂ)
    (hρ : ∀ l, ∑ m, ρ m * ∏ j, point N Ω (torsion M l) (f (m j)) = 0) (a : V (Fin g)) :
    ∑ m, ρ m * ∏ j, point N Ω a (f (m j)) = 0 := by
  by_contra ha
  obtain ⟨l, hl⟩ := dense g N M d 1 Ω {∑ m, C (ρ m) * ∏ j, X (0, f (m j))} h hN M₀ hM
    (by
      rw [Finset.sum_singleton]
      refine (IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul ?_ _).totalDegree_le
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ ((0 : Fin 1), f (m j)))
    fun H hH => by
      rw [Finset.mem_singleton.1 hH]
      exact ⟨⟨∑ _j : Fin d, Pi.single 0 1, IsWeightedHomogeneous.sum _ _ _ fun m _ =>
        (IsWeightedHomogeneous.prod _ _ _ fun j _ => isWeightedHomogeneous_X ℂ _ _).C_mul _⟩,
        fun _ => a, by simpa using ha⟩
  exact hl _ (Finset.mem_singleton_self _) (by simpa using hρ (l 0))

theorem eval_pderiv_rename {ι : Type} [Fintype ι] [Fintype κ] {f : κ → ι} {b : ι} (hb : b ∉ Set.range f) (x : ι → ℂ)
    (Q : MvPolynomial (Option κ) ℂ) :
    eval x (pderiv b (rename (fun o => o.elim b f) Q)) = eval (x ∘ fun o => o.elim b f) (pderiv none Q) := by
  classical
  have c := sum_pderiv_rename (fun o : Option κ => o.elim b f) x (Pi.single b 1) Q
  have hf : ∀ o, f o ≠ b := fun o h => hb ⟨o, h⟩
  simpa [Fintype.sum_option, Pi.single_apply, hf] using c

theorem exists_equation (rational : TorsionRational) (dense : TorsionDense) {L : Type} [Field L] [NumberField L]
    (z : NullPoint g M L) (hN : Even N) (M₀ : M ≠ 0) (hM : N * (equationDegree g N).factorial ∣ M)
    (e : Option (Option (Fin g)) → ThetaIndex (Fin g) N) (free : ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n,
      Q.IsHomogeneous n → (∀ a, eval ((point N z.Ω a ∘ e) ∘ some) Q = 0) → Q = 0) :
    ∃ v : (Fin (equationDegree g N) → Option (Option (Fin g))) → L,
      (∀ a, eval (point N z.Ω a ∘ e) (∑ m, C (z.i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (point N z.Ω a ∘ e) (pderiv none (∑ m, C (z.i (v m)) * ∏ j, X (m j) : MvPolynomial _ ℂ)) ≠ 0) ∧
      (∃ m, v m = 1) ∧ logHeight v ≤ ((g + 2) ^ equationDegree g N * ((g + 2) ^ equationDegree g N +
        equationDegree g N) : ℕ) * (logHeight z.y + finrank ℚ L) := by
  choose x hx hh using rational g N M L z M₀ (dvd_of_mul_right_dvd hM)
  have h0 := logHeight_nonneg z.y
  obtain ⟨Q, Q0, hQ, hv⟩ := exists_form z.siegel hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) e
  obtain ⟨R, hR, hw, hs⟩ := exists_separable_relation (commonPoint z.siegel hN e) none free _ Q Q0 hQ hv
  obtain ⟨v, v1, v2, v3, v4⟩ := exists_rational_relation z.i (q := fun a => point N z.Ω a ∘ e) (t := torsion M)
    (x := fun l => x l ∘ e) h0 (fun l => (hx l).imp fun c hc => ⟨hc.1, congrArg (· ∘ e) hc.2⟩)
    (fun l => (logHeight_comp_le _ _).trans (hh l)) (sum_eq_zero_of_torsion dense z.siegel hN M₀ hM e) hR hw hs
  refine ⟨v, v1, v2, v3, v4.trans ?_⟩
  rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin, ← Nat.cast_pow]
  generalize (g + 2) ^ equationDegree g N = n
  generalize equationDegree g N = d
  push_cast
  rw [mul_assoc]
  gcongr
  nlinarith [mul_nonneg n.cast_nonneg h0, mul_nonneg (d.cast_nonneg (α := ℝ)) (finrank ℚ L).cast_nonneg]

end Equation

theorem equations_of (kernel : TangentKernel) (rational : TorsionRational) (dense : TorsionDense) :
    Equations equationBound := by
  intro g N M L _ _ z hN hI M₀ hM
  have hd : equationDegree g N ≤ equationBound g N := Nat.le_add_left _ _
  obtain ⟨f, free⟩ := exists_free (p := point N z.Ω) (frame N z.Ω) (commonPoint z.siegel hN id)
    (fun n Q => kernel g N n z.Ω Q z.siegel) fun a => Function.ne_iff.1 (hI _ z.siegel a)
  choose ρ ρ1 ρ2 ρ3 ρ4 using fun b : ThetaIndex (Fin g) N => exists_equation rational dense z hN M₀
    ((mul_dvd_mul_left N (Nat.factorial_dvd_factorial hd)).trans hM) (fun o => o.elim b f) free
  refine ⟨f, _, ρ, hd, free, ?_, fun b hb => ?_⟩
  · refine ((logHeight_join_le ρ ρ3).trans (Finset.sum_le_sum fun b _ => ρ4 b)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right _ _))
      (add_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _))
  · intro P
    have e : P = rename (fun o : Option (Option (Fin g)) => o.elim b f) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) := by
      simp only [P, map_sum, map_mul, map_prod, rename_C, rename_X]
    simp only [e, eval_rename, eval_pderiv_rename hb]
    exact ⟨ρ1 b, ρ2 b⟩

end ThetaBound
