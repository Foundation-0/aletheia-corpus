/- Reading edition
Constructs homogeneous relations among theta constants with characteristics having
controlled height via a Siegel-type argument and torsion density, deriving explicit
computable constants for the projective chart bound hypothesis.
-/

import P.Periods.H.HomogeneousRelationsAndFreeCoordinates
import P.Periods.L.LogarithmicHeightsOfKernelSeparators
import P.Periods.T.ThetaConstantsAsLineBundleSections
import P.AdditionalResults.C.ComputableFunctionClosureRules

namespace PeriodLatticeRealization

open Transcendence.K MvPolynomial Height Module PolyIntegerPoints

def relationDegree2 (g N : ℕ) : ℕ := (g + 1) * ((g + 1) * N ^ 2) ^ g

def projectionBoundConstant (g N : ℕ) : ℕ :=
  N ^ g * N ^ g * ((g + 2) ^ relationDegree2 g N * ((g + 2) ^ relationDegree2 g N + relationDegree2 g N)) +
    relationDegree2 g N

theorem computable_projectionBound : Computable₂ projectionBoundConstant := by
  have hg : Computable fun x : ℕ × ℕ => x.1 + 1 := Computable2.tailComplementSum.add .fst (.const 1)
  have hd : Computable fun x : ℕ × ℕ => relationDegree2 x.1 x.2 :=
    Computable2.tailComplementSum.mul hg (Computable2.tailComplementSum.pow (Computable2.tailComplementSum.mul hg (Computable2.tailComplementSum.pow .snd (.const 2))) .fst)
  have hn : Computable fun x : ℕ × ℕ => (x.1 + 2) ^ relationDegree2 x.1 x.2 := Computable2.tailComplementSum.pow (Computable2.tailComplementSum.add .fst (.const 2)) hd
  have hN : Computable fun x : ℕ × ℕ => x.2 ^ x.1 := Computable2.tailComplementSum.pow .snd .fst
  exact Computable2.tailComplementSum.add (Computable2.tailComplementSum.mul (Computable2.tailComplementSum.mul hN hN) (Computable2.tailComplementSum.mul hn (Computable2.tailComplementSum.add hn hd))) hd

namespace PolyIntegerPoints

theorem exists_small_height_relation {A Λ κ L : Type} [Fintype κ] [Field L] [NumberField L] (i : L →+* ℂ) {q : A → κ → ℂ}
    {t : Λ → A} {x : Λ → κ → L} {h : ℝ} (h0 : 0 ≤ h) (hx : ∀ l, LatticeDescription i (x l) (q (t l)))
    (hh : ∀ l, logHeight (x l) ≤ h) {d : ℕ}
    (dense : ∀ ρ : (Fin d → κ) → ℂ, (∀ l, ∑ m, ρ m * ∏ j, q (t l) (m j) = 0) → ∀ a, ∑ m, ρ m * ∏ j, q a (m j) = 0)
    {R : MvPolynomial κ ℂ} (hR : R.IsHomogeneous d) (hWitness : ∀ a, eval (q a) R = 0) {s : κ}
    (hd : ∃ a, eval (q a) (pderiv s R) ≠ 0) :
    ∃ v : (Fin d → κ) → L, (∀ a, eval (q a) (∑ m, C (i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (q a) (pderiv s (∑ m, C (i (v m)) * ∏ j, X (m j) : MvPolynomial κ ℂ)) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ Fintype.card κ ^ d * (Fintype.card κ ^ d * finrank ℚ L + d * h) := by
  obtain ⟨ρ, rfl⟩ := exists_monomial_expansion4 d R hR
  obtain ⟨a, ha⟩ := hd
  have value : ∀ (w : (Fin d → κ) → ℂ) l,
      ∑ m, w m * ∏ j, q (t l) (m j) = 0 ↔ ∑ m, w m * i (∏ j, x l (m j)) = 0 := fun w l => by
    obtain ⟨c, c0, e⟩ := hx l
    rw [← mul_eq_zero_iff_left (pow_ne_zero d c0) (b := ∑ m, w m * i _), Finset.mul_sum, e]
    simp [Finset.prod_mul_distrib, mul_left_comm]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C, eval_prod, eval_X] at hWitness ha ⊢
  obtain ⟨v, v1, v2, v3, hBound64⟩ := exists_bounded_kernel_separator i (fun l (m : Fin d → κ) => ∏ j, x l (m j))
    (mul_nonneg d.cast_nonneg h0)
    (fun l => (logHeight_prod_le_sum fun _ => x l).trans (by simpa using mul_le_mul_of_nonneg_left (hh l) d.cast_nonneg))
    _ ρ (fun l => (value ρ l).1 (hWitness _)) ha
  refine ⟨v, dense _ fun l => (value _ l).2 ?_, ⟨a, v2⟩, v3, by simpa using hBound64⟩
  simpa only [map_sum, map_mul, map_zero] using congrArg i (v1 l)

variable {g N M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : Type}

theorem theta_simultaneous_nonvanishing (h : CellAssignment Ω) (hN : Even N) (f : κ → LayeredIndex (Fin g) N) : HasSimultaneousNonvanishing fun a => trivialAbelianVariety N Ω a ∘ f := by
  intro τ _ H hH
  have := Fintype.ofFinite τ
  choose n hn using fun t => (hH t).1
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (IsWeightedAutomorphic.prod_ne_zero2 h Finset.univ
    (fun t _ => isSection_eval_homogeneous h hN f (hn t)) fun t _ => Function.ne_iff.2 (hH t).2)
  rw [Finset.prod_apply] at ha
  exact ⟨a, fun t => Finset.prod_ne_zero_iff.1 ha t (Finset.mem_univ t)⟩

theorem exists_homogeneous_chart_numerator (h : CellAssignment Ω) (hN : Even N) (N₀ : N ≠ 0) (f : Option (Option (Fin g)) → LayeredIndex (Fin g) N) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous (relationDegree2 g N) ∧ ∀ a, eval (trivialAbelianVariety N Ω a ∘ f) Q = 0 := by
  obtain ⟨P, hP, hi⟩ := exists_independent_homogeneous_family (κ := Option (Fin g)) (((g + 1) * N ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hP
  refine exists_relation_of_dependent_evals _ hP hi fun hi => ?_
  have e := IsWeightedAutomorphic.card_le_of_linearIndependent2 h hN N₀ (by positivity) (fun u => isSection_eval_homogeneous h hN f (hP u)) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
    mul_pow _ (_ ^ g), ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)

theorem relation_extends_from_torsion [Fintype κ] (dense : TorsionEvaluationDensity) (h : CellAssignment Ω) (hN : Even N) (M₀ : M ≠ 0) {d : ℕ}
    (hM : N * d.factorial ∣ M) (f : κ → LayeredIndex (Fin g) N) (ρ : (Fin d → κ) → ℂ)
    (hρ : ∀ l, ∑ m, ρ m * ∏ j, trivialAbelianVariety N Ω (scaledShiftPoint M l) (f (m j)) = 0) (a : V (Fin g)) :
    ∑ m, ρ m * ∏ j, trivialAbelianVariety N Ω a (f (m j)) = 0 := by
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

theorem eval_pderiv_rename_elim {ι : Type} [Fintype ι] [Fintype κ] {f : κ → ι} {b : ι} (hb : b ∉ Set.range f) (x : ι → ℂ)
    (Q : MvPolynomial (Option κ) ℂ) :
    eval x (pderiv b (rename (fun o => o.elim b f) Q)) = eval (x ∘ fun o => o.elim b f) (pderiv none Q) := by
  classical
  have c := sum_pderiv_rename2 (fun o : Option κ => o.elim b f) x (Pi.single b 1) Q
  have hf : ∀ o, f o ≠ b := fun o h => hb ⟨o, h⟩
  simpa [Fintype.sum_option, Pi.single_apply, hf] using c

theorem exists_small_height_relation2 (hLattice10 : TorsionValueHeightBound) (dense : TorsionEvaluationDensity) {L : Type} [Field L] [NumberField L]
    (z : AlgebraicThetaPoint g M L) (hN : Even N) (M₀ : M ≠ 0) (hM : N * (relationDegree2 g N).factorial ∣ M)
    (e : Option (Option (Fin g)) → LayeredIndex (Fin g) N) (free : ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n,
      Q.IsHomogeneous n → (∀ a, eval ((trivialAbelianVariety N z.Ω a ∘ e) ∘ some) Q = 0) → Q = 0) :
    ∃ v : (Fin (relationDegree2 g N) → Option (Option (Fin g))) → L,
      (∀ a, eval (trivialAbelianVariety N z.Ω a ∘ e) (∑ m, C (z.i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (trivialAbelianVariety N z.Ω a ∘ e) (pderiv none (∑ m, C (z.i (v m)) * ∏ j, X (m j) : MvPolynomial _ ℂ)) ≠ 0) ∧
      (∃ m, v m = 1) ∧ logHeight v ≤ ((g + 2) ^ relationDegree2 g N * ((g + 2) ^ relationDegree2 g N +
        relationDegree2 g N) : ℕ) * (logHeight z.y + finrank ℚ L) := by
  choose x hx hh using hLattice10 g N M L z M₀ (dvd_of_mul_right_dvd hM)
  have h0 := logHeight_nonneg z.y
  obtain ⟨Q, hQMem, hQ, hWitness⟩ := exists_homogeneous_chart_numerator z.siegelProof hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) e
  obtain ⟨R, hR, hw, hs⟩ := exists_relation_pderiv_none_ne_zero (theta_simultaneous_nonvanishing z.siegelProof hN e) none free _ Q hQMem hQ hWitness
  obtain ⟨v, v1, v2, v3, hBound64⟩ := exists_small_height_relation z.i (q := fun a => trivialAbelianVariety N z.Ω a ∘ e) (t := scaledShiftPoint M)
    (x := fun l => x l ∘ e) h0 (fun l => (hx l).imp fun c hc => ⟨hc.1, congrArg (· ∘ e) hc.2⟩)
    (fun l => (logHeight_comp_le _ _).trans (hh l)) (relation_extends_from_torsion dense z.siegelProof hN M₀ hM e) hR hw hs
  refine ⟨v, v1, v2, v3, hBound64.trans ?_⟩
  rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin, ← Nat.cast_pow]
  generalize (g + 2) ^ relationDegree2 g N = n
  generalize relationDegree2 g N = d
  push_cast
  rw [mul_assoc]
  gcongr
  nlinarith [mul_nonneg n.cast_nonneg h0, mul_nonneg (d.cast_nonneg (α := ℝ)) (finrank ℚ L).cast_nonneg]

end PolyIntegerPoints

theorem projective_chart_bounds_hold (kernel : RelationGradientKernel) (hLattice10 : TorsionValueHeightBound) (dense : TorsionEvaluationDensity) :
    ProjectiveChartBounds projectionBoundConstant := by
  intro g N M L _ _ z hN hI M₀ hM
  have hd : relationDegree2 g N ≤ projectionBoundConstant g N := Nat.le_add_left _ _
  obtain ⟨f, free⟩ := exists_algebraically_independent_selection (p := trivialAbelianVariety N z.Ω) (jetMatrix N z.Ω) (theta_simultaneous_nonvanishing z.siegelProof hN id)
    (fun n Q => kernel g N n z.Ω Q z.siegelProof) fun a => Function.ne_iff.1 (hI _ z.siegelProof a)
  choose ρ rho4 hDeriv24 hSwapFixThree hTermLe9 using fun b : LayeredIndex (Fin g) N => exists_small_height_relation2 hLattice10 dense z hN M₀
    ((mul_dvd_mul_left N (Nat.factorial_dvd_factorial hd)).trans hM) (fun o => o.elim b f) free
  refine ⟨f, _, ρ, hd, free, ?_, fun b hb => ?_⟩
  · refine ((log_height_uncurry_le_sum ρ hSwapFixThree).trans (Finset.sum_le_sum fun b _ => hTermLe9 b)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right _ _))
      (add_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _))
  · intro P
    have e : P = rename (fun o : Option (Option (Fin g)) => o.elim b f) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) := by
      simp only [P, map_sum, map_mul, map_prod, rename_C, rename_X]
    simp only [e, eval_rename, eval_pderiv_rename_elim hb]
    exact ⟨rho4 b, hDeriv24 b⟩

end PeriodLatticeRealization
