/- Reading edition
Extends homogeneous vanishing from selected lattice classes, compares rational theta point
heights with constant heights, and bounds set cardinality using heights and torsion.
-/

import P.Periods.T.TraceDescentAndThetaJetData
import P.Periods.E.EffectiveThetaHeightComparison
import P.Periods.L.LogHeightFromThetaRelations
import P.Periods.T.ThetaQuarticRootOfUnityRelations
import P.Periods.T.ThetaRelationsAnnihilateJets

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 MvPolynomial Height Module

variable {g k N q q' r : ℕ} {ι : Type} {X : ArithmeticThetaSystem g k ⊤} {ψ : ι → V (Fin g) → ℂ} {E : V (Fin g) → ℂ}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem ArithmeticThetaSystem.isSection_of_isLatticeSection2 {F : V (Fin g) → ℂ} (h : IsLatticeSection X.Ω X.lattice q F) :
    IsWeightedAutomorphic (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : RatCharSpace (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ intLattice (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • localShiftPoint l = withTensor (2 • k • m) := by
    ext <;> simp [withTensor, localShiftPoint, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

private theorem ArithmeticThetaSystem.isLatticeSection_eval_homogeneous (h : ∀ l, IsLatticeSection X.Ω X.lattice q (ψ l)) {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : IsLatticeSection X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(IsWeightedAutomorphic.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l => isSection_of_isLatticeSection2 (h l)) fun d hd => ?_).holomorphic,
    fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = ex ((q : ℝ) * sym (withTensor l) a) • (ψ · (a + withTensor l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, eval_smul_of_isHomogeneous hQ, translateWitt, ← zpow_natCast, ← ex_int_mul]
    push_cast
    rw [mul_assoc]

theorem ArithmeticThetaSystem.eval_eq_zero_of_eq_zero_on_support (h : ∀ l, IsLatticeSection X.Ω X.lattice q (ψ l)) (hE : IsLatticeSection X.Ω X.lattice q' E)
    (E₀ : E ≠ 0) {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) (zero : ∀ a, E a ≠ 0 → eval (ψ · a) Q = 0) (a) :
    eval (ψ · a) Q = 0 := by
  by_contra ha
  refine (isLatticeSection_eval_homogeneous h hQ).1.mul_ne_zero2 X.siegelProof hE.1 (Function.ne_iff.2 ⟨a, ha⟩) E₀ (funext fun b => ?_)
  exact mul_eq_zero.2 (or_iff_not_imp_right.2 (zero b))

theorem ArithmeticThetaSystem.theta_simultaneous_nonvanishing (h : ∀ l, IsLatticeSection X.Ω X.lattice q (ψ l)) (hE : IsLatticeSection X.Ω X.lattice q' E)
    (E₀ : E ≠ 0) {S : Set (V (Fin g))} (hS : ∀ a, E a ≠ 0 → a ∈ S) : PolyIntegerPoints.HasSimultaneousNonvanishing fun (a : S) l => ψ l a := by
  intro τ _ H hH
  have := Fintype.ofFinite τ
  choose n hn using fun t => (hH t).1
  have sec (t) := isSection_of_isLatticeSection2 (isLatticeSection_eval_homogeneous h (hn t))
  obtain ⟨a, ha⟩ := Function.ne_iff.1 ((IsWeightedAutomorphic.abelianProd Finset.univ fun t _ => sec t).holomorphic.mul_ne_zero2 X.siegelProof hE.1
    (IsWeightedAutomorphic.prod_ne_zero2 X.siegelProof Finset.univ (fun t _ => sec t)
      fun t _ => (hH t).2.elim fun a ha => Function.ne_iff.2 ⟨a, ha⟩) E₀)
  rw [Pi.mul_apply, Finset.prod_apply] at ha
  exact ⟨⟨a, hS a (right_ne_zero_of_mul ha)⟩,
    fun t => Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul ha) t (Finset.mem_univ t)⟩

theorem ArithmeticThetaSystem.exists_homogeneous_relation2 (h : ∀ l, IsLatticeSection X.Ω X.lattice q (ψ l)) (q₀ : q ≠ 0)
    (f : Option (Option (Fin g)) → ι) : ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (relationDegree2 g (2 * k * q)) ∧ ∀ a, eval ((ψ · a) ∘ f) Q = 0 := by
  have k₀ := X.ne_zero
  obtain ⟨P, hP, hi⟩ := PolyIntegerPoints.exists_independent_homogeneous_family (κ := Option (Fin g)) (((g + 1) * (2 * k * q) ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hP
  refine PolyIntegerPoints.exists_relation_of_dependent_evals _ hP hi fun hi => ?_
  have e := IsWeightedAutomorphic.card_le_of_linearIndependent2 X.siegelProof (even_two_mul k) (by positivity) (by positivity)
    (fun u => isSection_of_isLatticeSection2 (isLatticeSection_eval_homogeneous (ψ := ψ ∘ f) (fun l => h (f l)) (hP u))) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at e
  refine e.not_gt (lt_of_le_of_lt ?_ (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero))
  rw [pow_succ' (_ ^ g), mul_comm (_ ^ g), ← mul_pow]
  refine Nat.pow_le_pow_left ?_ g
  generalize ((g + 1) * (2 * k * q) ^ 2) ^ g = t
  calc (g + 1) * t * q * (2 * k) ^ 2 ≤ (g + 1) * t * q ^ 2 * (2 * k) ^ 2 := by
        gcongr
        exact Nat.le_self_pow two_ne_zero q
    _ = _ := by ring

theorem ArithmeticThetaSystem.VanishingOnFixedImpliesZero.hEvalZero7 (s : X.VanishingOnFixedImpliesZero r) (r₀ : r ≠ 0) (h : ∀ l, IsLatticeSection X.Ω X.lattice q (ψ l))
    {Q : MvPolynomial ι ℂ} {n m : ℕ} (hQ : Q.IsHomogeneous n) (q₀ : q ≠ 0) (hn : n * q ≤ m) (hr : m.factorial ∣ r)
    (zero : ∀ a : RatCharSpace (Fin g), (a : RatCharSpace (Fin g) ⧸ X.lattice) ∈ X.fix_target_keys → eval (ψ · (withTensor a)) Q = 0) (a) :
    eval (ψ · a) Q = 0 := by
  rcases eq_or_ne n 0 with rfl | n₀
  · have e (x : ι → ℂ) : eval x Q = eval 0 Q := by simpa using (eval_smul_of_isHomogeneous hQ 0 x).symm
    rw [e, ← e (ψ · (withTensor 0))]
    exact zero 0 fun σ => map_zero _
  obtain ⟨t, ht⟩ := ((Nat.dvd_factorial (by positivity) hn).trans hr).trans (dvd_pow_self r two_ne_zero)
  have t₀ : t ≠ 0 := right_ne_zero_of_mul (ht ▸ pow_ne_zero 2 r₀)
  have form := isLatticeSection_eval_homogeneous h (hQ.pow t)
  rw [mul_right_comm, ← ht] at form
  simpa [t₀] using congrFun (s _ form fun b hb => by simp [zero b hb, t₀]) a

theorem logHeight_le_thetaNull_add (h : CellAssignment Ω) (N₀ : N ≠ 0) (hN : 8 ∣ N) {L : Type} [Field L] [NumberField L] {i : L →+* ℂ}
    {a : V (Fin g)} (ha : IsRat a) {x y : LayeredIndex (Fin g) N → L} (hx : LatticeDescription i x (trivialAbelianVariety N Ω a))
    (hy : LatticeDescription i y (thetaNullValue N Ω)) : logHeight x ≤ logHeight y + ((4 ^ g + 1) * finrank ℚ L : ℕ) := by
  obtain ⟨m, l, m₀, hl⟩ := ha
  obtain ⟨κ, hKappaMem, hκ⟩ := hx
  obtain ⟨μ, μ₀, hμ⟩ := hy
  have M₀ : N * m ≠ 0 := mul_ne_zero N₀ m₀
  have two : 2 ∣ N := Dvd.dvd.trans (by decide) hN
  have e : a = scaledShiftPoint (N * m) ((N : ℤ) • l) := by
    rw [scaledShiftPoint, PiIExponential.latticePoint_zsmul, ← hl, smul_smul, smul_smul, Int.cast_natCast, mul_assoc, ← Nat.cast_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 M₀), one_smul]
  have root (M : ℕ) (n : ℤ) : IsOfFinOrder (ex (1 / M ^ 2) ^ n) := by
    rw [← ex_int_mul]
    simpa using isOfFinOrder_ex_rat (n * (1 / M ^ (2 : ℕ)))
  have null (c : LayeredIndex (Fin g) 8) : ∃ (u : ℂ) (b : _), IsOfFinOrder u ∧ thetaConstantsLevelEight Ω c = u * (μ * i (y b)) := by
    obtain ⟨n, b, p⟩ := theta_division_eq_phase_mul_value h N₀ hN 0 c
    have p' : thetaNullValue 8 Ω c = ex (1 / N ^ 2) ^ n * (μ * i (y b)) := by
      rw [hμ, scaledShiftPoint, PiIExponential.latticePoint_zero, smul_zero, theta_const_eq_translate h] at p
      simpa [translateWitt, sym_zero_right, PiIExponential.ex_zero, thetaNullValue] using p
    refine ⟨_, b, (isOfFinOrder_ex_rat ((∑ i, (c.1 i * c.2 i : ℕ)) / 64)).mul (root N n), ?_⟩
    rw [mul_assoc, ← p', theta_level_eight_eq_phase_mul_constant h, ← mul_assoc, ← PiIExponential.ex_add]
    simp [neg_div, PiIExponential.ex_zero]
  choose ζ t' hζ null using null
  have key := logHeight_ratio_bound_of_theta_relations (δ := LayeredIndex (Fin g) 2) (ε := Unit) i i (y := x) (w := y)
    (fun p => theta_values_ne_zero_of_even h (even_iff_two_dvd.2 two) N₀ (by rw [hμ]; ext; simp [p])) (θ := μ⁻¹ • thetaNullValue (N * m) Ω)
    (smul_ne_zero (inv_ne_zero μ₀) (theta_values_ne_zero_of_even h (even_iff_two_dvd.2 (two.mul_right m)) M₀)) (m := 2 ^ g) (n := 1)
    (by positivity) (c := μ⁻¹ * κ) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, p⟩ := exists_quartic_theta_relation h M₀ (two.mul_right m) b
      refine ⟨fun d => u d * ζ (t d) ^ 3, s, t' ∘ t, fun d => (hu d).mul (hζ _).pow, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, null, Function.comp_apply] at p ⊢
      rw [mul_pow, mul_left_comm, p, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨n, c, p⟩ := theta_division_eq_phase_mul_value h M₀ (dvd_mul_right N m) ((N : ℤ) • l) b
      refine ⟨fun _ => _, fun _ _ => c, fun _ => root (N * m) n, ?_⟩
      rw [← e, hκ] at p
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at p ⊢
      rw [mul_assoc, p, Fintype.sum_unique, Fin.prod_univ_one, mul_left_comm]
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have card : Fintype.card (LayeredIndex (Fin g) 2) = 4 ^ g := by simp [← mul_pow]
  rw [div_le_iff₀ d₀, card, Fintype.card_unique, Nat.cast_one, one_mul, add_mul, add_mul,
    div_mul_cancel₀ _ d₀.ne'] at key
  push_cast at key ⊢
  linarith

private theorem exists_bounded_integer_representative [Fintype ι] {x : ι → ℚ} (ne : x ≠ 0) {H : ℕ} (low : logHeight x ≤ H) :
    ∃ (z : ι → ℤ) (c : ℚ), c ≠ 0 ∧ x = c • ((↑) ∘ z) ∧ ∀ l, |z l| ≤ 3 ^ H := by
  have := (Function.ne_iff.1 ne).nonempty
  obtain ⟨⟨d, d₀⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose w hw using hd
  obtain ⟨z, hz, gcd⟩ := Finset.extract_gcd w Finset.univ_nonempty
  have d₁ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d₀)
  have e : x = (((Finset.univ.gcd w : ℤ) : ℚ) / d) • (((↑) : ℤ → ℚ) ∘ z) := funext fun l => by
    have p : ((w l : ℤ) : ℚ) = d * x l := by simpa using hw l
    rw [hz l (Finset.mem_univ l), Int.cast_mul] at p
    rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, div_mul_eq_mul_div, p, mul_div_cancel_left₀ _ d₁]
  have c₀ := left_ne_zero_of_smul (e ▸ ne)
  refine ⟨z, _, c₀, e, fun l => ?_⟩
  rw [e, logHeight_smul_eq_logHeight _ c₀, logHeight_eq_log_mulHeight, Real.log_le_iff_le_exp (mulHeight_pos _),
    Rat.mulHeight_eq_max_abs_of_gcd_eq_one gcd, ← mul_one (H : ℝ), Real.exp_nat_mul] at low
  have p := low.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le H)
  exact (Finite.le_ciSup (fun l => |z l|) l).trans (by exact_mod_cast p)

theorem encard_le_of_height_and_torsion [Fintype ι] {T : Type} [AddCommGroup T] {S : Set T} {n b H : ℕ}
    (torsion : {y : T | n • y = 0}.encard ≤ b) {x : S → ι → ℚ} (ne : ∀ s, x s ≠ 0) (low : ∀ s, logHeight (x s) ≤ H)
    (fibre : ∀ (s s' : S) (c : ℚ), x s = c • x s' → n • (s.1 - s'.1) = 0) :
    S.encard ≤ ((2 * 3 ^ H + 1) ^ Fintype.card ι * b : ℕ) := by
  classical
  choose z c c₀ hz bound using fun s => exists_bounded_integer_representative (ne s) (low s)
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have := hS.to_subtype
  have back (s : S) : z (Function.invFun z (z s)) = z s := Function.invFun_eq ⟨s, rfl⟩
  let B := Fintype.piFinset fun _ : ι => Finset.Icc (-3 ^ H : ℤ) (3 ^ H)
  have card : B.card = (2 * 3 ^ H + 1) ^ Fintype.card ι := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
    congr 1
    exact (congrArg Int.toNat (by push_cast; ring)).trans (Int.toNat_natCast _)
  refine (Function.Embedding.encard_le (t := (B : Set (ι → ℤ)) ×ˢ {y : T | n • y = 0})
    ⟨fun s => ⟨(z s, s.1 - (Function.invFun z (z s)).1), ?_, ?_⟩, fun s s' e => ?_⟩).trans ?_
  · exact Fintype.mem_piFinset.2 fun l => Finset.mem_Icc.2 (abs_le.1 (bound s l))
  · refine fibre s _ (c s / c (Function.invFun z (z s))) ?_
    rw [hz s, hz (Function.invFun z (z s)), back, smul_smul, div_mul_cancel₀ _ (c₀ _)]
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (congrArg Subtype.val e)
    dsimp only at e₁ e₂
    rw [e₁] at e₂
    exact Subtype.ext (sub_left_injective e₂)
  · rw [Set.encard_prod, Set.encard_coe_eq_coe_finsetCard, card, Nat.cast_mul]
    gcongr

end PeriodLatticeRealization
