/- Reading edition
Lift the graph and its tangent data to derive a bound on the Jacobian determinant
of g₁ and g₂. Its size is at most C times the budget to the power ε times |g₁ g₂|.
-/

module
public import P.Arithmetic.C.ConditionalHeightBoundInterfaces

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Filter

namespace JacobianEstimate

theorem eventually_bounded6 {σ : Type} (H : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, Bounded2 g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem setOf_bounded_finite2 (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | Bounded2 e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have hMonomial : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
      Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e :=
    fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' hEq h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := hMonomial H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := hMonomial H' hEq a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

theorem exists_int_poly_eq_const_mul (g : BinaryPolynomial2) :
    ∃ (D : ℚ) (G : MvPolynomial (Fin 2) ℤ), D ≠ 0 ∧ map (Int.castRingHom ℚ) G = C D * g := by
  classical
  let N : ℕ := ∏ m ∈ g.support, (g.coeff m).den
  have hN : (N : ℚ) ≠ 0 := by
    simp only [N, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.2 fun m _ => by exact_mod_cast (g.coeff m).den_nz
  refine ⟨N, ∑ m ∈ g.support, monomial m (((N / (g.coeff m).den : ℕ) : ℤ) * (g.coeff m).num), hN, ?_⟩
  ext m
  simp only [map_sum, map_monomial, coeff_sum, coeff_monomial, coeff_C_mul]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · have hd : (g.coeff m).den ∣ N := Finset.dvd_prod_of_mem _ hm
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hd (by exact_mod_cast (g.coeff m).den_nz)]
    conv_rhs => rw [← Rat.num_div_den (g.coeff m)]
    ring
  · rw [notMem_support_iff.1 hm, mul_zero]

theorem aeval_int_cast_eq_cast_eval (p : Fin 2 → ℤ) (Q : MvPolynomial (Fin 2) ℤ) :
    aeval (fun t => (p t : ℚ)) Q = ((eval p Q : ℤ) : ℚ) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [map_intCast]
  | add q r hq hr => simp only [map_add, Int.cast_add, hq, hr]
  | mul_X q i hq => simp only [map_mul, aeval_X, eval_X, Int.cast_mul, hq]

theorem cast_eval_int (Q : MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) :
    ((eval ![z.1, z.2] Q : ℤ) : ℚ) = eval ![(z.1 : ℚ), (z.2 : ℚ)] (map (Int.castRingHom ℚ) Q) := by
  have hVecEq2 : ![(z.1 : ℚ), (z.2 : ℚ)] = fun t => ((![z.1, z.2] t : ℤ) : ℚ) := by
    funext t
    fin_cases t <;> rfl
  rw [hVecEq2, ← aeval_int_cast_eq_cast_eval, eval_map, aeval_def, algebraMap_int_eq]

theorem abs_eval_le_sum_abs_coeff_mul_budget_pow (Q : MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) :
    |((eval ![z.1, z.2] Q : ℤ) : ℝ)| ≤
      (∑ m ∈ Q.support, |(Q.coeff m : ℝ)|) * budget z ^ (Q.support.sup fun m => m 0 + m 1) := by
  have h1 : |(z.1 : ℝ)| ≤ budget z := by unfold budget; linarith [abs_nonneg (z.2 : ℝ)]
  have h2 : |(z.2 : ℝ)| ≤ budget z := by unfold budget; linarith [abs_nonneg (z.1 : ℝ)]
  have hs : 1 ≤ budget z := by unfold budget; linarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ)]
  rw [eval_eq', Int.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [Int.cast_mul, abs_mul, Int.cast_prod, Fin.prod_univ_two]
  gcongr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_pow, abs_mul, abs_pow]
  calc |(z.1 : ℝ)| ^ m 0 * |(z.2 : ℝ)| ^ m 1 ≤ budget z ^ m 0 * budget z ^ m 1 := by gcongr
    _ = budget z ^ (m 0 + m 1) := (pow_add _ _ _).symm
    _ ≤ budget z ^ (Q.support.sup fun m => m 0 + m 1) :=
      pow_le_pow_right₀ hs (Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 + m           1) hm)

theorem logHeight_int_le_of_abs_le (n : ℤ) {A s : ℝ} {D : ℕ} (hA : 0 ≤ A) (hs : 1 ≤ s)
    (h : |(n : ℝ)| ≤ A * s ^ D) : logHeight₁ (n : ℚ) ≤ Real.log (1 + A) + D * Real.log s := by
  rw [Rat.logHeight₁_eq_log_max]
  simp only [Rat.num_intCast, Rat.den_intCast]
  have hOneLePow : 1 ≤ s ^ D := one_le_pow₀ hs
  have hpos : (0 : ℝ) < ((max n.natAbs 1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log hpos ?_
  rw [Nat.cast_max, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]
  refine max_le ?_ ?_ <;> nlinarith [abs_nonneg (n : ℝ)]

theorem pderiv_inr_rename_inl3 {σ ν : Type} (j : ν) (P : MvPolynomial σ ℤ) :
    pderiv (Sum.inr j) (rename (Sum.inl : σ → σ ⊕ ν) P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, Derivation.leibniz, pderiv_X, Pi.single_apply]

theorem finitePlace_eq_one_or_succ (w : FinitePlace ℚ) (n : ℤ) : w (n : ℚ) = 1 ∨ w ((n : ℚ) + 1) = 1 := by
  have hna : IsNonarchimedean (w : ℚ → ℝ) := fun a b => map_add_le_max w a b
  have hle : ∀ k : ℤ, w (k : ℚ) ≤ 1 := fun k =>
    hna.apply_intCast_le_one (by simp) (by simp) (fun a => by simp)
  by_contra h
  push_neg at h
  have h0 : w (n : ℚ) < 1 := lt_of_le_of_ne (hle n) h.1
  have h1 : w ((n : ℚ) + 1) < 1 := lt_of_le_of_ne (by exact_mod_cast hle (n + 1)) h.2
  have h2 := map_add_le_max w ((n : ℚ) + 1) (-(n : ℚ))
  rw [add_neg_cancel_comm, map_one, map_neg_eq_map] at h2
  exact absurd h2 (not_le.2 (max_lt h1 h0))

theorem sum_infinitePlace_log_eq_log_abs (q : ℚ) :
    ∑ v : InfinitePlace ℚ, (v.mult : ℝ) * Real.log (v q) = Real.log |(q : ℝ)| := by
  rw [Fintype.sum_unique]
  have hWitness : (default : InfinitePlace ℚ) = Rat.infinitePlace := Subsingleton.elim _ _
  rw [hWitness, InfinitePlace.mult, if_pos Rat.isReal_infinitePlace, Rat.infinitePlace_apply]
  simp

theorem tangentLogMinor_unit {x : Fin 2 ⊕ Fin 4 → ℚ} {v : Fin 2 → Fin 2 ⊕ Fin 4 → ℚ} (I : Fin 2 → Fin 2 ⊕ Fin 4)
    (hWitness : ∀ s t, v s (I t) = if s = t then 1 else 0) : tangentLogMinor x v I = 1 / (x (I 0) * x (I 1)) := by
  unfold tangentLogMinor
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, hWitness]
  simp
  ring

def shiftedFrameSystem (G₁ G₂ : MvPolynomial (Fin 2) ℤ) : Fin 4 → MvPolynomial (Fin 2) ℤ := ![X 0 + 1, X 1 + 1, G₁, G₂]

def evalGraphClosure (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (j : Fin 4) : MvPolynomial (Fin 2 ⊕ Fin 4) ℤ :=
  X (Sum.inr j) - rename Sum.inl (P j)

def lift (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) : Fin 2 ⊕ Fin 4 → ℚ :=
  Sum.elim (fun t => ((eval ![z.1, z.2] (X t) : ℤ) : ℚ)) fun j => ((eval ![z.1, z.2] (P j) : ℤ) : ℚ)

def augmentedJacobian2 (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) : Fin 2 → Fin 2 ⊕ Fin 4 → ℚ := fun s =>
  Sum.elim (fun t => if s = t then 1 else 0) fun j => ((eval ![z.1, z.2] (pderiv s (P j)) : ℤ) : ℚ)

theorem aeval_lift_rename (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) (Q : MvPolynomial (Fin 2) ℤ) :
    aeval (lift P z) (rename Sum.inl Q) = ((eval ![z.1, z.2] Q : ℤ) : ℚ) := by
  have h : lift P z ∘ Sum.inl = fun t => ((![z.1, z.2] t : ℤ) : ℚ) := by
    funext t
    simp [lift]
  rw [aeval_rename, h, aeval_int_cast_eq_cast_eval]

theorem graph_tangent_lift (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) :
    IsTangentData (evalGraphClosure P) (lift P z) (augmentedJacobian2 P z) := by
  refine ⟨fun i => ?_, ?_, fun s t => rfl, fun s i => ?_⟩
  · rw [evalGraphClosure, map_sub, aeval_lift_rename, aeval_X]
    simp [lift]
  · have h : (Matrix.of fun i j => aeval (lift P z) (pderiv (Sum.inr j) (evalGraphClosure P i))) = 1 := by
      ext i j
      simp [evalGraphClosure, pderiv_inr_rename_inl3, pderiv_X, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [h, Matrix.det_one]
    exact one_ne_zero
  · rw [Fintype.sum_sum_type]
    simp only [evalGraphClosure, map_sub, pderiv_X, pderiv_inr_rename_inl3,
      pderiv_rename Sum.inl_injective, aeval_lift_rename, augmentedJacobian2]
    simp [Pi.single_apply]

end JacobianEstimate

open JacobianEstimate in
theorem jacobian_estimate_holds : JacobianEstimate := by
  intro e heProp heAux g₁ g₂ ε hε
  set jacDet : BinaryPolynomial2 := pderiv 0 g₁ * pderiv 1 g₂ - pderiv 1 g₁ * pderiv 0 g₂ with hgEq13
  by_cases hgNeZero10 : jacDet = 0
  · refine ⟨1, 0, one_ne_zero, fun z _ => ?_⟩
    rw [hgNeZero10]
    simp [val, ev]
  have hg₁ : g₁ ≠ 0 := fun h => hgNeZero10 (by simp [hgEq13, h])
  have hg₂ : g₂ ≠ 0 := fun h => hgNeZero10 (by simp [hgEq13, h])
  obtain ⟨D₁, G₁, hD1Ne, hG₁⟩ := exists_int_poly_eq_const_mul g₁
  obtain ⟨D₂, G₂, hD2Ne, hG₂⟩ := exists_int_poly_eq_const_mul g₂
  set P := shiftedFrameSystem G₁ G₂ with hP
  let Q : Fin 2 ⊕ Fin 4 → MvPolynomial (Fin 2) ℤ := Sum.elim X P
  let A : Fin 2 ⊕ Fin 4 → ℝ := fun l => ∑ m ∈ (Q l).support, |((Q l).coeff m : ℝ)|
  let Dg : Fin 2 ⊕ Fin 4 → ℕ := fun l => (Q l).support.sup fun m => m 0 + m 1
  set K₁ : ℝ := ∑ l, Real.log (1 + A l) with hK₁
  set degSum : ℕ := ∑ l, Dg l with hDNe
  have hA : ∀ l, 0 ≤ A l := fun l => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK1Nonneg : 0 ≤ K₁ := Finset.sum_nonneg fun l _ => Real.log_nonneg (by linarith [hA l])
  obtain ⟨g, hgSix, hgB, hBudget⟩ : ∃ g : ℕ, 6 ≤ g ∧ (∀ i, Bounded2 g (evalGraphClosure P i)) ∧ (degSum : ℝ) ≤ ε * (g + 1) := by
    obtain ⟨g, h1, h2, h3⟩ := ((eventually_ge_atTop 6).and ((eventually_all.2 fun i =>
      eventually_bounded6 (evalGraphClosure P i)).and (eventually_ge_atTop ⌈(degSum : ℝ) / ε⌉₊))).exists
    refine ⟨g, h1, h2, ?_⟩
    have h4 : (degSum : ℝ) / ε ≤ g := (Nat.le_ceil _).trans (by exact_mod_cast h3)
    rw [div_le_iff₀ hε] at h4
    nlinarith
  have hS := setOf_bounded_finite2 (Fin 2) (e g)
  classical
  set E : BinaryPolynomial2 := ∏ R ∈ hS.toFinset.filter (· ≠ 0), map (Int.castRingHom ℚ) R with hE
  set H : BinaryPolynomial2 := g₁ * g₂ * jacDet * E with hH
  set K₀ : ℝ := (heProp g (Module.finrank ℚ ℚ) : ℝ) * (1 + Real.log |(discr ℚ : ℝ)|) with hK₀
  have hENe : E ≠ 0 := Finset.prod_ne_zero_iff.2 fun R hR h =>
    (Finset.mem_filter.1 hR).2 (map_injective _ Int.cast_injective (h.trans (map_zero _).symm))
  refine ⟨H, Real.exp (K₁ + K₀), ?_, fun z hz => ?_⟩
  · simp only [hH]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hg₁ hg₂) hgNeZero10) hENe
  set pt : Fin 2 → ℚ := ![(z.1 : ℚ), (z.2 : ℚ)] with hVecEq2
  have hValEval : ∀ f : BinaryPolynomial2, val f z = eval pt f := fun f => rfl
  rw [hValEval] at hz
  simp only [hH, map_mul] at hz
  obtain ⟨⟨⟨hEvalG1Ne, hEvalG2Ne⟩, hEvalJacNe⟩, hRest⟩ := by
    simpa only [mul_ne_zero_iff] using hz
  set x := lift P z with hx
  set v := augmentedJacobian2 P z with hWitness
  have hcard : Fintype.card (Fin 2 ⊕ Fin 4) ≤ g := by simp; omega
  rcases heAux g (Fin 2) (Fin 4) (evalGraphClosure P) hcard hgB ℚ x v (graph_tangent_lift P z) with
    ⟨R, hSizePos2, hRb, hR⟩ | imported_bound_spec
  ·
    exfalso
    apply hRest
    simp only [hE, map_prod]
    refine Finset.prod_eq_zero (i := R) (Finset.mem_filter.2 ⟨hS.mem_toFinset.2 hRb, hSizePos2⟩) ?_
    have h : aeval (x ∘ Sum.inl) R = aeval (lift P z) (rename Sum.inl R) := by
      rw [aeval_rename]
    rw [h, aeval_lift_rename] at hR
    rw [hVecEq2, ← cast_eval_int]
    exact_mod_cast hR
  have hScaleEval : ∀ (G : MvPolynomial (Fin 2) ℤ) (D : ℚ) (g' : BinaryPolynomial2), map (Int.castRingHom ℚ) G = C D * g' →
      ((eval ![z.1, z.2] G : ℤ) : ℚ) = D * eval pt g' ∧
      ∀ s, ((eval ![z.1, z.2] (pderiv s G) : ℤ) : ℚ) = D * eval pt (pderiv s g') := by
    intro G D g' hG
    refine ⟨by rw [cast_eval_int, hG]; simp [hVecEq2], fun s => ?_⟩
    rw [cast_eval_int, ← pderiv_map, hG, pderiv_C_mul]
    simp [hVecEq2]
  obtain ⟨hGFirst, hDFirst2⟩ := hScaleEval G₁ D₁ g₁ hG₁
  obtain ⟨hGSecond, hDSecond2⟩ := hScaleEval G₂ D₂ g₂ hG₂
  let a : InfinitePlace ℚ → Fin 2 → Fin 2 ⊕ Fin 4 := fun _ => ![Sum.inr 2, Sum.inr 3]
  have hMinorEq : tangentLogMinor x v ![Sum.inr 2, Sum.inr 3] = eval pt jacDet / (eval pt g₁ * eval pt g₂) := by
    have e₁ : ∀ s, v s (Sum.inr 2) = D₁ * eval pt (pderiv s g₁) := fun s => hDFirst2 s
    have e₂ : ∀ s, v s (Sum.inr 3) = D₂ * eval pt (pderiv s g₂) := fun s => hDSecond2 s
    have f₁ : x (Sum.inr 2) = D₁ * eval pt g₁ := hGFirst
    have f₂ : x (Sum.inr 3) = D₂ * eval pt g₂ := hGSecond
    have hJacEval : eval pt jacDet = eval pt (pderiv 0 g₁) * eval pt (pderiv 1 g₂) -
        eval pt (pderiv 1 g₁) * eval pt (pderiv 0 g₂) := by
      rw [hgEq13, map_sub, map_mul, map_mul]
    unfold tangentLogMinor
    rw [Matrix.det_fin_two]
    show v 0 (Sum.inr 2) / x (Sum.inr 2) * (v 1 (Sum.inr 3) / x (Sum.inr 3)) -
      v 0 (Sum.inr 3) / x (Sum.inr 3) * (v 1 (Sum.inr 2) / x (Sum.inr 2)) = _
    rw [e₁, e₁, e₂, e₂, f₁, f₂, hJacEval]
    field_simp
  let c : FinitePlace ℚ → Fin 2 → Fin 2 ⊕ Fin 4 := fun w t =>
    if w (x (Sum.inl t)) = 1 then Sum.inl t else (![Sum.inr 0, Sum.inr 1] : Fin 2 → Fin 2 ⊕ Fin 4) t
  have hCoordEval : ∀ s t : Fin 2, v s ((![Sum.inr 0, Sum.inr 1] : Fin 2 → Fin 2 ⊕ Fin 4) t) =
      if s = t then 1 else 0 := by
    intro s t
    fin_cases s <;> fin_cases t <;>
      simp [hWitness, augmentedJacobian2, hP, shiftedFrameSystem, pderiv_X, Pi.single_apply, Derivation.map_one_eq_zero]
  have hvc : ∀ w s t, v s (c w t) = if s = t then 1 else 0 := by
    intro w s t
    by_cases h : w (x (Sum.inl t)) = 1
    · simp only [c, if_pos h]
      rfl
    · simp only [c, if_neg h]
      exact hCoordEval s t
  have hunit : ∀ (w : FinitePlace ℚ) (t : Fin 2), w (x (c w t)) = 1 := by
    intro w t
    simp only [c]
    split_ifs with h
    · exact h
    · have h' := (finitePlace_eq_one_or_succ w (![z.1, z.2] t)).resolve_left (by simpa [hx, lift] using h)
      fin_cases t <;> simpa [hx, lift, hP, shiftedFrameSystem] using h'
  have hMinorInv : ∀ w, tangentLogMinor x v (c w) = 1 / (x (c w 0) * x (c w 1)) := fun w =>
    tangentLogMinor_unit (c w) (hvc w)
  have hxc : ∀ w t, x (c w t) ≠ 0 := fun w t h => by
    have := hunit w t
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hsum := imported_bound_spec a c (fun _ => by
      rw [hMinorEq]; exact div_ne_zero hEvalJacNe (mul_ne_zero hEvalG1Ne hEvalG2Ne))
    (fun w => by rw [hMinorInv]; exact one_div_ne_zero (mul_ne_zero (hxc w 0) (hxc w 1)))
  have hframe : ArithmeticCore.V.placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a c =
      Real.log |((eval pt jacDet / (eval pt g₁ * eval pt g₂) : ℚ) : ℝ)| := by
    simp only [ArithmeticCore.V.placeLogSum]
    rw [finsum_eq_zero_of_forall_eq_zero fun w => ?_, add_zero]
    · simp only [a]
      rw [hMinorEq, sum_infinitePlace_log_eq_log_abs]
    · have hNoNontriv : ¬ ∃ i, w (x (c w i)) ≠ 1 := by
        push_neg
        exact hunit w
      rw [if_neg hNoNontriv, hMinorInv, map_div₀, map_one, map_mul, hunit w 0, hunit w 1]
      simp
  rw [hframe, ← hK₀] at hsum
  have hs1 : 1 ≤ budget z := by unfold budget; linarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ)]
  have hL : 0 ≤ Real.log (budget z) := Real.log_nonneg hs1
  have hxQ : ∀ l, x l = ((eval ![z.1, z.2] (Q l) : ℤ) : ℚ) := by
    rintro (t | j) <;> rfl
  have hSumHeight : ∑ l, logHeight₁ (x l) ≤ K₁ + degSum * Real.log (budget z) := by
    calc ∑ l, logHeight₁ (x l) ≤ ∑ l, (Real.log (1 + A l) + Dg l * Real.log (budget z)) :=
          Finset.sum_le_sum fun l _ => by
            rw [hxQ]
            exact logHeight_int_le_of_abs_le _ (hA l) hs1 (abs_eval_le_sum_abs_coeff_mul_budget_pow (Q l) z)
      _ = K₁ + degSum * Real.log (budget z) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hK₁, hDNe, Nat.cast_sum]
  have hgp : (0 : ℝ) < g + 1 := by positivity
  have hLogJac : Real.log |((eval pt jacDet / (eval pt g₁ * eval pt g₂) : ℚ) : ℝ)| ≤
      K₁ + K₀ + ε * Real.log (budget z) := by
    have h1 : (1 / (g + 1 : ℝ)) * ∑ l, logHeight₁ (x l) ≤ K₁ + ε * Real.log (budget z) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hgp]
      have hg0 : (0 : ℝ) ≤ g := by positivity
      nlinarith [mul_nonneg hK1Nonneg hg0, mul_nonneg (sub_nonneg.2 hBudget) hL]
    linarith
  have hq : (0 : ℝ) < |((eval pt jacDet / (eval pt g₁ * eval pt g₂) : ℚ) : ℝ)| := by
    apply abs_pos.2
    exact_mod_cast div_ne_zero hEvalJacNe (mul_ne_zero hEvalG1Ne hEvalG2Ne)
  have hgg : (0 : ℝ) < |((eval pt g₁ * eval pt g₂ : ℚ) : ℝ)| := by
    apply abs_pos.2
    exact_mod_cast mul_ne_zero hEvalG1Ne hEvalG2Ne
  have hExpSplit : Real.exp (K₁ + K₀ + ε * Real.log (budget z)) = Real.exp (K₁ + K₀) * budget z ^ ε := by
    rw [Real.exp_add, Real.rpow_def_of_pos (by linarith), mul_comm ε]
  rw [Real.log_le_iff_le_exp hq, hExpSplit, Rat.cast_div, abs_div, div_le_iff₀ hgg] at hLogJac
  simp only [hValEval, map_mul]
  exact hLogJac

end ArithmeticCore.Deduction2.BinaryValues2
