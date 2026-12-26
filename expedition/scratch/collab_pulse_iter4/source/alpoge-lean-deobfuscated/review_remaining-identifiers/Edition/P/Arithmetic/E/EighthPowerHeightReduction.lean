/- Reading edition
Outside a finite set of places, every nonzero coordinate has valuation exponent divisible
by eight. The tuple height bound and the finite exceptional set give finiteness for
sums of two eighth powers, with a condition at a place over two in the projective case.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace dyadic_reduction_holds

theorem map_plane_octic_form4 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (u : Fin 4 → R) :
    f (planeOcticForm u) = planeOcticForm (f ∘ u) := by
  simp only [planeOcticForm, octicAuxiliaryPolynomial, Function.comp_apply, map_sub, map_mul, map_add, map_pow, map_ofNat]

theorem plane_octic_form_smul {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    planeOcticForm (c • u) = c ^ 8 * planeOcticForm u := by
  simp only [planeOcticForm, octicAuxiliaryPolynomial, Pi.smul_apply, smul_eq_mul]
  ring

theorem special_r_finite {F : Type} [Field F] [CharZero F] (j : Fin 3) :
    {r : F | planeOcticForm ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ swapOneSucc j) = 0}.Finite := by
  let V : Fin 4 → Polynomial F := ![Polynomial.C 2, -1, Polynomial.X, -1 - Polynomial.X]
  let p : Polynomial F := planeOcticForm (V ∘ swapOneSucc j)
  have hEvalEq : ∀ r : F, p.eval r = planeOcticForm ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ swapOneSucc j) := by
    intro r
    have h := map_plane_octic_form4 (Polynomial.evalRingHom r) (V ∘ swapOneSucc j)
    rw [Polynomial.coe_evalRingHom] at h
    rw [h]
    congr 1
    funext i
    simp only [Function.comp_apply]
    generalize swapOneSucc j i = k
    fin_cases k <;> simp [V]
  have hp : p ≠ 0 := by
    intro h0
    have h1 := hEvalEq 1
    rw [h0, Polynomial.eval_zero] at h1
    fin_cases j <;> norm_num [planeOcticForm, octicAuxiliaryPolynomial, swapOneSucc, Equiv.swap_apply_def] at h1
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun r hr => ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hEvalEq] at hr ⊢
  exact hr

theorem finite_bddAbove {α : Type} (s : Set α) (hs : s.Finite) (f : α → ℝ) :
    ∃ M : ℝ, ∀ x ∈ s, f x ≤ M := by
  obtain ⟨M, hM⟩ := (hs.image f).bddAbove
  exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩

theorem ratio_height_le {F : Type} [Field F] [NumberField F] (a : Fin 4 → F) (i j : Fin 4) :
    logHeight₁ (a i / a j) ≤ logHeight a := by
  rw [logHeight₁_div_eq_logHeight]
  have h : ![a i, a j] = a ∘ ![i, j] := by
    funext k
    fin_cases k <;> rfl
  rw [h]
  exact logHeight_comp_le _ _

theorem finite_of_bounded_ratios {F : Type} [Field F] [NumberField F]
    (T : Set (Projectivization F (Fin 4 → F))) (B : ℝ)
    (h : ∀ P ∈ T, ∀ i j, logHeight₁ ((P.rep i / P.rep j) ^ 8) ≤ B) : T.Finite := by
  have hR := NumberField.finite_setOfPred_logHeight₁_le F (B / 8)
  have hI : Set.InjOn (fun P : Projectivization F (Fin 4 → F) => fun i j => P.rep i / P.rep j)
      T := by
    intro P _ Q _ hPQ
    obtain ⟨k, hk⟩ : ∃ k, P.rep k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact P.rep_nonzero (funext hc)
    have e : ∀ i, P.rep i / P.rep k = Q.rep i / Q.rep k := fun i => congrFun (congrFun hPQ i) k
    have hk' : Q.rep k ≠ 0 := by
      intro h0
      have h1 := e k
      rw [div_self hk, h0, div_zero] at h1
      exact one_ne_zero h1
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep k / Q.rep k, funext fun i => ?_⟩
    have h1 := e i
    rw [div_eq_div_iff hk hk'] at h1
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hk']
    linear_combination -h1
  have hfin : (Set.pi Set.univ fun _ : Fin 4 => Set.pi Set.univ fun _ : Fin 4 =>
      {x : F | logHeight₁ x ≤ B / 8}).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => hR
  refine Set.Finite.of_finite_image (hfin.subset ?_) hI
  rintro _ ⟨P, hP, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
  intro i j
  have h1 := h P hP i j
  rw [logHeight₁_pow] at h1
  push_cast at h1
  linarith


def hasOrderDivisibleByEightAt {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (w : F) : Prop :=
  ∃ n : ℤ, v.valuation F w = WithZero.exp (8 * n)

def zeroOrOrderDivisibleByEightOutside {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (w : F) :
    Prop :=
  ∀ v ∉ S, w = 0 ∨ hasOrderDivisibleByEightAt v w

theorem eight_dvd_order_of_eighth_power {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (hx : x ≠ 0) : hasOrderDivisibleByEightAt v (x ^ 8) := by
  obtain ⟨k, hk⟩ := ArithmeticCore.DiophantineExamples.Field.exceptional_quadruple_finiteness.valuation_eq_exp_of_ne_zero v hx
  refine ⟨k, ?_⟩
  rw [map_pow, hk, ← WithZero.exp_nsmul, nsmul_eq_mul]
  norm_cast

theorem eight_dvd_order_neg {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {w : F}
    (h : hasOrderDivisibleByEightAt v w) : hasOrderDivisibleByEightAt v (-w) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [Valuation.map_neg, hn]⟩

theorem eight_dvd_order_div {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {w w' : F}
    (h : hasOrderDivisibleByEightAt v w) (h' : hasOrderDivisibleByEightAt v w') : hasOrderDivisibleByEightAt v (w / w') := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  refine ⟨n - m, ?_⟩
  rw [map_div₀, hn, hm, ← WithZero.exp_sub]
  congr 1
  ring

theorem pow_eight_outside {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (x : F) :
    zeroOrOrderDivisibleByEightOutside S (x ^ 8) := by
  intro v _
  by_cases hx : x = 0
  · left
    rw [hx]
    ring
  · exact Or.inr (eight_dvd_order_of_eighth_power v hx)

theorem neg_outside {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} {w : F}
    (h : zeroOrOrderDivisibleByEightOutside S w) : zeroOrOrderDivisibleByEightOutside S (-w) := by
  intro v hWitness
  rcases h v hWitness with h0 | h0
  · left
    rw [h0, neg_zero]
  · exact Or.inr (eight_dvd_order_neg h0)

theorem two_mul_outside {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) {w : F} (h : zeroOrOrderDivisibleByEightOutside S w) : zeroOrOrderDivisibleByEightOutside S (2 * w) := by
  intro v hWitness
  rcases h v hWitness with h0 | ⟨n, hn⟩
  · left
    rw [h0, mul_zero]
  · exact Or.inr ⟨n, by rw [map_mul, h2 v hWitness, one_mul, hn]⟩

theorem full_of_forall_eighth_power_outside {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (a : Fin 4 → F) (h : ∀ i, zeroOrOrderDivisibleByEightOutside S (a i)) : ValuationAdmissibility S a := by
  intro v hWitness k hk i
  rw [map_div₀]
  rcases h i v hWitness with h0 | ⟨n, hn⟩
  · right
    rw [h0, map_zero, zero_div]
    exact zero_le
  rcases h k v hWitness with h0 | ⟨m, hm⟩
  · right
    rw [h0, map_zero, div_zero]
    exact zero_le
  have hle := hk i
  rw [hn, hm, WithZero.exp_le_exp] at hle
  rw [hn, hm, ← WithZero.exp_sub]
  rcases eq_or_lt_of_le hle with he | hlt
  · left
    rw [he, sub_self, WithZero.exp_zero]
  · right
    rw [WithZero.exp_le_exp]
    omega

theorem no_sq_eq_neg32 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (hWitness : v.valuation F 2 = WithZero.exp (-1 : ℤ)) (g q : F) (hg : g ≠ 0) (hq : hasOrderDivisibleByEightAt v q)
    (h : g ^ 2 = -32 * q) : False := by
  obtain ⟨m, hm⟩ := ArithmeticCore.DiophantineExamples.Field.exceptional_quadruple_finiteness.valuation_eq_exp_of_ne_zero v hg
  obtain ⟨n, hn⟩ := hq
  have h32 : (-32 : F) = -(2 ^ 5) := by norm_num
  have h1 := congrArg (fun w => v.valuation F w) h
  rw [map_pow, map_mul, h32, Valuation.map_neg, map_pow, hWitness, hm, hn, ← WithZero.exp_nsmul,
    ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_inj] at h1
  simp only [nsmul_eq_mul] at h1
  push_cast at h1
  omega

theorem ratio_height_double {F : Type} [Field F] [NumberField F] (b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (h1 : logHeight₁ (c / b) ≤ B) (h2 : logHeight₁ (d / b) ≤ B) (x y : F)
    (hx : x = b ∨ x = c ∨ x = d) (hy : y = b ∨ y = c ∨ y = d) : logHeight₁ (x / y) ≤ 2 * B := by
  have hinv : ∀ s t : F, logHeight₁ (s / t) = logHeight₁ (t / s) := fun s t => by
    rw [← inv_div, logHeight₁_inv]
  have hcd : logHeight₁ (c / d) ≤ 2 * B := by
    have e : c / d = (c / b) * (d / b)⁻¹ := by field_simp
    rw [e]
    have := logHeight₁_mul_le (c / b) (d / b)⁻¹
    rw [logHeight₁_inv] at this
    linarith
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first
    | (rw [div_self (by assumption), logHeight₁_one]; linarith)
    | linarith
    | (rw [hinv]; linarith)


theorem three_term_ratio_bound {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) (B : ℝ)
    (hA : ∀ a : Fin 4 → F, NondegenerateZeroSum a → ValuationAdmissibility S a → OnPermutedOctic a ∨ logHeight a ≤ B)
    (hR : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, planeOcticForm ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ swapOneSucc j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B)
    (b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hs : b + c + d = 0) (hbc3 : b + c ≠ 0)
    (hNonzero13 : b + d ≠ 0) (hbOutside : zeroOrOrderDivisibleByEightOutside S b) (hcOutside : zeroOrOrderDivisibleByEightOutside S c) (wd : zeroOrOrderDivisibleByEightOutside S d) :
    logHeight₁ (c / b) ≤ B ∧ logHeight₁ (d / b) ≤ B := by
  have hdb : d / b = -1 - c / b := by
    field_simp
    linear_combination hs
  rw [hdb]
  by_cases hq : c = -2 * b ∨ c = b ∨ d = -2 * b ∨ d = b
  · apply hR
    rcases hq with h | h | h | h
    · right; left
      rw [h]
      field_simp
    · left
      rw [h, div_self hb]
    · left
      have e : c = b := by linear_combination hs - h
      rw [e, div_self hb]
    · right; left
      have e : c = -2 * b := by linear_combination hs - h
      rw [e]
      field_simp
  push Not at hq
  obtain ⟨hBounded, hFormula, hEvalNeg, hTensor⟩ := hq
  let a : Fin 4 → F := ![2 * b, -b, c, d]
  have hP : NondegenerateZeroSum a := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_four]
      show 2 * b + -b + c + d = 0
      linear_combination hs
    · intro i
      fin_cases i
      exacts [mul_ne_zero two_ne_zero hb, neg_ne_zero.2 hb, hc, hd]
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd rfl hij
        | (intro h
           simp [a] at h
           first
             | exact hb (by linear_combination h)
             | exact hBounded (by linear_combination h)
             | exact hFormula (by linear_combination h)
             | exact hEvalNeg (by linear_combination h)
             | exact hTensor (by linear_combination h)
             | exact hb (by linear_combination -h)
             | exact hBounded (by linear_combination -h)
             | exact hFormula (by linear_combination -h)
             | exact hEvalNeg (by linear_combination -h)
             | exact hTensor (by linear_combination -h)
             | exact hb (by linear_combination hs - h)
)
  have hF : ValuationAdmissibility S a := by
    refine full_of_forall_eighth_power_outside S a fun i => ?_
    fin_cases i
    exacts [two_mul_outside h2 hbOutside, neg_outside hbOutside, hcOutside, wd]
  rcases hA a hP hF with ⟨j, hj⟩ | hh
  · apply hR
    right; right
    refine ⟨j, ?_⟩
    let V : Fin 4 → F := ![2, -1, c / b, -1 - c / b]
    have hav : a = b • V := by
      funext i
      fin_cases i
      · show 2 * b = b * 2
        ring
      · show -b = b * -1
        ring
      · show c = b * (c / b)
        field_simp
      · show d = b * (-1 - c / b)
        field_simp
        linear_combination hs
    rw [hav] at hj
    have e : planeOcticForm ((b • V) ∘ swapOneSucc j) = b ^ 8 * planeOcticForm (V ∘ swapOneSucc j) :=
      plane_octic_form_smul b (V ∘ swapOneSucc j)
    rw [e] at hj
    exact (mul_eq_zero.1 hj).resolve_left (pow_ne_zero 8 hb)
  · rw [← hdb]
    have e1 : logHeight₁ (c / b) = logHeight₁ (a 2 / a 1) := by
      show _ = logHeight₁ (c / -b)
      rw [div_neg, logHeight₁_neg]
    have e2 : logHeight₁ (d / b) = logHeight₁ (a 3 / a 1) := by
      show _ = logHeight₁ (d / -b)
      rw [div_neg, logHeight₁_neg]
    rw [e1, e2]
    exact ⟨(ratio_height_le a 2 1).trans hh, (ratio_height_le a 3 1).trans hh⟩

theorem zero_coord_ratio_bound {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ a : Fin 4 → F, NondegenerateZeroSum a → ValuationAdmissibility S a → OnPermutedOctic a ∨ logHeight a ≤ B)
    (hR : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, planeOcticForm ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ swapOneSucc j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B)
    (a : Fin 4 → F) (z : Fin 4) (hz : a z = 0) (hs : ∑ i, a i = 0)
    (hp : ∀ i j, i ≠ j → a i + a j ≠ 0) (hw : ∀ i, zeroOrOrderDivisibleByEightOutside S (a i)) :
    ∀ i j, logHeight₁ (a i / a j) ≤ 2 * B := by
  have hNonzero : ∀ k, k ≠ z → a k ≠ 0 := fun k hk h => hp z k (Ne.symm hk) (by rw [hz, h, add_zero])
  rw [Fin.sum_univ_four] at hs
  have key : ∀ b c d : Fin 4, b ≠ z → c ≠ z → d ≠ z → a b + a c + a d = 0 → b ≠ c → b ≠ d →
      ∀ i j, (i = z ∨ i = b ∨ i = c ∨ i = d) → (j = z ∨ j = b ∨ j = c ∨ j = d) →
      logHeight₁ (a i / a j) ≤ 2 * B := by
    intro b c d hb hc hd hThreeSumZero hbc hCond i j hi hj
    obtain ⟨h1, hRatioBound⟩ := three_term_ratio_bound S h2 B hA hR (a b) (a c) (a d) (hNonzero b hb) (hNonzero c hc) (hNonzero d hd) hThreeSumZero
      (hp b c hbc) (hp b d hCond) (hw b) (hw c) (hw d)
    rcases hi with rfl | hi
    · rw [hz, zero_div, logHeight₁_zero]
      linarith
    rcases hj with rfl | hj
    · rw [hz, div_zero, logHeight₁_zero]
      linarith
    exact ratio_height_double (a b) (a c) (a d) (hNonzero b hb) (hNonzero c hc) (hNonzero d hd) B hB h1 hRatioBound (a i) (a j)
      (by rcases hi with rfl | rfl | rfl <;> simp) (by rcases hj with rfl | rfl | rfl <;> simp)
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j
  obtain rfl | rfl | rfl | rfl := h4 z
  · exact key 1 2 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 2 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 1 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 1 2 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)

theorem normalize_dyadic_solution {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (hWitness : v.valuation F 2 = WithZero.exp (-1 : ℤ)) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hE : ∀ i, hasOrderDivisibleByEightAt v (a i)) (hs : ∑ i, a i = 0) (j : Fin 3) (hj : planeOcticForm (a ∘ swapOneSucc j) = 0) :
    ∃ u : Fin 4 → F, (u 3 = -32 ∧ ∑ i, u i = 0 ∧ planeOcticForm u = 0 ∧ u ∉ ellipticToOctic '' affineEllipticPoints F) ∧
      ∀ i k, a i / a k = u (swapOneSucc j i) / u (swapOneSucc j k) := by
  have hσ : ∀ i, swapOneSucc j (swapOneSucc j i) = i := fun i => Equiv.swap_apply_self _ _ _
  set σ := swapOneSucc j
  set c : F := -32 / a (σ 3) with hcEq
  have hc : c ≠ 0 := div_ne_zero (by norm_num) (ha _)
  have hu : ∀ i, (c • (a ∘ σ)) i = c * a (σ i) := fun i => rfl
  refine ⟨c • (a ∘ σ), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hu, hcEq]
    field_simp [ha (σ 3)]
  · simp only [hu, ← Finset.mul_sum]
    rw [Equiv.sum_comp σ a, hs, mul_zero]
  · rw [plane_octic_form_smul, hj, mul_zero]
  · rintro ⟨P, -, hP⟩
    have h0 := congrFun hP 0
    have h3 := congrFun hP 3
    rw [hu] at h0 h3
    simp [ellipticToOctic] at h0 h3
    have hg : (P.1 ^ 2 + 3 - 2 * P.2) ^ 2 = -32 * (a (σ 0) / a (σ 3)) := by
      rw [h0, hcEq]
      ring
    refine no_sq_eq_neg32 v hWitness (P.1 ^ 2 + 3 - 2 * P.2) (a (σ 0) / a (σ 3)) ?_ (eight_dvd_order_div (hE _) (hE _)) hg
    intro h
    apply mul_ne_zero hc (ha (σ 0))
    rw [← h0, h]
    ring
  · intro i k
    rw [hu, hu, hσ, hσ, mul_div_mul_left _ _ hc]


theorem height_ratio_signed_powers {F : Type} [Field F] [NumberField F] (x : Fin 4 → F) (i j : Fin 4) :
    logHeight₁ ((x i / x j) ^ 8) =
      logHeight₁ ((![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] : Fin 4 → F) i /
        (![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] : Fin 4 → F) j) := by
  rw [div_pow]
  fin_cases i <;> fin_cases j <;> simp [neg_div, div_neg, logHeight₁_neg]

theorem reduction_main : EighthPowerFinitenessFromDescent := by
  intro hTupleHeightBound hWeightStep F _ _ hWitness
  obtain ⟨v0, hv0Two⟩ := hWitness
  set S : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F 2 ≠ 1} with hSDef15
  have hS : S.Finite := ArithmeticCore.DiophantineExamples.Field.exceptional_quadruple_finiteness.finite_nonunit_valuations2 (2 : F) two_ne_zero
  have h2 : ∀ v ∉ S, v.valuation F 2 = 1 := fun v hWitness => by simpa [hSDef15] using hWitness
  obtain ⟨heightBound, hA⟩ : ∃ heightBound : ℝ, ∀ a : Fin 4 → F, NondegenerateZeroSum a → ValuationAdmissibility S a →
      OnPermutedOctic a ∨ logHeight a ≤ heightBound :=
    ⟨_, fun a hp hf => hTupleHeightBound F S hS a hp hf⟩
  have hHeightLeSum : ∀ (u : Fin 4 → F) (i k : Fin 4),
      logHeight₁ (u i / u k) ≤ ∑ i', ∑ k', logHeight₁ (u i' / u k') := by
    intro u i k
    calc logHeight₁ (u i / u k) ≤ ∑ k', logHeight₁ (u i / u k') :=
          Finset.single_le_sum (f := fun k' => logHeight₁ (u i / u k'))
            (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ k)
      _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ k', logHeight₁ (u i' / u k'))
            (fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ i)
  obtain ⟨sumBound, hSumBound⟩ := finite_bddAbove _ (hWeightStep F) fun u => ∑ i', ∑ k', logHeight₁ (u i' / u k')
  have hFinite : {r : F | r = 1 ∨ r = -2 ∨
      ∃ j, planeOcticForm ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ swapOneSucc j) = 0}.Finite := by
    refine ((Set.finite_singleton (1 : F)).union ((Set.finite_singleton (-2 : F)).union
      (Set.finite_iUnion fun j => special_r_finite (F := F) j))).subset ?_
    rintro r (h | h | ⟨j, hj⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Set.mem_iUnion.2 ⟨j, hj⟩))
  obtain ⟨rBound, hRBound⟩ := finite_bddAbove _ hFinite fun r => logHeight₁ r + logHeight₁ (-1 - r)
  set B := |heightBound| + |sumBound| + |rBound| with hBDef
  have hB0 : 0 ≤ B := by positivity
  have hA' : ∀ a : Fin 4 → F, NondegenerateZeroSum a → ValuationAdmissibility S a → OnPermutedOctic a ∨ logHeight a ≤ B := by
    intro a hp hf
    rcases hA a hp hf with h | h
    · exact Or.inl h
    · right
      have := le_abs_self heightBound
      have := abs_nonneg sumBound
      have := abs_nonneg rBound
      linarith
  have hR' : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, planeOcticForm ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ swapOneSucc j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B := by
    intro r hr
    have h := hRBound r hr
    have := zero_le_logHeight₁ r
    have := zero_le_logHeight₁ (-1 - r)
    have := le_abs_self rBound
    have := abs_nonneg heightBound
    have := abs_nonneg sumBound
    constructor <;> linarith
  apply finite_of_bounded_ratios _ (2 * B)
  rintro P ⟨heq, hNonzero, hProp3, hProp4⟩ i j
  rw [height_ratio_signed_powers]
  set x := P.rep
  set a : Fin 4 → F := ![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] with hA6
  have hsum : ∑ i, a i = 0 := by
    rw [Fin.sum_univ_four]
    show x 0 ^ 8 + x 1 ^ 8 + -x 2 ^ 8 + -x 3 ^ 8 = 0
    linear_combination heq
  have hPairSumNe : ∀ i j, i ≠ j → a i + a j ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (intro h
         simp [a] at h
         first
           | exact hNonzero (by linear_combination h)
           | exact hNonzero (by linear_combination -h)
           | exact hProp3 (by linear_combination h)
           | exact hProp3 (by linear_combination -h)
           | exact hProp4 (by linear_combination h)
           | exact hProp4 (by linear_combination -h)
           | exact hNonzero (by linear_combination h + heq)
           | exact hNonzero (by linear_combination -h + heq)
           | exact hNonzero (by linear_combination h - heq)
           | exact hNonzero (by linear_combination -h - heq)
           | exact hProp3 (by linear_combination h + heq)
           | exact hProp3 (by linear_combination -h + heq)
           | exact hProp3 (by linear_combination h - heq)
           | exact hProp3 (by linear_combination -h - heq)
           | exact hProp4 (by linear_combination h + heq)
           | exact hProp4 (by linear_combination -h + heq)
)
  have hAllProp : ∀ i, zeroOrOrderDivisibleByEightOutside S (a i) := by
    intro i
    fin_cases i
    exacts [pow_eight_outside S _, pow_eight_outside S _, neg_outside (pow_eight_outside S _),
      neg_outside (pow_eight_outside S _)]
  revert i j
  by_cases hz : ∃ z, a z = 0
  · obtain ⟨z, hz⟩ := hz
    exact zero_coord_ratio_bound S h2 B hB0 hA' hR' a z hz hsum hPairSumNe hAllProp
  push Not at hz
  have e0 : ∀ i, a i = 0 ↔ x i = 0 := by
    intro i
    fin_cases i <;> simp [a]
  have hx : ∀ i, x i ≠ 0 := fun i h => hz i ((e0 i).2 h)
  have hE : ∀ i, hasOrderDivisibleByEightAt v0 (a i) := by
    intro i
    fin_cases i
    exacts [eight_dvd_order_of_eighth_power v0 (hx 0), eight_dvd_order_of_eighth_power v0 (hx 1), eight_dvd_order_neg (eight_dvd_order_of_eighth_power v0 (hx 2)),
      eight_dvd_order_neg (eight_dvd_order_of_eighth_power v0 (hx 3))]
  intro i j
  rcases hA' a ⟨hsum, hz, hPairSumNe⟩ (full_of_forall_eighth_power_outside S a hAllProp) with ⟨permIdx, hOcticZero⟩ | hh
  · obtain ⟨u, hu, huSpec⟩ := normalize_dyadic_solution v0 hv0Two a hz hE hsum permIdx hOcticZero
    rw [huSpec]
    have h1 := (hHeightLeSum u (swapOneSucc permIdx i) (swapOneSucc permIdx j)).trans (hSumBound u hu)
    have := le_abs_self sumBound
    have := abs_nonneg heightBound
    have := abs_nonneg rBound
    linarith
  · have := ratio_height_le a i j
    linarith

end dyadic_reduction_holds

theorem dyadic_reduction_holds : EighthPowerFinitenessFromDescent := by
  exact dyadic_reduction_holds.reduction_main

end ArithmeticCore.PlaneOctic2
