import ZilberPink.Siegel.AuxiliaryFunction.RootBounds

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.ScaleAuxiliaryFunction
open Polynomial

variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem o2 (Y : ℕ) : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
theorem Bd.add {x y : ℝ} {a : ℕ} (h : Bd x a) (h' : Bd y a) : Bd (x + y) (a + 1) :=
  ⟨add_nonneg h.1 h'.1, by rw [pow_succ]; linarith [h.2, h'.2]⟩
theorem Bd.mono {x : ℝ} {a b : ℕ} (h : Bd x a) (l : a ≤ b) : Bd x b := ⟨h.1, h.le l⟩
theorem Bd.of {m Y : ℕ} (h : m ≤ 2 ^ Y) : Bd m Y := ⟨by positivity, by exact_mod_cast h⟩

theorem mem_integralClosureRat_of_int_mul {N : ℤ} (hN : N ≠ 0) {a : L} (h : N * a ∈ IntegralClosureRat T) : a ∈ IntegralClosureRat T := by
  have := mul_mem (ratCast_mem_integralClosureRat T (N : ℚ)⁻¹) h
  rwa [Rat.cast_inv, Rat.cast_intCast, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 hN)] at this
theorem mem_integralClosureRat_of_nat_mul {N : ℕ} (hN : 0 < N) {a : L} (h : N * a ∈ IntegralClosureRat T) : a ∈ IntegralClosureRat T :=
  mem_integralClosureRat_of_int_mul (N := N) (by omega) (by simpa using h)

theorem val_le {A : Subring L} (φ : A →+* ℂ) {N : ℕ} (hN : 0 < N) {a : L} (ha : a ∈ A) :
    ‖val φ a‖ ≤ ‖val φ (N * a)‖ := by
  rw [val_mul φ (natCast_mem _ N) ha, val_natCast, norm_mul, Complex.norm_natCast]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hN)

theorem scale {b : τ → L} {N D E : ℕ} {B W : ℝ} (hN : 0 < N) (hW : 1 ≤ W) (hb : ∀ i, HasPolyHouseBound T (N * b i) E W) {a : L}
    (h1 : ∀ (O : ValuationSubring L) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (b i) ≤ γ) → O.valuation a ≤ γ ^ D)
    (h2 : HasPolynomialGrowth₂ (IntegralClosureRat T) b a D B) : HasPolyHouseBound T ((N ^ D : ℕ) * a) (E * D) (N ^ D * (B * W ^ D)) := by
  have ha : ((N ^ D : ℕ) : L) * a ∈ AZ T := mem_integralClosureInt.2 fun O hO => by
    have vp : 0 < O.valuation N := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hN.ne'))
    have := h1 O _ ((one_le_inv₀ vp).2 (v_nat_le _ N)) fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ vp, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (mem_integralClosureInt.1 (hb i).1 O hO)
    rw [← O.valuation_le_one_iff, Nat.cast_pow, map_mul, map_pow]
    exact (mul_le_mul' le_rfl this).trans_eq (by rw [← mul_pow, mul_inv_cancel₀ vp.ne', one_pow])
  refine ⟨ha, fun φ ρ r1 r2 => ?_⟩
  have := h2 φ (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ r1)) fun i =>
    (val_le φ hN (mem_integralClosureRat_of_nat_mul hN (hb i).aq)).trans ((hb i).2 φ ρ r1 r2)
  rw [val_mul φ (natCast_mem _ _) (mem_integralClosureRat_of_nat_mul (pow_pos hN D) (mem_AQ_of_mem_AZ ha)), val_natCast, norm_mul, Complex.norm_natCast,
    Nat.cast_pow, mul_assoc, mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem hs_root' {ν : ℤ} (hν : ν ≠ 0) {V : L} {c : ℕ → L} {d D : ℕ} {B : ℝ} (hB : 1 ≤ B) (hc : ∀ k, HasPolyHouseBound T (c k) D B)
    (h : ∑ k ∈ Finset.range d, c k * V ^ k + ν * V ^ d = 0) : HasPolyHouseBound T (ν.natAbs * V) D (ν.natAbs * (d * B)) := by
  have n0 : (ν : L) ≠ 0 := Int.cast_ne_zero.2 hν
  have h1 : ν * V ∈ AZ T := mem_integralClosureInt.2 fun O hO => by
    rcases O.mem_or_inv_mem V with l | l
    · exact mul_mem (intCast_mem _ _) l
    by_cases V0 : V = 0
    · simp [V0]
    obtain rfl | ⟨m, rfl⟩ := d.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ m, d = m + 1)
    · simp [hν] at h
    have e : ν * V = -∑ k ∈ Finset.range (m + 1), c k * V⁻¹ ^ (m - k) := by
      apply mul_right_cancel₀ (pow_ne_zero m V0)
      rw [mul_assoc, ← pow_succ', ← neg_eq_of_add_eq_zero_right h, neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      rw [Nat.add_sub_cancel_left, inv_pow]; field_simp; ring
    rw [e]; exact neg_mem (sum_mem fun k _ => mul_mem (mem_integralClosureInt.1 (hc k).1 O hO) (pow_mem l _))
  have hV := mem_integralClosureRat_of_int_mul hν (mem_AQ_of_mem_AZ h1)
  refine ⟨?_, fun φ ρ r1 r2 => ?_⟩
  · rw [Nat.cast_natAbs]
    rcases abs_choice ν with e | e <;> rw [e]
    exacts [h1, by simpa using neg_mem h1]
  have n1 : (ν : ℂ) ≠ 0 := Int.cast_ne_zero.2 hν
  have := congrArg (val φ) h
  rw [val_zero, val_add φ (sum_mem fun k _ => mul_mem (hc k).aq (pow_mem hV k)) (mul_mem (intCast_mem _ _) (pow_mem hV d)),
    val_sum φ _ fun k _ => mul_mem (hc k).aq (pow_mem hV k), val_mul φ (intCast_mem _ _) (pow_mem hV d)] at this
  simp only [val_mul φ (hc _).aq (pow_mem hV _), val_pow φ hV, val_intCast] at this
  have hb := root_bd (x := val φ V) (c := fun k => (ν : ℂ)⁻¹ * val φ (c k)) (n := d) hB (one_le_pow₀ r1 (n := D)) (by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left this]; field_simp; ring) fun k hk => by
      have : (1 : ℝ) ≤ ‖(ν : ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hν
      rw [norm_mul, norm_inv]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ this)).trans (((hc k).2 φ ρ r1 r2).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ r1) (by omega)) (by linarith)))
  rw [val_mul φ (natCast_mem _ _) hV, val_natCast, norm_mul, Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem eval_shear {F : Type} [Field F] (c : τ → ℕ) (P : MvPolynomial τ ℤ) (b : τ → F) (V : F) :
    (MvPolynomial.aeval (fun i => C (MvPolynomial.X i) + C (MvPolynomial.C (c i : ℤ)) * X) P :
      (MvPolynomial τ ℤ)[X]).eval₂ (intPolyEval b) V = MvPolynomial.aeval (fun i => b i + c i * V) P := by
  refine (MvPolynomial.map_aeval _ (eval₂RingHom (intPolyEval b) V) P).trans ?_
  rw [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp

theorem step (p1 : P1) [Fintype τ] {b : τ → L} {c : τ → ℕ} {N X d : ℕ} {ν : ℤ} {Q : (MvPolynomial τ ℤ)[X]} {V z : L}
    (hX : 2 ≤ X) (hN : 0 < N) (hN' : N ≤ 2 ^ X) (hb : ∀ i, HasPolyHouseBound T (N * b i) X (2 ^ X)) (hc : ∀ i, c i ≤ X) (hν : ν ≠ 0)
    (d0 : 0 < d) (dX : d ≤ X) (hd : Q.natDegree = d) (hl : Q.coeff d = MvPolynomial.C ν)
    (hQ : ∀ k, PS (Q.coeff k) X (2 ^ X)) (hz : HasPolyHouseBound T z X (2 ^ X)) (e : Q.eval₂ (intPolyEval b) V = z) :
    ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (8 * (X * X)) ∧ ∀ i, HasPolyHouseBound T (N' * (b i + c i * V)) (8 * (X * X)) (2 ^ (8 * (X * X))) := by
  have xx : 2 * X ≤ X * X := Nat.mul_le_mul_right X hX
  have bN := Bd.of hN'
  have bν : Bd ν.natAbs X := ⟨by positivity, by
    have := (hl ▸ hQ d) 0 1 le_rfl (by simp)
    simpa [Nat.cast_natAbs] using this⟩
  have s1 : ∀ k, HasPolyHouseBound T ((N ^ X : ℕ) * intPolyEval b (Q.coeff k)) (X * X) (2 ^ (3 * (X * X))) := fun k =>
    (scale hN (o2 X) hb (fun O γ g1 g2 => v_aeval_le g1 g2 (p1 _ _ _ _ (hQ k)).1) fun φ ρ r1 r2 => by
      rw [jZ_eq_aeval, val_aeval φ fun i => mem_integralClosureRat_of_nat_mul hN (hb i).aq]; exact hQ k _ ρ r1 r2).mono le_rfl
      (((bN.pow le_rfl).mul ((Bd.tp X).mul ((Bd.tp X).pow le_rfl))).le (by omega))
  have s2 : HasPolyHouseBound T ((N ^ X : ℕ) * z) (X * X) (2 ^ (3 * (X * X))) := ((HasPolyHouseBound.natCast _).mul hz).mono (by omega) (by
    rw [Nat.cast_pow]; exact ((bN.pow le_rfl).mul (Bd.tp X)).le (by omega))
  have s3 := hs_root' (T := T) (ν := ν * (N ^ X : ℕ)) (mul_ne_zero hν (by positivity)) (V := V) (d := d) (D := X * X)
    (c := fun k => (N ^ X : ℕ) * intPolyEval b (Q.coeff k) - if k = 0 then (N ^ X : ℕ) * z else 0) (o2 (3 * (X * X) + 1))
    (fun k => ((s1 k).sub (B' := 2 ^ (3 * (X * X))) (by split_ifs; exacts [s2, HasPolyHouseBound.zero (by positivity)])).mono le_rfl
      ((Bd.tp _).add (Bd.tp _)).2) (by
      rw [eval₂_eq_sum_range, hd, Finset.sum_range_succ, hl] at e
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, d0, if_true,
        mul_assoc, ← Finset.mul_sum]
      rw [← e]; simp; ring)
  set n := (ν * (N ^ X : ℕ)).natAbs
  have bn : Bd n (X + X * X) := by
    rw [show n = ν.natAbs * N ^ X by simp [n, Int.natAbs_mul, Int.natAbs_pow], Nat.cast_mul, Nat.cast_pow]
    exact bν.mul (bN.pow le_rfl)
  refine ⟨n * N, Nat.mul_pos (Int.natAbs_pos.2 (mul_ne_zero hν (by positivity))) hN, by
    exact_mod_cast (bn.mul bN).le (b := 8 * (X * X)) (by omega), fun i => ?_⟩
  have := ((((HasPolyHouseBound.natCast n).mul (hb i)).mono (D' := 0 + 0 + X * X) (by omega) le_rfl).add
    (((HasPolyHouseBound.natCast N).mul (HasPolyHouseBound.natCast (c i))).mul s3)).mono (D' := 8 * (X * X)) (by omega)
    ((((bn.mul (Bd.tp X)).mono (b := 7 * (X * X)) (by omega)).add (((bN.mul (Bd.nat (hc i))).mul
      (bn.mul ((Bd.nat dX).mul (Bd.tp _)))).mono (by omega))).le (b := 8 * (X * X)) (by omega))
  convert this using 1
  push_cast; ring

theorem rk_eq {ξ : τ → L} {A : IntermediateField ℚ L} (h : A ≤ K0 ξ) :
    Module.finrank A (IntermediateField.adjoin A (Set.range ξ)) = A.relfinrank (K0 ξ) := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le h, IntermediateField.extendScalars_adjoin]

theorem rk_le {ξ b : τ → L} {c : τ → ℕ} {A : IntermediateField ℚ L} (h : A ≤ K0 ξ) {V : L} (hV : V ∈ K0 ξ)
    (hb : ∀ i, b i ∈ A) (e : ∀ i, ξ i = b i + c i * V) {p : L[X]} (p0 : p ≠ 0) (hp : ∀ k, p.coeff k ∈ A)
    (hr : p.eval V = 0) : A.relfinrank (K0 ξ) ≤ p.natDegree := by
  obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap A L) p).1 ((lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hp k⟩, rfl⟩)
  have q0 : q ≠ 0 := by rintro rfl; simp at p0
  rw [eval_map_algebraMap] at hr
  have e' : IntermediateField.extendScalars h = IntermediateField.adjoin A {V} := by
    refine le_antisymm ?_ (IntermediateField.adjoin_simple_le_iff.2 hV)
    rw [IntermediateField.extendScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [e]
    exact add_mem (IntermediateField.algebraMap_mem _ (⟨_, hb i⟩ : A))
      (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ V))
  rw [IntermediateField.relfinrank_eq_finrank_of_le h, e', natDegree_map,
    IntermediateField.adjoin.finrank (IsAlgebraic.isIntegral ⟨q, q0, hr⟩)]
  exact natDegree_le_of_dvd (minpoly.dvd _ _ hr) q0

theorem K0_le {A : IntermediateField ℚ L} (h : ∀ i, T i ∈ A) : K0 T ≤ A :=
  IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h)

theorem alg_of {A B : IntermediateField ℚ L} [Algebra.IsAlgebraic A L]
    (h : A ≤ (algebraicClosure B L).restrictScalars ℚ) : Algebra.IsAlgebraic B L :=
  ⟨fun a => IsIntegral.isAlgebraic ((int_iff (algebraMap B L)).2 fun O hO =>
    (int_iff (algebraMap A L)).1 (Algebra.IsIntegral.isIntegral (R := A) a) O fun x =>
      (int_iff (algebraMap B L)).1 (mem_algebraicClosure_iff'.1 (h x.2)) O hO)⟩

theorem rebase [Finite σ] {T' : σ → L} (hT : IsTranscendenceBasis ℚ T) (h : ∀ i, T i ∈ IntegralClosureRat T') :
    IsTranscendenceBasis ℚ T' := by
  have := hT.isAlgebraic_field
  have : Algebra.IsAlgebraic (K0 T') L := alg_of (A := K0 T) (K0_le fun i => mem_algebraicClosure_iff'.2
    ((int_iff (algebraMap (K0 T') L)).2 fun O hO => mem_integralClosureRat.1 (h i) O (fun i => hO ⟨_, T_K0 T' i⟩)
      fun q => hO ⟨_, SubfieldClass.ratCast_mem _ q⟩))
  have := (IntermediateField.isAlgebraic_adjoin_iff_top).1 this
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ T' hT.cardinalMk_eq_trdeg.le

theorem scaleBaseChange_of_scaleShearInduction (p1 : P1) (sh : ShearLeadingCoefficient) (h3 : H3) (h6 : H6) (sc1 : ScaleShearInduction) : ScaleBaseChange := by
  intro m C
  let fA : ℕ → ℕ := fun X => (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3
  let fB : ℕ → ℕ := fun X => 8 * (fA X * fA X)
  obtain ⟨c, hc⟩ : PolynomiallyBounded fun X => 4 * (fB X * X) + 4 * (X * fA X) + 4 * fA X := by
    have xx := PolynomiallyBounded.id.mul PolynomiallyBounded.id
    have bA : PolynomiallyBounded fA := (((((xx.add (PolynomiallyBounded.const 2)).mul xx).add ((PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).mul PolynomiallyBounded.id)).add xx).add
      PolynomiallyBounded.id).add (PolynomiallyBounded.const 3)
    exact (((PolynomiallyBounded.const 4).mul (((PolynomiallyBounded.const 8).mul (bA.mul bA)).mul PolynomiallyBounded.id)).add ((PolynomiallyBounded.const 4).mul (PolynomiallyBounded.id.mul bA))).add
      ((PolynomiallyBounded.const 4).mul bA)
  obtain ⟨C', sc1⟩ := sc1 m (c * (C + 1))
  refine ⟨C' * c, ?_⟩
  intro F _ _ _ S i₀ P hS hP
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, rm, PX, XP, M⟩ := sc1 F S P hP
  have hc : 4 * (fB X * X) + 4 * (X * fA X) + 4 * fA X ≤ X ^ c := hc X (by omega)
  have YP : X ^ c ≤ P ^ (C' * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left XP c
  have hA : fA X = (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3 := rfl
  have hB : fB X = 8 * (fA X * fA X) := rfl
  generalize fA X = A at *
  have := M.basis.isAlgebraic_field
  choose Gs sG eG using M.poly
  have ξA : ∀ i, ξ i ∈ IntegralClosureRat T := fun i => mem_integralClosureRat_of_nat_mul M.pos (M.hs i).aq
  have : FiniteDimensional (K0 T) (IntermediateField.adjoin (K0 T) (Set.range ξ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have dg : deg T (N * ξ i₀) ≤ X := (deg_le' (mul_mem (natCast_mem _ N)
    (IntermediateField.subset_adjoin (K0 T) _ (Set.mem_range_self i₀)))).trans M.rank
  obtain ⟨p, -, pd, pe, ps⟩ := h3 _ L T M.basis _ (M.hs i₀).1
  have ps : ∀ k, PS (p.coeff k) (X * X) (2 ^ ((X + 1) * X)) := fun k => (ps X _ (o2 X) (M.hs i₀) k).mono
    (Nat.mul_le_mul_right X (by omega)) ((Bd.two X).pow dg).2
  have G0 : p.coeff 0 ≠ 0 := fun e => by
    have h := congrArg (coeff · 0) pe
    simp only [coeff_map, e, map_zero] at h
    have := (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral _)).1 ((map_eq_zero _).1 h.symm)
    exact hS (by rw [← M.ev_eq, (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M.pos.ne'), val_zero])
  have cG : ∀ f, MvPolynomial.aeval ξ (MvPolynomial.aeval Gs f) = intPolyEval T f := fun f => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [eG]; rfl
  have bN := Bd.of M.le
  have xA := Nat.mul_le_mul_left X (show X * X ≤ A by omega)
  obtain ⟨Q, sQ, eQ⟩ : ∃ Q, PS Q (X ^ c) (2 ^ X ^ c) ∧ intPolyEval T (p.coeff 0) = ξ i₀ * MvPolynomial.aeval ξ Q := by
    have sN : ∀ n : ℤ, n.natAbs = N → PS (MvPolynomial.C n : MvPolynomial (Fin m) ℤ) 0 (2 ^ X) := fun n hn =>
      (PS.C n).mono le_rfl (by rw [← Int.cast_abs, ← Nat.cast_natAbs, hn]; exact bN.2)
    refine ⟨MvPolynomial.C (-N : ℤ) * ∑ k ∈ Finset.range X, MvPolynomial.aeval Gs (p.coeff (k + 1)) *
      (MvPolynomial.C (N : ℤ) * MvPolynomial.X i₀) ^ k, ((sN _ (by simp)).mul (PS.sum _ fun k hk =>
        ((ps (k + 1)).comp (o2 X) sG).mul ((((sN _ (by simp)).mul (PS.X i₀)).pow k).mono (D' := X) (B' := 2 ^ (X * X))
          (by simpa using (Finset.mem_range.1 hk).le)
          (by rw [mul_one]; exact ((Bd.tp X).pow (Finset.mem_range.1 hk).le).2)))).mono (by omega)
      (((Bd.tp X).mul ((Bd.nat (Finset.card_range X).le).mul (((Bd.tp _).mul ((Bd.tp X).pow le_rfl)).mul
        (Bd.tp _)))).le (by omega)), ?_⟩
    have e : p.eval₂ (intPolyEval T) (N * ξ i₀) = 0 := by rw [← eval_map, pe, eval_map_algebraMap, minpoly.aeval]
    rw [eval₂_eq_sum_range' _ (show p.natDegree < X + 1 by omega), Finset.sum_range_succ', pow_zero, mul_one] at e
    simp only [map_mul, map_sum, map_pow, cG, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  have ps0 := ps 0
  generalize p.coeff 0 = G at G0 eQ ps0
  by_cases d0 : G.totalDegree = 0
  · obtain ⟨g, hg⟩ : ∃ g, G = MvPolynomial.C g := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 d0⟩
    refine .inl ⟨g, Q, fun e => G0 (by rw [hg, e, map_zero]), ?_, ?_⟩
    · have := ((hg ▸ ps0 : PS (MvPolynomial.C g) _ _).mono le_rfl ((Bd.tp _).le (b := P ^ (C' * c)) (by omega)))
        0 1 le_rfl (by simp)
      have h : |(g : ℝ)| ≤ 2 ^ P ^ (C' * c) := by simpa using this
      exact_mod_cast h
    · have := congrArg (val ev) eQ
      rw [hg, val_mul ev (ξA _) (aeval_mem _ ξA Q), val_aeval ev ξA] at this
      simpa [M.ev_eq] using this
  obtain rfl | ⟨n, rfl⟩ := r.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ n, r = n + 1)
  · exact absurd (by rw [MvPolynomial.eq_C_of_isEmpty G, MvPolynomial.totalDegree_C]) d0
  obtain ⟨e, ν, ν0, he, q1, q2, q3⟩ := sh _ G G0
  have dG := (p1 _ _ _ _ ps0).1
  let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons G fun j =>
    MvPolynomial.C (e 0 : ℤ) * MvPolynomial.X j.succ - MvPolynomial.C (e j.succ : ℤ) * MvPolynomial.X 0
  have sH : ∀ j, PS (H j) A (2 ^ A) := by
    have : ∀ i k : Fin (n + 1), PS (MvPolynomial.C (e i : ℤ) * MvPolynomial.X k) A (2 ^ (X * X + 1)) := fun i k =>
      ((PS.C _).mul (PS.X k)).mono (by omega) (by simpa using (Bd.nat ((he i).2.trans (Nat.succ_le_succ dG))).2)
    exact Fin.cases (ps0.mono (by omega) ((Bd.tp _).le (by omega))) fun j =>
      ((this _ _).sub (this _ _)).mono le_rfl (((Bd.tp _).add (Bd.tp _)).le (by omega))
  let T' : Fin (n + 1) → L := fun j => intPolyEval T (H j)
  let b : Fin (n + 1) → L := Fin.cons 0 fun j => T' j.succ / e 0
  have e0 : (e 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (he 0).1; omega)
  have eT : ∀ i, T i = b i + e i * (T 0 / e 0) := Fin.cases (by simp [b]; field_simp) fun j => by
    simp [b, T', H]; field_simp; ring
  have eV := eval_shear e G b (T 0 / e 0)
  simp only [← eT] at eV
  change _ = T' 0 at eV
  obtain ⟨N', n0, n1, n2⟩ := step (T := T') p1 (b := b) (c := e) (N := e 0) (X := A) (by omega) (he 0).1
    (((he 0).2.trans (by omega)).trans Nat.lt_two_pow_self.le) (Fin.cases (by simpa [b] using HasPolyHouseBound.zero (by positivity))
      fun j => by simpa [b, mul_div_cancel₀ _ e0] using (HasPolyHouseBound.var (T := T') j.succ).mono (by omega) (o2 A))
    (fun i => (he i).2.trans (by omega)) ν0 (Nat.pos_of_ne_zero d0) (by omega) q1 q2 (fun k => (q3 _ _ ps0 k).mono
      (by omega) (by
        have := (((Bd.nat (le_refl (X * X + 2))).pow (le_refl (X * X))).mul (Bd.tp ((X + 1) * X))).le (b := A) (by omega)
        exact_mod_cast this)) ((HasPolyHouseBound.var 0).mono (by omega) (o2 A)) eV
  simp only [← eT, ← hB] at n1 n2
  have TA : ∀ i, T i ∈ IntegralClosureRat T' := fun i => mem_integralClosureRat_of_nat_mul n0 (n2 i).aq
  have eA : IntegralClosureRat T' = IntegralClosureRat T := le_antisymm
    (fun a ha => mem_integralClosureRat.2 fun O h1 h2 => mem_integralClosureRat.1 ha O (fun j => aeval_mem O h1 _) h2)
    fun a ha => mem_integralClosureRat.2 fun O h1 h2 => mem_integralClosureRat.1 ha O (fun j => mem_integralClosureRat.1 (TA j) O h1 h2) h2
  have bs := rebase M.basis TA
  obtain ⟨ev', hev⟩ : ∃ ev' : IntegralClosureRat T' →+* F, ∀ a, val ev' a = val ev a := by
    rw [eA]; exact ⟨ev, fun _ => rfl⟩
  have k1 : K0 T' ≤ K0 T := K0_le fun j => aeval_mem _ (T_K0 T) _
  have k2 : K0 T ≤ K0 ξ := K0_le fun j => eG j ▸ aeval_mem _ (T_K0 ξ) _
  have bK : ∀ i, b i ∈ K0 T' := Fin.cases (zero_mem _) fun j => div_mem (T_K0 T' _) (natCast_mem _ _)
  have bN' := Bd.of n1
  refine .inr ⟨n, X ^ c, L, _, ‹_›, ‹_›, T', ξ, ev', N' ^ X * N, rm, by omega, YP, ⟨bs, Nat.mul_pos (pow_pos n0 X) M.pos,
    by exact_mod_cast ((bN'.pow (le_refl X)).mul bN).le (b := X ^ c) (by omega), fun i => ?_,
    fun i => (hev _).trans (M.ev_eq i), fun j => ⟨_, ((sH j).comp (o2 X) sG).mono (by omega)
      (((Bd.tp A).mul ((Bd.tp X).pow le_rfl)).le (by omega)), cG _⟩, ?_, fun f sf hf => ?_⟩, Q, sQ, eQ⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (scale n0 (o2 _) n2 ((h6 _ L T M.basis _ X _ (o2 X)).1 (M.hs i)) (eA ▸ (M.hs i).2)).mono (by omega)
      (((bN'.pow le_rfl).mul ((Bd.tp X).mul ((Bd.tp _).pow le_rfl))).le (by omega))
  · have r1 := rk_le k1 (div_mem (T_K0 T 0) (natCast_mem _ (e 0))) bK eT (p := map (intPolyEval b) _ - Polynomial.C (T' 0))
      (fun h => by
        have := congrArg (coeff · G.totalDegree) h
        simp only [coeff_sub, coeff_map, q2, coeff_C_of_ne_zero d0] at this
        simp [ν0] at this)
      (fun k => by
        rw [coeff_sub, coeff_map, coeff_C]
        exact sub_mem (aeval_mem _ bK _) (by split_ifs; exacts [T_K0 T' 0, zero_mem _]))
      ((eval_sub _ _ _).trans (sub_eq_zero.2 (((eval_map _ _).trans eV).trans eval_C.symm)))
    rw [natDegree_sub_C] at r1
    have r2 := M.rank
    rw [rk_eq k2] at r2
    rw [rk_eq (k1.trans k2), ← IntermediateField.relfinrank_mul_relfinrank k1 k2, mul_comm]
    exact (Nat.mul_le_mul r2 (r1.trans (natDegree_map_le.trans (q1.trans_le dG)))).trans (by omega)
  · have z1 : (A + 1) * (X ^ c) ^ C ≤ X ^ (c * (C + 1)) := by
      rw [pow_mul, pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at z1
    have := M.indep _ ((sf.comp (o2 A) sH).mono (by omega) (((Bd.tp _).mul ((Bd.tp A).pow le_rfl)).le (by omega))) (by
      rw [MvPolynomial.comp_aeval_apply, ← hf]
      simp only [hev]
      simp only [T', jZ_eq_aeval, val_aeval ev (apply_mem_integralClosureRat T)])
    refine jZ_injective bs.1 ?_
    have h := congrArg (MvPolynomial.aeval T) this
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h.trans ((map_zero _).trans (map_zero _).symm)

end SiegelZilberPink.ScaleAuxiliaryFunction
