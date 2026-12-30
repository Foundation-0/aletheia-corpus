import ZilberPink.Siegel.AuxiliaryFunction.Scale.Basic
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.ScaleAuxiliaryFunction.ScaleShear
open MvPolynomial

theorem shear (h1 : P1) (hS : ShearLeadingCoefficient) {τ : Type} [Fintype τ] {f : MvPolynomial τ ℤ} {Y : ℕ} (f0 : f ≠ 0) (hf : PolySizeLe f Y) :
    ∃ (c : τ → ℕ) (N : ℤ) (Q : Polynomial (MvPolynomial τ ℤ)), N ≠ 0 ∧ (∀ i, 0 < c i ∧ c i ≤ 2 ^ Y) ∧
      Q.natDegree = f.totalDegree ∧ f.totalDegree ≤ Y ∧ Q.coeff f.totalDegree = C N ∧
      (∀ k, PolySizeLe (Q.coeff k) ((Y + 2) * Y + Y)) ∧ ∀ (L : Type) [Field L] (w : τ → L) (t : L),
        (Q.map (intPolyEval w)).eval t = aeval (fun i => w i + c i * t) f := by
  obtain ⟨c, N, N0, hc, a, b, d⟩ := hS τ f f0
  have hd := (h1 τ f _ _ hf).1
  refine ⟨c, N, _, N0, fun i => ⟨(hc i).1, ((hc i).2.trans (Nat.succ_le_succ hd)).trans Nat.lt_two_pow_self⟩, a, hd, b,
    fun k => (d _ _ hf k).mono (Nat.le_add_left _ _) ?_, fun L _ w t => shear_eval w c t f⟩
  have : (Y : ℝ) + 2 ≤ 2 ^ (Y + 2) := by exact_mod_cast (Nat.lt_two_pow_self (n := Y + 2)).le
  rw [pow_add _ _ Y, pow_mul]
  gcongr

theorem monic_of {L τ : Type} [Field L] [CharZero L] {q : Polynomial (MvPolynomial τ ℤ)} {N : ℤ} {d : ℕ} (w : τ → L)
    {s : L} (hd : q.natDegree = d) (lc : q.coeff d = C N) (N0 : N ≠ 0) (s0 : (Polynomial.C s).coeff d = 0) :
    ∃ p : Polynomial L, p.Monic ∧ p.natDegree = d ∧
      (∀ k, p.coeff k = (aeval w (q.coeff k) - (Polynomial.C s).coeff k) * (((N : ℚ)⁻¹ : ℚ) : L)) ∧
      ∀ t, p.eval t = 0 ↔ (q.map (intPolyEval w)).eval t = s := by
  have n0 : (N : L) ≠ 0 := Int.cast_ne_zero.2 N0
  have co : ∀ k, ((q.map (intPolyEval w) - Polynomial.C s) * Polynomial.C (N : L)⁻¹).coeff k =
      (aeval w (q.coeff k) - (Polynomial.C s).coeff k) * (((N : ℚ)⁻¹ : ℚ) : L) := fun k => by
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_sub, Polynomial.coeff_map, jZ_eq_aeval, Rat.cast_inv, Rat.cast_intCast]
  have le : ((q.map (intPolyEval w) - Polynomial.C s) * Polynomial.C (N : L)⁻¹).natDegree ≤ d := by
    refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
    rw [Polynomial.natDegree_sub_C]
    exact hd ▸ Polynomial.natDegree_map_le
  have c1 := co d
  rw [s0, lc] at c1
  replace c1 := c1.trans (show _ = (1 : L) by simp [n0])
  refine ⟨_, Polynomial.monic_of_natDegree_le_of_coeff_eq_one d le c1,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero le (c1 ▸ one_ne_zero), co, fun t => ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
  exact or_iff_left (inv_ne_zero n0)

theorem val_rat {σ L F : Type} [Field L] [CharZero L] [Field F] [CharZero F] {T : σ → L} (φ : IntegralClosureRat T →+* F) (q : ℚ) :
    val φ (q : L) = q := by
  have d0 : (q.den : F) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have e : (q : L) * q.den = q.num := by rw [Rat.cast_def]; field_simp
  have := val_mul φ (ratCast_mem_integralClosureRat T q) (natCast_mem _ q.den)
  rw [e, val_intCast, val_natCast] at this
  rw [Rat.cast_def (K := F), this]; field_simp

theorem ex_basis (R : Type) [Field R] (m : ℕ) : ∃ (L : Type) (_ : Field L) (_ : Algebra R L) (_ : IsAlgClosed L)
    (T : Fin m → L), IsTranscendenceBasis R T := by
  have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial (Fin m) R)) (nonZeroDivisors (MvPolynomial (Fin m) R))
  exact ⟨_, _, _, inferInstance, _, ((IsTranscendenceBasis.mvPolynomial (Fin m) R).algebraMap_comp
    (A := FractionRing (MvPolynomial (Fin m) R))).algebraMap_comp
    (A := AlgebraicClosure (FractionRing (MvPolynomial (Fin m) R)))⟩

theorem generic (h0 : H0) {m : ℕ} {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) {X Z : ℕ}
    (hX : 2 ≤ X) (h : Indep S Z) : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin m → L)
      (ev : IntegralClosureRat T →+* F), Model S X Z T T ev 1 := by
  obtain ⟨L, _, _, _, T, hT⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin m → L),
      IsTranscendenceBasis ℚ T := by
    obtain ⟨L, _, _, i, T, h⟩ := ex_basis ℚ m
    exact ⟨L, _, algebraRat.charZero L, i, T, by convert h; exact Subsingleton.elim _ _⟩
  obtain ⟨ev, hev⟩ := (h0 _ L T hT F).1 S
  refine ⟨L, _, _, inferInstance, T, ev, hT, one_pos, Nat.one_le_two_pow, fun i => ?_, hev,
    fun j => ⟨MvPolynomial.X j, ps_mono (ps_X j) (by omega), by simp⟩, (rk_le _ ?_).2, by simpa only [hev] using h⟩
  · simpa using (HasPolyHouseBound.var (T := T) i).mono (by omega : 1 ≤ X) (one_two X)
  · refine ⟨Unit, inferInstance, fun _ => 1, by simp; omega, fun x hx => ⟨fun _ => x, fun _ => ?_, by simp⟩⟩
    rw [range_sub]
    exact adjoin_sub (E := (K0 T).toSubfield) (fun a => a.2) (Set.range_subset_iff.2 (T_K0 T)) hx

theorem scalePolyBounded_rt {f : ℕ → ℕ} (h : ScalePolyBounded f) : ScalePolyBounded fun X => rt (f X) :=
  ((((((ScalePolyBounded.const 2).mul h).mul h).add h).add (ScalePolyBounded.const 1)).add (h.mul ((h.mul h).add h))).add h

theorem pow_bd {ν n Y : ℕ} (h : ν ≤ 2 ^ Y) (h' : n ≤ 2 ^ Y) : ν ^ Y * n ≤ 2 ^ (Y * Y + Y) := by
  rw [pow_add, pow_mul]; exact Nat.mul_le_mul (Nat.pow_le_pow_left h Y) h'
theorem mul_bd {a b Y Y' : ℕ} (h : a ≤ 2 ^ Y) (h' : b ≤ 2 ^ Y') : a * b ≤ 2 ^ (Y + Y') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
theorem up_bd {a Y Y' : ℕ} (h : a ≤ 2 ^ Y) (h' : Y ≤ Y') : a ≤ 2 ^ Y' := h.trans (Nat.pow_le_pow_right two_pos h')

theorem step (h1 : P1) (hS : ShearLeadingCoefficient) (h0 : H0) (h4 : H4) : ∃ e : ℕ, ∀ (m : ℕ) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] (S : Fin (m + 1) → F) (f : MvPolynomial (Fin (m + 1)) ℤ) (Y : ℕ), f ≠ 0 → PolySizeLe f Y → aeval S f = 0 →
    ∃ S' : Fin m → F, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (ξ' : Fin m → L)
      (ev : IntegralClosureRat T →+* F) (N X Z : ℕ), 2 ≤ X → (Y + 2) * Y + Y ≤ X → Model S' X Z T ξ' ev N →
      X ≤ X ^ e ∧ ∃ (ξ : Fin (m + 1) → L) (N' : ℕ), Model S (X ^ e) Z T ξ ev N' := by
  have p2 := ScalePolyBounded.id.add ScalePolyBounded.id
  obtain ⟨e, he⟩ := ((scalePolyBounded_rt p2).add (p2.mul p2)).add ((ScalePolyBounded.const 8).mul ScalePolyBounded.id)
  refine ⟨e, fun m F _ _ _ S f Y f0 hf hS0 => ?_⟩
  obtain ⟨c, N₁, Q, N0, hc, nd, dY, lc, hQ, ev_Q⟩ := shear h1 hS f0 hf
  refine ⟨fun j => c 0 * S j.succ - c j.succ * S 0, fun σ L _ _ _ _ T ξ' ev N X Z X2 YX M => ?_⟩
  have he : rt (X + X) + (X + X) * (X + X) + 8 * X ≤ X ^ e := he X X2
  refine ⟨by omega, ?_⟩
  have cX : ∀ i, c i ≤ 2 ^ X := fun i => up_bd (hc i).2 (by omega)
  have c0 : (c 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  have c0' : (c 0 : F) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  obtain ⟨w, w0, w1⟩ : ∃ w : Fin (m + 1) → L, w 0 = 0 ∧ ∀ j : Fin m, c 0 * w j.succ = ξ' j :=
    ⟨Fin.cons 0 fun j => ξ' j / c 0, rfl, fun j => mul_div_cancel₀ _ c0⟩
  have ν0 : 0 < N * c 0 := Nat.mul_pos M.pos (hc 0).1
  have hν := mul_bd M.le (cX 0)
  have hw : ∀ i, ElementSizeLe T ((N * c 0 : ℕ) * w i) (X + X) := Fin.cases (by rw [w0, mul_zero]; exact elementSizeLe_zero) fun j => by
    rw [Nat.cast_mul, mul_assoc, w1]; exact elementSizeLe_mono (M.hs j) (Nat.le_add_right _ _)
  have wq : ∀ i, w i ∈ IntegralClosureRat T := fun i => mem_integralClosureRat_of_natCast_mul ν0 (hw i).aq
  have vw : ∀ i, val ev (w i) + c i * (S 0 / c 0) = S i := Fin.cases (by rw [w0, val_zero]; field_simp; simp) fun j => by
    have := M.ev_eq j
    rw [← w1, val_mul ev (natCast_mem _ _) (wq _), val_natCast] at this
    field_simp
    linear_combination this
  obtain ⟨p, pm, pd, pc, pe⟩ := monic_of w (s := 0) nd lc N0 (by simp)
  simp only [map_zero, Polynomial.coeff_zero, sub_zero] at pc
  obtain ⟨t, tq, ht, vt⟩ := (h0 σ L T M.basis F).2 ev p (S 0 / c 0) pm
    (fun k => pc k ▸ mul_mem (aeval_mem _ wq _) (ratCast_mem_integralClosureRat T _)) (by
      have a := ev_Q F (fun i => val ev (w i)) (S 0 / c 0)
      simp only [vw] at a
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (nd.trans pd.symm).le))] at a
      have b := congrArg (· * (((N₁ : ℚ)⁻¹ : ℚ) : F)) (a.trans hS0)
      simp only [Finset.sum_mul, zero_mul] at b
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) b
      rw [pc, val_mul ev (aeval_mem _ wq _) (ratCast_mem_integralClosureRat T _), val_aeval ev wq, val_rat, Polynomial.coeff_map, jZ_eq_aeval]
      ring)
  have hQ' : ∀ k, PolySizeLe (Q.coeff k) (X + X) := fun k => ps_mono (hQ k) (by omega)
  have hr := elementSizeLe_mul_root h1 h4 M.basis nd (by omega) lc N0 hQ' ν0 hν hw elementSizeLe_zero (by simp) ((pe t).1 ht)
  have hA := pow_bd hν (ps_const (lc ▸ hQ' _))
  have A0 : 0 < (N * c 0) ^ (X + X) * N₁.natAbs := Nat.mul_pos (pow_pos ν0 _) (Int.natAbs_pos.2 N0)
  generalize (N * c 0) ^ (X + X) * N₁.natAbs = A at hr hA A0
  have sq : (X + X) * (X + X) = 4 * (X * X) := by ring
  refine ⟨fun i => w i + c i * t, N * c 0 * A, M.basis, Nat.mul_pos ν0 A0, up_bd (mul_bd hν hA) (by omega), fun i => ?_,
    fun i => ?_, fun j => ?_, (rk_le _ ?_).2, M.indep⟩
  · have e1 : ((N * c 0 * A : ℕ) : L) * (w i + c i * t) =
        A * ((N * c 0 : ℕ) * w i) + (N * c 0 * c i : ℕ) * (A * t) := by push_cast; ring
    rw [e1]
    exact elementSizeLe_mono (elementSizeLe_add (Y := rt (X + X) + (X + X) * (X + X) + 4 * X) (elementSizeLe_mono (elementSizeLe_mul (elementSizeLe_natCast hA) (hw i)) (by omega))
      (elementSizeLe_mono (elementSizeLe_mul (elementSizeLe_natCast (mul_bd hν (cX i))) hr) (by omega))) (by omega)
  · rw [val_add ev (wq i) (mul_mem (natCast_mem _ _) tq), val_mul ev (natCast_mem _ _) tq, val_natCast, vt, vw]
  · obtain ⟨G, hG, eG⟩ := M.poly j
    have x2 : (X + 1 + 1) * X = X * X + 2 * X := by ring
    refine ⟨_, ps_mono (ps_comp hG fun i => ps_lin (cX 0) (cX i.succ) i.succ 0) (by omega), ?_⟩
    rw [comp_aeval_apply, ← eG]
    congr 2
    funext i
    simp [w0, ← w1]
    ring
  · have al : Algebra.IsAlgebraic (K0 T) L := M.basis.isAlgebraic_field
    have := fd_adjoin (K := K0 T) ξ'
    have wE : ∀ i, w i ∈ IntermediateField.adjoin (K0 T) (Set.range ξ') :=
      Fin.cases (w0 ▸ zero_mem _) fun j => by
        rw [eq_div_of_mul_eq c0 ((mul_comm _ _).trans (w1 j))]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩) (natCast_mem _ _)
    have r1 := rk_root (K := IntermediateField.adjoin (K0 T) (Set.range ξ')) pm.ne_zero (fun k => by
      rw [range_sub, pc]; exact mul_mem (aeval_mem _ wE _) (SubfieldClass.ratCast_mem _ _)) ht
    rw [range_sub] at r1
    refine ((rk_of _).trans r1).mono subset_rfl (adjoin_sub (E := (IntermediateField.adjoin _ {t}).toSubfield)
      (fun a => IntermediateField.algebraMap_mem _ (⟨a, IntermediateField.algebraMap_mem _ a⟩ :
        IntermediateField.adjoin (K0 T) (Set.range ξ'))) (Set.range_subset_iff.2 fun i => add_mem
        (IntermediateField.algebraMap_mem _ (⟨w i, wE i⟩ : IntermediateField.adjoin (K0 T) (Set.range ξ')))
        (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ t))))
      ((Nat.mul_le_mul (show p.natDegree ≤ X by omega) M.rank).trans (by omega))

theorem sc1 (h1 : P1) (hS : ShearLeadingCoefficient) (h0 : H0) (h4 : H4) : ScaleShearInduction := by
  obtain ⟨e, st⟩ := step h1 hS h0 h4
  intro m
  induction m with
  | zero =>
    refine fun C => ⟨1, fun F _ _ _ S P P2 => ?_⟩
    obtain ⟨L, _, _, _, T, ev, M⟩ := generic h0 S (Z := P ^ C) P2 fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, by simp, M⟩
  | succ m ih =>
    intro C
    obtain ⟨C', ih⟩ := ih (e * C)
    have pC : ScalePolyBounded fun P => P ^ C := ⟨C, fun _ _ => le_rfl⟩
    obtain ⟨a, ha⟩ := (((pC.add (ScalePolyBounded.const 2)).mul pC).add pC).add ScalePolyBounded.id
    refine ⟨a * C' * e + 1, fun F _ _ _ S P P2 => ?_⟩
    by_cases h : Indep S (P ^ C)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := generic h0 S P2 h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, Nat.le_self_pow (by omega) P, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, f0⟩ := h
    obtain ⟨S', st⟩ := st m F S f _ f0 hf e0
    have ha : (P ^ C + 2) * P ^ C + P ^ C + P ≤ P ^ a := ha P P2
    obtain ⟨r, X, L, _, _, _, T, ξ', ev, N, rm, PX, XP, M⟩ := ih F S' (P ^ a) (by omega)
    obtain ⟨Xe, ξ, N', M'⟩ := st _ L T ξ' ev N X _ (by omega) (by omega) M
    rw [pow_mul] at M'
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, by omega, ?_, M'⟩
    refine (Nat.pow_le_pow_left XP e).trans ?_
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
end SiegelZilberPink.ScaleAuxiliaryFunction.ScaleShear
