module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.CoverRoot

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {d : ℕ}

private lemma evalPair_eq_eval₂ (r : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : evalPair r s y = Polynomial.eval₂ (MvPolynomial.eval s) y r := by
  unfold evalPair
  rw [Polynomial.eval_map]

private lemma continuous_evalPair (r : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => evalPair r p.1 p.2 := by
  have h : ∀ p : (Fin d → ℂ) × ℂ, evalPair r p.1 p.2 =
      ∑ i ∈ Finset.range (r.natDegree + 1), eval p.1 (r.coeff i) * p.2 ^ i := by
    intro p
    rw [evalPair_eq_eval₂, Polynomial.eval₂_eq_sum_range]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma eval_aeval_coord {ι : Type} (t : Fin d → MvPolynomial ι ℂ) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval t R) = eval (fun j => eval x (t j)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, aeval_X, eval_X]

private lemma eval_eval₂_aeval {ι : Type} (t : Fin d → MvPolynomial ι ℂ) (l : MvPolynomial ι ℂ)
    (x : ι → ℂ) (A : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (Polynomial.eval₂ (aeval t).toRingHom l A) =
      evalPair A (fun j => eval x (t j)) (eval x l) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq, evalPair_eq_eval₂]
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, evalPair_eq_eval₂, map_mul, map_pow,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_aeval_coord]

private def homogenized {ι : Type} [Fintype ι] (D : MvPolynomial (Fin d) ℂ)
    (G : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : ℕ) (r : MvPolynomial ι ℂ) :
    Polynomial (MvPolynomial (Fin d) ℂ) :=
  ∑ m ∈ r.support, Polynomial.C (MvPolynomial.C (r.coeff m) * D ^ (N - ∑ i, m i)) *
    ∏ i, G i ^ m i

private lemma evalPair_homogenized {ι : Type} [Fintype ι] (D : MvPolynomial (Fin d) ℂ)
    (G : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : ℕ) (r : MvPolynomial ι ℂ)
    (hr : r.totalDegree ≤ N) (s : Fin d → ℂ) (y : ℂ) (hD : eval s D ≠ 0) :
    evalPair (homogenized D G N r) s y =
      eval s D ^ N * eval (fun i => evalPair (G i) s y / eval s D) r := by
  rw [evalPair_eq_eval₂, MvPolynomial.eval_eq' _ r, Finset.mul_sum]
  simp only [homogenized, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow, ← evalPair_eq_eval₂]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : (∑ i, m i) ≤ N := by
    have := (le_totalDegree hm).trans hr
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hdeg
  rw [hj, Nat.add_sub_cancel_left]
  simp only [map_mul, MvPolynomial.eval_C, map_pow, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, pow_add]
  field_simp

theorem continuousRootRationalOf_holds : ContinuousRootRationalOf := by
  intro hcov ι _ P h d 𝒢 hP hpres q w hq hroot hcont
  obtain ⟨hFm, hFi, hD0, hind, -, hFz, hnum, hsurj, hsep⟩ := hpres
  set xOf : (Fin d → ℂ) × ℂ → ι → ℂ :=
    fun p i => evalPair (𝒢.numer i) p.1 p.2 / eval p.1 𝒢.disc with hxOf
  have hlift : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 𝒢.disc ≠ 0 → evalPair 𝒢.eqn p.1 p.2 = 0 →
      xOf p ∈ zeroLocus ℂ P ∧ 𝒢.coords (xOf p) = p.1 := by
    intro p hD hF
    obtain ⟨x, hx, hxs, hxy⟩ := hsurj p.1 p.2 hD hF
    have hxe : xOf p = x := by
      funext i
      have := (hnum x hx (by rw [hxs]; exact hD)).2 i
      rw [hxs, hxy] at this
      simp only [hxOf]
      rw [← this]
      field_simp
    exact hxe ▸ ⟨hx, hxs⟩
  have hback : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 →
      xOf (𝒢.coords x, eval x 𝒢.sep) = x := by
    intro x hx hD
    funext i
    simp only [hxOf]
    rw [← (hnum x hx hD).2 i]
    field_simp
  have hmaps : Set.MapsTo xOf {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.disc ≠ 0 ∧
      evalPair 𝒢.eqn p.1 p.2 = 0} {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.coords x) 𝒢.disc ≠ 0} :=
    fun p hp => by
      obtain ⟨h1, h2⟩ := hlift p hp.1 hp.2
      exact ⟨h1, by rw [h2]; exact hp.1⟩
  have hxcont : ContinuousOn xOf {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.disc ≠ 0 ∧
      evalPair 𝒢.eqn p.1 p.2 = 0} := by
    refine continuousOn_pi.2 fun i => ?_
    exact (continuous_evalPair _).continuousOn.div
      ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1
  set n := q.natDegree
  set N := (Finset.range n).sup fun k => (q.coeff k).totalDegree
  set a : ℕ → Polynomial (MvPolynomial (Fin d) ℂ) := fun k =>
    Polynomial.C 𝒢.disc ^ (N * (n - 1 - k)) * homogenized 𝒢.disc 𝒢.numer N (q.coeff k) with ha
  set Q : Polynomial (Polynomial (MvPolynomial (Fin d) ℂ)) :=
    Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (a k) * Polynomial.X ^ k with hQ
  have hQm : Q.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun k hk => ?_)
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hk))
  set v : (Fin d → ℂ) × ℂ → ℂ := fun p => eval p.1 𝒢.disc ^ N * w (xOf p) with hv
  have hvcont : ContinuousOn v {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.disc ≠ 0 ∧
      evalPair 𝒢.eqn p.1 p.2 = 0} :=
    (((MvPolynomial.continuous_eval _).comp continuous_fst).pow N).continuousOn.mul
      (hcont.comp hxcont hmaps)
  have hQroot : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 𝒢.disc ≠ 0 → evalPair 𝒢.eqn p.1 p.2 = 0 →
      (Q.map (Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2)).eval (v p) = 0 := by
    intro p hD hF
    have hr := hroot (xOf p) (hmaps ⟨hD, hF⟩).1 (hmaps ⟨hD, hF⟩).2
    rw [hq.as_sum] at hr
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C] at hr
    simp only [hQ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    have hterm : ∀ k ∈ Finset.range n,
        Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2 (a k) * v p ^ k =
          eval p.1 𝒢.disc ^ (N * n) * (eval (xOf p) (q.coeff k) * w (xOf p) ^ k) := by
      intro k hk
      have hkn := Finset.mem_range.1 hk
      have hdegk : (q.coeff k).totalDegree ≤ N :=
        Finset.le_sup (f := fun k => (q.coeff k).totalDegree) hk
      simp only [ha, hv, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        ← evalPair_eq_eval₂]
      rw [evalPair_homogenized _ _ _ _ hdegk _ _ hD]
      have hexp : N * n = N * (n - 1 - k) + N + N * k := by
        have : n = (n - 1 - k) + 1 + k := by omega
        conv_lhs => rw [this]
        ring
      rw [hexp, pow_add, pow_add, mul_pow, ← pow_mul]
      simp only [hxOf]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hlead : v p ^ n = eval p.1 𝒢.disc ^ (N * n) * w (xOf p) ^ n := by
      simp only [hv, mul_pow, ← pow_mul]
    rw [hlead, ← mul_add]
    exact mul_eq_zero_of_right _ hr
  obtain ⟨B, A, hB, hBA⟩ := hcov d 𝒢.eqn 𝒢.disc hFm hFi hD0 hsep Q v hQm hQroot hvcont
  refine ⟨Polynomial.eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep A, aeval 𝒢.coord (B * 𝒢.disc ^ N),
    hind _ (mul_ne_zero hB (pow_ne_zero _ hD0)), fun x hx hD => ?_⟩
  have hF : evalPair 𝒢.eqn (𝒢.coords x) (eval x 𝒢.sep) = 0 := hFz x hx
  have := hBA (𝒢.coords x, eval x 𝒢.sep) hD hF
  simp only [hv, hback x hx hD] at this
  rw [eval_aeval_coord, eval_eval₂_aeval, map_mul, map_pow]
  change eval (𝒢.coords x) B * eval (𝒢.coords x) 𝒢.disc ^ N * w x = _
  rw [mul_assoc, this]
  rfl

end AbcNumberFields.ThetaHeights
