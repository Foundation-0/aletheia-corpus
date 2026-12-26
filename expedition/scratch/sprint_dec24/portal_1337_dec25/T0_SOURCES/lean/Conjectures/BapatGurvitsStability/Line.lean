import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Bapat–Gurvits stability: homogeneous polynomials along lines

`line G x e` is the univariate polynomial `t ↦ G (x + t e)`.  For a homogeneous complex polynomial
the lemmas `norm_eval_ge` and `homotopy` are elementary substitutes for Hurwitz's theorem.  They
give `nonvanishing_core`: a ternary form whose zeros in the first variable are real for real values
of the other two, and which is a product of positive linear factors on two coordinate planes, does
not vanish at `(z, u, v)` with `z > 0` and `u, v ≥ 0`.
-/

namespace BapatGurvitsStability

open MvPolynomial

section Ring

variable {σ : Type*} {R : Type*} [CommRing R]

/-- The univariate polynomial `t ↦ G (x + t e)`. -/
noncomputable def line (G : MvPolynomial σ R) (x e : σ → R) : Polynomial R :=
  aeval (fun j => Polynomial.C (x j) + Polynomial.C (e j) * Polynomial.X) G

theorem eval_line (G : MvPolynomial σ R) (x e : σ → R) (t : R) :
    (line G x e).eval t = eval (fun j => x j + t * e j) G := by
  unfold line
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, mul_comm t]

theorem eval_smul_of_homogeneous {N : ℕ} {G : MvPolynomial σ R} (hG : G.IsHomogeneous N)
    (c : R) (x : σ → R) : eval (fun j => c * x j) G = c ^ N * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h := hG.degree_eq_sum_deg_support hd
  have h2 : ∑ i ∈ d.support, d i = N := h.symm
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h2]
  ring

theorem line_degree_aux {ι : Type*} (s : Finset ι) (k : ι → ℕ) (a b : ι → R) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ k i).natDegree
        ≤ ∑ i ∈ s, k i ∧
      (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ k i).coeff
        (∑ i ∈ s, k i) = ∏ i ∈ s, b i ^ k i := by
  classical
  have h1 : ∀ i, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X).natDegree ≤ 1 := by
    intro i; compute_degree
  have hp : ∀ i (m : ℕ),
      ((Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ m).natDegree ≤ m ∧
      ((Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ m).coeff m = b i ^ m := by
    intro i m
    constructor
    · exact (Polynomial.natDegree_pow_le_of_le m (h1 i)).trans (by simp)
    · have := Polynomial.coeff_pow_of_natDegree_le (m := m) (h1 i)
      simpa using this
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    refine ⟨Polynomial.natDegree_mul_le_of_le (hp i _).1 ih.1, ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (hp i _).1 ih.1, (hp i _).2, ih.2]

theorem line_degree {N : ℕ} {G : MvPolynomial σ R} (hG : G.IsHomogeneous N) (x e : σ → R) :
    (line G x e).natDegree ≤ N ∧ (line G x e).coeff N = eval e G := by
  have hL : line G x e = ∑ d ∈ G.support, Polynomial.C (G.coeff d) *
      ∏ i ∈ d.support, (Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X) ^ d i := by
    unfold line
    rw [aeval_def, eval₂_eq]
    rfl
  constructor
  · rw [hL]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [show N = ∑ i ∈ d.support, d i from hG.degree_eq_sum_deg_support hd]
    exact (line_degree_aux _ _ _ _).1
  · rw [hL, Polynomial.finsetSum_coeff, eval_eq]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Polynomial.coeff_C_mul]
    conv_lhs => rw [show N = ∑ i ∈ d.support, d i from hG.degree_eq_sum_deg_support hd]
    rw [(line_degree_aux _ _ _ _).2]

theorem line_mul (F G : MvPolynomial σ R) (x e : σ → R) :
    line (F * G) x e = line F x e * line G x e := map_mul _ _ _

theorem line_add (F G : MvPolynomial σ R) (x e : σ → R) :
    line (F + G) x e = line F x e + line G x e := map_add _ _ _

theorem line_X (i : σ) (x e : σ → R) :
    line (X i) x e = Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X := aeval_X _ _

theorem line_C (a : R) (x e : σ → R) : line (C a) x e = Polynomial.C a := aeval_C _ _

theorem line_zero (x e : σ → R) : line 0 x e = 0 := map_zero _

theorem derivative_line [Fintype σ] (G : MvPolynomial σ R) (x e : σ → R) :
    (line G x e).derivative = ∑ j, Polynomial.C (e j) * line (pderiv j G) x e := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [line_C, line_zero]
  | add p q hp hq => simp only [line_add, map_add, hp, hq, Finset.sum_add_distrib, mul_add]
  | mul_X p i hp =>
    have h1 : ∀ j, Polynomial.C (e j) * line (pderiv j (p * X i)) x e =
        Polynomial.C (e j) * line (pderiv j p) x e * line (X i) x e +
          (if i = j then Polynomial.C (e i) * line p x e else 0) := by
      intro j
      rw [pderiv_mul, line_add, line_mul]
      by_cases h : i = j
      · subst h; simp [mul_add, mul_assoc]
      · rw [pderiv_X_of_ne h]; simp [h, line_zero, mul_assoc]
    simp only [h1, line_mul, Polynomial.derivative_mul, hp, Finset.sum_add_distrib,
      Finset.sum_mul]
    congr 1
    have h2 : (line (X i : MvPolynomial σ R) x e).derivative = Polynomial.C (e i) := by
      rw [line_X]; simp
    rw [h2, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), mul_comm]

end Ring

section Complex

variable {σ : Type*}

theorem pow_card_le_prod_norm (s : Multiset ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ ρ ∈ s, δ ≤ ‖ρ‖) :
    δ ^ Multiset.card s ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, norm_mul, pow_succ, mul_comm]
    exact mul_le_mul (h a (by simp)) (ih fun ρ hρ => h ρ (by simp [hρ])) (by positivity)
      (norm_nonneg _)

/-- If `t ↦ G (x + t e)` has no zero with `Im t > -δ`, then `|G x| ≥ |G e| δ ^ N`. -/
theorem norm_eval_ge {N : ℕ} {G : MvPolynomial σ ℂ} (hG : G.IsHomogeneous N) (x e : σ → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ s : ℂ, -δ < s.im → eval (fun j => x j + s * e j) G ≠ 0) :
    ‖eval e G‖ * δ ^ N ≤ ‖eval x G‖ := by
  by_cases he : eval e G = 0
  · simp [he]
  obtain ⟨hd, hc⟩ := line_degree hG x e
  set L := line G x e with hL
  have hdeg : L.natDegree = N :=
    le_antisymm hd (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact he))
  have hsp : L.Splits := IsAlgClosed.splits L
  have hcard : Multiset.card L.roots = N := by rw [← hdeg]; exact hsp.natDegree_eq_card_roots.symm
  have hL0 : L ≠ 0 := by
    intro h0; rw [h0] at hc; exact he (by simpa using hc.symm)
  have hfac := hsp.eq_prod_roots
  have hlead : L.leadingCoeff = eval e G := by rw [Polynomial.leadingCoeff, hdeg, hc]
  have hev : eval x G = L.eval 0 := by rw [hL, eval_line]; simp
  have hev2 : L.eval 0 = eval e G * (L.roots.map fun a => -a).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.eval_mul, Polynomial.eval_C, hlead, Polynomial.eval_multiset_prod,
      Multiset.map_map]
    simp
  rw [hev, hev2, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have := pow_card_le_prod_norm (L.roots.map fun a => -a) hδ (by
    intro ρ hρ
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hρ
    have hz : L.eval a = 0 := (Polynomial.mem_roots hL0).1 ha
    rw [hL, eval_line] at hz
    have him : a.im ≤ -δ := by
      by_contra hcon
      exact h a (not_le.1 hcon) hz
    rw [norm_neg]
    have := Complex.abs_im_le_norm a
    have h2 := neg_abs_le a.im
    linarith)
  simpa [hcard] using this

variable [Fintype σ]

/-- Zeros of `t ↦ G (x s + t e)` cannot enter the closed upper half-plane along a path on which
no real zero occurs. -/
theorem homotopy {N : ℕ} {G : MvPolynomial σ ℂ} (hG : G.IsHomogeneous N) {e : σ → ℂ}
    (he : eval e G ≠ 0) {x : ℝ → σ → ℂ} (hx : Continuous x)
    (hreal : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, eval (fun j => x s j + (t : ℂ) * e j) G ≠ 0)
    (h0 : ∀ t : ℂ, 0 ≤ t.im → eval (fun j => x 0 j + t * e j) G ≠ 0) :
    ∀ t : ℂ, 0 ≤ t.im → eval (fun j => x 1 j + t * e j) G ≠ 0 := by
  have hGc : Continuous fun y : σ → ℂ => eval y G := MvPolynomial.continuous_eval G
  -- the good parameters form a closed set
  set A : Set ℝ := {s | ∀ t : ℂ, 0 < t.im →
    ‖eval e G‖ * t.im ^ N ≤ ‖eval (fun j => x s j + t * e j) G‖} with hA
  have hAc : IsClosed A := by
    have : A = ⋂ (t : ℂ) (_ : 0 < t.im),
        {s | ‖eval e G‖ * t.im ^ N ≤ ‖eval (fun j => x s j + t * e j) G‖} := by
      ext s; simp [hA]
    rw [this]
    refine isClosed_iInter fun t => isClosed_iInter fun _ => ?_
    refine isClosed_le continuous_const (hGc.comp ?_).norm
    exact continuous_pi fun j => ((continuous_apply j).comp hx).add continuous_const
  -- a priori bound for the zeros
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℂ,
      eval (fun j => x s j + t * e j) G = 0 → ‖t‖ ≤ M := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hx.continuousOn
    have hopen : ∀ᶠ y in nhds e, eval y G ≠ 0 := hGc.continuousAt.eventually_ne he
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hopen
    refine ⟨max 1 (C / η + 1), fun s hs t ht => ?_⟩
    by_contra hcon
    rw [not_le, max_lt_iff] at hcon
    have ht0 : t ≠ 0 := by rintro rfl; simp at hcon; linarith [hcon.1]
    have hnt : 0 < ‖t‖ := norm_pos_iff.2 ht0
    refine hball (y := fun j => t⁻¹ * x s j + e j) ?_ ?_
    · rw [dist_eq_norm]
      have h1 : ((fun j => t⁻¹ * x s j + e j) - e) = t⁻¹ • x s := by
        ext j; simp
      rw [h1, norm_smul, norm_inv]
      have h2 := hC s hs
      have h3 : C < ‖t‖ * η := by
        have := hcon.2
        have h4 : C / η < ‖t‖ := by linarith
        exact (div_lt_iff₀ hη).1 h4
      rw [inv_mul_lt_iff₀ hnt]
      linarith
    · have h5 := eval_smul_of_homogeneous hG t (fun j => t⁻¹ * x s j + e j)
      have h6 : (fun j => t * (t⁻¹ * x s j + e j)) = fun j => x s j + t * e j := by
        ext j; field_simp
      rw [h6, ht] at h5
      rcases mul_eq_zero.1 h5.symm with h7 | h7
      · exact absurd h7 (pow_ne_zero _ ht0)
      · exact h7
  -- the bad parameters form a closed set
  set B : Set ℝ := Prod.fst '' {q : ℝ × ℂ | (q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ Metric.closedBall 0 M) ∧
    0 ≤ q.2.im ∧ eval (fun j => x q.1 j + q.2 * e j) G = 0} with hB
  have hBc : IsClosed B := by
    refine IsCompact.isClosed (IsCompact.image ?_ continuous_fst)
    have h1 : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) M) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    refine h1.inter_right (IsClosed.inter ?_ ?_)
    · exact isClosed_le continuous_const (Complex.continuous_im.comp continuous_snd)
    · refine isClosed_eq (hGc.comp ?_) continuous_const
      exact continuous_pi fun j => ((continuous_apply j).comp (hx.comp continuous_fst)).add
        (continuous_snd.mul continuous_const)
  have hgood : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ∉ B →
      ∀ t : ℂ, 0 ≤ t.im → eval (fun j => x s j + t * e j) G ≠ 0 := by
    intro s hs hsB t ht hz
    exact hsB ⟨(s, t), ⟨⟨hs, by simpa using hM s hs t hz⟩, ht, hz⟩, rfl⟩
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ A ∪ B := by
    intro s hs
    by_cases hsB : s ∈ B
    · exact Or.inr hsB
    · refine Or.inl fun t ht => norm_eval_ge hG _ e ht.le fun w hw => ?_
      have := hgood s hs hsB (t + w) (by simp only [Complex.add_im]; linarith)
      convert this using 3
      funext j
      ring
  have hdisj : ¬ (Set.Icc (0 : ℝ) 1 ∩ (A ∩ B)).Nonempty := by
    rintro ⟨s, hs, hsA, ⟨⟨s', t⟩, ⟨-, ht, hz⟩, rfl⟩⟩
    simp only at hs hsA ht hz
    rcases ht.lt_or_eq with ht | ht
    · have := hsA t ht
      rw [hz, norm_zero] at this
      have h2 : 0 < ‖eval e G‖ * t.im ^ N := mul_pos (norm_pos_iff.2 he) (pow_pos ht _)
      linarith
    · refine hreal s' hs t.re ?_
      have : ((t.re : ℝ) : ℂ) = t := by apply Complex.ext <;> simp [← ht]
      rw [this]; exact hz
  have h0B : (0 : ℝ) ∉ B := by
    rintro ⟨⟨s', t⟩, ⟨-, ht, hz⟩, hs'⟩
    simp only at hs' ht hz
    subst hs'
    exact h0 t ht hz
  refine hgood 1 (by simp) fun h1B => hdisj ?_
  refine isPreconnected_closed_iff.1 isPreconnected_Icc A B hAc hBc hsub ⟨0, by simp, ?_⟩
    ⟨1, by simp, h1B⟩
  exact (hsub (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)).resolve_right h0B

/-- The core nonvanishing statement for ternary forms. -/
theorem nonvanishing_core {N : ℕ} {G : MvPolynomial (Fin 3) ℂ} (hG : G.IsHomogeneous N)
    (h1 : ∀ z : ℂ, 0 < z.im → ∀ u v : ℝ, eval ![z, (u : ℂ), (v : ℂ)] G ≠ 0)
    (h2 : ∀ v : ℂ, 0 ≤ v.im → eval ![Complex.I, 0, v] G ≠ 0)
    (h2' : eval ![0, 0, (1 : ℂ)] G ≠ 0)
    (h3 : ∀ u : ℂ, 0 ≤ u.im → eval ![Complex.I, u, 0] G ≠ 0)
    (h3' : eval ![0, (1 : ℂ), 0] G ≠ 0) (z u v : ℝ) (hz : 0 < z) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    eval ![(z : ℂ), (u : ℂ), (v : ℂ)] G ≠ 0 := by
  have him : ∀ (s : ℝ) (z0 : ℂ), s ∈ Set.Icc (0 : ℝ) 1 → 0 < z0.im →
      0 < ((1 - s : ℝ) * Complex.I + (s : ℂ) * z0).im := by
    intro s z0 hs hz0
    have : ((1 - s : ℝ) * Complex.I + (s : ℂ) * z0).im = (1 - s) + s * z0.im := by simp
    rw [this]
    rcases hs.1.lt_or_eq with h | h
    · nlinarith [hs.2, mul_pos h hz0]
    · rw [← h]; simp
  have step1 : ∀ z0 : ℂ, 0 < z0.im → ∀ u0 : ℝ, ∀ t : ℂ, 0 ≤ t.im →
      eval ![z0, (u0 : ℂ), t] G ≠ 0 := by
    intro z0 hz0 u0 t ht
    have := homotopy hG (e := ![0, 0, 1]) h2'
      (x := fun s : ℝ => ![((1 - s : ℝ) * Complex.I + (s : ℂ) * z0), (s : ℂ) * u0, 0])
      (by
        refine continuous_pi fun j => ?_
        fin_cases j <;> simp <;> fun_prop)
      (by
        intro s hs t
        have := h1 _ (him s z0 hs hz0) (s * u0) t
        convert this using 3
        funext j
        fin_cases j <;> simp)
      (by
        intro t ht
        convert h2 t ht using 3
        funext j
        fin_cases j <;> simp) t ht
    convert this using 3
    funext j
    fin_cases j <;> simp
  have step2 : ∀ z0 : ℂ, 0 < z0.im → ∀ v0 : ℂ, 0 ≤ v0.im → ∀ t : ℂ, 0 ≤ t.im →
      eval ![z0, t, v0] G ≠ 0 := by
    intro z0 hz0 v0 hv0 t ht
    have := homotopy hG (e := ![0, 1, 0]) h3'
      (x := fun s : ℝ => ![((1 - s : ℝ) * Complex.I + (s : ℂ) * z0), 0, (s : ℂ) * v0])
      (by
        refine continuous_pi fun j => ?_
        fin_cases j <;> simp <;> fun_prop)
      (by
        intro s hs t
        have := step1 _ (him s z0 hs hz0) t ((s : ℂ) * v0) (by
          simp; exact mul_nonneg hs.1 hv0)
        convert this using 3
        funext j
        fin_cases j <;> simp)
      (by
        intro t ht
        convert h3 t ht using 3
        funext j
        fin_cases j <;> simp) t ht
    convert this using 3
    funext j
    fin_cases j <;> simp
  intro h
  refine step2 (Complex.I * z) (by simpa using hz) (Complex.I * v) (by simpa using hv)
    (Complex.I * u) (by simpa using hu) ?_
  have := eval_smul_of_homogeneous hG Complex.I ![(z : ℂ), (u : ℂ), (v : ℂ)]
  rw [h, mul_zero] at this
  rw [← this]
  congr 2
  ext j
  fin_cases j <;> simp

end Complex

end BapatGurvitsStability
