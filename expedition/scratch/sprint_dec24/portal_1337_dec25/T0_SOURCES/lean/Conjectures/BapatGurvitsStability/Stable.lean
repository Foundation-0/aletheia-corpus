import Conjectures.BapatGurvitsStability.Majorization
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Bapat–Gurvits stability: stable forms that are positive on the closed positive orthant

`TPos d p` says that the real polynomial `p` is homogeneous of degree `d`, does not vanish when all
arguments have positive imaginary parts, and is positive at nonzero nonnegative real points.  The
class is closed under partial derivatives (`TPos.deriv`) and under setting the first variable to
zero (`TPos.restrict`).  `TPos.rts` are the negated roots of `t ↦ p (x + t e)`.
-/

namespace BapatGurvitsStability

open MvPolynomial

/-- Homogeneous, stable, and positive at nonzero nonnegative points. -/
structure TPos {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop where
  hom : p.IsHomogeneous d
  stab : ∀ z : Fin n → ℂ, (∀ i, 0 < (z i).im) → eval z (map (algebraMap ℝ ℂ) p) ≠ 0
  pos : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∃ i, 0 < x i) → 0 < eval x p

namespace TPos

variable {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}

theorem ne_zero (h : TPos d p) (z : Fin n → ℂ) (hz : ∀ i, 0 ≤ (z i).im) (hz' : ∃ i, 0 < (z i).im) :
    eval z (map (algebraMap ℝ ℂ) p) ≠ 0 := by
  set P := map (algebraMap ℝ ℂ) p with hP
  have hPh : P.IsHomogeneous d := h.hom.map _
  have hpos : 0 < ‖eval (fun j => ((z j).im : ℂ)) P‖ := by
    rw [hP, eval_ofReal, Complex.norm_real]
    exact norm_pos_iff.2 (h.pos _ hz hz').ne'
  have h1 : ∀ ε : ℝ, 0 < ε → ‖eval (fun j => ((z j).im : ℂ)) P‖ ≤
      ‖eval (fun j => z j + (ε : ℂ) * Complex.I) P‖ := by
    intro ε hε
    have := norm_eval_ge hPh (fun j => z j + (ε : ℂ) * Complex.I) (fun j => ((z j).im : ℂ))
      zero_le_one (fun s hs => h.stab _ fun j => by
        simp
        nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + s.im) (hz j)])
    simpa using this
  have hc : Continuous fun ε : ℝ => ‖eval (fun j => z j + (ε : ℂ) * Complex.I) P‖ :=
    ((MvPolynomial.continuous_eval P).comp (by fun_prop)).norm
  have h2 : ‖eval (fun j => ((z j).im : ℂ)) P‖ ≤ ‖eval z P‖ := by
    have ht : Filter.Tendsto (fun ε : ℝ => ‖eval (fun j => z j + (ε : ℂ) * Complex.I) P‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖eval z P‖) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    exact ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => h1 ε hε)
  exact norm_pos_iff.1 (hpos.trans_le h2)

theorem eval_conj (p : MvPolynomial (Fin n) ℝ) (z : Fin n → ℂ) :
    eval (fun j => (starRingEnd ℂ) (z j)) (map (algebraMap ℝ ℂ) p) =
      (starRingEnd ℂ) (eval z (map (algebraMap ℝ ℂ) p)) := by
  rw [eval_map, eval_map, eval₂_comp_left (starRingEnd ℂ)]
  congr 1
  ext r; simp

theorem ne_zero' (h : TPos d p) (z : Fin n → ℂ) (hz : ∀ i, (z i).im ≤ 0)
    (hz' : ∃ i, (z i).im < 0) : eval z (map (algebraMap ℝ ℂ) p) ≠ 0 := by
  intro h0
  refine h.ne_zero (fun j => (starRingEnd ℂ) (z j)) (by simpa using hz) (by simpa using hz') ?_
  rw [eval_conj, h0, map_zero]

/-- On a real line in a nonnegative direction all zeros are real. -/
theorem im_eq_zero (h : TPos d p) (x e : Fin n → ℝ) (he : ∀ i, 0 ≤ e i) (he' : ∃ i, 0 < e i)
    (t : ℂ) (ht : eval (fun j => (x j : ℂ) + t * (e j : ℂ)) (map (algebraMap ℝ ℂ) p) = 0) :
    t.im = 0 := by
  obtain ⟨i, hi⟩ := he'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine h.ne_zero' _ (fun j => ?_) ⟨i, ?_⟩ ht
    · simpa using mul_nonpos_of_nonpos_of_nonneg hlt.le (he j)
    · simpa using mul_neg_of_neg_of_pos hlt hi
  · refine h.ne_zero _ (fun j => ?_) ⟨i, ?_⟩ ht
    · simpa using mul_nonneg hlt.le (he j)
    · simpa using mul_pos hlt hi

theorem single_nonneg (i : Fin n) : ∀ j, (0 : ℝ) ≤ (Pi.single i 1 : Fin n → ℝ) j := by
  intro j; by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem single_pos (i : Fin n) : ∃ j, (0 : ℝ) < (Pi.single i 1 : Fin n → ℝ) j := ⟨i, by simp⟩

theorem eval_derivative_line_single {R : Type*} [CommRing R] (G : MvPolynomial (Fin n) R)
    (x : Fin n → R) (i : Fin n) :
    (line G x (Pi.single i 1)).derivative = line (pderiv i G) x (Pi.single i 1) := by
  rw [derivative_line, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem ofReal_single (i : Fin n) :
    (fun j => (((Pi.single i 1 : Fin n → ℝ) j : ℝ) : ℂ)) = Pi.single i 1 := by
  funext j; by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem sum_re_pos (s : Multiset ℂ) (hs : s ≠ 0) (φ : ℂ → ℝ) (hφ : ∀ a ∈ s, 0 < φ a) :
    0 < (s.map φ).sum := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    have h1 := hφ a (by simp)
    by_cases h : s = 0
    · subst h; simpa using h1
    · have := ih h fun b hb => hφ b (by simp [hb]); linarith

/-- Logarithmic derivative in a coordinate direction, as a sum over the zeros. -/
theorem logDeriv_eq (h : TPos (d + 1) p) (i : Fin n) (z : Fin n → ℂ)
    (hz : eval z (map (algebraMap ℝ ℂ) p) ≠ 0) :
    ∃ s : Multiset ℂ, s ≠ 0 ∧
      (∀ a ∈ s, eval (fun j => z j + a * (Pi.single i 1 : Fin n → ℂ) j)
        (map (algebraMap ℝ ℂ) p) = 0) ∧
      eval z (map (algebraMap ℝ ℂ) (pderiv i p)) /
        eval z (map (algebraMap ℝ ℂ) p) = (s.map fun a => 1 / (0 - a)).sum := by
  set P := map (algebraMap ℝ ℂ) p with hP
  set L := line P z (Pi.single i 1) with hL
  have hPh : P.IsHomogeneous (d + 1) := h.hom.map _
  obtain ⟨hd, hc⟩ := line_degree hPh z (Pi.single i 1)
  have hlead : eval (Pi.single i 1) P ≠ 0 := by
    rw [← ofReal_single, hP, eval_ofReal]
    exact_mod_cast (h.pos _ (single_nonneg i) (single_pos i)).ne'
  have hL0 : L ≠ 0 := by
    intro h0; rw [← hL, h0] at hc; exact hlead (by simpa using hc.symm)
  have hdeg : L.natDegree = d + 1 :=
    le_antisymm hd (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact hlead))
  have hsp : L.Splits := IsAlgClosed.splits L
  have hev : L.eval 0 = eval z P := by rw [hL, eval_line]; simp
  refine ⟨L.roots, ?_, ?_, ?_⟩
  · intro h0
    have := hsp.natDegree_eq_card_roots
    rw [h0, hdeg] at this; simp at this
  · intro a ha
    have := (Polynomial.mem_roots hL0).1 ha
    rwa [Polynomial.IsRoot, hL, eval_line] at this
  · have := hsp.eval_derivative_div_eval_of_ne_zero (x := 0) (by rwa [hev])
    rw [← this, hev, hL, eval_derivative_line_single, eval_line, hP, pderiv_map]
    simp

theorem deriv (h : TPos (d + 1) p) (i : Fin n) : TPos d (pderiv i p) where
  hom := by simpa using IsHomogeneous.pderiv (i := i) h.hom
  stab := by
    intro z hz h0
    have hne := h.stab z hz
    obtain ⟨s, hs, hs1, hs2⟩ := h.logDeriv_eq i z hne
    rw [h0, zero_div] at hs2
    have h1 : 0 < (s.map fun a => (-(1 / (0 - a)).im)).sum := by
      refine sum_re_pos s hs _ fun a ha => ?_
      have ha0 := hs1 a ha
      have him : a.im < 0 := by
        by_contra hcon
        rw [not_lt] at hcon
        refine h.stab _ (fun j => ?_) ha0
        by_cases hj : j = i
        · subst hj; simp; linarith [hz j]
        · simpa [Pi.single_eq_of_ne hj] using hz j
      have hna : 0 < Complex.normSq a := Complex.normSq_pos.2 (by rintro rfl; simp at him)
      simp only [zero_sub, one_div, Complex.inv_im, Complex.neg_im, neg_neg, Complex.normSq_neg]
      rw [neg_div', lt_div_iff₀ hna]; linarith
    have h2 : (s.map fun a => (-(1 / (0 - a)).im)).sum =
        -((s.map fun a => 1 / (0 - a)).sum).im := by
      have h3 := map_multiset_sum Complex.imAddGroupHom (s.map fun a => 1 / (0 - a))
      rw [Multiset.map_map] at h3
      rw [Multiset.sum_map_neg]
      exact congrArg Neg.neg h3.symm
    rw [h2, ← hs2] at h1
    simp at h1
  pos := by
    intro x hx hx'
    have hp0 := h.pos x hx hx'
    have hne : eval (fun j => (x j : ℂ)) (map (algebraMap ℝ ℂ) p) ≠ 0 := by
      rw [eval_ofReal]; exact_mod_cast hp0.ne'
    obtain ⟨s, hs, hs1, hs2⟩ := h.logDeriv_eq i _ hne
    rw [eval_ofReal, eval_ofReal] at hs2
    have h1 : 0 < (s.map fun a => ((1 / (0 - a)).re)).sum := by
      refine sum_re_pos s hs _ fun a ha => ?_
      have ha0 := hs1 a ha
      have him : a.im = 0 := h.im_eq_zero x (Pi.single i 1) (single_nonneg i) (single_pos i) a (by
        rw [← ofReal_single] at ha0; exact ha0)
      have har : a = (a.re : ℂ) := Complex.ext (by simp) (by simp [him])
      have hre : a.re < 0 := by
        by_contra hcon
        rw [not_lt] at hcon
        have h3 := h.pos (fun j => x j + a.re * (Pi.single i 1 : Fin n → ℝ) j)
          (fun j => add_nonneg (hx j) (mul_nonneg hcon (single_nonneg i j)))
          (by
            obtain ⟨j, hj⟩ := hx'
            exact ⟨j, add_pos_of_pos_of_nonneg hj (mul_nonneg hcon (single_nonneg i j))⟩)
        rw [← ofReal_single, har] at ha0
        have h4 := eval_ofReal p (fun j => x j + a.re * (Pi.single i 1 : Fin n → ℝ) j)
        push_cast at h4
        rw [h4] at ha0
        exact h3.ne' (by exact_mod_cast ha0)
      rw [har, zero_sub, one_div, ← Complex.ofReal_neg, ← Complex.ofReal_inv, Complex.ofReal_re]
      exact inv_pos.2 (by linarith)
    have h2 : (s.map fun a => ((1 / (0 - a)).re)).sum =
        ((s.map fun a => 1 / (0 - a)).sum).re := by
      have h3 := map_multiset_sum Complex.reAddGroupHom (s.map fun a => 1 / (0 - a))
      rw [Multiset.map_map] at h3
      exact h3.symm
    rw [h2, ← hs2, ← Complex.ofReal_div, Complex.ofReal_re] at h1
    exact (div_pos_iff_of_pos_right hp0).1 h1

/-- Set the first variable to zero. -/
noncomputable def restr {R : Type*} [CommRing R] (p : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial (Fin n) R :=
  aeval (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) R) p

theorem eval_restr {R : Type*} [CommRing R] (p : MvPolynomial (Fin (n + 1)) R) (x : Fin n → R) :
    eval x (restr p) = eval (Fin.cons 0 x : Fin (n + 1) → R) p := by
  unfold restr
  rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp

theorem map_restr (p : MvPolynomial (Fin (n + 1)) ℝ) :
    map (algebraMap ℝ ℂ) (restr p) = restr (map (algebraMap ℝ ℂ) p) := by
  unfold restr
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, map_X, aeval_X]
    congr 1
    refine Fin.cases ?_ (fun k => ?_) i <;> simp

theorem restrict {p : MvPolynomial (Fin (n + 2)) ℝ} (h : TPos d p) : TPos d (restr p) where
  hom := by
    have := h.hom.aeval (n := 1) (Fin.cons 0 X : Fin (n + 2) → MvPolynomial (Fin (n + 1)) ℝ) (by
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa using isHomogeneous_zero _ _ _
      · simpa using isHomogeneous_X _ _)
    simpa [restr] using this
  stab := by
    intro z hz
    rw [map_restr, eval_restr]
    refine h.ne_zero _ (fun j => ?_) ⟨1, by simpa using hz 0⟩
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simpa using (hz k).le
  pos := by
    intro x hx hx'
    rw [eval_restr]
    obtain ⟨i, hi⟩ := hx'
    refine h.pos _ (fun j => ?_) ⟨i.succ, by simpa using hi⟩
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simpa using hx k

end TPos

end BapatGurvitsStability
