module
public import AbcConjecture.Preliminaries.WittJets.OneVariableExpansion

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace WittJetsTheory
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace KernelAux

theorem der_mem {σ : Type*} {δ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
    {s : Set σ} (h : ∀ u ∈ s, δ (X u) ∈ supported k s) {f : MvPolynomial σ k}
    (hf : f ∈ supported k s) : δ f ∈ supported k s := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨u, hu, rfl⟩ := hx; exact h u hu
  | algebraMap r => rw [Derivation.map_algebraMap]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx' hy) (Subalgebra.mul_mem _ hy' hx)

def lev (i : Fin n) (j : ℕ) : Set (V n) := {v | v.1 ≠ i ∨ v.2 < j}

def Const (i : Fin n) (f : MvPolynomial (V n) k) : Prop := ∀ l, pderiv (i, l) f = 0

theorem lev_mono {i : Fin n} {j j' : ℕ} (h : j ≤ j') :
    supported k (lev i j) ≤ supported k (lev i j') :=
  supported_mono fun v hv => by
    rcases hv with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by omega)

theorem X_mem_lev {i : Fin n} {l j : ℕ} (h : l < j) :
    (X (i, l) : MvPolynomial (V n) k) ∈ supported k (lev i j) :=
  X_mem_supported.mpr (Or.inr h)

theorem pderiv_eq_zero_of_mem_supported {i : Fin n} {j l : ℕ} {f : MvPolynomial (V n) k} (hf : f ∈ supported k (lev i j))
    (hl : j ≤ l) : pderiv (i, l) f = 0 := by
  have := derivation_eqOn_supported (D₁ := pderiv (i, l)) (D₂ := 0) (s := lev i j)
    (fun u hu => by
      have hu' : u ≠ (i, l) := by
        rintro rfl
        simp [lev] at hu
        omega
      simp [pderiv_X, hu']) hf
  simpa using this

theorem pderiv_mem_supported {i : Fin n} {j : ℕ} (l : ℕ) {f : MvPolynomial (V n) k}
    (hf : f ∈ supported k (lev i j)) : pderiv (i, l) f ∈ supported k (lev i j) :=
  der_mem (fun u _ => by
    rw [pderiv_X, Pi.single_apply]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _) hf

section Main
variable (i : Fin n) (D : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))

theorem c_eq (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) (hj : 1 ≤ j) : D (X (i, j)) =
      -∑ l ∈ Finset.range j, (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) := by
  have := hrec j hj
  simp only [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at this
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact this

theorem c_mem (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) : D (X (i, j)) ∈ supported k (lev i j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [h0]; exact Subalgebra.one_mem _
    · rw [c_eq i D hrec j hj]
      refine Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun l hl => ?_)
      have hl : l < j := Finset.mem_range.mp hl
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (X_mem_lev hl) _) (lev_mono hl.le (ih l hl))

theorem c_succ (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) : ∃ r0 ∈ supported k (lev i j),
      D (X (i, j + 1)) = -((X (i, j) : MvPolynomial (V n) k) ^ (p - 1) * D (X (i, j))) + r0 := by
  refine ⟨-∑ l ∈ Finset.range j,
    (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j + 1 - l) - 1) * D (X (i, l)), ?_, ?_⟩
  · refine Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun l hl => ?_)
    have hl : l < j := Finset.mem_range.mp hl
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (X_mem_lev hl) _)
      (lev_mono hl.le (c_mem i D h0 hrec l))
  · rw [c_eq i D hrec (j + 1) (by omega), Finset.sum_range_succ, show j + 1 - j = 1 by omega,
      pow_one]
    ring

theorem D_mem (hne : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    {j : ℕ} {f : MvPolynomial (V n) k} (hf : f ∈ supported k (lev i j)) :
    D f ∈ supported k (lev i j) := by
  refine der_mem (fun u hu => ?_) hf
  by_cases h1 : u.1 = i
  · obtain ⟨a, b⟩ := u
    simp only at h1
    subst h1
    have hb : b < j := by simpa [lev] using hu
    exact lev_mono hb.le (c_mem a D h0 hrec b)
  · rw [hne u h1]; exact Subalgebra.zero_mem _

theorem cast_cancel {x : MvPolynomial (V n) k} {m : ℕ} (hm : ¬ p ∣ m)
    (h : x * (m : MvPolynomial (V n) k) = 0) : x = 0 := by
  have hne0 : (m : MvPolynomial (V n) k) ≠ 0 := by
    rw [← map_natCast (C : k →+* MvPolynomial (V n) k), Ne, C_eq_zero,
      CharP.cast_eq_zero_iff k p]
    exact hm
  exact (mul_eq_zero.mp h).resolve_right hne0

theorem claim (hne : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0) :
    ∀ j, ∀ f b : MvPolynomial (V n) k, f ∈ supported k (lev i j) → b ∈ supported k (lev i j) →
      Const i b → D f = b * D (X (i, j)) → b = 0 ∧ Const i f := by
  intro j
  induction j with
  | zero =>
    intro f b hf hb _ hD
    have hD0 : D f = 0 := by
      have := derivation_eqOn_supported (D₁ := D) (D₂ := 0) (s := lev i 0)
        (fun u hu => by
          have hu' : u.1 ≠ i := by simpa [lev] using hu
          simp [hne u hu']) hf
      simpa using this
    rw [hD0, h0, mul_one] at hD
    exact ⟨hD.symm, fun l => pderiv_eq_zero_of_mem_supported hf (Nat.zero_le l)⟩
  | succ j ih =>
    intro f b hf hb hbc hD
    have hv : ((i, j) : V n) ∉ lev i j := by simp [lev]
    have hset : lev i (j + 1) \ {((i, j) : V n)} = lev i j := by
      ext ⟨a, c⟩
      by_cases ha : a = i
      · subst ha; simp [lev]; omega
      · simp [lev, ha]
    have hP : CoefIn (supported k (lev i j)) (theta (i, j) f) := by
      have := theta_coef (k := k) (v := ((i, j) : V n)) hf
      rwa [hset] at this
    have hB : CoefIn (supported k (lev i j)) (theta (i, j) b) := by
      have := theta_coef (k := k) (v := ((i, j) : V n)) hb
      rwa [hset] at this
    have hfP : f = (theta (i, j) f).eval (X (i, j)) := (eval_theta _ f).symm
    have hbB : b = (theta (i, j) b).eval (X (i, j)) := (eval_theta _ b).symm
    set P := theta (k := k) ((i, j) : V n) f with hPdef
    set B := theta (k := k) ((i, j) : V n) b with hBdef
    set cj := D (X (i, j)) with hcjdef
    have hcj : cj ∈ supported k (lev i j) := c_mem i D h0 hrec j
    obtain ⟨r0, hr0, hc⟩ := c_succ i D h0 hrec j
    rw [← hcjdef] at hc
    have hBc : ∀ r l, pderiv (i, l) (B.coeff r) = 0 := by
      intro r l
      by_cases hl : j ≤ l
      · exact pderiv_eq_zero_of_mem_supported (hB r) hl
      · have hne' : ((i, j) : V n) ≠ (i, l) := by
          intro h; simp at h; omega
        have h1 := derivation_eval_eq_add (pderiv (i, l)) B (X (i, j))
        rw [← hbB, hbc l, pderiv_X, Pi.single_apply, if_neg hne', mul_zero, add_zero] at h1
        have h2 := eq_zero_of_eval hv (fun r => by rw [coeff_derivationCoeffwise]; exact pderiv_mem_supported l (hB r)) h1.symm
        have h3 := Polynomial.ext_iff.mp h2 r
        rwa [coeff_derivationCoeffwise, Polynomial.coeff_zero] at h3
    have hBp : ∀ r, ¬ p ∣ r → B.coeff r = 0 := by
      have h1 := derivation_eval_eq_add (pderiv ((i, j) : V n)) B (X (i, j))
      rw [← hbB, hbc j, pderiv_X_self, mul_one] at h1
      have hdc : dc (pderiv ((i, j) : V n)) B = 0 := by
        refine Polynomial.ext fun r => ?_; rw [coeff_derivationCoeffwise, Polynomial.coeff_zero]; exact pderiv_eq_zero_of_mem_supported (hB r) le_rfl
      rw [hdc, Polynomial.eval_zero, zero_add] at h1
      have h2 := eq_zero_of_eval hv hB.derivative h1.symm
      intro r hr
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 :=
        ⟨r - 1, by
          have : r ≠ 0 := by rintro rfl; exact hr (dvd_zero p)
          omega⟩
      have h3 := Polynomial.ext_iff.mp h2 r'
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h3
      exact cast_cancel hr (by push_cast; exact h3)
    have hQ : (dc D P + Polynomial.C cj * Polynomial.derivative P -
        B * (Polynomial.C r0 - Polynomial.X ^ (p - 1) * Polynomial.C cj)).eval (X (i, j)) = 0 := by
      have h1 := derivation_eval_eq_add D P (X (i, j))
      rw [← hfP, ← hcjdef] at h1
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [← hbB]
      have h2 : D f = b * (-((X (i, j) : MvPolynomial (V n) k) ^ (p - 1) * cj) + r0) := by
        rw [hD, hc]
      rw [h1] at h2
      linear_combination h2
    have hdcm : CoefIn (supported k (lev i j)) (dc D P) := fun r => by
      rw [coeff_derivationCoeffwise]; exact D_mem i D hne h0 hrec (hP r)
    have hQ0 := eq_zero_of_eval hv
      ((hdcm.add ((CoefIn.C hcj).mul hP.derivative)).sub
        (hB.mul ((CoefIn.C hr0).sub ((CoefIn.X_pow _).mul (CoefIn.C hcj))))) hQ
    have hE : ∀ r, D (P.coeff r) + cj * (P.coeff (r + 1) * ((r : MvPolynomial (V n) k) + 1)) -
        (B.coeff r * r0 - (if p - 1 ≤ r then B.coeff (r - (p - 1)) else 0) * cj) = 0 := by
      intro r
      have h1 := Polynomial.ext_iff.mp hQ0 r
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_add, coeff_derivationCoeffwise,
        Polynomial.coeff_C_mul, Polynomial.coeff_derivative, mul_sub, Polynomial.coeff_sub,
        Polynomial.coeff_mul_C, ← mul_assoc B, Polynomial.coeff_mul_C,
        Polynomial.coeff_mul_X_pow'] at h1
      linear_combination h1
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hB0 : B = 0 := by
      refine Polynomial.ext fun r => ?_
      rw [Polynomial.coeff_zero]
      by_cases hr : p ∣ r
      · obtain ⟨m, rfl⟩ := hr
        have e := hE (p * m + (p - 1))
        have hnd : ¬ p ∣ p * m + (p - 1) := by
          intro h
          have h' := (Nat.dvd_add_right (dvd_mul_right p m)).mp h
          have := Nat.le_of_dvd (by omega) h'
          omega
        have hcast : ((p * m + (p - 1) : ℕ) : MvPolynomial (V n) k) + 1 = 0 := by
          have := (CharP.cast_eq_zero_iff (MvPolynomial (V n) k) p (p * m + (p - 1) + 1)).mpr
            ⟨m + 1, by rw [Nat.mul_succ]; omega⟩
          rwa [Nat.cast_succ] at this
        rw [hBp _ hnd, if_pos (by omega), show p * m + (p - 1) - (p - 1) = p * m by omega,
          hcast] at e
        have hDx : D (P.coeff (p * m + (p - 1))) = (-B.coeff (p * m)) * cj := by
          linear_combination e
        have := ih _ _ (hP _) (Subalgebra.neg_mem _ (hB _))
          (fun l => by rw [map_neg, hBc, neg_zero]) hDx
        exact neg_eq_zero.mp this.1
      · exact hBp r hr
    have hb0 : b = 0 := by rw [hbB, hB0, Polynomial.eval_zero]
    have hE' : ∀ r, D (P.coeff r) = (-(P.coeff (r + 1) * ((r : MvPolynomial (V n) k) + 1))) * cj := by
      intro r
      have e := hE r
      rw [hB0] at e
      simp only [Polynomial.coeff_zero, ite_self] at e
      linear_combination e
    have hconst : ∀ d r, P.natDegree ≤ r + d →
        Const i (P.coeff r) ∧ P.coeff (r + 1) * ((r : MvPolynomial (V n) k) + 1) = 0 := by
      intro d
      induction d with
      | zero =>
        intro r hr
        have hz : P.coeff (r + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        refine ⟨(ih _ 0 (hP r) (Subalgebra.zero_mem _) (fun l => map_zero _)
          (by rw [hE' r, hz]; ring)).2, by rw [hz, zero_mul]⟩
      | succ d ihd =>
        intro r hr
        have h1 := (ihd (r + 1) (by omega)).1
        have := ih _ _ (hP r) (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (hP _)
          (Subalgebra.add_mem _ (Subalgebra.natCast_mem _ r) (Subalgebra.one_mem _))))
          (fun l => by simp [h1 l]) (hE' r)
        exact ⟨this.2, neg_eq_zero.mp this.1⟩
    refine ⟨hb0, fun l => ?_⟩
    have h1 := derivation_eval_eq_add (pderiv (i, l)) P (X (i, j))
    rw [← hfP] at h1
    rw [h1]
    have hdc : dc (pderiv (i, l)) P = 0 := by
      refine Polynomial.ext fun r => ?_; rw [coeff_derivationCoeffwise, Polynomial.coeff_zero]
      exact (hconst P.natDegree r (by omega)).1 l
    have hder : Polynomial.derivative P = 0 := by
      refine Polynomial.ext fun r => ?_; rw [Polynomial.coeff_derivative, Polynomial.coeff_zero]
      exact (hconst P.natDegree r (by omega)).2
    rw [hdc, hder]
    simp

end Main
end KernelAux

open KernelAux in
theorem pderiv_eq_zero_of_der (i : Fin n)
    (D : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))
    (hne : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    {F : MvPolynomial (V n) k} (hF : D F = 0) (j : ℕ) : pderiv (i, j) F = 0 := by
  have hF' : F ∈ supported k (lev i (F.vars.sup fun v => v.2 + 1)) := by
    rw [mem_supported]
    intro v hv
    exact Or.inr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Finset.le_sup (f := fun v : V n => v.2 + 1) (Finset.mem_coe.mp hv)))
  have := claim i D hne h0 hrec _ F 0 hF' (Subalgebra.zero_mem _) (fun l => map_zero _)
    (by rw [hF, zero_mul])
  exact this.2 j

theorem not_irreducible_of_pderiv {σ : Type*} [PerfectRing k p] {F : MvPolynomial σ k}
    (h : ∀ v, pderiv v F = 0) : ¬ Irreducible F := by
  classical
  have hdvd : ∀ m ∈ F.support, ∀ v, p ∣ m v := by
    intro m hm v
    rcases Nat.eq_zero_or_pos (m v) with h0 | hpos
    · rw [h0]; exact dvd_zero p
    have h1 := coeff_pderiv (i := v) F (m - Finsupp.single v 1)
    rw [h v, coeff_zero] at h1
    have hm' : m - Finsupp.single v 1 + Finsupp.single v 1 = m := by
      ext u
      by_cases hu : u = v
      · subst hu; simp; omega
      · simp [Ne.symm hu]
    rw [hm'] at h1
    have hc : AddMonoidAlgebra.coeff F m ≠ 0 := mem_support_iff.mp hm
    have h2 : (((m - Finsupp.single v 1 : σ →₀ ℕ) v : ℕ) : k) + 1 = 0 := by
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact absurd h2 hc
      · exact h2
    have e : ((m - Finsupp.single v 1 : σ →₀ ℕ) v) + 1 = m v := by simp; omega
    have h3 : ((m v : ℕ) : k) = 0 := by rw [← e]; push_cast; exact h2
    exact (CharP.cast_eq_zero_iff k p _).mp h3
  set G : MvPolynomial σ k := ∑ m ∈ F.support,
    monomial (Finsupp.mapRange (fun x => x / p) (Nat.zero_div p) m)
      ((frobeniusEquiv k p).symm (AddMonoidAlgebra.coeff F m)) with hGdef
  have hG : G ^ p = F := by
    rw [hGdef, sum_pow_char]
    conv_rhs => rw [← support_sum_monomial_coeff F]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmm : p • Finsupp.mapRange (fun x => x / p) (Nat.zero_div p) m = m := by
      ext v; simp [Nat.mul_div_cancel' (hdvd m hm v)]
    have hfr := frobenius_apply_frobeniusEquiv_symm k p (AddMonoidAlgebra.coeff F m)
    rw [frobenius_def] at hfr
    rw [monomial_pow, hmm, hfr]
  intro hirr
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [← hG] at hirr
  rcases hirr.isUnit_or_isUnit (a := G ^ (p - 1)) (b := G)
    (by rw [← pow_succ]; congr 1; omega) with hu | hu
  · exact hirr.not_isUnit (by
      have : IsUnit G := (isUnit_pow_iff (by omega)).mp hu
      exact this.pow p)
  · exact hirr.not_isUnit (hu.pow p)

end WittJetsTheory
