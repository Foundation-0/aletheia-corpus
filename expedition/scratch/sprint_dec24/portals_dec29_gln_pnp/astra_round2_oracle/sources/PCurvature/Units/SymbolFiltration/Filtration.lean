import PCurvature.Units.SymbolFiltration.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv

noncomputable section
namespace PCurvatureTheory.Diag.Micro
open MvPolynomial
variable {K ι : Type*} [Field K] {k : ℕ} (w : ι → ℕ) (h : Fin k → MvPolynomial ι K)

def gen (b : Fin k) : MvPolynomial (Fin k) (MvPolynomial ι K) := ell _ b - C (h b)

inductive Fil : ℕ → ℤ → MvPolynomial (Fin k) (MvPolynomial ι K) → Prop
  | const {m d r} : Low w d r → Fil m d (C r)
  | add {m d f g} : Fil m d f → Fil m d g → Fil m d (f + g)
  | var {m d d' f} (a) : Fil m d f → d + 2 ≤ d' → Fil m d' (f * X a)
  | eqn {m m' d d' f} (b : Fin k) : Fil m d f → m < m' → d + 2 * b.1 + 1 ≤ d' → Fil m' d' (f * gen h b)

variable {w h} {m m' : ℕ} {d d' c : ℤ} {f g : MvPolynomial (Fin k) (MvPolynomial ι K)}

theorem Fil.zero : Fil w h m d 0 := by simpa using Fil.const (w := w) (h := h) (m := m) (d := d) low_zero

theorem Fil.one : Fil w h m 0 1 := .const (low_C 1 le_rfl)

theorem Fil.mul_C (H : Fil w h m d f) {r} (hr : Low w c r) (hm : m ≤ m') (hd : d + c ≤ d') : Fil w h m' d' (f * C r) := by
  induction H generalizing m' d' with
  | const H => rw [← C_mul]; exact .const (low_mul H hr hd)
  | add _ _ i j => rw [add_mul]; exact (i hm hd).add (j hm hd)
  | var a _ _ ih => rw [mul_right_comm]; exact (ih hm le_rfl).var a (by omega)
  | eqn b _ _ _ ih => rw [mul_right_comm]; exact (ih le_rfl le_rfl).eqn b (by omega) (by omega)

theorem Fil.mul (H : Fil w h m d f) (G : Fil w h m' d' g) {n : ℕ} (hm : m + m' ≤ n) (hd : d + d' ≤ c) : Fil w h n c (f * g) := by
  induction G generalizing n c with
  | const hr => exact H.mul_C hr (by omega) hd
  | add _ _ i j => rw [mul_add]; exact (i hm hd).add (j hm hd)
  | var a _ _ ih => rw [← mul_assoc]; exact (ih hm le_rfl).var a (by omega)
  | eqn b _ _ _ ih => rw [← mul_assoc]; exact (ih le_rfl le_rfl).eqn b (by omega) (by omega)

theorem Fil.mono (H : Fil w h m d f) (hm : m ≤ m') (hd : d ≤ d') : Fil w h m' d' f := by
  simpa using H.mul (.one (m := 0)) hm (c := d') (by omega)

theorem Fil.eq_zero (H : Fil w h m d f) (hd : d < 0) : f = 0 := by
  induction H with
  | const H => exact C_eq_zero.2 (support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun e he => by have := H e he; omega))
  | add _ _ i j => rw [i hd, j hd, add_zero]
  | var a _ _ ih => rw [ih (by omega), zero_mul]
  | eqn b _ _ _ ih => rw [ih (by omega), zero_mul]

theorem fil_monomial (e : Fin k →₀ ℕ) : Fil w h 0 (2 * (e.degree : ℕ)) (monomial e 1) := by
  induction e using Finsupp.induction_linear with
  | zero => simpa using .one
  | add e e' i j => simpa only [monomial_mul_monomial, mul_one] using i.mul j le_rfl (by rw [map_add]; omega)
  | single a n =>
    rw [← X_pow_eq_monomial, Finsupp.degree_single]
    induction n with
    | zero => simpa using .one
    | succ n ih => rw [pow_succ]; exact ih.var a (by omega)

theorem exists_fil (f) : ∃ d, Fil w h 0 d f := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    obtain ⟨d, hd⟩ := (r.support.image fun e => 2 * (Finsupp.weight w e : ℤ)).exists_le
    exact ⟨d, .const fun e he => hd _ (Finset.mem_image_of_mem _ he)⟩
  | add f g i j =>
    obtain ⟨d, i⟩ := i; obtain ⟨d', j⟩ := j
    exact ⟨max d d', (i.mono le_rfl (by omega)).add (j.mono le_rfl (by omega))⟩
  | mul_X f a i => obtain ⟨d, i⟩ := i; exact ⟨_, i.var a le_rfl⟩

theorem fil_ell (b : Fin k) : Fil w h 0 (2 * b.1 + 2) (ell _ b) := by
  have : Fil w h 0 (2 * b.1 + 2) (esymm (Fin k) _ (b + 1)) := by
    rw [esymm_eq_sum_monomial]
    exact Finset.sum_induction _ _ (fun _ _ => .add) .zero fun t ht =>
      (fil_monomial _).mono le_rfl (by simp [(Finset.mem_powersetCard.1 ht).2, mul_add])
  simpa [ell] using (Fil.const (m := 0) (low_C ((-1 : K) ^ b.1) le_rfl)).mul this le_rfl le_rfl

theorem Fil.mul_pderiv (H : Fil w h m d f) (a b) (hd : d ≤ d') : Fil w h m d' (f * pderiv a (X b)) := by
  by_cases e : b = a
  · simpa [e] using H.mono le_rfl hd
  · simpa [pderiv_X_of_ne e] using .zero

theorem Fil.pderiv_zero (H : Fil w h m d f) (hm : m = 0) (a) : Fil w h m (d - 2) (pderiv a f) := by
  induction H with
  | const => rw [pderiv_C]; exact .zero
  | add _ _ i j => rw [map_add]; exact (i hm).add (j hm)
  | var b H _ ih => rw [pderiv_mul]; exact ((ih hm).var b (by omega)).add (H.mul_pderiv a b (by omega))
  | eqn => omega

theorem Fil.deriv (H : Fil w h m d f) (a) : Fil w h m (d - 1) (pderiv a f) := by
  induction H with
  | const => rw [pderiv_C]; exact .zero
  | add _ _ i j => rw [map_add]; exact i.add j
  | var b H _ ih => rw [pderiv_mul]; exact (ih.var b (by omega)).add (H.mul_pderiv a b (by omega))
  | eqn b H hm _ ih =>
    rw [pderiv_mul]
    refine (ih.eqn b hm (by omega)).add ?_
    rw [gen, map_sub, pderiv_C, sub_zero]
    exact H.mul ((fil_ell b).pderiv_zero rfl a) hm.le (by omega)

end PCurvatureTheory.Diag.Micro
