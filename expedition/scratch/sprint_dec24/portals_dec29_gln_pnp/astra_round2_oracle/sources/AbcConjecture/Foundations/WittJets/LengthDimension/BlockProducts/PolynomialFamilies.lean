module

public import AbcConjecture.Foundations.WittJets.LengthDimension.Defs
public import AbcConjecture.Foundations.WittJets.Definitions.WittAction

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

section Algebra
variable {A : Type} [Ring A] [Algebra (PrimeFieldClosure₂ p) A]

variable (p j A) in
def Pol (w : B → ℤ) : AddSubmonoid (WittPolynomials.Pt p B (PrimeFieldClosure₂ p) → A) where
  carrier := {F | ∃ co : WittPolynomials.Mon (blockDepth₂ j) →₀ A, (∀ I ∈ co.support, ∀ β, (WittPolynomials.tw p I β : ℤ) = w β) ∧ ∀ ξ, F ξ = pv co ξ}
  zero_mem' := ⟨0, by simp, fun ξ => by simp [WittPolynomials.val]⟩
  add_mem' := by
    classical
    rintro F F' ⟨co, hw, hF⟩ ⟨co', hw', hF'⟩
    refine ⟨co + co', fun I hI => (Finset.mem_union.1 (Finsupp.support_add hI)).elim (hw I) (hw' I), fun ξ => ?_⟩
    rw [Pi.add_apply, hF, hF']
    exact (Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

theorem term_mem_pol {w : B → ℤ} {I : WittPolynomials.Mon (blockDepth₂ j)} (hI : ∀ β, (WittPolynomials.tw p I β : ℤ) = w β) (a : A) :
    (fun ξ => WittPolynomials.ev (PrimeFieldClosure₂ p) (blockDepth₂ j) ξ (MvPolynomial.monomial I 1) • a) ∈ Pol p j A w := by
  refine ⟨Finsupp.single I a, fun J hJ => ?_, fun ξ => ?_⟩
  · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hJ)]
  · rw [pv, WittPolynomials.val, Finsupp.sum_single_index (by exact smul_zero _)]

theorem one_mem_pol : 1 ∈ Pol p j A 0 := by
  have := term_mem_pol (p := p) (j := j) (w := 0) (I := 0) (fun β => by simp [WittPolynomials.tw]) (1 : A)
  simpa [Pi.one_def] using this

theorem mul_mem_pol {w w' : B → ℤ} {F F' : WittPolynomials.Pt p B (PrimeFieldClosure₂ p) → A} (h : F ∈ Pol p j A w) (h' : F' ∈ Pol p j A w') :
    F * F' ∈ Pol p j A (w + w') := by
  obtain ⟨co, hw, hF⟩ := h
  obtain ⟨co', hw', hF'⟩ := h'
  have expand : F * F' = ∑ I ∈ co.support, ∑ J ∈ co'.support,
      fun ξ => WittPolynomials.ev (PrimeFieldClosure₂ p) (blockDepth₂ j) ξ (MvPolynomial.monomial (I + J) 1) • (co I * co' J) := by
    ext ξ
    simp only [Pi.mul_apply, hF, hF', WittPolynomials.val, Finsupp.sum, Finset.sum_mul_sum, Finset.sum_apply, smul_mul_smul_comm,
      ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [expand]
  refine sum_mem fun I hI => sum_mem fun J hJ => term_mem_pol (fun β => ?_) _
  rw [Pi.add_apply, ← hw I hI, ← hw' J hJ, WittPolynomials.tw, map_add, Nat.cast_add]
  rfl

theorem list_prod_mem_pol {w : B → B → ℤ} {F : B → WittPolynomials.Pt p B (PrimeFieldClosure₂ p) → A} (h : ∀ β, F β ∈ Pol p j A (w β))
    (l : List B) : (fun ξ => (l.map fun β => F β ξ).prod) ∈ Pol p j A (l.map w).sum := by
  induction l with
  | nil => exact one_mem_pol
  | cons β l ih => exact mul_mem_pol (h β) ih
end Algebra

def bvar (β : B) (i : Fin (j β + 1)) : WittPolynomials.Var (blockDepth₂ j) := ⟨(β, i), i.2⟩

variable (p) in
def blockExponent (β : B) (I : Fin (j β + 1) →₀ ℕ) : WittPolynomials.Mon (blockDepth₂ j) :=
  ∑ i, Finsupp.single (bvar β i) (p ^ (j β - i) * I i)

omit [DecidableEq B] in
theorem ev_monomial_bexp_eq_wmono (ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) (β : B) (I : Fin (j β + 1) →₀ ℕ) :
    WittPolynomials.ev (PrimeFieldClosure₂ p) (blockDepth₂ j) ξ (MvPolynomial.monomial (blockExponent p β I) 1) = wittMonomial (ξ β) I := by
  rw [blockExponent, MvPolynomial.monomial_sum_one, map_prod, wittMonomial]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← MvPolynomial.X_pow_eq_monomial, map_pow, WittPolynomials.ev, MvPolynomial.aeval_X, pow_mul]
  rfl

omit [Fact p.Prime] in
theorem towerWeight_bexp_eq (β β' : B) (I : Fin (j β + 1) →₀ ℕ) :
    WittPolynomials.tw p (blockExponent p β I) β' = if β = β' then (∑ i, I i) * p ^ j β else 0 := by
  have term : ∀ (i : Fin (j β + 1)) (m : ℕ),
      WittPolynomials.tw p (Finsupp.single (bvar β i) m) β' = m * if β = β' then p ^ (i : ℕ) else 0 :=
    fun i m => Finsupp.weight_single _ _ _
  rw [WittPolynomials.tw, blockExponent, map_sum]
  simp only [← WittPolynomials.tw.eq_1, term]
  split_ifs
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.2), mul_comm]
  · simp

theorem _root_.AbcFoundations.WittJets.Graded.mem_pol {M : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {β : B} {N : Lvl M} {D : ℕ}
    {f : WittVector p (PrimeFieldClosure₂ p) → End M} {co : (Fin (j β + 1) →₀ ℕ) → End M} (h : Graded N D f co) (a b : ℤ) :
    (fun ξ => N.pr p D a * f (ξ β) * N.pr p D b) ∈ Pol p j (End M) (Pi.single β ((b - a) * p ^ j β)) := by
  rcases lt_or_ge b a with hab | hab
  · simp only [h.up _ a b hab]
    exact zero_mem _
  obtain ⟨k, rfl⟩ := Int.le.dest hab
  simp only [h.poly, ← ev_monomial_bexp_eq_wmono]
  rw [← Finset.sum_fn]
  refine sum_mem fun I hI => term_mem_pol (fun β' => ?_) _
  rw [towerWeight_bexp_eq, (Finset.mem_finsuppAntidiag.1 hI).1]
  by_cases e : β = β'
  · subst e
    simp
  · simp [e]

end AbcFoundations.WittJets.AutomorphicFormDictionary
