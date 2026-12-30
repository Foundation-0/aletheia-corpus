import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

namespace PCurvatureTheory.Zero.Spectral
open Polynomial
variable {κ K : Type*} [Field κ] [Field K] [Algebra κ K]

theorem coeff_mem (O : Submodule κ K) {f : K[X]} (h : {t : κ | f.eval (algebraMap κ K t) ∈ O}.Infinite) (k : ℕ) : f.coeff k ∈ O := by
  by_contra hk
  obtain ⟨φ, ne, ker⟩ := O.exists_le_ker_of_notMem hk
  obtain ⟨g, hg, ev⟩ : ∃ g : κ[X], g.coeff k = φ (f.coeff k) ∧ ∀ t, g.eval t = φ (f.eval (algebraMap κ K t)) := by
    clear * -
    induction f using Polynomial.induction_on' with
    | add f f' h h' => obtain ⟨g, a, b⟩ := h; obtain ⟨g', a', b'⟩ := h'; exact ⟨g + g', by simp [*]⟩
    | monomial n a =>
      refine ⟨monomial n (φ a), by simp [coeff_monomial, apply_ite φ], fun t => ?_⟩
      rw [eval_monomial, eval_monomial, ← map_pow, mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rw [← hg, g.eq_zero_of_infinite_isRoot (h.mono fun t ht => (ev t).trans (ker ht))] at ne
  exact ne rfl

theorem exists_independent (E : κ → K → Prop) {n : ℕ}
    (h : ∀ s : Finset K, s.card < n → {t | ∃ ξ, E t ξ ∧ Transcendental (Algebra.adjoin κ (s : Set K)) ξ}.Infinite)
    {Q : MvPolynomial (Fin n) κ} (hQ : Q ≠ 0) : ∃ t ξ, Q.eval t ≠ 0 ∧ AlgebraicIndependent κ ξ ∧ ∀ l, E (t l) (ξ l) := by
  classical
  induction n with
  | zero =>
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective _ Q
    exact ⟨0, 0, by simpa using hQ, algebraicIndependent_empty_type, (·.elim0)⟩
  | succ n ih =>
    obtain ⟨t, ξ, ht, ind, hE⟩ := ih (fun s hs => h s (by omega)) (Q := (MvPolynomial.finSuccEquiv κ n Q).leadingCoeff) (by simpa)
    have ne : (MvPolynomial.finSuccEquiv κ n Q).map (MvPolynomial.eval t) ≠ 0 := fun h => ht (by rw [leadingCoeff, ← coeff_map, h, coeff_zero])
    obtain ⟨u, ⟨η, hη, tr⟩, hu⟩ := (h (Finset.univ.image ξ) (Finset.card_image_le.trans_lt (by simp))).exists_notMem_finite (finite_setOfPred_isRoot ne)
    rw [Fintype.coe_image_univ] at tr
    refine ⟨Fin.cons u t, Fin.cons η ξ, by rwa [MvPolynomial.eval_eq_eval_mv_eval'], ?_, Fin.cases hη hE⟩
    convert (AlgebraicIndependent.option_iff.2 ⟨ind, tr⟩).comp _ (finSuccEquiv n).injective using 1
    exact funext (Fin.cases (by simp) (by simp))

theorem exists_parameters [IsAlgClosed K] {χ : K[X][X]} (monic : χ.Monic) {U : Set κ} (hU : U.Infinite) {n : ℕ} {Q : MvPolynomial (Fin n) κ} (hQ : Q ≠ 0)
    (h : ∀ t ξ, Q.eval t ≠ 0 → (∀ l, t l ∈ U ∧ (χ.map (evalRingHom (algebraMap κ K (t l)))).IsRoot (ξ l)) → ¬AlgebraicIndependent κ ξ) :
    ∃ s : Finset K, s.card < n ∧ ∀ j k, IsAlgebraic (Algebra.adjoin κ (s : Set K)) ((χ.coeff j).coeff k) := by
  by_contra! H
  obtain ⟨t, ξ, ht, ind, hE⟩ := exists_independent (fun t ξ => t ∈ U ∧ (χ.map (evalRingHom (algebraMap κ K t))).IsRoot ξ) (fun s hs fin => by
    obtain ⟨j, k, H⟩ := H s hs
    let O := (Subalgebra.algebraicClosure (Algebra.adjoin κ (s : Set K)) K).restrictScalars κ
    refine H (coeff_mem O.toSubmodule ((hU.sdiff fin).mono fun t ht => ?_) k)
    have : χ.map (evalRingHom (algebraMap κ K t)) ∈ liftsRing O.val.toRingHom := by
      rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (monic.map (evalRingHom (algebraMap κ K t)))]
      refine multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun ξ hξ => ?_)
      exact ⟨X - C ⟨ξ, by_contra fun tr => ht.2 ⟨ξ, ⟨ht.1, isRoot_of_mem_roots hξ⟩, tr⟩⟩, by simp⟩
    obtain ⟨f, hf⟩ := this
    have : (f.coeff j : K) = (χ.coeff j).eval (algebraMap κ K t) := by simpa using congrArg (coeff · j) hf
    exact show _ ∈ O from this ▸ (f.coeff j).2) hQ
  exact h t ξ ht hE ind

end PCurvatureTheory.Zero.Spectral
