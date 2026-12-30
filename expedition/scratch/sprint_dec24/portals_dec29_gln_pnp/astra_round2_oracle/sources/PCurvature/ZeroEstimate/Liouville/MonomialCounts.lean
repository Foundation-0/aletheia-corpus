import PCurvature.ZeroEstimate.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Ideal

namespace PCurvatureTheory.Zero.Mon
open Module Finset MvPolynomial
variable {F τ : Type*} [Field F] [Fintype τ]

theorem pow_le_card {d : ℕ} (hd : 0 < d) (k : ℕ) : k ^ d ≤ d ^ d * Fintype.card (Mon (Fin d) k) := by
  have : NeZero d := ⟨hd.ne'⟩
  have lt (f : Fin d → Fin k) : (Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ) / d).degree < k := by
    refine Nat.lt_of_mul_lt_mul_left (a := d) ?_
    simpa [Finsupp.degree_eq_sum, mul_sum] using sum_lt_sum_of_nonempty univ_nonempty fun i _ => (Nat.mul_div_le (f i) d).trans_lt (f i).2
  have := Fintype.card_le_of_injective (β := (Fin d → Fin d) × Mon (Fin d) k) (fun f => (fun i => ⟨(f i : Fin k) % d, Nat.mod_lt _ hd⟩, ⟨_, lt f⟩))
    fun f g e => funext fun i => Fin.ext (Nat.ext_div_mod congr($(e).2.1 i) congr(($(e).1 i).1))
  simpa using this

theorem card_le (V : Set (MvPolynomial τ F)) (k : ℕ) : Fintype.card (Mon τ k) ≤
    finrank F (MvPolynomial τ F ⧸ Ideal.span V ⊔ idealOfVars τ F ^ k) +
      finrank F (Submodule.span F (Set.range fun (p : V × Mon τ k) (α : Mon τ k) => (monomial p.2.1 1 * p.1.1).coeff α.1)) := by
  classical
  set J := Ideal.span V ⊔ idealOfVars τ F ^ k
  set W := Submodule.span F (Set.range fun (p : V × Mon τ k) (α : Mon τ k) => (monomial p.2.1 1 * p.1.1).coeff α.1)
  let π : MvPolynomial τ F →ₗ[F] Mon τ k → F := .pi fun α => lcoeff F α.1
  have ker (f) : f ∈ idealOfVars τ F ^ k ↔ π f = 0 := by simp [mem_pow_idealOfVars_iff', π, funext_iff]
  have span (f) (hf : f ∈ Ideal.span V) (g) : π (g * f) ∈ W := by
    induction hf using Submodule.span_induction generalizing g with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, map_add]; exact add_mem (hx g) (hy g)
    | smul a x _ hx => rw [smul_eq_mul, ← mul_assoc]; exact hx _
    | mem v hv =>
      induction g using MvPolynomial.induction_on' with
      | add x y hx hy => rw [add_mul, map_add]; exact add_mem hx hy
      | monomial γ c =>
        rw [show monomial γ c = c • monomial γ (1 : F) by simp [smul_monomial], smul_mul_assoc, map_smul]
        refine W.smul_mem _ ?_
        obtain h | h := lt_or_ge γ.degree k
        · exact Submodule.subset_span ⟨(⟨v, hv⟩, ⟨γ, h⟩), rfl⟩
        · rw [(ker _).1 (Ideal.mul_mem_right _ _ ((monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero).2 h))]; exact zero_mem _
  obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun x =>
    ⟨∑ α : Mon τ k, monomial α.1 (x α), funext fun α => by simp [π, coeff_monomial, Subtype.val_inj]⟩)
  have hσ (x) : π (σ x) = x := congr($hσ x)
  let ψ := (Ideal.Quotient.mkₐ F J).toLinearMap ∘ₗ σ
  have top : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top.2 <| Ideal.Quotient.mk_surjective.forall.2 fun f =>
    ⟨π f, Ideal.Quotient.eq.2 (Ideal.mem_sup_right ((ker _).2 (by simp [hσ])))⟩
  rw [← finrank_fintype_fun_eq_card F, ← ψ.finrank_range_add_finrank_ker, top, finrank_top]
  refine Nat.add_le_add_left (Submodule.finrank_mono fun x hx => ?_) _
  obtain ⟨f, hf, g, hg, e⟩ := Submodule.mem_sup.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx : σ x ∈ J)
  rw [← hσ x, ← e, map_add, (ker g).1 hg]
  simpa using span f hf 1

end PCurvatureTheory.Zero.Mon
