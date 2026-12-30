import PCurvature.ZeroEstimate.Basic
import PCurvature.ZeroEstimate.Poles.CyclicLattice
import PCurvature.ZeroEstimate.Poles.LatticeVolume

namespace PCurvatureTheory.Zero
open Polynomial IsLocalRing Matrix

namespace Poles
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (O : ValuationSubring K) (q : K[X]) (A : Matrix ι ι K[X])

noncomputable def row : Module.End K (ι → K[X]) :=
  q • (derivative (R := K)).compLeft ι + A.vecMulLinear.restrictScalars K

theorem row_apply (u : ι → K[X]) (b) : row q A u b = q * derivative (u b) + ∑ a, u a * A a b := rfl

theorem nabla_iterate (n : ℕ) (h : Matrix ι ι K[X]) (a) : (nabla q A)^[n] h a = (row q A)^[n] (h a) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => exact ih _

variable {q A}

theorem leibniz (hq : gauss O q ≤ 1) : Leibniz (gauss O) (row q A).toAddMonoidHom := fun c =>
  ⟨q * derivative c, by rw [map_mul]; exact mul_le_of_le_one_of_le hq (gauss_derivative O c), fun u => by
    funext b; simp [row_apply, mul_assoc, ← Finset.mul_sum]; ring⟩

theorem natDegree_row {δ : ℕ} (hq : q.natDegree ≤ δ) (hA : ∀ a b, (A a b).natDegree ≤ δ) (n : ℕ) (a b : ι) :
    ((row q A)^[n] ((1 : Matrix ι ι K[X]) a) b).natDegree ≤ n * δ := by
  induction n generalizing b with
  | zero => simp only [Function.iterate_zero, id, one_apply]; split_ifs <;> simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', row_apply, add_one_mul, mul_comm q]
    exact natDegree_add_le_of_degree_le (natDegree_mul_le_of_le ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (ih b))) hq)
      (natDegree_sum_le_of_forall_le _ _ fun c _ => natDegree_mul_le_of_le (ih c) (hA _ _))

theorem gauss_row {γ} (one : 1 ≤ γ) (hq : gauss O q ≤ 1) (hA : ∀ a b, gauss O (A a b) ≤ γ) (n : ℕ) (a b : ι) :
    gauss O ((row q A)^[n] ((1 : Matrix ι ι K[X]) a) b) ≤ γ ^ n := by
  induction n generalizing b with
  | zero => simp only [Function.iterate_zero, id, one_apply]; split_ifs <;> simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', row_apply, pow_succ, mul_comm q]
    refine (gauss O).map_add_le ?_ ((gauss O).map_sum_le fun c _ => ?_) <;> rw [map_mul]
    exacts [mul_le_mul' ((gauss_derivative O _).trans (ih b)) (hq.trans one), mul_le_mul' (ih c) (hA _ _)]

end Poles

open Poles in
theorem wronskian_mem (ι : Type) [Fintype ι] [DecidableEq ι] (δ : ℕ) :
    ∃ C : ℕ, ∀ (K : Type) [Field K] (O : ValuationSubring K) [Infinite (ResidueField O)] (q : K[X]) (A : Matrix ι ι K[X]),
    q.natDegree ≤ δ → (∀ a b, (A a b).natDegree ≤ δ) → (∀ k, q.coeff k ∈ O) → Integral O q A →
    ∀ θ ∈ O, (∀ a b k, θ * (A a b).coeff k ∈ O) → ∀ (N : ℕ) (o : Fin N × ι × ι → ℕ), θ ^ C * wronskian q A o ∈ O := by
  let r := Fintype.card ι
  refine ⟨r * r * (r * δ * r) + 1, ?_⟩
  rintro K _ O _ q A dq dA hq ⟨m, c, hc, monic⟩ θ hθ hA N o
  obtain rfl | θ0 := eq_or_ne θ 0
  · simp
  have pos : 0 < O.valuation θ := by simpa [zero_lt_iff]
  have big : 1 ≤ (O.valuation θ)⁻¹ := (one_le_inv₀ pos).2 (O.valuation_le_one ⟨θ, hθ⟩)
  rw [← gauss_le_one] at hq
  replace hA (a b) : gauss O (A a b) ≤ (O.valuation θ)⁻¹ := (gauss_le O).2 fun k => by
    rw [← mul_one (_⁻¹), le_inv_mul_iff₀ pos, ← map_mul]; exact O.valuation_le_one ⟨_, hA a b k⟩
  let v (x : Fin (r + 1) × ι) := (Poles.row q A)^[x.1] ((1 : Matrix ι ι K[X]) x.2)
  have : Nonempty (ι → Fin (r + 1) × ι) := ⟨(0, ·)⟩
  obtain ⟨s, hs⟩ := Finite.exists_max fun s : ι → _ => gauss O (Matrix.of (v ∘ s)).det
  set G : Matrix ι ι K[X] := .of (v ∘ s)
  have one : 1 ≤ gauss O G.det := le_of_eq_of_le (by show _ = gauss O (1 : Matrix ι ι K[X]).det; simp) (hs (0, ·))
  let ℓ (a : ι) := LinearMap.proj a ∘ₗ G.adjugate.vecMulLinear
  have all (a b n) : gauss O (ℓ a ((Poles.row q A)^[n] ((1 : Matrix ι ι K[X]) b))) ≤ gauss O G.det := by
    refine (leibniz O hq).early (ℓ a) (r := r) (a := c) (fun h => by simpa [r] using h.fintype_card_le_finrank)
      (fun f h => by ext k; simpa [h] using le_gauss O f k) (fun i => (gauss_le_one O).2 (hc i)) ?_ (fun i hi => ?_) n
    · funext a; simpa [nabla_iterate, Matrix.sum_apply] using congr($monic b a)
    · refine le_of_eq_of_le (congrArg _ ?_) (hs (Function.update s a (⟨i, by omega⟩, b)))
      show (_ ᵥ* G.adjugate) a = _
      rw [← mulVec_transpose, adjugate_transpose, ← cramer_eq_adjugate_mulVec, cramer_transpose_apply, Function.comp_update]; rfl
  let e : (Fin N × ι) × ι ≃ Fin N × ι × ι := (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (.prodComm _ _))
  have key := det_le_of_lattice O (G := G) (δ := r * δ) (fun a b => (natDegree_row dq dA _ _ _).trans (by gcongr; omega)) one
    (fun b => Poles.row q A ^ o (e b)) (by
      rintro b f c _ hf (rfl | rfl) a <;> rw [Module.End.pow_apply] <;>
        refine ((leibniz O hq).smul_le (ℓ a) (fun i _ => ?_) f).trans (mul_le_of_le_one_left' hf)
      · have := all a (s c).2 (i + (s c).1)
        rwa [Function.iterate_add_apply] at this
      · exact all _ _ _)
  have hG : gauss O G.det ≤ ((O.valuation θ)⁻¹ ^ r) ^ r :=
    det_le _ fun a b => (gauss_row O big hq hA _ _ _).trans (pow_le_pow_right' big (by omega))
  have : O.valuation (wronskian q A o) ≤ (O.valuation θ)⁻¹ ^ (r * r * (r * δ * r)) := by
    rw [pow_mul, pow_mul _ r r]
    refine le_of_eq_of_le (congrArg _ ?_) ((le_gauss O _ 0).trans (key.trans (pow_le_pow_left' hG _)))
    rw [← constantCoeff_apply, RingHom.map_det, wronskian, ← det_submatrix_equiv_self e]
    congr 1; ext b ⟨⟨j, c⟩, a⟩
    have this (i : ι) : Matrix.single a c (X ^ (j : ℕ) : K[X]) i = if i = a then Pi.single c (X ^ (j : ℕ)) else 0 := by
      funext k; by_cases h : a = i <;> simp [Matrix.single_apply, Pi.single_apply, h, eq_comm]
    show (∑ i, (nabla q A)^[_] (Matrix.single a c (X ^ (j : ℕ))) i i).coeff 0 = _
    rw [Fintype.sum_eq_single a fun i hi => by simp [nabla_iterate, this, hi]]
    simp [nabla_iterate, this, Module.End.pow_apply]
  rw [← O.valuation_le_one_iff, map_mul, map_pow, ← le_inv_mul_iff₀ (pow_pos pos _), mul_one, ← inv_pow]
  exact this.trans (pow_le_pow_right' big (by omega))

end PCurvatureTheory.Zero
