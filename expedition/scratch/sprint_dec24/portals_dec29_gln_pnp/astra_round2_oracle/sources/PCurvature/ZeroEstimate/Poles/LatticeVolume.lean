import PCurvature.ZeroEstimate.Poles.GaussValuation
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace PCurvatureTheory.Zero.Poles
open Polynomial IsLocalRing Matrix
open scoped Kronecker
variable {K ι : Type*} [Field K] (O : ValuationSubring K) [Infinite (ResidueField O)] [Fintype ι] [DecidableEq ι]
  {G : Matrix ι ι K[X]} {δ N : ℕ}

theorem eq_sum_fin {f : K[X]} (h : f.natDegree < N) : f = ∑ j : Fin N, f.coeff j • X ^ (j : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range fun j => f.coeff j • (X : K[X]) ^ j]
  simpa [smul_X_eq_monomial] using f.as_sum_range' N h

theorem exists_volume (hG : ∀ a b, (G a b).natDegree ≤ δ) (one : 1 ≤ gauss O G.det) (N : ℕ) :
    ∃ u : Fin N × ι → ι → K[X], (∀ x, ∃ f c, gauss O f ≤ 1 ∧ (u x = f • G c ∨ u x = f • (1 : Matrix ι ι K[X]) c)) ∧ (∀ x c, (u x c).natDegree < N) ∧
      gauss O G.det ^ N ≤ gauss O G.det ^ δ * O.valuation (Matrix.of fun y x : Fin N × ι => (u x y.2).coeff y.1).det := by
  obtain ⟨z, hz⟩ := exists_eval O G.det
  let H (j : Fin N) := if j < N - δ then G else 1
  let u (x : Fin N × ι) := (X - C (z : K)) ^ (x.1 : ℕ) • H x.1 x.2
  have deg (x c) : (u x c).natDegree < N := by
    have : (H x.1 x.2 c).natDegree < N - x.1 := by
      have := hG x.2 c
      simp only [H]; split_ifs
      · omega
      · rw [one_apply]; split_ifs <;> simp
    refine natDegree_mul_le.trans_lt ?_
    simp only [natDegree_pow, natDegree_X_sub_C]; omega
  have hz1 : gauss O (C (z : K)) ≤ 1 := by simpa using O.valuation_le_one z
  refine ⟨u, fun x => ⟨(X - C (z : K)) ^ (x.1 : ℕ), x.2, ?_, ?_⟩, deg, ?_⟩
  · rw [map_pow]; exact pow_le_one' ((gauss O).map_sub_le (by simp) hz1) _
  · simp only [u, H]; split_ifs <;> simp
  let E : Matrix _ _ K := .of fun y x : Fin N × ι => (taylor (z : K) (u x y.2)).coeff y.1
  let T : Matrix _ _ K := .of fun k j : Fin N => ((X + C (z : K)) ^ (j : ℕ)).coeff k
  have hE (y x) : E y x = if x.1 ≤ y.1 then (taylor (z : K) (H x.1 x.2 y.2)).coeff (y.1 - x.1) else 0 := by
    simp [E, u, taylor_mul, taylor_pow, coeff_X_pow_mul']
  have mul : E = T ⊗ₖ 1 * Matrix.of fun y x : Fin N × ι => (u x y.2).coeff y.1 := by
    ext y x
    conv_lhs => simp only [E, of_apply]; rw [eq_sum_fin (deg x y.2)]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, one_apply, T, mul_comm]
  have hT : O.valuation T.det ≤ 1 := by
    refine (det_le (γ := 1) _ fun k j => (le_gauss O _ _).trans ?_).trans (by simp)
    rw [map_pow]; exact pow_le_one' ((gauss O).map_add_le (by simp) hz1) _
  have tri : Eᵀ.BlockTriangular Prod.fst := fun x y h => by simp [hE, h.not_ge]
  have block (k : Fin N) : O.valuation (Eᵀ.toSquareBlock Prod.fst k).det = if k < N - δ then gauss O G.det else 1 := by
    let e : ι ≃ {a : Fin N × ι // a.1 = k} := ⟨fun c => ⟨(k, c), rfl⟩, (·.1.2), fun _ => rfl, by rintro ⟨_, rfl⟩; rfl⟩
    have : (Eᵀ.toSquareBlock Prod.fst k).submatrix e e = (evalRingHom (z : K)).mapMatrix (H k) := by
      ext a b; simp [toSquareBlock_def, hE, e]
    rw [← det_submatrix_equiv_self e, this, ← RingHom.map_det]
    simp only [H]; split_ifs <;> simp [hz]
  have vol : O.valuation E.det = gauss O G.det ^ (N - δ) := by
    rw [← det_transpose, tri.det_fintype, map_prod]
    simp [block, Finset.prod_ite, Fin.card_filter_val_lt]
  rw [mul, det_mul, det_kronecker, det_one, one_pow, mul_one, map_mul, map_pow] at vol
  calc _ ≤ gauss O G.det ^ (δ + (N - δ)) := pow_le_pow_right' one (by omega)
    _ ≤ _ := by rw [pow_add, ← vol]; exact mul_le_mul' le_rfl (mul_le_of_le_one_left' (pow_le_one' hT _))

theorem det_le_of_lattice (hG : ∀ a b, (G a b).natDegree ≤ δ) (one : 1 ≤ gauss O G.det) (L : (Fin N × ι) × ι → Module.End K (ι → K[X]))
    (h : ∀ b f c u, gauss O f ≤ 1 → u = f • G c ∨ u = f • (1 : Matrix ι ι K[X]) c → ∀ a, gauss O ((L b u ᵥ* G.adjugate) a) ≤ gauss O G.det) :
    gauss O (Matrix.of fun b x : (Fin N × ι) × ι => L b (Pi.single x.1.2 (X ^ (x.1.1 : ℕ))) x.2).det ≤ gauss O G.det ^ (δ * Fintype.card ι) := by
  obtain ⟨u, hu, deg, vol⟩ := exists_volume O hG one N
  set W := Matrix.of fun b x : (Fin N × ι) × ι => L b (Pi.single x.1.2 (X ^ (x.1.1 : ℕ))) x.2
  set E := Matrix.of fun y x : Fin N × ι => (u x y.2).coeff y.1
  have sum (x) : u x = ∑ y : Fin N × ι, E y x • Pi.single y.2 (X ^ (y.1 : ℕ)) := by
    funext c; rw [eq_sum_fin (deg x c)]; simp [Fintype.sum_prod_type, Pi.single_apply, E]
  have key := det_le (gauss O) (M := W * C.mapMatrix E ⊗ₖ G.adjugate) (γ := gauss O G.det) fun b x => by
    obtain ⟨f, c, hf, hc⟩ := hu x.1
    refine le_of_eq_of_le (congrArg _ ?_) (h b f c _ hf hc x.2)
    rw [sum x.1, Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp only [vecMul, dotProduct, map_sum, map_smul, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
    simp [W, smul_eq_C_mul]; ring
  rw [det_mul, det_kronecker, ← RingHom.map_det, det_adjugate] at key
  simp only [map_mul, map_pow, gauss_C, Fintype.card_prod, Fintype.card_fin] at key
  generalize gauss O G.det = g at *
  generalize Fintype.card ι = r at *
  obtain _ | r := r
  · simpa using key
  refine le_of_mul_le_mul_right (a := g ^ (N * (r + 1) * (r + 1))) ?_ (pow_pos (zero_lt_one.trans_le one) _)
  calc _ = gauss O W.det * ((g ^ N) ^ (r + 1) * (g ^ r) ^ (N * (r + 1))) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 2; ring
    _ ≤ gauss O W.det * ((g ^ δ * O.valuation E.det) ^ (r + 1) * (g ^ r) ^ (N * (r + 1))) :=
      mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' vol _) le_rfl)
    _ = g ^ (δ * (r + 1)) * (gauss O W.det * (O.valuation E.det ^ (r + 1) * (g ^ r) ^ (N * (r + 1)))) := by
      rw [mul_pow, ← pow_mul g δ, mul_assoc, mul_left_comm]
    _ ≤ _ := mul_le_mul' le_rfl key

end PCurvatureTheory.Zero.Poles
