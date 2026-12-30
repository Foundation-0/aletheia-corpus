import PCurvature.Units.OperatorAction.Defs
import Mathlib.RingTheory.Derivation.MapCoeffs

namespace PCurvatureTheory.Diag.Action
open Matrix Polynomial Finset
variable {R S T κ : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Fintype κ] [DecidableEq κ] {k : ℕ}

theorem sum_det_updateRow (A B : Matrix κ κ S) : ∑ a, (A.updateRow a (B a)).det = (B * A.adjugate).trace := by
  simp only [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]; rfl

theorem det_add_vecMulVec (A : Matrix κ κ S) (v z : κ → S) : (A + vecMulVec v z).det = A.det + (vecMulVec v z * A.adjugate).trace := by
  let B (s : Finset κ) := A + vecMulVec (fun a => if a ∈ s then v a else 0) z
  have (s : Finset κ) : (B s).det = A.det + ∑ a ∈ s, (A.updateRow a (vecMulVec v z a)).det := by
    induction s using Finset.induction with
    | empty => rw [sum_empty, add_zero]; congr; ext; simp [B, vecMulVec_apply]
    | insert a s ha ih =>
      have e : B (insert a s) = (B s).updateRow a (B s a + v a • z) := by
        ext i j; by_cases h : i = a <;> simp [B, h, ha, vecMulVec_apply]
      have : ((B s).updateRow a z).det = (A.updateRow a z).det :=
        det_eq_of_forall_row_eq_smul_add_const (fun a => if a ∈ s then v a else 0) a (by simp [ha]) fun i j => by
          by_cases h : i = a <;> simp [B, h, ha, vecMulVec_apply]
      rw [e, det_updateRow_add, updateRow_eq_self, ih, sum_insert ha, show vecMulVec v z a = v a • z from rfl, det_updateRow_smul,
        det_updateRow_smul, this]
      ring
  simpa [B, sum_det_updateRow] using this univ

theorem derivation_det (d : Derivation R S S) (A : Matrix κ κ S) : d A.det = (A.map d * A.adjugate).trace := by
  have (f : κ → S) (s : Finset κ) : d (∏ i ∈ s, f i) = ∑ a ∈ s, ∏ i ∈ s, if i = a then d (f a) else f i := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp only [prod_insert ha, sum_insert ha, d.leibniz, ih, smul_eq_mul, mul_sum, ite_true]
      rw [add_comm, mul_comm]
      refine congr(_ * $(prod_congr rfl fun i hi => ?_) + $(sum_congr rfl fun i hi => ?_)) <;> rw [ite_eq_right (by grind)]
  rw [← sum_det_updateRow, ← det_transpose]
  simp only [← det_transpose (A.updateRow _ _)]
  simp only [det_apply, map_sum, Units.smul_def, map_zsmul, this, Finset.smul_sum, transpose_apply, updateRow_apply, Matrix.map_apply]
  rw [Finset.sum_comm]; congr! 5 with a _ σ _ i _ h
  rw [h]

noncomputable def adj (L : Matrix κ κ S) (i : ℕ) : Matrix κ κ S := L.charmatrix.adjugate.map (·.coeff i)

section
variable (L : Matrix κ κ S) (i : ℕ)

theorem adj_map (f : S →+* T) : adj (L.map f) i = (adj L i).map f := by
  have := (mapRingHom f).map_adjugate L.charmatrix
  simp only [RingHom.mapMatrix_apply, coe_mapRingHom] at this
  ext; simp [adj, charmatrix_map, ← this]

theorem adj_transpose : adj Lᵀ i = (adj L i)ᵀ := by
  rw [adj, charmatrix_transpose, ← adjugate_transpose]; rfl

theorem adjugate_mul_map : L.charmatrix.adjugate * L.map C = (X : S[X]) • L.charmatrix.adjugate - L.charpoly • 1 := by
  rw [charpoly, ← adjugate_mul]
  generalize L.charmatrix.adjugate = a
  simp [charmatrix, mul_sub, smul_eq_mul_diagonal]

theorem adj_comm : adj L i * L = L * adj L i := by
  have : L.charmatrix.adjugate * L.map C = L.map C * L.charmatrix.adjugate := by
    rw [adjugate_mul_map, charpoly, ← mul_adjugate]
    generalize L.charmatrix.adjugate = a
    simp [charmatrix, sub_mul, smul_eq_diagonal_mul]
  ext a b
  simpa [adj, mul_apply] using congr(($this a b).coeff i)

theorem coeff_trace (B : Matrix κ κ S) : (B.map C * L.charmatrix.adjugate).trace.coeff i = (B * adj L i).trace := by
  simp [trace, mul_apply, adj]

theorem charpoly_add_vecMulVec (v z : κ → S) :
    (L + vecMulVec v z).charpoly.coeff i = L.charpoly.coeff i - (vecMulVec v z * adj L i).trace := by
  have e : vecMulVec (fun a => -C (v a)) (fun a => C (z a)) = -(vecMulVec v z).map C := by
    ext1; simp [vecMulVec_apply]
  have := det_add_vecMulVec L.charmatrix (fun a => -C (v a)) fun a => C (z a)
  rw [e, neg_mul, trace_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  rw [← coeff_trace, ← coeff_sub, charpoly, charpoly, ← this, charmatrix, map_add, ← sub_sub]; rfl

end
variable (L : Matrix (Fin (k + 1)) (Fin (k + 1)) S)

theorem grad_comm : ∀ N, Commute (grad L N) L
  | 0 => .zero_left _
  | N + 1 => ((Commute.refl L).mul_left (grad_comm N)).add_left ((Commute.one_left L).smul_left _)

theorem rem_of_le : ∀ N ≤ k, rem L N = X ^ N
  | 0, _ => rfl
  | N + 1, h => by simp [rem, rem_of_le N (by omega), show k ≠ N by omega, pow_succ']

theorem rem_succ : rem L (k + 1) = X ^ (k + 1) - L.charpoly := by simp [rem, rem_of_le L k le_rfl, pow_succ']

theorem derivation_rem (d : Derivation R S S) (N i : ℕ) : d ((rem L N).coeff i) = (grad L N * L.map d * adj L i).trace := by
  obtain ⟨D, hD⟩ : ∃ D : Derivation R S[X] S[X], ∀ f n, (D f).coeff n = d (f.coeff n) :=
    ⟨PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs, fun _ _ => rfl⟩
  have hC (a : S) : D (C a) = C (d a) := by ext; simp [hD, coeff_C, apply_ite d]
  have hX : D X = 0 := by ext; simp [hD, coeff_X, apply_ite d]
  have hχ : D L.charpoly = -((L.map d).map C * L.charmatrix.adjugate).trace := by
    rw [charpoly, derivation_det, ← trace_neg, ← neg_mul]; congr 2
    ext1; simp [charmatrix_apply, hC, diagonal_apply, apply_ite D, hX]
  rw [← hD, ← coeff_trace]; refine congrArg (coeff · i) ?_
  induction N with
  | zero => simp [rem, grad]
  | succ N ih =>
    have e (B : Matrix _ _ S) : ((L * B).map C * L.charmatrix.adjugate).trace =
        X * (B.map C * L.charmatrix.adjugate).trace - L.charpoly * C B.trace := by
      rw [Matrix.map_mul, trace_mul_cycle, adjugate_mul_map, trace_mul_comm]
      simp only [mul_sub, Matrix.mul_smul, trace_sub, trace_smul, mul_one, smul_eq_mul, AddMonoidHom.map_trace C B]
    have top : adj L k = 1 := by
      have h : (matPolyEquiv L.charmatrix.adjugate) * (X - C L) = L.charpoly.map (algebraMap S _) := by
        rw [← matPolyEquiv_charmatrix, ← map_mul, adjugate_mul, matPolyEquiv_smul_one]; rfl
      nontriviality S
      have m : (matPolyEquiv L.charmatrix.adjugate).Monic := (monic_X_sub_C L).of_mul_monic_right (h ▸ L.charpoly_monic.map _)
      have := congr(natDegree $h)
      rw [m.natDegree_mul (monic_X_sub_C L), natDegree_X_sub_C, L.charpoly_monic.natDegree_map, charpoly_natDegree_eq_dim] at this
      rw [← m.coeff_natDegree, show natDegree (matPolyEquiv L.charmatrix.adjugate) = k by simpa using this]
      ext; simp [adj]
    have : d ((rem L N).coeff k) = (grad L N * L.map d).trace := by rw [← hD, ih, coeff_trace, top, mul_one]
    have sm (c : S) (B : Matrix (Fin (k + 1)) (Fin (k + 1)) S) : (c • B).map C = C c • B.map C := by ext1; simp
    rw [rem, grad, add_mul, Matrix.map_add _ (map_add C), add_mul, trace_add, Matrix.mul_assoc L, e]
    simp only [map_sub, D.leibniz, hX, hC, hχ, ih, this, smul_eq_mul, Matrix.smul_mul, one_mul, sm, trace_smul]
    ring

end PCurvatureTheory.Diag.Action
