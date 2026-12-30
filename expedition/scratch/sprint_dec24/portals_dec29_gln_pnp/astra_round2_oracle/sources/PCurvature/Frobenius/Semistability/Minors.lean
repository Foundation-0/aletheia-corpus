import PCurvature.Frobenius.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

namespace PCurvatureTheory.Frob.Stable
open Polynomial Matrix Filter

variable {R S k α β γ : Type} [CommRing R] [CommRing S] [Field k] [Fintype β] {n p : ℕ}

def tensor (n : ℕ) (M : Matrix α γ R) : Matrix (Fin n → α) (Fin n → γ) R := .of fun I J => ∏ i, M (I i) (J i)

theorem tensor_mul (M : Matrix α β R) (N : Matrix β γ R) : tensor n (M * N) = tensor n M * tensor n N := by
  ext I J; simp [tensor, mul_apply, Finset.prod_univ_sum, Finset.prod_mul_distrib]

theorem tensor_smul (c : R) (M : Matrix α γ R) : tensor n (c • M) = c ^ n • tensor n M := by
  ext I J; simp [tensor, Finset.prod_mul_distrib]

theorem tensor_one [DecidableEq α] : tensor n (1 : Matrix α α R) = 1 := by
  ext I J; simp [tensor, one_apply, Finset.prod_boole, funext_iff]

theorem map_tensor (f : R →+* S) (w : (Fin n → β) → R) (M : Matrix β γ R) (J) :
    f ((w ᵥ* tensor n M) J) = ((fun I => f (w I)) ᵥ* tensor n (M.map f)) J := by
  simp [tensor, vecMul, dotProduct]

theorem minors_tensor (W : Matrix (Fin n) β R) (M : Matrix β γ R) (J) :
    ((fun I => (W.submatrix id I).det) ᵥ* tensor n M) J = ((W * M).submatrix id J).det := by
  have e {δ : Type} (V : Matrix (Fin n) δ R) (I) : (V.submatrix id I).det = ∑ σ : Equiv.Perm (Fin n), σ.sign * tensor n V σ I := det_apply' _
  simp only [e, tensor_mul, mul_apply, vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem exists_minor [IsDomain R] [DecidableEq β] (M : Matrix α β R) (h : ∀ v, M *ᵥ v = 0 → v = 0) :
    ∃ I : β → α, (M.submatrix I id).det ≠ 0 := by
  have (s : Finset β) : ∃ N : Matrix β β R, N.det ≠ 0 ∧ ∀ j ∈ s, ∃ a, M a = N j := by
    induction s using Finset.induction with
    | empty => exact ⟨1, by simp⟩
    | insert j s _ ih =>
      obtain ⟨N, hN, hs⟩ := ih
      obtain ⟨a, ha⟩ := Function.ne_iff.1 <| mt (h fun i => N.adjugate i j) fun e => hN <| by
        simpa [mul_apply, funext_iff.1 e] using congr($(N.mul_adjugate) j j).symm
      refine ⟨N.updateRow j (M a), ?_, fun i hi => ?_⟩
      · rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
        exact ha
      · by_cases e : i = j
        · exact ⟨a, by simp [e]⟩
        · simpa [e] using hs i (by simpa [e] using hi)
  obtain ⟨N, hN, hs⟩ := this .univ
  choose I hI using fun j => hs j (by simp)
  exact ⟨I, by rwa [show M.submatrix I id = N from funext hI]⟩

theorem eventually_injective [IsDomain R] [Algebra.IsAlgebraic ℤ R] (M : Matrix α β R) (f : R →+* k) (h : ∀ v, M.map f *ᵥ v = 0 → v = 0) :
    ∀ᶠ p in atTop, ∀ (k : Type) [Field k] [CharP k p] (f : R →+* k) v, M.map f *ᵥ v = 0 → v = 0 := by
  classical
  obtain ⟨I, hI⟩ := exists_minor _ h
  have e {k : Type} [Field k] (f : R →+* k) : ((M.map f).submatrix I id).det = f (M.submatrix I id).det := (f.map_det (M.submatrix I id)).symm
  obtain ⟨N, hN, c, hc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) (M.submatrix I id).det).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero fun z => hI (by rw [e, z, map_zero]))
  filter_upwards [eventually_gt_atTop N.natAbs] with p hp k _ _ f v hv
  refine eq_zero_of_mulVec_eq_zero (M := (M.map f).submatrix I id) (fun z => hN ?_) (funext fun j => congrFun hv (I j))
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((CharP.intCast_eq_zero_iff k p N).1 (by simpa [← e, z] using congr(f $hc))) hp

theorem exists_relation (U : Matrix β (Fin n) R) {I : Fin n → β} (hI : (U.submatrix I id).det ≠ 0) {i : β} (hi : ∀ l, I l ≠ i) :
    ∃ h : β → R, h i ≠ 0 ∧ h ᵥ* U = 0 ∧ ∀ j, h j ∈ AddSubgroup.closure (Set.range fun I => (U.submatrix I id).det) := by
  classical
  let K : Fin (n + 1) → β := Fin.cons i I
  refine ⟨fun j => ∑ l with K l = j, (-1 : ℤ) ^ l.1 • (U.submatrix (K ∘ l.succAbove) id).det, ?_, funext fun c => ?_,
    fun j => sum_mem fun l _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self _)) _⟩
  · simpa [Finset.sum_filter, Fin.sum_univ_succ, K, hi, Function.comp_def] using hI
  · have := det_zero_of_column_eq (M := U.submatrix K (Fin.cons c id)) c.succ_ne_zero (by simp)
    rw [det_succ_column_zero] at this
    simp only [vecMul, dotProduct, Finset.sum_filter, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans this
    simp [mul_right_comm]

theorem exists_split [IsDomain R] [IsPrincipalIdealRing R] (φ : R →+* R) (hφ : Function.Injective φ) (G : Matrix α β R) :
    ∃ (n : ℕ) (W : Matrix (Fin n) β R) (V : Matrix β (Fin n) R), W * V = 1 ∧ ∀ v, W *ᵥ v = 0 ↔ G *ᵥ (φ ∘ v) = 0 := by
  classical
  let L : (β → R) →ₛₗ[φ] α → R :=
    { toFun v := G *ᵥ (φ ∘ v)
      map_add' v w := by rw [← mulVec_add]; congr 1; ext; simp
      map_smul' c v := by rw [← mulVec_smul]; congr 1; ext; simp }
  have : Module.IsTorsionFree R ((β → R) ⧸ L.ker) := .of_smul_eq_zero fun c x => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    simp [map_eq_zero_iff φ hφ]
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := R) (M := (β → R) ⧸ L.ker)
  let W := (b.equivFun.toLinearMap ∘ₗ L.ker.mkQ).toMatrix'
  have e : W.mulVec = b.equivFun ∘ L.ker.mkQ := funext (LinearMap.toMatrix'_mulVec _)
  obtain ⟨V, hV⟩ := mulVec_surjective_iff_exists_right_inverse.1 (e ▸ b.equivFun.surjective.comp L.ker.mkQ_surjective)
  refine ⟨n, W, V, hV, fun v => ?_⟩
  rw [e]
  exact b.equivFun.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _)

theorem derivative_matrix (M : Matrix α β R[X]) (N : Matrix β γ R[X]) :
    (M * N).map derivative = M.map derivative * N + M * N.map derivative := by
  ext1 i j; simp [mul_apply, Finset.sum_add_distrib]

theorem descent [CharP k p] (hp : p ≠ 0) {q : k[X]} (hq : q ≠ 0) {A : Matrix β β k[X]} {U : Matrix β (Fin n) k[X]} (hU : q • U.map derivative = A * U)
    (h : ∀ u : Fin n → k[X], U *ᵥ (expand k p ∘ u) = 0 → u = 0) (v) (hv : U *ᵥ v = 0) : v = 0 := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, derivative^[N] (v i) = 0 :=
    (eventually_all.2 fun i => (eventually_gt_atTop (v i).natDegree).mono fun _ => iterate_derivative_eq_zero).exists
  induction N generalizing v with
  | zero => exact funext hN
  | succ N ih =>
    have := ih (fun i => derivative (v i)) (by
      have e : U.map derivative *ᵥ v + U *ᵥ (fun i => derivative (v i)) = 0 := funext fun i => by
        simpa [mulVec, dotProduct, Finset.sum_add_distrib] using congrArg derivative (congrFun hv i)
      replace e := congrArg (q • ·) e
      rw [smul_add, ← smul_mulVec, hU, ← mulVec_mulVec, hv] at e
      simpa [hq] using e) fun i => by rw [← hN i, Function.iterate_succ_apply]
    obtain ⟨u, rfl⟩ : ∃ u : Fin n → k[X], expand k p ∘ u = v := ⟨fun i => contract p (v i), funext fun i => expand_contract p (congrFun this i) hp⟩
    simp [h u hv]

theorem exists_factors [CharP k p] (hp : p ≠ 0) {q : k[X]} (hq : q ≠ 0) {A G : Matrix β β k[X]} (h : q • G.map derivative = A * G) :
    ∃ (n : ℕ) (U : Matrix β (Fin n) k[X]) (W : Matrix (Fin n) β k[X]) (I J : Fin n → β),
      G = U * W.map (expand k p) ∧ (U.submatrix I id).det ≠ 0 ∧ (W.submatrix id J).det ≠ 0 := by
  classical
  let φ : k[X] →+* k[X] := expand k p
  obtain ⟨n, W, V, hV, hW⟩ := exists_split φ (expand_injective (by omega)) G
  have hU : q • (G * V.map φ).map derivative = A * (G * V.map φ) := by
    have : (V.map φ).map derivative = 0 := by ext1; simp [φ, derivative_expand]
    rw [derivative_matrix, this, Matrix.mul_zero, add_zero, ← Matrix.smul_mul, h, Matrix.mul_assoc]
  obtain ⟨I, hI⟩ := exists_minor (G * V.map φ) <| descent hp hq hU fun u hu => by
    have e : φ ∘ (V *ᵥ u) = V.map φ *ᵥ (φ ∘ u) := funext (φ.map_mulVec V u)
    simpa [hV] using (hW (V *ᵥ u)).2 (by rw [e, mulVec_mulVec]; exact hu)
  obtain ⟨J, hJ⟩ := exists_minor Wᵀ fun v e => by simpa [mulVec_transpose, hV] using congr($e ᵥ* V)
  refine ⟨n, G * V.map φ, W, I, J, ?_, hI, by rwa [← det_transpose, transpose_submatrix]⟩
  have (Z : Matrix β β k[X]) (z : W * Z = 0) : G * φ.mapMatrix Z = 0 := by
    ext1 i j
    have := (hW fun i => Z i j).1 (funext fun l => by simpa [mul_apply, mulVec, dotProduct] using congr($z l j))
    simpa [mul_apply, mulVec, dotProduct] using congrFun this i
  specialize this (1 - V * W) (by simp [Matrix.mul_sub, ← Matrix.mul_assoc, hV])
  rwa [map_sub, map_one, mul_sub, mul_one, sub_eq_zero, RingHom.mapMatrix_apply, Matrix.map_mul, ← Matrix.mul_assoc] at this

end PCurvatureTheory.Frob.Stable
