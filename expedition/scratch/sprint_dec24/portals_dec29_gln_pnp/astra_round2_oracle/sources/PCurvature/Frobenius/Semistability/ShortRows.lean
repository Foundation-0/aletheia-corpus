import PCurvature.Frobenius.Semistability.RowTensors

namespace PCurvatureTheory.Frob.Stable
open Polynomial Matrix

variable {k ι κ : Type} [Field k] [Fintype ι] [DecidableEq ι] [Fintype κ] {m b p : ℕ} [CharP k p] {T T' : Framed k ι κ m b} {G : Matrix ι ι k[X]}

theorem minor_mul {R : Type} [CommRing R] {n : ℕ} (f : k[X] →+* R) (U : Matrix ι (Fin n) k[X]) (W : Matrix (Fin n) ι R) (φ : R →+* R) (I J : Fin n → ι) :
    ((U.map f * W.map φ).submatrix I J).det = f (U.submatrix I id).det * φ (W.submatrix id J).det := by
  rw [f.map_det, φ.map_det, ← det_mul]; rfl

theorem exists_row (hp : p ≠ 0) (h : Cartier p T T' G) (hG : G.det = 0) (ss : ∀ n ≤ Fintype.card ι, Semistable T' n (n * ((b + 1) * (2 * b + 1)))) :
    ∃ u ≠ 0, (∀ i, natDegree (u i) ≤ Fintype.card ι * (b * (Fintype.card κ + 1))) ∧ u ᵥ* G = 0 := by
  classical
  obtain ⟨n, U, W, I, J, e, hI, hJ⟩ := exists_factors hp (fun z => by simpa [z] using T.unit) h.horizontal
  have inj : Function.Injective I := fun i j z => by_contra fun ne => hI (det_zero_of_row_eq ne (by ext1; simp [z]))
  have hn : n ≤ Fintype.card ι := by simpa using Fintype.card_le_of_injective I inj
  obtain ⟨i, hi⟩ : ∃ i, ∀ l, I l ≠ i := by
    by_contra! surj
    obtain ⟨v, hv, z⟩ := exists_vecMul_eq_zero_iff.2 hG
    have z' : v ᵥ* U = 0 := eq_zero_of_vecMul_eq_zero (M := (expand k p).mapMatrix (W.submatrix id J))
      (by rwa [← AlgHom.map_det, expand_ne_zero (by omega)]) (by rw [e, ← vecMul_vecMul] at z; exact funext fun l => congrFun z (J l))
    refine hv (Function.Surjective.injective_comp_right surj (eq_zero_of_vecMul_eq_zero hI (funext fun l => ?_)))
    exact (Function.Bijective.sum_comp ⟨inj, surj⟩ fun i => v i * U i l).trans (congrFun z' l)
  choose K hK min using fun a : Option κ => Finset.exists_min_image {I | (U.submatrix I id).det ≠ 0}
    (fun I => ((loc (a.map T.pt) (U.submatrix I id).det).order : ℚ)) ⟨I, by simpa using hI⟩
  let ν (a) : ℚ := (loc (a.map T.pt) (U.submatrix (K a) id).det).order
  obtain ⟨β, sβ, hβ⟩ := exists_orders h
  have pos : (0 : ℚ) < p := by positivity
  have sum := ss n hn (fun J => (W.submatrix id J).det) (fun z => hJ (congrFun z J)) (fun J => by
    have o := ord_det (M := (loc none).mapMatrix (G.submatrix I J)) fun i j => ord_loc_none.2 (h.degree (I i) (J j))
    have : (G.submatrix I J).det = (U.submatrix I id).det * expand k p (W.submatrix id J).det := e ▸ minor_mul (.id _) U W (expand k p).toRingHom I J
    rw [← RingHom.map_det, Finset.sum_neg_distrib, ← Nat.cast_sum, ord_loc_none, this] at o
    by_cases z : (W.submatrix id J).det = 0
    · simp [z]
    rw [natDegree_mul hI ((expand_ne_zero (by omega)).2 z), natDegree_expand] at o
    exact Nat.le_of_mul_le_mul_right (by simpa [mul_assoc] using le_of_add_le_right o) (Nat.pos_of_ne_zero hp))
    (fun a => (n * β a - ν a) / p) fun a J => by
      have o := ord_det (M := (G.map (loc (a.map T.pt)) * (T'.H a).map (stretch p)).submatrix (K a) J) fun i j => hβ a (K a i) (J j)
      rw [e, Matrix.map_mul, show (W.map (expand k p)).map (loc (a.map T.pt)) = (W.map (loc (a.map T'.pt))).map (stretch p) from
        Matrix.ext fun _ _ => loc_cartier hp h a _, Matrix.mul_assoc, ← Matrix.map_mul, minor_mul, ← minors_tensor] at o
      simp only [RingHom.map_det (loc (a.map T'.pt))]
      refine ord_cancel hp ((map_ne_zero_iff _ (loc_injective (a.map T.pt))).2 (Finset.mem_filter.1 (hK a)).2) (o.mono (le_of_eq ?_))
      simp [ν, mul_sub, mul_div_cancel₀ _ pos.ne', Finset.mul_sum]; ring
  rw [← Finset.sum_div, div_le_iff₀ pos, Finset.sum_sub_distrib, ← Finset.mul_sum, sβ] at sum
  obtain ⟨v, hv, z, mem⟩ := exists_relation U hI hi
  obtain ⟨Z, hZ, fac⟩ := exists_factor T.apart ν
  choose u hu deg using fun j => fac (v j) fun a => by
    refine AddSubgroup.closure_induction ?_ (by simp [Ord.zero]) (fun _ _ _ _ x y => by simpa using x.add y)
      (fun _ _ x => by simpa using x.neg) (p := fun P _ => Ord (ν a) (loc (a.map T.pt) P)) (mem j)
    rintro _ ⟨I, rfl⟩
    by_cases z : (U.submatrix I id).det = 0
    · simp [z, Ord.zero]
    · exact (Ord.order _).mono (min a I (by simpa using z))
  refine ⟨u, fun z => hv (by simp [hu, z]), fun j => ?_, ?_⟩
  · by_cases z : u j = 0
    · simp [z]
    refine le_trans ?_ (Nat.mul_le_mul_right _ hn)
    rw [← Nat.cast_le (α := ℚ)]; push_cast; linarith [deg j z]
  · rw [show v = Z • u from funext hu, smul_vecMul, smul_eq_zero_iff_right hZ] at z
    rw [e, ← vecMul_vecMul, z, zero_vecMul]

end PCurvatureTheory.Frob.Stable
