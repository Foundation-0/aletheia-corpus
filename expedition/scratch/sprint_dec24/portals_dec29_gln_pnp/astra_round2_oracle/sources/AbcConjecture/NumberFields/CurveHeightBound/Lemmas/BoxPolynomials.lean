import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.IrreducibilityStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial

section Ring
variable {R : Type} [CommRing R]

lemma coeffAt_add (P Q : R[X][X]) (e : ℕ × ℕ) : coeffAt (P + Q) e = coeffAt P e + coeffAt Q e := by
  simp [coeffAt]

lemma coeffAt_neg (P : R[X][X]) (e : ℕ × ℕ) : coeffAt (-P) e = -coeffAt P e := by
  simp [coeffAt]

lemma coeffAt_zero (e : ℕ × ℕ) : coeffAt (0 : R[X][X]) e = 0 := by
  simp [coeffAt]

lemma coeffAt_sum {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    coeffAt (∑ i ∈ s, f i) e = ∑ i ∈ s, coeffAt (f i) e := by
  simp [coeffAt]

lemma coeffAt_C_mul (c : R) (P : R[X][X]) (e : ℕ × ℕ) : coeffAt (C (C c) * P) e = c * coeffAt P e := by
  simp [coeffAt, coeff_C_mul]

lemma coeffAt_monoAt (e f : ℕ × ℕ) : coeffAt (monoAt e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨f1, f2⟩ := f
  simp only [coeffAt, monoAt, coeff_monomial, Prod.mk.injEq]
  by_cases h1 : e1 = f1 <;> by_cases h2 : e2 = f2 <;> simp [h1, h2, coeff_monomial]

lemma boxPt_injective (A T : ℕ) : Function.Injective (boxPt A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [boxPt, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

private lemma boxPt_le (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : (boxPt A T k).1 ≤ A ∧ (boxPt A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2, Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

lemma exists_boxPt {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) : ∃ k, boxPt A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩), by simp [boxPt]⟩

def boxPoly (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * monoAt (boxPt A T k)

lemma coeffAt_boxPoly (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    coeffAt (boxPoly A T v) e = ∑ k, if boxPt A T k = e then v k else 0 := by
  simp only [boxPoly, coeffAt_sum, coeffAt_C_mul, coeffAt_monoAt, mul_ite, mul_one, mul_zero]

lemma coeffAt_boxPoly_boxPt (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (k : Fin ((A + 1) * (T + 1))) :
    coeffAt (boxPoly A T v) (boxPt A T k) = v k := by
  rw [coeffAt_boxPoly, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(boxPt_injective A T).ne hl]
  · simp

lemma coeffAt_boxPoly_of_not {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R) {e : ℕ × ℕ}
    (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) : coeffAt (boxPoly A T v) e = 0 := by
  rw [coeffAt_boxPoly]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  rw [← hk]
  exact boxPt_le A T k

lemma degBox_iff {A T : ℕ} {P : R[X][X]} :
    DegBox A T P ↔ ∀ e : ℕ × ℕ, coeffAt P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h1, h2⟩ e he
    refine ⟨?_, ?_⟩
    · by_contra h
      exact he (by simp [coeffAt, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 (not_le.mp h))])
    · by_contra h
      exact he (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h2 e.1) (not_le.mp h)))
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      rw [coeff_zero]
      by_contra hc
      exact absurd (h (i, j) hc).1 (not_le.mpr hi)
    · by_contra hc
      exact absurd (h (i, j) hc).2 (not_le.mpr hj)

lemma degBox_boxPoly (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : DegBox A T (boxPoly A T v) :=
  degBox_iff.mpr fun _ he => by_contra fun h => he (coeffAt_boxPoly_of_not v h)

lemma boxPoly_coeffAt {A T : ℕ} {P : R[X][X]} (hP : DegBox A T P) :
    boxPoly A T (fun k => coeffAt P (boxPt A T k)) = P := by
  ext i j
  change coeffAt _ (i, j) = coeffAt P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := exists_boxPt (e := (i, j)) h.1 h.2
    rw [← hk, coeffAt_boxPoly_boxPt]
  · rw [coeffAt_boxPoly_of_not _ h]
    by_contra hc
    exact h (degBox_iff.mp hP (i, j) (Ne.symm hc))

lemma eq_zero_of_coeffAt_boxPt {A T : ℕ} {P : R[X][X]} (hP : DegBox A T P)
    (h : ∀ k, coeffAt P (boxPt A T k) = 0) : P = 0 := by
  rw [← boxPoly_coeffAt hP]
  simp [h, boxPoly]

private lemma DegBox.mono {A T A' T' : ℕ} {P : R[X][X]} (h : DegBox A T P) (hA : A ≤ A') (hT : T ≤ T') :
    DegBox A' T' P :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

lemma degBox_zero {A T : ℕ} : DegBox A T (0 : R[X][X]) :=
  ⟨by simp, fun i => by simp⟩

lemma DegBox.C_mul {A T : ℕ} {P : R[X][X]} (c : R) (hP : DegBox A T P) : DegBox A T (C (C c) * P) :=
  degBox_iff.mpr fun e he => degBox_iff.mp hP e (by rw [coeffAt_C_mul] at he; exact right_ne_zero_of_mul he)

private lemma DegBox.add {A T : ℕ} {P Q : R[X][X]} (hP : DegBox A T P) (hQ : DegBox A T Q) : DegBox A T (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i => by
    rw [coeff_add]; exact natDegree_add_le_of_degree_le (hP.2 i) (hQ.2 i)⟩

private lemma DegBox.neg {A T : ℕ} {P : R[X][X]} (hP : DegBox A T P) : DegBox A T (-P) :=
  ⟨(natDegree_neg P).le.trans hP.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hP.2 i⟩

private lemma DegBox.sub {A T : ℕ} {P Q : R[X][X]} (hP : DegBox A T P) (hQ : DegBox A T Q) : DegBox A T (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

private lemma DegBox.mul {A T A' T' : ℕ} {P Q : R[X][X]} (hP : DegBox A T P) (hQ : DegBox A' T' Q) :
    DegBox (A + A') (T + T') (P * Q) :=
  ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i => by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hP.2 _) (hQ.2 _))⟩

private lemma DegBox.derivative {A T : ℕ} {P : R[X][X]} (hP : DegBox A T P) : DegBox (A - 1) T (derivative P) := by
  refine ⟨(natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP.1 1), fun i => ?_⟩
  have hc : ((i : R[X]) + 1) = C ((i : R) + 1) := by simp
  rw [coeff_derivative, hc]
  exact (natDegree_mul_C_le _ _).trans (hP.2 _)

private lemma coeff_innerDerivative_ring (u : R[X][X]) (j : ℕ) : (dTR u).coeff j = derivative (u.coeff j) := by
  simp only [dTR, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hj
    simp only [mem_support_iff, not_not] at hj
    simp [hj]

private lemma DegBox.dTR {A T : ℕ} {P : R[X][X]} (hP : DegBox A T P) : DegBox A T (dTR P) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [coeff_innerDerivative_ring, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP.1 hj), derivative_zero]
  · rw [coeff_innerDerivative_ring]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hP.2 i))

lemma innerDerivative_add (P Q : R[X][X]) : dTR (P + Q) = dTR P + dTR Q := by
  ext1 j; simp [coeff_innerDerivative_ring]

lemma innerDerivative_C_mul (c : R) (P : R[X][X]) : dTR (C (C c) * P) = C (C c) * dTR P := by
  ext1 j; simp [coeff_innerDerivative_ring, coeff_C_mul]

lemma ruppertMap_add (G P Q : R[X][X]) : ruppertMap G (P + Q) = ruppertMap G P + ruppertMap G Q := by
  simp only [ruppertMap, dZeroR, innerDerivative_add, derivative_add]; ring

lemma ruppertMap_C_mul (G : R[X][X]) (c : R) (P : R[X][X]) :
    ruppertMap G (C (C c) * P) = C (C c) * ruppertMap G P := by
  simp only [ruppertMap, dZeroR, innerDerivative_C_mul, derivative_C_mul]; ring

lemma ruppertMap_sum (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R) (m : ι → R[X][X]) :
    ruppertMap G (∑ k ∈ s, C (C (v k)) * m k) = ∑ k ∈ s, C (C (v k)) * ruppertMap G (m k) := by
  classical
  refine Finset.induction_on s (by simp [ruppertMap, dZeroR, dTR]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, ruppertMap_add, ruppertMap_C_mul, ih]

lemma ruppertMap_self (G : R[X][X]) : ruppertMap G (derivative G) = 0 := by
  simp [ruppertMap]

lemma coeffAt_map {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    coeffAt (P.map (mapRingHom φ)) e = φ (coeffAt P e) := by
  simp [coeffAt, coeff_map]

lemma innerDerivative_map {K : Type} [CommRing K] (φ : R →+* K) (u : R[X][X]) :
    (dTR u).map (mapRingHom φ) = dTR (u.map (mapRingHom φ)) := by
  ext1 j
  simp [coeff_innerDerivative_ring, coeff_map, derivative_map]

lemma ruppertMap_map {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (ruppertMap G u).map (mapRingHom φ) = ruppertMap (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp only [ruppertMap, dZeroR, Polynomial.map_sub, Polynomial.map_mul, innerDerivative_map, ← derivative_map]

lemma monoAt_map {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (monoAt e : R[X][X]).map (mapRingHom φ) = monoAt e := by
  simp [monoAt]

lemma map_addCases {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ} (f₁ : Fin m → R[X][X])
    (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ) c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

lemma ruppertMat_map {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (ruppertMat a N G).map φ = ruppertMat a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, ruppertMat]
  rw [← coeffAt_map]
  erw [map_addCases]
  simp only [ruppertMap_map, monoAt_map, Polynomial.map_neg, Polynomial.map_mul]

lemma sylvesterMat_map {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (sylvesterMat a N G).map φ = sylvesterMat a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, sylvesterMat]
  rw [← coeffAt_map]
  erw [map_addCases]
  simp only [monoAt_map, Polynomial.map_mul, derivative_map]

def pairVec (A T A' T' : ℕ) (u w : R[X][X]) : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => coeffAt u (boxPt A T k)) (fun k => coeffAt w (boxPt A' T' k))

def pairFst (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) : R[X][X] :=
  boxPoly A T fun k => v (Fin.castAdd _ k)

def pairSnd (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) : R[X][X] :=
  boxPoly A' T' fun k => v (Fin.natAdd _ k)

section Pair
variable {A T A' T' : ℕ}

lemma pairFst_pairVec {u : R[X][X]} (w : R[X][X]) (hu : DegBox A T u) :
    pairFst A T A' T' (pairVec A T A' T' u w) = u := by
  simp only [pairFst, pairVec, Fin.addCases_left]
  exact boxPoly_coeffAt hu

lemma pairSnd_pairVec (u : R[X][X]) {w : R[X][X]} (hw : DegBox A' T' w) :
    pairSnd A T A' T' (pairVec A T A' T' u w) = w := by
  simp only [pairSnd, pairVec, Fin.addCases_right]
  exact boxPoly_coeffAt hw

lemma pairVec_pairFst_pairSnd (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    pairVec A T A' T' (pairFst A T A' T' v) (pairSnd A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [pairVec, pairFst, pairSnd, coeffAt_boxPoly_boxPt]

lemma smul_pairVec (c : R) (u w : R[X][X]) :
    c • pairVec A T A' T' u w = pairVec A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [pairVec, coeffAt_C_mul]

lemma pairVec_zero : pairVec A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [pairVec, coeffAt_zero]

lemma pairVec_inj {u w u' w' : R[X][X]} (hu : DegBox A T u) (hw : DegBox A' T' w) (hu' : DegBox A T u')
    (hw' : DegBox A' T' w') (h : pairVec A T A' T' u w = pairVec A T A' T' u' w') : u = u' ∧ w = w' :=
  ⟨by rw [← pairFst_pairVec w hu, h, pairFst_pairVec w' hu'],
    by rw [← pairSnd_pairVec u hw, h, pairSnd_pairVec u' hw']⟩

lemma degBox_pairFst (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    DegBox A T (pairFst A T A' T' v) :=
  degBox_boxPoly _ _ _

lemma degBox_pairSnd (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    DegBox A' T' (pairSnd A T A' T' v) :=
  degBox_boxPoly _ _ _

end Pair

lemma ruppertMat_mulVec (a N : ℕ) (G : R[X][X]) (v : Fin (ruppertCols a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (ruppertMat a N G).mulVec v o = coeffAt (ruppertMap G (pairFst (N - 1) (a * N) (2 * N) (2 * a * N) v) -
      G * pairSnd (N - 1) (a * N) (2 * N) (2 * a * N) v) (boxPt (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)), ruppertMat a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [ruppertMat, Fin.addCases_left, Fin.addCases_right, pairFst, pairSnd, boxPoly, ruppertMap_sum,
    Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, coeffAt_add, coeffAt_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · rw [coeffAt_C_mul, mul_comm]
  · rw [mul_left_comm G, coeffAt_neg, coeffAt_neg, coeffAt_C_mul]
    ring

lemma sylvesterMat_mulVec (a N : ℕ) (G : R[X][X]) (v : Fin (sylvesterCols a N) → R)
    (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (sylvesterMat a N G).mulVec v o = coeffAt (pairFst (N - 1) (a * N) (N - 1) (a * N) v * G +
      pairSnd (N - 1) (a * N) (N - 1) (a * N) v * derivative G) (boxPt (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)), sylvesterMat a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [sylvesterMat, Fin.addCases_left, Fin.addCases_right, pairFst, pairSnd, boxPoly, Finset.sum_mul,
    mul_assoc, coeffAt_add, coeffAt_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [coeffAt_C_mul, mul_comm]

end Ring

section Field
variable {K : Type} [Field K]

lemma ruppertEq_iff (G u w : K[X][X]) : RuppertEq G u w ↔ ruppertMap G u = G * w := Iff.rfl

variable {a N : ℕ} {G : K[X][X]}

lemma degBox_ruppert (hG : DegBox N (a * N) G) {u w : K[X][X]} (hu : DegBox (N - 1) (a * N) u)
    (hw : DegBox (2 * N) (2 * a * N) w) : DegBox (3 * N) (3 * a * N) (ruppertMap G u - G * w) := by
  have hg := hG.derivative
  have hGt := hG.dTR
  have hgt := hg.dTR
  have hdu : DegBox (2 * N) (2 * a * N) (dZeroR G u) :=
    ((hg.mul hu.dTR).mono (by omega) (le_of_eq (by ring))).sub
      ((hGt.mul hu.derivative).mono (by omega) (le_of_eq (by ring)))
  have hdg : DegBox (2 * N) (2 * a * N) (dZeroR G (derivative G)) :=
    ((hg.mul hgt).mono (by omega) (le_of_eq (by ring))).sub
      ((hGt.mul hg.derivative).mono (by omega) (le_of_eq (by ring)))
  exact (((hg.mul hdu).mono (by omega) (le_of_eq (by ring))).sub
    ((hu.mul hdg).mono (by omega) (le_of_eq (by ring)))).sub ((hG.mul hw).mono (by omega) (le_of_eq (by ring)))

lemma degBox_sylvester (hG : DegBox N (a * N) G) {x y : K[X][X]} (hx : DegBox (N - 1) (a * N) x)
    (hy : DegBox (N - 1) (a * N) y) : DegBox (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (le_of_eq (by ring))).add
    ((hy.mul hG.derivative).mono (by omega) (le_of_eq (by ring)))

lemma ruppertMat_mulVec_eq_zero (hG : DegBox N (a * N) G) (v : Fin (ruppertCols a N) → K) :
    (ruppertMat a N G).mulVec v = 0 ↔ RuppertEq G (pairFst (N - 1) (a * N) (2 * N) (2 * a * N) v)
      (pairSnd (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  rw [ruppertEq_iff]
  constructor
  · intro h
    rw [← sub_eq_zero]
    have hu := degBox_pairFst (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
    have hw := degBox_pairSnd (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
    have hP := degBox_ruppert hG hu hw
    refine eq_zero_of_coeffAt_boxPt hP fun o => ?_
    rw [← ruppertMat_mulVec, h, Pi.zero_apply]
  · intro h
    funext o
    rw [ruppertMat_mulVec, sub_eq_zero.mpr h, coeffAt_zero, Pi.zero_apply]

lemma sylvesterMat_mulVec_eq_zero (hG : DegBox N (a * N) G) (v : Fin (sylvesterCols a N) → K) :
    (sylvesterMat a N G).mulVec v = 0 ↔ pairFst (N - 1) (a * N) (N - 1) (a * N) v * G +
      pairSnd (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  constructor
  · intro h
    refine eq_zero_of_coeffAt_boxPt (degBox_sylvester hG (degBox_pairFst (A' := N - 1) (T' := a * N) v)
      (degBox_pairSnd (A := N - 1) (T := a * N) v)) fun o => ?_
    rw [← sylvesterMat_mulVec, h, Pi.zero_apply]
  · intro h
    funext o
    rw [sylvesterMat_mulVec, h, coeffAt_zero, Pi.zero_apply]

lemma rank_add_finrank_ker {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

lemma two_le_finrank_of_mem {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : Submodule K V)
    {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hli : LinearIndependent K ![x, y]) : 2 ≤ Module.finrank K p := by
  have hsp : Submodule.span K (Set.range ![x, y]) ≤ p := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have h := Submodule.finrank_mono hsp
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

lemma one_le_finrank_of_mem {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : Submodule K V)
    {x : V} (hx : x ∈ p) (h0 : x ≠ 0) : 1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end Field

theorem irrBox : IrrBox := by
  intro a N R _ G K _ φ hN hG
  rw [ruppertMat_map, sylvesterMat_map]
  have : FiniteDimensional K (Fin (ruppertCols a N) → K) := inferInstance
  have : FiniteDimensional K (Fin (sylvesterCols a N) → K) := inferInstance
  have kerR : ∀ v, v ∈ LinearMap.ker (ruppertMat a N (G.map (mapRingHom φ))).mulVecLin ↔
      RuppertEq (G.map (mapRingHom φ)) (pairFst (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (pairSnd (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ruppertMat_mulVec_eq_zero hG]
  have kerS : ∀ v, v ∈ LinearMap.ker (sylvesterMat a N (G.map (mapRingHom φ))).mulVecLin ↔
      pairFst (N - 1) (a * N) (N - 1) (a * N) v * G.map (mapRingHom φ) +
        pairSnd (N - 1) (a * N) (N - 1) (a * N) v * derivative (G.map (mapRingHom φ)) = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, sylvesterMat_mulVec_eq_zero hG]
  have rnR : (ruppertMat a N (G.map (mapRingHom φ))).rank +
      Module.finrank K (LinearMap.ker (ruppertMat a N (G.map (mapRingHom φ))).mulVecLin) = ruppertCols a N :=
    rank_add_finrank_ker _
  have rnS : (sylvesterMat a N (G.map (mapRingHom φ))).rank +
      Module.finrank K (LinearMap.ker (sylvesterMat a N (G.map (mapRingHom φ))).mulVecLin) = sylvesterCols a N :=
    rank_add_finrank_ker _
  have hg : DegBox (N - 1) (a * N) (derivative (G.map (mapRingHom φ))) := hG.derivative
  have hg0 : (pairVec (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 :
      Fin (ruppertCols a N) → K) ∈ LinearMap.ker (ruppertMat a N (G.map (mapRingHom φ))).mulVecLin := by
    refine (kerR _).mpr ?_
    rw [pairFst_pairVec _ hg, pairSnd_pairVec _ degBox_zero, ruppertEq_iff, ruppertMap_self, mul_zero]
  refine ⟨fun H => ?_, fun hd u w hu hw hR hne => ?_, fun H => ?_, fun x y hx hy hxy hne => ?_⟩
  · have hle : LinearMap.ker (ruppertMat a N (G.map (mapRingHom φ))).mulVecLin ≤
        Submodule.span K {(pairVec (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 :
          Fin (ruppertCols a N) → K)} := by
      intro v hv
      rw [kerR] at hv
      obtain ⟨hw0, c, hc⟩ := H _ _ (degBox_pairFst (A' := 2 * N) (T' := 2 * a * N) v)
        (degBox_pairSnd (A := N - 1) (T := a * N) v) hv
      refine (Submodule.mem_span_singleton (R := K) (M := Fin (ruppertCols a N) → K)).mpr ⟨c, ?_⟩
      have e := pairVec_pairFst_pairSnd (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← smul_pairVec] at e
      exact e
    have hfin : Module.Finite K (Submodule.span K {(pairVec (N - 1) (a * N) (2 * N) (2 * a * N)
        (derivative (G.map (mapRingHom φ))) 0 : Fin (ruppertCols a N) → K)}) :=
      FiniteDimensional.finiteDimensional_submodule _
    have h1 := (@Submodule.finrank_mono _ _ _ _ _ _ _ _ hfin hle).trans (finrank_span_le_card _)
    rw [Set.toFinset_singleton, Finset.card_singleton] at h1
    have h1' : Module.finrank K (LinearMap.ker (ruppertMat a N (G.map (mapRingHom φ))).mulVecLin) ≤ 1 := h1
    omega
  · have h1 : (pairVec (N - 1) (a * N) (2 * N) (2 * a * N) u w : Fin (ruppertCols a N) → K) ∈
        LinearMap.ker (ruppertMat a N (G.map (mapRingHom φ))).mulVecLin := by
      refine (kerR _).mpr ?_
      rw [pairFst_pairVec _ hu, pairSnd_pairVec _ hw]
      exact hR
    have hli : LinearIndependent K ![(pairVec (N - 1) (a * N) (2 * N) (2 * a * N) u w : Fin (ruppertCols a N) → K),
        pairVec (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0] := by
      refine linearIndependent_fin2.mpr ⟨?_, fun c hc => ?_⟩
      · intro h0
        exact hd (pairVec_inj hg degBox_zero degBox_zero degBox_zero (h0.trans pairVec_zero.symm)).1
      · change c • pairVec (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 =
          pairVec (N - 1) (a * N) (2 * N) (2 * a * N) u w at hc
        rw [smul_pairVec, mul_zero] at hc
        have huw := pairVec_inj (hg.C_mul c) degBox_zero hu hw hc
        rcases hne with h | h
        · exact h huw.2.symm
        · exact h c huw.1.symm
    have h2 := two_le_finrank_of_mem (V := Fin (ruppertCols a N) → K) _ h1 hg0 hli
    have h2' : 2 ≤ Module.finrank K (LinearMap.ker (ruppertMat a N (G.map (mapRingHom φ))).mulVecLin) := h2
    omega
  · have hbot : LinearMap.ker (sylvesterMat a N (G.map (mapRingHom φ))).mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [kerS] at hv
      obtain ⟨hx0, hy0⟩ := H _ _ (degBox_pairFst (A' := N - 1) (T' := a * N) v)
        (degBox_pairSnd (A := N - 1) (T := a * N) v) hv
      have hv' := pairVec_pairFst_pairSnd (A := N - 1) (T := a * N) (A' := N - 1) (T' := a * N) v
      rw [hx0, hy0, pairVec_zero] at hv'
      exact (Submodule.mem_bot K).mpr hv'.symm
    rw [hbot, finrank_bot] at rnS
    omega
  · have hv : (pairVec (N - 1) (a * N) (N - 1) (a * N) x y : Fin (sylvesterCols a N) → K) ∈
        LinearMap.ker (sylvesterMat a N (G.map (mapRingHom φ))).mulVecLin := by
      refine (kerS _).mpr ?_
      rw [pairFst_pairVec _ hx, pairSnd_pairVec _ hy]
      exact hxy
    have hv0 : (pairVec (N - 1) (a * N) (N - 1) (a * N) x y : Fin (sylvesterCols a N) → K) ≠ 0 := by
      intro h0
      have hxy0 := pairVec_inj hx hy degBox_zero degBox_zero (h0.trans pairVec_zero.symm)
      rcases hne with h | h
      · exact h hxy0.1
      · exact h hxy0.2
    have h1 := one_le_finrank_of_mem (V := Fin (sylvesterCols a N) → K) _ hv hv0
    have h1' : 1 ≤ Module.finrank K (LinearMap.ker (sylvesterMat a N (G.map (mapRingHom φ))).mulVecLin) := h1
    omega

end AbcNumberFields.D
