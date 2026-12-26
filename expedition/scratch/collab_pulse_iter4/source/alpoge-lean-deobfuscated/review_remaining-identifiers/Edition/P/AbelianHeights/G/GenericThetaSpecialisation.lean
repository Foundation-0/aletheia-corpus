/- Reading edition
Homogenize theta polynomials and specialize their coordinates to theta
quotients at generic points. Use linear independence of the evaluations to
force the coefficients of a relation to vanish and obtain linear disjointness.
-/

module
public import P.AbelianHeights.G.GenericPointsForThetaValues
public import P.AbelianHeights.M.MultiGradedHomogenizationProof

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open MvPolynomial Filter Topology

namespace ForGenericSequence

variable [Algebra AlgebraicNumbers3 ℂ] {g M : ℕ} {hM : 0 < M} {τ : Matrix (Fin g) (Fin g) ℂ} {E : Type} [Field E]
  [Algebra AlgebraicNumbers3 E] {x : ThetaCharacteristic g M → E} {J : Type} {z : J → Fin g → ℂ}

def homogenizeThetaPolynomial (hM : 0 < M) (D : ℕ) (P : MvPolynomial (ThetaCharacteristic g M) AlgebraicNumbers3) :
    MvPolynomial (ThetaCharacteristic g M) AlgebraicNumbers3 :=
  homogenizeByGroups (fun _ => ()) (fun _ : Unit => zeroCharacteristic hM) (fun _ => D) P

theorem homogenize_spec {K : Type} [Field K] [Algebra AlgebraicNumbers3 K] (D : ℕ) (P : MvPolynomial (ThetaCharacteristic g M) AlgebraicNumbers3)
    (hD : P.totalDegree ≤ D) :
    (∀ y : ThetaCharacteristic g M → K, y (zeroCharacteristic hM) ≠ 0 → aeval y (homogenizeThetaPolynomial hM D P) =
      y (zeroCharacteristic hM) ^ D * aeval (fun c => y c / y (zeroCharacteristic hM)) P) ∧
    (homogenizeThetaPolynomial hM D P).IsHomogeneous D := by
  obtain ⟨h1, -, h3⟩ := homogenization_properties_hold (ThetaCharacteristic g M) Unit AlgebraicNumbers3 K (fun _ => ())
    (fun _ => zeroCharacteristic hM) (fun _ => D) P (fun _ => rfl)
    (fun m hm _ => (group_degree_le_total_degree _ _ hm).trans hD)
  refine ⟨fun y hy => ?_, ?_⟩
  · have := h1 y fun _ => hy
    simp only [Finset.univ_unique, Finset.prod_singleton] at this
    exact this
  · have := h3
    simp only [Finset.univ_unique, Finset.sum_singleton] at this
    exact this

theorem aeval_pull_eq_zero_iff (hx : isThetaGenericPoint τ hM x) (hz : isThetaGeneric M τ z)
    (h0 : ∀ j, thetaSeries M τ (z j) (zeroCharacteristic hM) ≠ 0) (j : J)
    (P : MvPolynomial (ThetaCharacteristic g M) AlgebraicNumbers3) :
    aeval x P = 0 ↔ aeval (thetaRatio2 hM τ (z j)) P = 0 := by
  obtain ⟨hE, -⟩ := homogenize_spec (hM := hM) (K := E) _ P le_rfl
  obtain ⟨hC, hhom⟩ := homogenize_spec (hM := hM) (K := ℂ) _ P le_rfl
  have hx1 : aeval x (homogenizeThetaPolynomial hM P.totalDegree P) = aeval x P := by
    rw [hE x (by rw [hx.2.1]; exact one_ne_zero)]
    simp [hx.2.1]
  have hrel := hx.2.2 _ _ hhom
  rw [mem_theta_relations_iff, hx1] at hrel
  have hCSpec := hC (fun c => thetaSeries M τ (z j) c) (h0 j)
  constructor
  · intro h
    have := hrel.1 h (z j)
    rw [hCSpec] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (h0 j))
  · intro h
    refine hrel.2 fun w => ?_
    rcases hz (rename (fun c => (j, c)) (homogenizeThetaPolynomial hM P.totalDegree P)) with h' | h'
    · simpa [aeval_rename, Function.comp_def, thetaCoordinates2] using h' fun _ => w
    · exfalso
      apply h'
      simp only [aeval_rename, Function.comp_def, thetaCoordinates2]
      rw [hCSpec]
      exact mul_eq_zero_of_right _ h

theorem exists_eval_alg_hom (hx : isThetaGenericPoint τ hM x) (hz : isThetaGeneric M τ z)
    (h0 : ∀ j, thetaSeries M τ (z j) (zeroCharacteristic hM) ≠ 0) (j : J) :
    ∃ ev : E →ₐ[AlgebraicNumbers3] ℂ, ∀ P : MvPolynomial (ThetaCharacteristic g M) AlgebraicNumbers3, ev (aeval x P) = aeval (thetaRatio2 hM τ (z j)) P :=
  exists_eval_hom_of_same_kernel x hx.1 _ (aeval_pull_eq_zero_iff hx hz h0 j)

theorem isValue_of_eval_eq_theta (hx : isThetaGenericPoint τ hM x) {w : Fin g → ℂ}
    (hw : thetaSeries M τ w (zeroCharacteristic hM) ≠ 0) {ev : E →ₐ[AlgebraicNumbers3] ℂ}
    (hEvalThetaRatio : ∀ P : MvPolynomial (ThetaCharacteristic g M) AlgebraicNumbers3, ev (aeval x P) = aeval (thetaRatio2 hM τ w) P) : IsScaledThetaEvaluation τ x w ev := by
  unfold IsScaledThetaEvaluation isScaledEmbedding
  refine ⟨thetaSeries M τ w (zeroCharacteristic hM), funext fun c => ?_⟩
  have := hEvalThetaRatio (X c)
  rw [aeval_X, aeval_X] at this
  show _ = thetaSeries M τ w (zeroCharacteristic hM) * ev (x c)
  rw [this, thetaRatio2]
  field_simp

theorem theta_coeffs_vanish_of_linIndep (hx : isThetaGenericPoint τ hM x) (hτ : IsAlgebraicPeriod τ)
    (hNonzero : ∀ w, thetaSeries M τ w ≠ 0) (hDense2 : DenseRange (remaining_condition τ))
    (hd : ∀ c : ThetaCharacteristic g M, Differentiable ℂ fun w => thetaSeries M τ w c)
    [Fintype J] [DecidableEq J] (hz : isThetaGeneric M τ z)
    (h0 : ∀ j, thetaSeries M τ (z j) (zeroCharacteristic hM) ≠ 0) (j : J) {n : ℕ}
    (A : Fin n → MvPolynomial {p : J × ThetaCharacteristic g M // p.1 ≠ j} AlgebraicNumbers3)
    (P : Fin n → MvPolynomial (ThetaCharacteristic g M) AlgebraicNumbers3) (hP : LinearIndependent AlgebraicNumbers3 fun i => aeval x (P i))
    (hsum : ∑ i, aeval (fun p : {p : J × ThetaCharacteristic g M // p.1 ≠ j} => thetaRatio2 hM τ (z p.1.1) p.1.2) (A i) *
      aeval (thetaRatio2 hM τ (z j)) (P i) = 0) (i : Fin n) :
    aeval (fun p : {p : J × ThetaCharacteristic g M // p.1 ≠ j} => thetaRatio2 hM τ (z p.1.1) p.1.2) (A i) = 0 := by
  set c0 := zeroCharacteristic (g := g) hM with hc0
  set D := ∑ k, (P k).totalDegree
  set D' := ∑ k, (A k).totalDegree
  let dropFst : {p : J × ThetaCharacteristic g M // p.1 ≠ j} → {b : J // b ≠ j} := fun p => ⟨p.1.1, p.2⟩
  let addConst : {b : J // b ≠ j} → {p : J × ThetaCharacteristic g M // p.1 ≠ j} := fun b => ⟨(b.1, c0), b.2⟩
  let transformedPolys : Fin n → MvPolynomial (ThetaCharacteristic g M) AlgebraicNumbers3 := fun k => homogenizeThetaPolynomial hM D (P k)
  let restrictedPolys : Fin n → MvPolynomial {p : J × ThetaCharacteristic g M // p.1 ≠ j} AlgebraicNumbers3 :=
    fun k => homogenizeByGroups dropFst addConst (fun _ => D') (A k)
  have hDegLe : ∀ k, (P k).totalDegree ≤ D := fun k =>
    Finset.single_le_sum (f := fun k => (P k).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hDA : ∀ k, ∀ m ∈ (A k).support, ∀ b, groupDegree dropFst b m ≤ D' := fun k m hm b =>
    (group_degree_le_total_degree dropFst b hm).trans
      (Finset.single_le_sum (f := fun k => (A k).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
  have hA := fun k => homogenization_properties_hold _ _ AlgebraicNumbers3 ℂ dropFst addConst (fun _ => D') (A k) (fun _ => rfl) (hDA k)
  have hEvalEq : ∀ k, aeval (fun p : {p : J × ThetaCharacteristic g M // p.1 ≠ j} => thetaSeries M τ (z p.1.1) p.1.2) (restrictedPolys k) =
      (∏ b : {b : J // b ≠ j}, thetaSeries M τ (z b.1) c0 ^ D') *
        aeval (fun p : {p : J × ThetaCharacteristic g M // p.1 ≠ j} => thetaRatio2 hM τ (z p.1.1) p.1.2) (A k) :=
    fun k => (hA k).1 _ fun b => h0 b.1
  have hRestrict : ∀ k (w : Fin g → ℂ), thetaSeries M τ w c0 ≠ 0 →
      aeval (fun c => thetaSeries M τ w c) (transformedPolys k) = thetaSeries M τ w c0 ^ D * aeval (thetaRatio2 hM τ w) (P k) :=
    fun k w hw => (homogenize_spec (K := ℂ) D (P k) (hDegLe k)).1 _ hw
  have hPx : ∀ k, aeval x (transformedPolys k) = aeval x (P k) := fun k => by
    rw [(homogenize_spec (K := E) D (P k) (hDegLe k)).1 x (by rw [hx.2.1]; exact one_ne_zero)]
    simp [hx.2.1]
  have hHomog : ∀ k, (transformedPolys k).IsHomogeneous D := fun k => (homogenize_spec (K := ℂ) D (P k) (hDegLe k)).2
  let G : MvPolynomial (J × ThetaCharacteristic g M) AlgebraicNumbers3 :=
    ∑ k, rename Subtype.val (restrictedPolys k) * rename (fun c => (j, c)) (transformedPolys k)
  have hGEval : ∀ w : J → Fin g → ℂ, aeval (thetaCoordinates2 M τ w) G = ∑ k,
      aeval (fun p : {p : J × ThetaCharacteristic g M // p.1 ≠ j} => thetaSeries M τ (w p.1.1) p.1.2) (restrictedPolys k) *
        aeval (fun c => thetaSeries M τ (w j) c) (transformedPolys k) := fun w => by
    simp only [G, map_sum, map_mul, aeval_rename]
    rfl
  have hG : ∀ w, aeval (thetaCoordinates2 M τ w) G = 0 := by
    refine (hz G).resolve_right (not_not.2 ?_)
    rw [hGEval]
    have : ∀ k, aeval (fun p : {p : J × ThetaCharacteristic g M // p.1 ≠ j} => thetaSeries M τ (z p.1.1) p.1.2) (restrictedPolys k) *
        aeval (fun c => thetaSeries M τ (z j) c) (transformedPolys k) =
        ((∏ b : {b : J // b ≠ j}, thetaSeries M τ (z b.1) c0 ^ D') * thetaSeries M τ (z j) c0 ^ D) *
          (aeval (fun p : {p : J × ThetaCharacteristic g M // p.1 ≠ j} => thetaRatio2 hM τ (z p.1.1) p.1.2) (A k) *
            aeval (thetaRatio2 hM τ (z j)) (P k)) := fun k => by
      rw [hEvalEq k, hRestrict k (z j) (h0 j)]
      ring
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum, hsum, mul_zero]
  have hCoeffRel : ∀ q : {b : J // b ≠ j} → (Fin g ⊕ Fin g → ℚ), ∀ k,
      aeval (fun p : {p : J × ThetaCharacteristic g M // p.1 ≠ j} => thetaSeries M τ (remaining_condition τ (q (dropFst p))) p.1.2) (restrictedPolys k) =
        0 := by
    intro q
    have hq := fun b => hτ.2 M (q b) hM
    simp only [isScaledEmbedding] at hq
    choose y κ hScalarEq using hq
    have hκ : ∀ b, κ b ≠ 0 := fun b hb => hNonzero (remaining_condition τ (q b)) (by rw [hScalarEq b, hb, zero_smul])
    let α : Fin n → AlgebraicNumbers3 := fun k => aeval (fun p : {p : J × ThetaCharacteristic g M // p.1 ≠ j} => y (dropFst p) p.1.2) (restrictedPolys k)
    have hEvalRestr : ∀ k, aeval (fun p : {p : J × ThetaCharacteristic g M // p.1 ≠ j} =>
        thetaSeries M τ (remaining_condition τ (q (dropFst p))) p.1.2) (restrictedPolys k) = (∏ b, κ b ^ D') * algebraMap AlgebraicNumbers3 ℂ (α k) := fun k => by
      have e : (fun p : {p : J × ThetaCharacteristic g M // p.1 ≠ j} => thetaSeries M τ (remaining_condition τ (q (dropFst p))) p.1.2) =
          fun p => κ (dropFst p) * (algebraMap AlgebraicNumbers3 ℂ ∘ fun p => y (dropFst p) p.1.2) p := by
        funext p
        rw [hScalarEq]
        rfl
      rw [e, (hA k).2.1 κ (algebraMap AlgebraicNumbers3 ℂ ∘ fun p => y (dropFst p) p.1.2), aeval_algebraMap_apply]
    have hLinRel : ∀ w0 : Fin g → ℂ,
        ∑ k, algebraMap AlgebraicNumbers3 ℂ (α k) * aeval (fun c => thetaSeries M τ w0 c) (transformedPolys k) = 0 := by
      intro w0
      let w : J → Fin g → ℂ := fun b' => if h : b' = j then w0 else remaining_condition τ (q ⟨b', h⟩)
      have := hG w
      rw [hGEval] at this
      have hFunEq : (fun p : {p : J × ThetaCharacteristic g M // p.1 ≠ j} => thetaSeries M τ (w p.1.1) p.1.2) =
          fun p => thetaSeries M τ (remaining_condition τ (q (dropFst p))) p.1.2 := funext fun p => by
        show thetaSeries M τ (w p.1.1) p.1.2 = thetaSeries M τ (remaining_condition τ (q ⟨p.1.1, p.2⟩)) p.1.2
        rw [show w p.1.1 = remaining_condition τ (q ⟨p.1.1, p.2⟩) from dif_neg p.2]
      have e2 : w j = w0 := by simp [w]
      simp only [hFunEq, hEvalRestr, e2, mul_assoc] at this
      rw [← Finset.mul_sum] at this
      exact (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hκ b))
    let Q : MvPolynomial (ThetaCharacteristic g M) AlgebraicNumbers3 := ∑ k, α k • transformedPolys k
    have hQMem : Q ∈ thetaRelationIdeal AlgebraicNumbers3 (algebraMap AlgebraicNumbers3 ℂ) τ M := (mem_theta_relations_iff Q).2 fun w0 => by
      simp only [Q, map_sum, map_smul]
      simp only [Algebra.smul_def]
      exact hLinRel w0
    have hQHomog : Q.IsHomogeneous D :=
      IsHomogeneous.sum _ _ _ fun k _ => by rw [smul_eq_C_mul]; exact (hHomog k).C_mul _
    have hQx : aeval x Q = 0 := (hx.2.2 Q D hQHomog).2 hQMem
    have hα : ∀ k, α k = 0 := by
      refine Fintype.linearIndependent_iff.1 hP α ?_
      simpa [Q, map_sum, map_smul, hPx] using hQx
    intro k
    rw [hEvalRestr k, hα k, map_zero, mul_zero]
  have hEvalRel : ∀ k (v : {b : J // b ≠ j} → Fin g → ℂ),
      aeval (fun p : {p : J × ThetaCharacteristic g M // p.1 ≠ j} => thetaSeries M τ (v (dropFst p)) p.1.2) (restrictedPolys k) = 0 := by
    intro k
    have hp : ∀ p : {p : J × ThetaCharacteristic g M // p.1 ≠ j},
        Differentiable ℂ fun v : {b : J // b ≠ j} → Fin g → ℂ => thetaSeries M τ (v (dropFst p)) p.1.2 := fun p => by
      have h1 : Differentiable ℂ fun v : {b : J // b ≠ j} → Fin g → ℂ => v (dropFst p) := differentiable_apply _
      exact (hd p.1.2).comp h1
    have hcont : Continuous fun v : {b : J // b ≠ j} → Fin g → ℂ =>
        aeval (fun p : {p : J × ThetaCharacteristic g M // p.1 ≠ j} => thetaSeries M τ (v (dropFst p)) p.1.2) (restrictedPolys k) :=
      (differentiable_aeval_comp (X := {b : J // b ≠ j} → Fin g → ℂ)
        (fun p v => thetaSeries M τ (v (dropFst p)) p.1.2) hp (restrictedPolys k)).continuous
    have hD : DenseRange fun q : {b : J // b ≠ j} → (Fin g ⊕ Fin g → ℚ) => fun b => remaining_condition τ (q b) :=
      DenseRange.piMap fun _ => hDense2
    intro v
    exact congrFun (hD.equalizer hcont continuous_const (funext fun q => hCoeffRel q k)) v
  have := (hEvalRel i fun b => z b.1 :
    aeval (fun p : {p : J × ThetaCharacteristic g M // p.1 ≠ j} => thetaSeries M τ (z p.1.1) p.1.2) (restrictedPolys i) = 0)
  rw [hEvalEq i] at this
  exact (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (h0 b.1))

theorem linearly_disjoint_theta_evaluations (hx : isThetaGenericPoint τ hM x) (hτ : IsAlgebraicPeriod τ)
    (hNonzero : ∀ w, thetaSeries M τ w ≠ 0) (hDense2 : DenseRange (remaining_condition τ))
    (hd : ∀ c : ThetaCharacteristic g M, Differentiable ℂ fun w => thetaSeries M τ w c)
    [Fintype J] [DecidableEq J] (hz : isThetaGeneric M τ z)
    (h0 : ∀ j, thetaSeries M τ (z j) (zeroCharacteristic hM) ≠ 0) (ev : J → E →ₐ[AlgebraicNumbers3] ℂ)
    (homogeneousEvaluation : ∀ j (P : MvPolynomial (ThetaCharacteristic g M) AlgebraicNumbers3), ev j (aeval x P) = aeval (thetaRatio2 hM τ (z j)) P) :
    AreLinearlyDisjointEmbeddings (E := fun _ : J => E) ev := by
  intro j n a ha
  set Φ : MvPolynomial {p : J × ThetaCharacteristic g M // p.1 ≠ j} AlgebraicNumbers3 →ₐ[AlgebraicNumbers3] ℂ :=
    aeval fun p => thetaRatio2 hM τ (z p.1.1) p.1.2 with hΦ
  have hK : IntermediateField.adjoin AlgebraicNumbers3 (⋃ (j' : J) (_ : j' ≠ j), Set.range (ev j')) ≤
      IntermediateField.adjoin AlgebraicNumbers3 (Set.range Φ) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ hu
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨j', hj', y, rfl⟩ := hu
    obtain ⟨P, Q, rfl⟩ := exists_eq_aeval_div_aeval_of_adjoin_eq_top x hx.1 y
    rw [map_div₀, homogeneousEvaluation, homogeneousEvaluation]
    refine div_mem (IntermediateField.subset_adjoin _ _
      ⟨rename (fun c => (⟨(j', c), hj'⟩ : {p : J × ThetaCharacteristic g M // p.1 ≠ j})) P, ?_⟩)
      (IntermediateField.subset_adjoin _ _
        ⟨rename (fun c => (⟨(j', c), hj'⟩ : {p : J × ThetaCharacteristic g M // p.1 ≠ j})) Q, ?_⟩) <;>
      rw [hΦ, aeval_rename] <;> rfl
  rw [Fintype.linearIndependent_iff]
  intro cf hcf
  have hrep : ∀ k, ∃ A B, (cf k : ℂ) = Φ A / Φ B ∧ Φ B ≠ 0 := fun k => by
    obtain ⟨A, B, h⟩ := exists_ratio_of_mem_adjoin Φ (hK (cf k).2)
    by_cases hB : Φ B = 0
    · exact ⟨0, 1, by rw [h, hB, div_zero, map_zero, zero_div], by rw [map_one]; exact one_ne_zero⟩
    · exact ⟨A, B, h, hB⟩
  choose A B hAB hB0 using hrep
  have hExistsPolys : ∀ k, ∃ P Q : MvPolynomial (ThetaCharacteristic g M) AlgebraicNumbers3,
      a k = aeval x P / aeval x Q ∧ aeval x Q ≠ 0 := fun k => by
    obtain ⟨P, Q, h⟩ := exists_eq_aeval_div_aeval_of_adjoin_eq_top x hx.1 (a k)
    refine ⟨P, Q, h, fun hQ => ha.ne_zero k ?_⟩
    rw [h, hQ, div_zero]
  choose P Q hPQ hQNe11 using hExistsPolys
  set d : E := ∏ l, aeval x (Q l) with hdDef
  set prodPhi : ℂ := ∏ l, Φ (B l) with hProdEq10
  have hdNe : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hQNe11 l
  have hProdNeZero4 : prodPhi ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hB0 l
  let P' : Fin n → MvPolynomial (ThetaCharacteristic g M) AlgebraicNumbers3 := fun k => P k * ∏ l ∈ Finset.univ.erase k, Q l
  let A' : Fin n → MvPolynomial {p : J × ThetaCharacteristic g M // p.1 ≠ j} AlgebraicNumbers3 :=
    fun k => A k * ∏ l ∈ Finset.univ.erase k, B l
  have hP' : ∀ k, aeval x (P' k) = a k * d := fun k => by
    simp only [P', map_mul, map_prod, hPQ k, hdDef]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => aeval x (Q l)) (Finset.mem_univ k)]
    field_simp [hQNe11 k]
  have hA' : ∀ k, Φ (A' k) = cf k * prodPhi := fun k => by
    simp only [A', map_mul, map_prod, hAB k, hProdEq10]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => Φ (B l)) (Finset.mem_univ k)]
    field_simp [hB0 k]
  have hLinIndep : LinearIndependent AlgebraicNumbers3 fun k => aeval x (P' k) := by
    rw [Fintype.linearIndependent_iff] at ha ⊢
    intro c hc
    apply ha c
    simp only [hP', ← smul_mul_assoc, ← Finset.sum_mul] at hc
    exact (mul_eq_zero.1 hc).resolve_right hdNe
  have h2 : ∑ k, (cf k : ℂ) * ev j (a k) = 0 := by
    simpa only [Function.comp_apply, IntermediateField.smul_def, smul_eq_mul] using hcf
  have hsum : ∑ k, Φ (A' k) * aeval (thetaRatio2 hM τ (z j)) (P' k) = 0 := by
    have h1 : ∀ k, aeval (thetaRatio2 hM τ (z j)) (P' k) = ev j (a k) * ev j d := fun k => by
      rw [← homogeneousEvaluation, hP', map_mul]
    simp only [hA', h1]
    calc ∑ k, (cf k : ℂ) * prodPhi * (ev j (a k) * ev j d)
        = (prodPhi * ev j d) * ∑ k, (cf k : ℂ) * ev j (a k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [h2, mul_zero]
  intro k
  have := theta_coeffs_vanish_of_linIndep hx hτ hNonzero hDense2 hd hz h0 j A' P' hLinIndep hsum k
  rw [← hΦ, hA' k] at this
  exact Subtype.ext ((mul_eq_zero.1 this).resolve_right hProdNeZero4)

end ForGenericSequence

open ForGenericSequence in
public theorem generic_sequence_criterion : GenericSequenceCriterion := by
  intro hThetaSpec _ g M hM τ hEven hτ E _ _ x hx
  obtain ⟨hNonzero, -, -, hDense2, -, hdc⟩ := hThetaSpec g M hM τ hEven hτ
  refine ⟨countable_of_adjoin x hx.1, fun J _ => ?_⟩
  classical
  filter_upwards [theta_generic_residual (J := J) τ fun c => (hdc c).1] with z hz
  have h0 : ∀ j, thetaSeries M τ (z j) (zeroCharacteristic hM) ≠ 0 := fun j => hz.theta_ne_zero_at_point (hdc _).2 j
  choose ev homogeneousEvaluation using fun j => exists_eval_alg_hom hx hz h0 j
  exact ⟨ev, fun j => isValue_of_eval_eq_theta hx (h0 j) (homogeneousEvaluation j),
    linearly_disjoint_theta_evaluations hx hτ hNonzero hDense2 (fun c => (hdc c).1) hz h0 ev homogeneousEvaluation⟩

end ArithmeticCore.AbelianHeights2.Dual
