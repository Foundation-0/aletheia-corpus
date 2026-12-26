/- Reading edition
Combines determinant bounds, tangent estimates, and quotient substitution to represent
nonzero regular box values as quotients of explicitly bounded integer polynomials.
-/

import P.Arithmetic.S.SpecializedEquationsAndTangentCramerBounds

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.ImportedModel
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
open Fintype (card)
open TangentEntrySizeReduction (evalParamsVars_eq_aeval4 aeval_pderiv_subst quotOfSize_mono5 bounded_zero
  bounded_pderiv bounded_rename33)
open ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
variable {F : Type} [Field F]

namespace PointSizeBoundReduction

theorem bounded_one (hB : PolynomialBoundProperties) {τ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial τ ℤ) := by
  simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem bounded_X (hB : PolynomialBoundProperties) {τ : Type} (i : τ) : Bounded2 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ Empty 1 1 0 0).2.2.1 i

theorem bounded_det (hB : PolynomialBoundProperties) {τ ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial τ ℤ)) (h : ∀ i j, Bounded2 g (M i j)) :
        Bounded2 (card ι * (g + card ι)) M.det :=
  (hB τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem pointSizeBound_bounds (N g W D l' : ℕ) :
    liftedSizeBound2 N g + g + 1 ≤ certificateHeightBound N g W D l' ∧ ∀ n ≤ N, n * (2 * g + n) ≤
        certificateHeightBound N g W D l' := by
  have h1 : liftedSizeBound2 N g + g + 1 ≤ certificateHeightBound N g W D l' := by
    unfold certificateHeightBound
    have := Nat.le_mul_of_pos_left (liftedSizeBound2 N g + g + 2)
      (by positivity : 0 < 100 * (boxPolynomialSizeBound N W D l' + liftedSizeBound2 N g + 3) * (N + 1) ^ 2)
    omega
  refine ⟨h1, fun n hn => ?_⟩
  have h2 : n * (2 * g + n) ≤ liftedSizeBound2 N g := by
    unfold liftedSizeBound2
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem quotOfSize_aeval2 (hB : PolynomialBoundProperties) {τ : Type} {g : ℕ} (w : τ → F) {P : MvPolynomial τ ℤ}
    (hP : Bounded2 g P) : QuotOfSize2 g w (aeval w P) :=
  ⟨P, 1, hP, bounded_one hB g, by simp, by simp⟩

theorem quotOfSize_of_comp3 (hB : PolynomialBoundProperties) {τ τ' : Type} {g : ℕ} (w : τ' → F) (f : τ → τ') {y : F}
    (hy : QuotOfSize2 g (w ∘ f) y) : QuotOfSize2 g w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨rename f a, rename f b, bounded_rename33 hB ha f,
      bounded_rename33 hB hb f, by rwa [aeval_rename],
    by rw [aeval_rename, aeval_rename, hab]⟩

theorem quotOfSize_div2 (hB : PolynomialBoundProperties) {τ : Type} {g : ℕ} {w : τ → F} {y : F}
    (hy : QuotOfSize2 g w y) (i : τ)
    (hi : w i ≠ 0) : QuotOfSize2 (g + 1) w (y / w i) := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  refine ⟨a, b * X i, (hB τ τ g (g + 1) a a).1 (by omega) ha,
    (hB τ τ g 1 b (X i)).2.2.2.2.2.2.1 hb ((hB τ τ 1 1 b b).2.2.1 i), ?_, ?_⟩
  · simp [h0, hi]
  · rw [map_mul, aeval_X, ← hab]
    field_simp

variable {σ γ' : Type} [Fintype σ] [DecidableEq σ] {s r r' g : ℕ} (𝓛 : RationalPolynomialData σ r) {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) (c' : γ' → F)
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F)

theorem quotOfSize_boxCoord_normalizedColumns (hB : PolynomialBoundProperties) (hT : TangentEntrySizeBound) (hS : 𝓛.Size2 g)
    (hHeight35 : IsTangentFrameAt 𝓛 c₀ x V A)
    (hν : ∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l)) (k : Incidence (σ ⊕ Fin r) s 𝓛.s r') :
    QuotOfSize2 (liftedSizeBound2 (card σ + r) g + g + 1) (Sum.elim (Sum.elim c₀ c') x)
      (boxCoord (normalizedColumnExchange2 ε x V A ν) k) := by
  have hc : Sum.elim c₀ x = Sum.elim (Sum.elim c₀ c') x ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hc' : Sum.elim c' x = Sum.elim (Sum.elim c₀ c') x ∘ Sum.map Sum.inr id := by
    funext k; rcases k with k | l <;> rfl
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩
  · refine quotOfSize_mono5 hB (g := 1) (by omega) ?_
    exact ⟨X (Sum.inr l), 1, (hB _ Empty 1 1 0 0).2.2.1 _,
        bounded_one hB 1, by simp, by simp [boxCoord, normalizedColumnExchange2]⟩
  · have h := (hT σ r g 𝓛 x V A hS hHeight35 l).1 (ε a)
    rw [hc] at h
    exact quotOfSize_mono5 hB (by omega) (quotOfSize_div2 hB (quotOfSize_of_comp3 hB _ _ h) (Sum.inr l)
        (hHeight35.ne_zero l))
  · have h := (hT σ r g 𝓛 x V A hS hHeight35 l).2 a
    rw [hc] at h
    exact quotOfSize_mono5 hB (by omega) (quotOfSize_div2 hB (quotOfSize_of_comp3 hB _ _ h) (Sum.inr l)
        (hHeight35.ne_zero l))
  · have h := hν a l
    rw [hc'] at h
    exact quotOfSize_mono5 hB (by omega) (quotOfSize_div2 hB (quotOfSize_of_comp3 hB _ _ h) (Sum.inr l)
        (hHeight35.ne_zero l))

omit [DecidableEq σ] in
theorem card_incidence_le2 (hs : s = card σ) (hs' : 𝓛.s ≤ card σ) (hr' : r' ≤ card σ) :
    card (Incidence (σ ⊕ Fin r) s 𝓛.s r') ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [Incidence, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 := Nat.mul_le_mul_left (card σ + r) hs'
  have h2 := Nat.mul_le_mul_left (card σ + r) hr'
  subst hs
  nlinarith

omit [DecidableEq σ] in
theorem card_adaptedRescalingIndex_le (hr' : r' ≤ card σ) :
    card (SystemVarIndex (σ ⊕ Fin r) r' r) ≤ (card σ + r) * (card σ + r) + 4 * (card σ + r) + 2 := by
  simp only [SystemVarIndex, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card σ + r + 1) (show r' + r ≤ card σ + r by omega)
  nlinarith

theorem quotOfSize_ratio_eval (hB : PolynomialBoundProperties) (hT : TangentEntrySizeBound) (hQ : QuotientOfSizeTransfer)
    (hS : 𝓛.Size2 g)
    (hHeight35 : IsTangentFrameAt 𝓛 c₀ x V A) (hν : ∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l)) (hr' : r' ≤ card σ)
    (W D l' b : ℕ)
    {y : F} (P Q : MvPolynomial (Incidence (σ ⊕ Fin r) s 𝓛.s r') ℤ) (hP : Bounded2 b P)
    (hQb : Bounded2 b Q)
    (hb : b ≤ boxPolynomialSizeBound (card σ + r) W D l' + liftedSizeBound2 (card σ + r) g)
    (hyEq13 : y = aeval (boxCoord (normalizedColumnExchange2 ε x V A ν)) P / aeval (boxCoord (normalizedColumnExchange2 ε x V A ν)) Q)
    (hy : y ≠ 0) :
    QuotOfSize2 (certificateHeightBound (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y := by
  subst hyEq13
  have h := hQ hB b (liftedSizeBound2 (card σ + r) g + g + 1) _ (Incidence (σ ⊕ Fin r) s 𝓛.s r') F
    (Sum.elim (Sum.elim c₀ c') x) (boxCoord (normalizedColumnExchange2 ε x V A ν)) (rename Sum.inr P) (rename Sum.inr Q)
    (quotOfSize_boxCoord_normalizedColumns 𝓛 ε c' x V A ν hB hT hS hHeight35 hν) (bounded_rename33 hB hP _)
        (bounded_rename33 hB hQb _)
    (by rw [aeval_rename, Sum.elim_comp_inr]; intro h0; exact hy (by rw [h0, div_zero]))
  rw [aeval_rename, aeval_rename, Sum.elim_comp_inr] at h
  refine quotOfSize_mono5 hB ?_ h
  have hcard := card_incidence_le2 𝓛 (by simpa using Fintype.card_congr ε)
    (by simpa using Fintype.card_le_of_embedding 𝓛.e) hr'
  generalize card (Incidence (σ ⊕ Fin r) s 𝓛.s r') = m at hcard
  unfold certificateHeightBound
  generalize card σ + r = N at *
  generalize boxPolynomialSizeBound N W D l' = C at *
  generalize liftedSizeBound2 N g = t at *
  have hM : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : m * (t + g + 1) + 1 ≤ 4 * (N + 1) ^ 2 * (t + g + 2) := by
    have := Nat.mul_le_mul_right (t + g + 1) hcard
    nlinarith
  have h3 : 2 * (b + 1) ≤ 2 * (C + t + 3) := by omega
  calc 2 * (b + 1) * (m * (t + g + 1) + 1) ≤ 2 * (C + t + 3) * (4 * (N + 1) ^ 2 * (t + g + 2)) :=
        Nat.mul_le_mul h3 h2
    _ = 8 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := by ring
    _ ≤ 100 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := Nat.mul_le_mul_right _ (by omega)
    _ = 100 * (C + t + 3) * (N + 1) ^ 2 * (t + g + 2) := by ring

theorem quotOfSize_chart_value (hB : PolynomialBoundProperties) (hT : TangentEntrySizeBound) (hQ : QuotientOfSizeTransfer)
    (hN : CertificateMapCompatibility)
    (hC : CertificateSizeBounds) (hS : 𝓛.Size2 g) (hHeight35 : IsTangentFrameAt 𝓛 c₀ x V A)
    (hν : ∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l))
    (hr' : r' ≤ card σ) (D W l' : ℕ) (κ : GaussianRayAgreement σ s 𝓛.s r)
    (hκ : κ.BoundedWithUnitMinors (normalizedColumnExchange2 ε x V A ν) W) {y : F}
    (hy0 : y ≠ 0) (hy : y = κ.base_proof (normalizedColumnExchange2 ε x V A ν) ∨
        (∃ i, y = κ.leadingMinor (normalizedColumnExchange2 ε x V A ν) i) ∨
      y = (κ.scaledQuotientTuple (normalizedColumnExchange2 ε x V A ν) D W l').1 / (κ.scaledQuotientTuple (normalizedColumnExchange2 ε x V A ν) D W l').2.1 ∨
      ∃ i, y = (κ.differenceQuotientData (normalizedColumnExchange2 ε x V A ν) i).1 / (κ.differenceQuotientData (normalizedColumnExchange2 ε x V A ν) i).2.1) :
    QuotOfSize2 (certificateHeightBound (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y := by
  set z := normalizedColumnExchange2 ε x V A ν
  set gen := universalBox (σ ⊕ Fin r) s 𝓛.s r'
  have hgen : gen.map (aeval (boxCoord z) : MvPolynomial _ ℤ →ₐ[ℤ] F).toRingHom = z := by
    simp only [gen, GaussianRayData.map, universalBox, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := hN σ s 𝓛.s r r' D W l' κ _ F (aeval (boxCoord z)).toRingHom gen
  rw [hgen] at h1 h2 h3 h4
  obtain ⟨hScaledLe, hTagCapacity, hFirstIndexCard, hFirstCost, hFirstSize⟩ :=
    hC hB σ s 𝓛.s r r' D W l' κ (by simpa using Fintype.card_le_of_embedding 𝓛.e) hκ.1
  have key := fun {y : F} P Q hP hQb => quotOfSize_ratio_eval 𝓛 ε c' x V A ν hB hT hQ hS hHeight35 hν hr' W D
      l' _ (y := y)
    P Q hP hQb (Nat.le_add_right _ _)
  rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
  · exact key _ 1 hTagCapacity (bounded_one hB _) (by rw [map_one, div_one]; exact h2) hy0
  · exact key _ 1 (hScaledLe i) (bounded_one hB _) (by rw [map_one, div_one]; exact h1 i) hy0
  · exact key _ _ hFirstCost hFirstSize (by rw [h4]; rfl) hy0
  · exact key _ _ (hFirstIndexCard i).1 (hFirstIndexCard i).2 (by rw [h3 i]; rfl) hy0

end PointSizeBoundReduction

open PointSizeBoundReduction in
theorem point_size_bound_reduction_holds : PointSizeBoundReduction := by
  intro hT hQ hN hC hL hB σ γ' _ _ _ s r r' g D W l' 𝓛 F _ c₀
    ε c' x V A ν span hS hHeight35 hr' hν P
  have hs : s = card σ := by simpa using Fintype.card_congr ε
  have hs' : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hGData, hGSpec⟩ := pointSizeBound_bounds (card σ + r) g W D l'
  set z := normalizedColumnExchange2 ε x V A ν with hz
  set w := Sum.elim (Sum.elim c₀ c') x with hw
  have hc : Sum.elim c₀ x = w ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hcR : Sum.elim c₀ (x ∘ Sum.inl) = w ∘ Sum.map Sum.inl Sum.inl := by
    funext k; rcases k with k | l <;> rfl
  have poly : ∀ {n : ℕ} {y : F} (PowerOfTwoConstraints : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ), Bounded2 n PowerOfTwoConstraints →
      n ≤ certificateHeightBound (card σ + r) g W D l' → y = aeval w PowerOfTwoConstraints →
          QuotOfSize2 (certificateHeightBound (card σ + r) g W D l') w y := by
    rintro n y PowerOfTwoConstraints hP hn rfl
    exact quotOfSize_mono5 hB hn (quotOfSize_aeval2 hB w hP)
  classical
  obtain ⟨hfin, hSpec⟩ := hL σ s 𝓛.s r W
  let T : GaussianRayAgreement σ s 𝓛.s r → Finset F := fun κ => insert (κ.base_proof z)
    (insert ((κ.scaledQuotientTuple z D W l').1 / (κ.scaledQuotientTuple z D W l').2.1)
      (Finset.univ.image (κ.leadingMinor z) ∪ Finset.univ.image fun i =>
          (κ.differenceQuotientData z i).1 / (κ.differenceQuotientData z i).2.1))
  let U : Finset F := (Finset.univ.image (boxCoord z) ∪ {aeval x (jacobianDet9 fun i => subst c₀ (𝓛.ρ i)),
      (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else evalParamsVars c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det,
      (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det}) ∪
          hfin.toFinset.biUnion T
  have hsub : P ⊆ ↑U := by
    rintro y ⟨-, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨κ, hfin.mem_toFinset.2 hκ.1, ?_⟩)
      rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem
              (fun i => (κ.differenceQuotientData z i).1 / (κ.differenceQuotientData z i).2.1)
            (Finset.mem_univ i))))
  have hTCard : ∀ κ, (T κ).card ≤ card σ + r + 3 + card (SystemVarIndex (σ ⊕ Fin r) r' r) := by
    intro κ
    refine (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))))).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin, hs]
    omega
  have hFc : U.card ≤ card (Incidence (σ ⊕ Fin r) s 𝓛.s r') + 3 +
      hfin.toFinset.card * (card σ + r + 3 + card (SystemVarIndex (σ ⊕ Fin r) r' r)) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_le_three))
      (Finset.card_biUnion_le_card_mul _ _ _ fun κ _ => hTCard κ))
  refine ⟨U.finite_toSet.subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub U.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    refine hFc.trans ?_
    have hK : hfin.toFinset.card ≤ agreementCountBound (card σ + r) 𝓛.s W := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hSpec
    have h1 := card_incidence_le2 𝓛 hs hs' hr'
    have h2 := card_adaptedRescalingIndex_le (r := r) hr'
    have h3 : card σ + r + 3 + card (SystemVarIndex (σ ⊕ Fin r) r' r) ≤ 8 * (card σ + r + 1) ^ 2 := by
      nlinarith
    have h4 := Nat.mul_le_mul hK h3
    unfold agreementSizeBound
    generalize (card σ + r + 1) ^ 2 = M at *
    generalize agreementCountBound (card σ + r) 𝓛.s W = K at *
    have h5 : 8 * M * (K + 1) = K * (8 * M) + 8 * M := by ring
    have hOneLeM : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · simp [h] at h3
      · exact h
    omega
  · rintro y ⟨hy0, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact quotOfSize_mono5 hB hGData (quotOfSize_boxCoord_normalizedColumns 𝓛 ε c' x V A ν hB hT hS hHeight35 hν k)
    · refine poly (Matrix.of fun i j : Fin r =>
        rename (Sum.map Sum.inl id) (pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))).det
        (bounded_det hB _ fun i j => bounded_rename33 hB (bounded_pderiv hB (hS.2.2 i) _) _)
        (by simpa using hGSpec r (by omega)) ?_
      rw [jacobianDet9, AlgHom.map_det, AlgHom.map_det]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_rename,
          aeval_pderiv_subst, ← hc]
    · refine poly (Matrix.of fun i j : σ => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else rename (Sum.map Sum.inl Sum.inl) (pderiv (Sum.inr j) (𝓛.R i)) :
          Matrix σ σ (MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)).det
        (bounded_det hB _ fun i j => ?_) (hGSpec _ (by omega)) ?_
      · dsimp only [Matrix.of_apply]
        split_ifs
        · exact bounded_one hB _
        · exact bounded_zero hB _
        · exact bounded_rename33 hB (bounded_pderiv hB (hS.2.1 i) _) _
      · rw [AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp [aeval_rename, evalParamsVars_eq_aeval4, ← hcR]
    · refine quotOfSize_ratio_eval 𝓛 ε c' x V A ν hB hT hQ hS hHeight35 hν hr' W D l' _
        (Matrix.of fun i j : σ => Sum.elim (fun a => X (Sum.inr (Sum.inr (Sum.inl (Sum.inl i, a)))))
          (fun b => X (Sum.inr (Sum.inr (Sum.inr (Sum.inl i, b))))) (span j) :
            Matrix σ σ (MvPolynomial (Incidence (σ ⊕ Fin r) s 𝓛.s r') ℤ)).det 1
        (bounded_det hB (g := 1) _ fun i j => ?_) (bounded_one hB _) ?_ ?_ hy0
      · dsimp only [Matrix.of_apply]
        cases span j <;> exact bounded_X hB _
      · have := Nat.mul_le_mul (show card σ ≤ card σ + r + 1 by omega)
          (show 1 + card σ ≤ 2 * g + (card σ + r) + 2 by omega)
        unfold liftedSizeBound2
        omega
      · rw [map_one, div_one, AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        cases span j <;> simp [boxCoord]
    · exact quotOfSize_chart_value 𝓛 ε c' x V A ν hB hT hQ hN hC hS hHeight35 hν hr' D W l' κ hκ hy0 hy

end ArithmeticCore.UniformExplicitBoundsForm.ImportedModel
