/- Reading edition
Combines tangent bounds, quotient substitution and universal polynomial estimates to bound
quotient representations of normalized box coordinates and nonzero ratio values.
-/

module
public import P.Arithmetic.E.EvaluationTupleTransferAssembly
public import P.Arithmetic.T.TangentBoundsFromCramer

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One
open ArithmeticCore.V.Main7.SubstMap (subst)
open Fintype (card)
open ImplicitDerivativeBoundReduction (eval_params_vars_eq_aeval aeval_pderiv_subst quot_of_size_mono bounded_zero bounded_pderiv bounded_rename28)

namespace RequiredCoordinateBoundsReduction

theorem bounded_one (hB : PolynomialBoundProperties) {τ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial τ ℤ) := by
  simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem bounded_X (hB : PolynomialBoundProperties) {τ : Type} (i : τ) : Bounded2 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ Empty 1 1 0 0).2.2.1 i

theorem bounded_det (hB : PolynomialBoundProperties) {τ ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial τ ℤ)) (h : ∀ i j, Bounded2 g (M i j)) : Bounded2 (card ι * (g + card ι)) M.det :=
  (hB τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem implicit_and_det_bounds_le_point_size (N g W D l' : ℕ) :
    liftedSizeBound2 N g + g + 1 ≤ certificateHeightBound N g W D l' ∧ ∀ n ≤ N, n * (2 * g + n) ≤ certificateHeightBound N g W D l' := by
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

theorem quot_of_size_aeval (hB : PolynomialBoundProperties) {τ : Type} {g : ℕ} (w : τ → ℚ) {P : MvPolynomial τ ℤ}
    (hP : Bounded2 g P) : QuotOfSize2 g w (aeval w P) :=
  ⟨P, 1, hP, bounded_one hB g, by simp, by simp⟩

theorem quot_of_size_of_comp (hB : PolynomialBoundProperties) {τ τ' : Type} {g : ℕ} (w : τ' → ℚ) (f : τ → τ') {y : ℚ}
    (hy : QuotOfSize2 g (w ∘ f) y) : QuotOfSize2 g w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨rename f a, rename f b, bounded_rename28 hB ha f, bounded_rename28 hB hb f, by rwa [aeval_rename],
    by rw [aeval_rename, aeval_rename, hab]⟩

theorem quot_of_size_div_coord (hB : PolynomialBoundProperties) {τ : Type} {g : ℕ} {w : τ → ℚ} {y : ℚ} (hy : QuotOfSize2 g w y) (i : τ)
    (hi : w i ≠ 0) : QuotOfSize2 (g + 1) w (y / w i) := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  refine ⟨a, b * X i, (hB τ τ g (g + 1) a a).1 (by omega) ha,
    (hB τ τ g 1 b (X i)).2.2.2.2.2.2.1 hb ((hB τ τ 1 1 b b).2.2.1 i), ?_, ?_⟩
  · simp [h0, hi]
  · rw [map_mul, aeval_X, ← hab]
    field_simp

variable {σ γ' : Type} [Fintype σ] [DecidableEq σ] {s r r' g : ℕ} (𝓛 : RationalPolynomialData σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)

theorem quot_of_size_normalized_box_coord (hB : PolynomialBoundProperties) (hT : ImplicitDerivativeQuotientBound) (hS : 𝓛.Size2 g) (hHeight24 : 𝓛.FieldInequalityAt x V A)
    (hν : ∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l)) (k : Incidence (σ ⊕ Fin r) s 𝓛.s r') :
    QuotOfSize2 (liftedSizeBound2 (card σ + r) g + g + 1) (Sum.elim (Sum.elim 𝓛.c c') x)
      (boxCoord (normalizedColumnExchange ε x V A ν) k) := by
  have hc : Sum.elim 𝓛.c x = Sum.elim (Sum.elim 𝓛.c c') x ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hc' : Sum.elim c' x = Sum.elim (Sum.elim 𝓛.c c') x ∘ Sum.map Sum.inr id := by
    funext k; rcases k with k | l <;> rfl
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩
  · refine quot_of_size_mono hB (g := 1) (by omega) ?_
    exact ⟨X (Sum.inr l), 1, (hB _ Empty 1 1 0 0).2.2.1 _, bounded_one hB 1, by simp, by simp [boxCoord, normalizedColumnExchange]⟩
  · have h := (hT σ r g 𝓛 x V A hS hHeight24 l).1 (ε a)
    rw [hc] at h
    exact quot_of_size_mono hB (by omega) (quot_of_size_div_coord hB (quot_of_size_of_comp hB _ _ h) (Sum.inr l) (hHeight24.ne_zero l))
  · have h := (hT σ r g 𝓛 x V A hS hHeight24 l).2 a
    rw [hc] at h
    exact quot_of_size_mono hB (by omega) (quot_of_size_div_coord hB (quot_of_size_of_comp hB _ _ h) (Sum.inr l) (hHeight24.ne_zero l))
  · have h := hν a l
    rw [hc'] at h
    exact quot_of_size_mono hB (by omega) (quot_of_size_div_coord hB (quot_of_size_of_comp hB _ _ h) (Sum.inr l) (hHeight24.ne_zero l))

omit [DecidableEq σ] in
theorem card_incidence_le (hs : s = card σ) (hs' : 𝓛.s ≤ card σ) (hr' : r' ≤ card σ) :
    card (Incidence (σ ⊕ Fin r) s 𝓛.s r') ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [Incidence, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 := Nat.mul_le_mul_left (card σ + r) hs'
  have h2 := Nat.mul_le_mul_left (card σ + r) hr'
  subst hs
  nlinarith

omit [DecidableEq σ] in
theorem card_adapted_rescaling_index_le (hr' : r' ≤ card σ) :
    card (SystemVarIndex (σ ⊕ Fin r) r' r) ≤ (card σ + r) * (card σ + r) + 4 * (card σ + r) + 2 := by
  simp only [SystemVarIndex, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card σ + r + 1) (show r' + r ≤ card σ + r by omega)
  nlinarith

theorem quot_of_size_box_aeval_div_aeval (hB : PolynomialBoundProperties) (hT : ImplicitDerivativeQuotientBound) (hQ : QuotientOfSizeTransfer) (hS : 𝓛.Size2 g)
    (hHeight24 : 𝓛.FieldInequalityAt x V A) (hν : ∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l)) (hr' : r' ≤ card σ) (W D l' b : ℕ)
    {y : ℚ} (P Q : MvPolynomial (Incidence (σ ⊕ Fin r) s 𝓛.s r') ℤ) (hP : Bounded2 b P) (hQb : Bounded2 b Q)
    (hb : b ≤ boxPolynomialSizeBound (card σ + r) W D l' + liftedSizeBound2 (card σ + r) g)
    (hyDef4 : y = aeval (boxCoord (normalizedColumnExchange ε x V A ν)) P / aeval (boxCoord (normalizedColumnExchange ε x V A ν)) Q) (hy : y ≠ 0) :
    QuotOfSize2 (certificateHeightBound (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y := by
  subst hyDef4
  have h := hQ hB b (liftedSizeBound2 (card σ + r) g + g + 1) _ (Incidence (σ ⊕ Fin r) s 𝓛.s r') ℚ
    (Sum.elim (Sum.elim 𝓛.c c') x) (boxCoord (normalizedColumnExchange ε x V A ν)) (rename Sum.inr P) (rename Sum.inr Q)
    (quot_of_size_normalized_box_coord 𝓛 ε c' x V A ν hB hT hS hHeight24 hν) (bounded_rename28 hB hP _) (bounded_rename28 hB hQb _)
    (by rw [aeval_rename, Sum.elim_comp_inr]; intro h0; exact hy (by rw [h0, div_zero]))
  rw [aeval_rename, aeval_rename, Sum.elim_comp_inr] at h
  refine quot_of_size_mono hB ?_ h
  have hcard := card_incidence_le 𝓛 (by simpa using Fintype.card_congr ε)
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

theorem quot_of_size_regular_box_ratio (hB : PolynomialBoundProperties) (hT : ImplicitDerivativeQuotientBound) (hQ : QuotientOfSizeTransfer) (hN : CertificateMapCompatibility)
    (hC : CertificateSizeBounds) (hS : 𝓛.Size2 g) (hHeight24 : 𝓛.FieldInequalityAt x V A) (hν : ∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l))
    (hr' : r' ≤ card σ) (D W l' : ℕ) (κ : GaussianRayAgreement σ s 𝓛.s r) (hκ : κ.Regular2 (normalizedColumnExchange ε x V A ν) W) {y : ℚ}
    (hy0 : y ≠ 0) (hy : y = κ.base_proof (normalizedColumnExchange ε x V A ν) ∨ (∃ i, y = κ.leadingMinor (normalizedColumnExchange ε x V A ν) i) ∨
      y = (κ.scaledQuotientTuple (normalizedColumnExchange ε x V A ν) D W l').1 / (κ.scaledQuotientTuple (normalizedColumnExchange ε x V A ν) D W l').2.1 ∨
      ∃ i, y = (κ.differenceQuotientData (normalizedColumnExchange ε x V A ν) i).1 / (κ.differenceQuotientData (normalizedColumnExchange ε x V A ν) i).2.1) :
    QuotOfSize2 (certificateHeightBound (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y := by
  set z := normalizedColumnExchange ε x V A ν
  set gen := universalBox (σ ⊕ Fin r) s 𝓛.s r'
  have hgen : gen.map (aeval (boxCoord z) : MvPolynomial _ ℤ →ₐ[ℤ] ℚ).toRingHom = z := by
    simp only [gen, GaussianRayData.map, universalBox, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := hN σ s 𝓛.s r r' D W l' κ _ ℚ (aeval (boxCoord z)).toRingHom gen
  rw [hgen] at h1 h2 h3 h4
  obtain ⟨hScaledLe, hTagCapacity, hFirstIndexCard, hFirstCost, hFirstSize⟩ :=
    hC hB σ s 𝓛.s r r' D W l' κ (by simpa using Fintype.card_le_of_embedding 𝓛.e) hκ.1
  have key := fun {y : ℚ} P Q hP hQb => quot_of_size_box_aeval_div_aeval 𝓛 ε c' x V A ν hB hT hQ hS hHeight24 hν hr' W D l' _ (y := y)
    P Q hP hQb (Nat.le_add_right _ _)
  rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
  · exact key _ 1 hTagCapacity (bounded_one hB _) (by rw [map_one, div_one]; exact h2) hy0
  · exact key _ 1 (hScaledLe i) (bounded_one hB _) (by rw [map_one, div_one]; exact h1 i) hy0
  · exact key _ _ hFirstCost hFirstSize (by rw [h4]; rfl) hy0
  · exact key _ _ (hFirstIndexCard i).1 (hFirstIndexCard i).2 (by rw [h3 i]; rfl) hy0

end RequiredCoordinateBoundsReduction

open RequiredCoordinateBoundsReduction in
theorem regular_box_quotient_bounds : RequiredCoordinateBoundsReduction := by
  intro hT hQ hN hC hL hB σ γ' _ _ _ s r r' g D W l' 𝓛 ε c' x V A ν span hS hHeight24 hr' hν P
  have hs : s = card σ := by simpa using Fintype.card_congr ε
  have hs' : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hGData, hGSpec⟩ := implicit_and_det_bounds_le_point_size (card σ + r) g W D l'
  set z := normalizedColumnExchange ε x V A ν with hz
  set w := Sum.elim (Sum.elim 𝓛.c c') x with hw
  have hc : Sum.elim 𝓛.c x = w ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hcR : Sum.elim 𝓛.c (x ∘ Sum.inl) = w ∘ Sum.map Sum.inl Sum.inl := by
    funext k; rcases k with k | l <;> rfl
  have poly : ∀ {n : ℕ} {y : ℚ} (poly5 : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ), Bounded2 n poly5 →
      n ≤ certificateHeightBound (card σ + r) g W D l' → y = aeval w poly5 → QuotOfSize2 (certificateHeightBound (card σ + r) g W D l') w y := by
    rintro n y poly5 hP hn rfl
    exact quot_of_size_mono hB hn (quot_of_size_aeval hB w hP)
  obtain ⟨hfin, hLSpec⟩ := hL σ s 𝓛.s r W
  let T : GaussianRayAgreement σ s 𝓛.s r → Finset ℚ := fun κ => insert (κ.base_proof z)
    (insert ((κ.scaledQuotientTuple z D W l').1 / (κ.scaledQuotientTuple z D W l').2.1)
      (Finset.univ.image (κ.leadingMinor z) ∪ Finset.univ.image fun i => (κ.differenceQuotientData z i).1 / (κ.differenceQuotientData z i).2.1))
  let F : Finset ℚ := (Finset.univ.image (boxCoord z) ∪ {aeval x (jacobian5 fun i => subst 𝓛.c (𝓛.ρ i)),
      (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else evaluationHom2 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det,
      (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det}) ∪ hfin.toFinset.biUnion T
  have hsub : P ⊆ ↑F := by
    rintro y ⟨-, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨κ, hfin.mem_toFinset.2 hκ.1, ?_⟩)
      rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (κ.differenceQuotientData z i).1 / (κ.differenceQuotientData z i).2.1)
            (Finset.mem_univ i))))
  have hTCard : ∀ κ, (T κ).card ≤ card σ + r + 3 + card (SystemVarIndex (σ ⊕ Fin r) r' r) := by
    intro κ
    refine (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))))).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin, hs]
    omega
  have hFc : F.card ≤ card (Incidence (σ ⊕ Fin r) s 𝓛.s r') + 3 +
      hfin.toFinset.card * (card σ + r + 3 + card (SystemVarIndex (σ ⊕ Fin r) r' r)) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_le_three))
      (Finset.card_biUnion_le_card_mul _ _ _ fun κ _ => hTCard κ))
  refine ⟨F.finite_toSet.subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub F.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    refine hFc.trans ?_
    have hK : hfin.toFinset.card ≤ agreementCountBound (card σ + r) 𝓛.s W := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hLSpec
    have h1 := card_incidence_le 𝓛 hs hs' hr'
    have h2 := card_adapted_rescaling_index_le (r := r) hr'
    have h3 : card σ + r + 3 + card (SystemVarIndex (σ ⊕ Fin r) r' r) ≤ 8 * (card σ + r + 1) ^ 2 := by nlinarith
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
    · exact quot_of_size_mono hB hGData (quot_of_size_normalized_box_coord 𝓛 ε c' x V A ν hB hT hS hHeight24 hν k)
    · refine poly (Matrix.of fun i j : Fin r =>
        rename (Sum.map Sum.inl id) (pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))).det
        (bounded_det hB _ fun i j => bounded_rename28 hB (bounded_pderiv hB (hS.2.2 i) _) _)
        (by simpa using hGSpec r (by omega)) ?_
      rw [jacobian5, AlgHom.map_det, AlgHom.map_det]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_rename, aeval_pderiv_subst, ← hc]
    · refine poly (Matrix.of fun i j : σ => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else rename (Sum.map Sum.inl Sum.inl) (pderiv (Sum.inr j) (𝓛.R i)) :
          Matrix σ σ (MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)).det
        (bounded_det hB _ fun i j => ?_) (hGSpec _ (by omega)) ?_
      · dsimp only [Matrix.of_apply]
        split_ifs
        · exact bounded_one hB _
        · exact bounded_zero hB _
        · exact bounded_rename28 hB (bounded_pderiv hB (hS.2.1 i) _) _
      · rw [AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp [aeval_rename, eval_params_vars_eq_aeval, ← hcR]
    · refine quot_of_size_box_aeval_div_aeval 𝓛 ε c' x V A ν hB hT hQ hS hHeight24 hν hr' W D l' _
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
    · exact quot_of_size_regular_box_ratio 𝓛 ε c' x V A ν hB hT hQ hN hC hS hHeight24 hν hr' D W l' κ hκ hy0 hy

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
