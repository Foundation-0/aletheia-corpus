/- Reading edition
Develops valuation and dimension inequalities, coordinate symmetries, and approximation
arguments to combine quadrilateral estimates into a conditional uniform parameter theorem.
-/

import P.Arithmetic.Q.QuadrilateralProofDependencies

noncomputable section

namespace ArithmeticCore.QuadrilateralBound

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples
open Equiv

namespace UniformParameterProof

theorem dim_le_of_le5 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  unfold size2
  rw [dif_neg hx, dif_neg hy]
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem le_of_dim_le_of_order_zero {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : secondaryOrder x = 0)
    (hy0 : secondaryOrder y = 0) (h : size2 x ≤ size2 y) : x ≤ y := by
  unfold size2 at h
  unfold secondaryOrder at hx0 hy0
  rw [dif_neg hx, dif_neg hy] at h
  rw [dif_neg hx, neg_eq_zero] at hx0
  rw [dif_neg hy, neg_eq_zero] at hy0
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [hx0, hy0]⟩

theorem coordinate_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) :
    S.w d g = 0 ↔ S.projectedUnitValuation g = 0 := by
  rw [Valuation.zero_iff, Valuation.zero_iff]

theorem coordinate_order_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w d g ≤ S.w d h) : S.projectedUnitValuation g ≤ S.projectedUnitValuation h := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh : h ≠ 0 := fun hh =>
    hgd (le_antisymm (by rw [hh, Valuation.map_zero] at hgh; exact hgh) zero_le)
  apply le_of_dim_le_of_order_zero ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
    (S.real2 g) (S.real2 h)
  rw [← S.size d g, ← S.size d h]
  exact dim_le_of_le5 hgd hgh

theorem coordinate_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w d g = S.w d h) : S.projectedUnitValuation g = S.projectedUnitValuation h :=
  le_antisymm (coordinate_order_bound S d hgh.le) (coordinate_order_bound S d hgh.ge)

namespace estimates_imply_dimension_bound

theorem eq_of_dim_eq_of_order_zero2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : secondaryOrder x = 0)
    (hy0 : secondaryOrder y = 0) (h : size2 x = size2 y) : x = y :=
  le_antisymm (le_of_dim_le_of_order_zero hx hy hx0 hy0 h.le)
    (le_of_dim_le_of_order_zero hy hx hy0 hx0 h.ge)

theorem estimates_imply_coordinate_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d : (C.S y).Dir), ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u = ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u ∧
      ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u ≠ 0 := by
  intro G hGAux2 K F _ _ _ _ _ D u hAdmissible88 hNormalized12 B hB C y d
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  have hAlgTwo : algebraMap K F 2 = 2 := map_ofNat _ 2
  have h2 : (2 : F) ≠ 0 := by
    rw [← hAlgTwo]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 h2K
  have hTwoValLt2 : (C.S y).projectedUnitValuation 2 < 1 := by
    have := (C.S y).small
    simpa using this
  have hTwoValEq2 : (C.S y).w d 2 = (C.S y).projectedUnitValuation 2 := by
    refine eq_of_dim_eq_of_order_zero2 ((Valuation.ne_zero_iff _).2 h2) ((Valuation.ne_zero_iff _).2 h2)
      ?_ ((C.S y).real2 2) ((C.S y).size d 2)
    have := (C.S y).const d 2
    rwa [hAlgTwo] at this
  have hValTwoLtOne : (C.S y).w d 2 < 1 := hTwoValEq2 ▸ hTwoValLt2
  obtain ⟨t, hBt, -⟩ := C.localSpec y
  obtain ⟨q0, hFrobBound2⟩ := G.1.1.1 K F D u hAdmissible88 (C.S y).projectedUnitValuation (C.S y).δ0 t hTwoValLt2 (C.S y).generatorPencil2 hBt.1
  have hRNe14 := (G.1.2.1 K F D u hAdmissible88 (C.S y).projectedUnitValuation (C.S y).δ0 q0 hTwoValLt2 (C.S y).generatorPencil2 hFrobBound2).1
  have hRadiusEq10 := (G.1.2.1 K F D u hAdmissible88 ((C.S y).w d) ((C.S y).δ d) (C.q y d) hValTwoLtOne ((C.S y).ap d)
    (C.frob y d)).1
  have hlg := G.1.2.2.1 K F D u hAdmissible88 (C.S y) q0 (C.q y) ⟨t, hBt⟩ hFrobBound2 (C.frob y) d
  have hodd : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
    (hGAux2 K F D u hAdmissible88 hNormalized12 B hB C).1.2 y |>.1 d
  have hOrderZero : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u) = 0 := by
    obtain ⟨g, -, hg, -⟩ :=
      (G.2.2.2.2.2.2.2.2.2 K F D u hAdmissible88 (C.S y).projectedUnitValuation (C.S y).projectedUnitValuation (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
    rw [hg]; exact (C.S y).real2 g
  exact ⟨eq_of_dim_eq_of_order_zero2 hRadiusEq10 hRNe14 hodd hOrderZero hlg, hRNe14⟩

theorem local_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := by
    show ∑ i, u (σ i) = 0
    rw [Equiv.sum_comp σ u]
    exact h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, hij⟩ := h.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem dim_mul7 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    size2 (a * b) = size2 a + size2 b ∧ secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold size2 secondaryOrder
  simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  constructor
  · rfl
  · rw [← neg_add]; rfl

theorem exists_coordinate_over_closed_field {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) {t : F} (ht : IsApproximateSquareBasis S.projectedUnitValuation t) : Nonempty S.Dir := by
  by_contra hNonzero
  rw [not_nonempty_iff] at hNonzero
  obtain ⟨c, hc⟩ := S.scale t
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, Valuation.zero_iff] at hc
    exact ht.1 hc
  obtain ⟨c', hc'⟩ := S.regular (t / algebraMap K F c) (fun d => hNonzero.elim d)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(c * c')) two_pos
  have h1 := ht.2.1 (algebraMap K F a) 1
  have h2 : algebraMap K F a ^ 2 + t * 1 ^ 2 =
      algebraMap K F c * (t / algebraMap K F c - algebraMap K F c') := by
    rw [← map_pow, ha, map_neg, map_mul]
    field_simp
    ring
  rw [h2, Valuation.map_mul, Valuation.map_one, one_pow, mul_one] at h1
  have hWcNe : S.projectedUnitValuation (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have h3 : S.projectedUnitValuation (algebraMap K F c) * S.projectedUnitValuation (t / algebraMap K F c - algebraMap K F c') <
      S.projectedUnitValuation (algebraMap K F c) := mul_lt_of_lt_one_right (zero_lt_iff.2 hWcNe) hc'
  rw [h1, ← hc] at h3
  exact lt_irrefl _ (lt_of_le_of_lt (le_max_right _ _) h3)

theorem valuation_vector_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (a b : F) : nu2 w v (a + b) ≤ max (nu2 w v a) (nu2 w v b) := by
  have key : ∀ x y : F, w x ≤ w y → nu2 w v x ≤ nu2 w v y := by
    intro x y h
    unfold nu2
    have hr : ∀ e : F, (∏ i, v i) ^ 2 * e ^ 7 / v 0 = (∏ i, v i) ^ 2 / v 0 * e ^ 7 :=
      fun e => by ring
    rw [hr, hr, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) _) 7
  rcases le_total (w a) (w b) with h | h
  · exact (key _ _ ((w.map_add a b).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add a b).trans (max_le le_rfl h))).trans (le_max_left _ _)

theorem coordinate_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {R : Γ} (hR : secondaryOrder R = 0) (hRNe14 : R ≠ 0)
    {g h : F} (hgh : S.w d g ≤ S.w d h * R) : S.projectedUnitValuation g ≤ S.projectedUnitValuation h * R := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero, zero_mul] at hgh
    exact hgd (le_antisymm hgh zero_le)
  have hWhNe2 : S.projectedUnitValuation h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have hWhNe : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  obtain ⟨l1, -⟩ := dim_mul7 hWhNe hRNe14
  obtain ⟨hLamNe16, hBound⟩ := dim_mul7 hWhNe2 hRNe14
  apply le_of_dim_le_of_order_zero ((Valuation.ne_zero_iff _).2 hg) (mul_ne_zero hWhNe2 hRNe14) (S.real2 g)
    (by rw [hBound, S.real2 h, hR, add_zero])
  rw [hLamNe16, ← S.size d g, ← S.size d h, ← l1]
  exact dim_le_of_le5 hgd hgh

theorem estimates_imply_valuation_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ F} _ _ _ {D} u {_} C =>
    ∀ y, (∃ q0 : F → F, QuadraticCorrectionBounds (C.S y).projectedUnitValuation (C.S y).δ0 q0) ∧ ∀ q0 : F → F, QuadraticCorrectionBounds (C.S y).projectedUnitValuation (C.S y).δ0 q0 →
      AuxiliaryValuesBelowRadius D (C.S y).projectedUnitValuation (C.S y).δ0 q0 u ∧ ∀ (σ : Perm (Fin 4)) E, IsAdmissibleAuxiliaryValue D (C.S y).projectedUnitValuation (C.S y).δ0 q0 (u ∘ σ) E →
        nu2 (C.S y).projectedUnitValuation (u ∘ σ) E ≤ (C.S y).projectedUnitValuation 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C y
  obtain ⟨t, ht, -, -⟩ := C.localSpec y
  have hTwoValLt4 : (C.S y).projectedUnitValuation 2 < 1 := by simpa using (C.S y).small
  refine ⟨hG.1.1.1 K F D u huAdm (C.S y).projectedUnitValuation (C.S y).δ0 t hTwoValLt4 (C.S y).generatorPencil2 ht.1, ?_⟩
  intro q0 hFrobBound2
  have hExistsT3 : ∃ t, IsDerivativeControlParameter2 (C.S y) t := ⟨t, ht⟩
  obtain ⟨d⟩ := exists_coordinate_over_closed_field (C.S y) ht.1
  obtain ⟨hRadiusEq10, hRNe14⟩ := estimates_imply_coordinate_bound hG hQ K F D u huAdm hNormalized12 B hB C y d
  obtain ⟨qWitness, hWitness2⟩ := hQ K F D u huAdm hNormalized12 B hB C
  have hFlat3 : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u) = 0 := by
    have h := (qWitness.2 y).1 d
    unfold ArithmeticCore.DiophantineExamples.directionalRadiusOrder at h
    rwa [hRadiusEq10] at h
  have hTwoNe15 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hOrderOne : secondaryOrder (1 : Γ) = 0 := by
    unfold secondaryOrder
    rw [dif_neg one_ne_zero]
    rfl
  have hTwoValLt3 : (C.S y).w d 2 < 1 := by
    have hTwoOrderZero : secondaryOrder ((C.S y).w d 2) = 0 := by
      have h := (C.S y).const d 2
      rwa [map_ofNat] at h
    rw [← not_le]
    intro h1
    have h := dim_le_of_le5 one_ne_zero h1
    rw [(C.S y).size d 2] at h
    exact absurd (le_of_dim_le_of_order_zero one_ne_zero ((Valuation.ne_zero_iff _).2 hTwoNe15) hOrderOne
      ((C.S y).real2 2) h) (not_le.2 hTwoValLt4)
  have hsymm := hG.1.2.1 K F D u huAdm (C.S y).projectedUnitValuation (C.S y).δ0 q0 hTwoValLt4 (C.S y).generatorPencil2 hFrobBound2
  have hbound : ∀ (σ : Perm (Fin 4)) E, IsAdmissibleAuxiliaryValue D (C.S y).projectedUnitValuation (C.S y).δ0 q0 (u ∘ σ) E →
      nu2 (C.S y).projectedUnitValuation (u ∘ σ) E ≤ (C.S y).projectedUnitValuation 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u := by
    intro σ E hE
    obtain ⟨σ', E', hσ', hPowBound47⟩ := (hG.1.2.2.2.1 K F D u huAdm ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      hTwoValLt3 ((C.S y).ap d) (C.frob y d)).1 (σ 0)
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        IsAdmissibleAuxiliaryValue D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ', E'), hσ', hPowBound47⟩
    have hEncodeEq2 : to_absolute_value_apply D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        nu2 ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold to_absolute_value_apply
      exact dif_pos hex
    have hc := hex.choose_spec
    generalize hex.choose = c at hEncodeEq2 hc
    obtain ⟨hc0, hCTwo2⟩ := hc
    have hτ : (σ⁻¹ * c.1) 0 = 0 := by simp [Perm.mul_apply, hc0]
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c.1) = u ∘ c.1 := by
      funext i
      simp
    have hA := hG.1.2.2.2.2.1 K F D (u ∘ σ) (local_coordinate_estimate huAdm σ) (C.S y) q0 (C.q y)
      hExistsT3 hFrobBound2 (C.frob y) d (σ⁻¹ * c.1) E c.2 hτ hE (by rw [hcomp]; exact hCTwo2)
    rw [hsymm.2.1 σ] at hA
    have hNuEq10 : nu2 (C.S y).projectedUnitValuation (u ∘ σ) c.2 = nu2 (C.S y).projectedUnitValuation (u ∘ c.1) c.2 := by
      unfold nu2
      have hp : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = ∏ i, u i := fun τ => Equiv.prod_comp τ u
      rw [hp σ, hp c.1]
      simp only [Function.comp_apply, hc0]
    have he : nu2 (C.S y).projectedUnitValuation (u ∘ c.1) c.2 ≤
        (C.S y).projectedUnitValuation 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u := by
      have hq := hWitness2 y d (σ 0)
      rw [hEncodeEq2, hRadiusEq10] at hq
      unfold nu2 at hq ⊢
      rw [← Valuation.map_pow, ← Valuation.map_pow] at hq ⊢
      exact coordinate_valuation_bound (C.S y) d hFlat3 hRNe14 hq
    have hsum := valuation_vector_bound (C.S y).projectedUnitValuation (u ∘ σ) (E - c.2) c.2
    rw [sub_add_cancel, hNuEq10] at hsum
    exact hsum.trans (max_le hA he)
  refine ⟨?_, hbound⟩
  intro σ E hE
  have hTwoValEq2 : (C.S y).projectedUnitValuation 2 ^ 49 < 1 := pow_lt_one₀ zero_le hTwoValLt4 (by norm_num)
  exact lt_of_le_of_lt (hbound σ E hE) (mul_lt_of_lt_one_left (zero_lt_iff.2 hRNe14) hTwoValEq2)

theorem coordinate_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h0 : S.projectedUnitValuation 2 < 1 := by have := S.small; simpa using this
  by_cases h2 : (2 : F) = 0
  · rw [h2, Valuation.map_zero]; exact zero_lt_one
  have hd : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hw0 : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hTwoOrderZero : secondaryOrder (S.w d 2) = 0 := by have := S.const d 2; rwa [map_ofNat] at this
  exact lt_of_le_of_lt (le_of_dim_le_of_order_zero hd hw0 hTwoOrderZero (S.real2 2) (by rw [S.size d 2])) h0

theorem valuation_vector_max_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (E E' : F) : nu2 w v E ≤ max (nu2 w v (E - E')) (nu2 w v E') := by
  have h : w E ≤ max (w (E - E')) (w E') := by
    have := w.map_add (E - E') E'; rwa [sub_add_cancel] at this
  unfold nu2
  simp only [map_div₀, map_mul, map_pow]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (by gcongr; exact zero_le)
  · exact le_max_of_le_right (by gcongr; exact zero_le)

theorem coordinate_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne := fun i => h.ne (σ i)
  off := fun i j hij => h.off (σ i) (σ j) (fun e => hij (σ.injective e))
  exists_nondegenerate_index := by
    obtain ⟨i, j, hij⟩ := h.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem estimates_imply_product_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y d, AuxiliaryValuesBelowRadius D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u ∧ ∀ (σ : Perm (Fin 4)) E,
      IsAdmissibleAuxiliaryValue D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E →
        nu2 ((C.S y).w d) (u ∘ σ) E ≤ (C.S y).w d 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C y d
  have hBA := estimates_imply_coordinate_bound hG hQ K F D u huAdm hNormalized12 B hB C y d
  have hQ' := hQ K F D u huAdm hNormalized12 B hB C
  obtain ⟨⟨hAlg, hGInput4, hLocalBound, hLocalAux, hGlobalAux2, hGlobalEstimate2⟩, -⟩ := hG
  have h2 := coordinate_difference_bound (C.S y) d
  have hAp2 := (C.S y).ap d
  have hFrob7 := C.frob y d
  have key : ∀ (σ : Perm (Fin 4)) E,
      IsAdmissibleAuxiliaryValue D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E → nu2 ((C.S y).w d) (u ∘ σ) E ≤
        max ((C.S y).w d 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u)
        (to_absolute_value_apply D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0)) := by
    intro σ E hE
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        IsAdmissibleAuxiliaryValue D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
    have hEncodeEq2 : to_absolute_value_apply D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        nu2 ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold to_absolute_value_apply; rw [dif_pos hex]
    have hc := hex.choose_spec
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * hex.choose.1) = u ∘ hex.choose.1 := by
      ext i; simp
    have hN := ((hLocalAux K F D (u ∘ σ) (coordinate_product_bound huAdm σ) _ _ _ h2 hAp2 hFrob7).2 E hE).2
      (σ⁻¹ * hex.choose.1) hex.choose.2 (by simp [Perm.mul_apply, hc.1])
      (by rw [hcomp]; exact hc.2)
    rw [(hGInput4 K F D u huAdm _ _ _ h2 hAp2 hFrob7).2.1 σ] at hN
    have hNuEq : nu2 ((C.S y).w d) (u ∘ σ) hex.choose.2 =
        nu2 ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold nu2
      simp only [Function.comp_apply, hc.1, Equiv.prod_comp]
    rw [hEncodeEq2, ← hNuEq]
    exact le_trans (valuation_vector_max_bound _ _ E hex.choose.2) (max_le_max hN le_rfl)
  refine ⟨fun σ E hE => lt_of_le_of_lt (key σ E hE) (max_lt ?_ ?_), fun σ E hE =>
    le_trans (key σ E hE) (max_le le_rfl (hQ'.2 y d (σ 0)))⟩
  · have hR : ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u ≠ 0 := by rw [hBA.1]; exact hBA.2
    have hp : (C.S y).w d 2 ^ 49 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 hR) hp
  · obtain ⟨Y, -, hYBound, hYSpec⟩ := (hQ'.1.2 y).2 (σ 0) d |>.2 (by simp)
    rw [hBA.1]; exact lt_of_le_of_lt hYBound hYSpec

theorem local_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g * h) = logDeriv2 D g + logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring

theorem local_difference_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g / h) = logDeriv2 D g - logDeriv2 D h := by
  have h1 : logDeriv2 D (g / h * h) = logDeriv2 D (g / h) + logDeriv2 D h :=
    local_product_estimate D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring

theorem local_max_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    logDeriv2 D (a / c) = logDeriv2 D (a / b) + logDeriv2 D (b / c) := by
  rw [local_difference_estimate D ha hc, local_difference_estimate D ha hb,
    local_difference_estimate D hb hc]; ring

theorem local_height_estimate2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valuation_coordinate_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordValuation w (u ∘ σ) = maxCoordValuation w u := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · exact Finset.sup_le fun i _ => by
      have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
      simpa using this

theorem coordinate_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [valuation_coordinate_max]; rfl

theorem coordinate_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  have h : logDeriv2 D (u j / u i) = -logDeriv2 D (u i / u j) := by
    rw [local_difference_estimate D (hu j) (hu i), local_difference_estimate D (hu i) (hu j)]; ring
  rw [h, neg_pow, mul_comm (u j) (u i)]
  congr 1
  rw [show (-1 : F) ^ 7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg]

theorem coordinate_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ σ) = ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  simp only [coordinate_max_bound]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · exact Finset.sup_le fun c _ => by
      have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa using this

theorem coordinate_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F}
    (hR : ∀ σ : Perm (Fin 4), ArithmeticCore.DiophantineExamples.pairingGrowth D w δ (u ∘ σ) = ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u) (hL : AuxiliaryValuesBelowRadius D w δ q u)
    (τ : Perm (Fin 4)) : AuxiliaryValuesBelowRadius D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ * σ) E hE

theorem swap_pairs_eq_comp_perm2 {F : Type} (u : Fin 4 → F) :
    swapPairs3 u = u ∘ (swap 0 2 * swap 1 3 : Perm (Fin 4)) := by
  funext i; fin_cases i <;> rfl

theorem valuation_swap_pairs_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    orderWithinPairs w u = u ∘ ((if w (u 1) < w (u 0) then swap 0 1 else 1 : Perm (Fin 4)) *
      (if w (u 3) < w (u 2) then swap 2 3 else 1 : Perm (Fin 4))) := rfl

theorem swap_pairs_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D w (swapPairs3 u) = ArithmeticCore.DiophantineExamples.pairValuationMax D w u := by
  rw [swap_pairs_eq_comp_perm2]
  unfold ArithmeticCore.DiophantineExamples.pairValuationMax
  rw [coordinate_max_bound, coordinate_max_bound]
  simp [swap_apply_of_ne_of_ne, max_comm]

theorem swap_pairs_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D w (orderWithinPairs w u) = ArithmeticCore.DiophantineExamples.pairValuationMax D w u := by
  rw [valuation_swap_pairs_bound]
  unfold ArithmeticCore.DiophantineExamples.pairValuationMax
  rw [coordinate_max_bound, coordinate_max_bound]
  split_ifs <;> simp [swap_apply_of_ne_of_ne, coordinate_ratio_bound D w hu 1 0,
    coordinate_ratio_bound D w hu 3 2]

theorem valuation_swap_pairs_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (i : Fin 4) :
    w (u i) ≤ maxCoordValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem swap_pairs_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold pp logDeriv2
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp

theorem swap_pairs_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i : Fin 4)
    (hi : w (u i) ≤ w (u 3)) (h23 : w (u 2) = w (u 3)) :
    pp D w u i 2 ≤ max (pp D w u i 3) (pp D w u 2 3) := by
  have hm : logDeriv2 D (u 2 / u 3) = -logDeriv2 D (u 3 / u 2) := by
    rw [local_difference_estimate D (hu 2) (hu 3), local_difference_estimate D (hu 3) (hu 2)]; ring
  unfold pp
  rw [local_max_estimate D (hu i) (hu 3) (hu 2), hm]
  simp only [div_eq_mul_inv, Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, h23]
  rcases le_total (w (logDeriv2 D (u 3 / u 2))) (w (logDeriv2 D (u i * (u 3)⁻¹))) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have : w (logDeriv2 D (u i * (u 3)⁻¹) + logDeriv2 D (u 3 * (u 2)⁻¹)) ≤ w (logDeriv2 D (u i * (u 3)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl (by simpa [div_eq_mul_inv] using h))
    gcongr
  · refine le_trans ?_ (le_max_right _ _)
    have : w (logDeriv2 D (u i * (u 3)⁻¹) + logDeriv2 D (u 3 * (u 2)⁻¹)) ≤ w (logDeriv2 D (u 3 * (u 2)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le (by simpa [div_eq_mul_inv] using h) le_rfl)
    gcongr

theorem bound_of_theta_le_lt_one {s Θ t : Γ} (ht : t < 1) (hThetaLeT2 : Θ ≤ t) (hThetaLe8 : Θ ≤ s)
    (hs : s ≠ 0) : max (t ^ 7 * Θ ^ 4 / s ^ 3) (Θ ^ 7) ≤ 1 := by
  have hThetaLeOne4 : Θ ≤ 1 := hThetaLeT2.trans ht.le
  refine max_le ?_ (pow_le_one₀ zero_le hThetaLeOne4)
  have hLastNe4 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
  rw [div_le_iff₀ (zero_lt_iff.2 hLastNe4), one_mul]
  calc t ^ 7 * Θ ^ 4 ≤ 1 * Θ ^ 3 := by
        rw [pow_succ Θ 3, mul_comm (Θ ^ 3) Θ, ← mul_assoc]
        gcongr
        exact mul_le_one' (pow_le_one₀ zero_le ht.le) hThetaLeOne4
    _ ≤ s ^ 3 := by rw [one_mul]; exact pow_le_pow_left₀ zero_le hThetaLe8 3

theorem small_theta_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hVal01Eq3 : w (b 0) ≤ w (b 1)) (hL : w (lam D b) ≠ 0)
    (hFineThree : w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ 1) : pp D w b 0 3 ≤ pp D w b 1 3 := by
  have hl : lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hz : logDeriv2 D (b 0 / b 3) = lam D b * (normalizedLogDerivRatio D b + 1) := by
    rw [local_max_estimate D (hb 0) (hb 1) (hb 3)]
    have hl' : logDeriv2 D (b 1 / b 3) ≠ 0 := hl
    unfold normalizedLogDerivRatio lam; rw [mul_add, mul_div_cancel₀ _ hl', mul_one]
  have key : w (b 0) * w (normalizedLogDerivRatio D b + 1) ^ 7 ≤ w (b 1) := by
    rcases le_or_gt (w (normalizedLogDerivRatio D b)) 1 with h | h
    · have : w (normalizedLogDerivRatio D b + 1) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le h (by rw [Valuation.map_one]))
      calc w (b 0) * w (normalizedLogDerivRatio D b + 1) ^ 7 ≤ w (b 0) * 1 := by
            gcongr; exact pow_le_one₀ zero_le this
        _ ≤ w (b 1) := by rw [mul_one]; exact hVal01Eq3
    · have e : w (normalizedLogDerivRatio D b + 1) = w (normalizedLogDerivRatio D b) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact h)
      have e2 : w (b 0) * w (normalizedLogDerivRatio D b) ^ 7 = w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) * w (b 1) := by
        rw [← Valuation.map_pow, ← Valuation.map_mul, ← Valuation.map_mul]
        congr 1; field_simp [hb 1]
      rw [e, e2]
      calc w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) * w (b 1) ≤ 1 * w (b 1) := by gcongr
        _ = w (b 1) := one_mul _
  unfold pp
  have hLamEq11 : lam D b = logDeriv2 D (b 1 / b 3) := rfl
  rw [hz, ← hLamEq11, mul_pow]
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  calc w (b 0) * w (b 3) * (w (lam D b) ^ 7 * w (normalizedLogDerivRatio D b + 1) ^ 7)
      = (w (b 0) * w (normalizedLogDerivRatio D b + 1) ^ 7) * (w (b 3) * w (lam D b) ^ 7) := by ac_rfl
    _ ≤ w (b 1) * (w (b 3) * w (lam D b) ^ 7) := by gcongr
    _ = w (b 1) * w (b 3) * w (lam D b) ^ 7 := by ac_rfl

theorem valuation_bound_of_small_b {F : Type} [Field F] (w : Valuation F Γ) {b : Fin 4 → F}
    (hsum : ∑ i, b i = 0) (h23 : w (b 2) ≤ w (b 3)) (h3 : w (b 3) = maxCoordValuation w b)
    (hs : w (b 0 + b 1) < maxCoordValuation w b) : w (b 2) = w (b 3) := by
  refine le_antisymm h23 (not_lt.1 fun h => ?_)
  have e : b 2 + b 3 = -(b 0 + b 1) := by
    rw [Fin.sum_univ_four] at hsum; linear_combination hsum
  have := Valuation.map_add_eq_of_lt_right w h
  rw [e, Valuation.map_neg, h3] at this
  exact (ne_of_lt hs) this

theorem small_parameter_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (hVal01Eq3 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = maxCoordValuation w b) (hs : w (b 0 + b 1) < maxCoordValuation w b) (hL : w (lam D b) ≠ 0)
    (hFineThree : w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ 1) (hnn : ArithmeticCore.DiophantineExamples.pairValuationMax D w b < ArithmeticCore.DiophantineExamples.pairValuationSup D w b) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w b = pp D w b 1 3 := by
  have hSmallB := valuation_bound_of_small_b w hsum h23 h3 hs
  have hPair03Bound := small_theta_coordinate_bound D w hb hVal01Eq3 hL hFineThree
  have hVal03Le : w (b 0) ≤ w (b 3) := hVal01Eq3.trans (h3 ▸ valuation_swap_pairs_max w b 1)
  have h13 : w (b 1) ≤ w (b 3) := h3 ▸ valuation_swap_pairs_max w b 1
  have hPair02Bound := swap_pairs_difference_bound D w hb 0 hVal03Le hSmallB
  have hPairOneTwo := swap_pairs_difference_bound D w hb 1 h13 hSmallB
  have hBase := coordinate_ratio_bound D w hb
  have hPair01Le : pp D w b 0 1 ≤ ArithmeticCore.DiophantineExamples.pairValuationMax D w b := le_max_left _ _
  have hPair23Le : pp D w b 2 3 ≤ ArithmeticCore.DiophantineExamples.pairValuationMax D w b := le_max_right _ _
  set X := pp D w b 1 3
  have all : ∀ i j, pp D w b i j ≤ max X (ArithmeticCore.DiophantineExamples.pairValuationMax D w b) := by
    intro i j
    have A := le_trans hPair01Le (le_max_right X (ArithmeticCore.DiophantineExamples.pairValuationMax D w b))
    have B := le_trans hPair23Le (le_max_right X (ArithmeticCore.DiophantineExamples.pairValuationMax D w b))
    have C := le_trans hPair03Bound (le_max_left X (ArithmeticCore.DiophantineExamples.pairValuationMax D w b))
    have E := hPair02Bound.trans (max_le_max hPair03Bound hPair23Le)
    have G := hPairOneTwo.trans (max_le_max (le_refl X) hPair23Le)
    have H := le_max_left X (ArithmeticCore.DiophantineExamples.pairValuationMax D w b)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, swap_pairs_product_bound D w hb]
    · exact zero_le
    · exact A
    · exact E
    · exact C
    · rw [hBase]; exact A
    · exact zero_le
    · exact G
    · exact H
    · rw [hBase]; exact E
    · rw [hBase]; exact G
    · exact zero_le
    · exact B
    · rw [hBase]; exact C
    · rw [hBase]; exact H
    · rw [hBase]; exact B
    · exact zero_le
  have hle : ArithmeticCore.DiophantineExamples.pairValuationSup D w b ≤ max X (ArithmeticCore.DiophantineExamples.pairValuationMax D w b) := Finset.sup_le fun c _ => all c.1 c.2
  have hXLeSup : X ≤ ArithmeticCore.DiophantineExamples.pairValuationSup D w b :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w b c.1 c.2) (Finset.mem_univ (1, 3))
  refine le_antisymm ?_ hXLeSup
  rcases le_total X (ArithmeticCore.DiophantineExamples.pairValuationMax D w b) with h | h
  · rw [max_eq_right h] at hle; exact absurd (lt_of_lt_of_le hnn hle) (lt_irrefl _)
  · rwa [max_eq_left h] at hle

theorem valuation_bound_of_large_b {F : Type} [Field F] (w : Valuation F Γ) {b : Fin 4 → F}
    (hVal01Eq3 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3)) (h3 : w (b 3) = maxCoordValuation w b) :
    pairMaxRatio w b = w (b 1 / b 3) := by
  unfold pairMaxRatio
  rw [max_eq_right hVal01Eq3, max_eq_right h23,
    min_eq_left (h3 ▸ valuation_swap_pairs_max w b 1), ← h3, Valuation.map_div]

theorem large_parameter_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (h3 : w (b 3) = maxCoordValuation w b) : pp D w b 1 3 = w (b 1 / b 3 * lam D b ^ 7) := by
  unfold pp lam
  rw [← h3, ← Valuation.map_pow, ← Valuation.map_div]
  congr 1
  field_simp [hb 3]

theorem parameter_cases_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (hVal01Eq3 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = maxCoordValuation w b) (hs : w (b 0 + b 1) < maxCoordValuation w b) (hL : w (lam D b) ≠ 0)
    (hFineThree : w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ 1) (hnn : ArithmeticCore.DiophantineExamples.pairValuationMax D w b < ArithmeticCore.DiophantineExamples.pairValuationSup D w b)
    (hNotControlledEq : ¬ LocalConfiguration D w b → ArithmeticCore.DiophantineExamples.pairingGrowth D w δ b = (pairMaxRatio w b * ArithmeticCore.DiophantineExamples.pairValuationSup D w b) ^ 14)
    (hControlledEq : LocalConfiguration D w b → ArithmeticCore.DiophantineExamples.pairingGrowth D w δ b = (pairMaxRatio w b * ArithmeticCore.DiophantineExamples.pairValuationSup D w b) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ b ^ 8) :
    if w (b 0 + b 1) < w (b 1) then
      ArithmeticCore.DiophantineExamples.pairingGrowth D w δ b * w (b 1 / b 3) ^ 28 = w (b 1 * scaledPairSumHalfSymbol D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
    else ArithmeticCore.DiophantineExamples.pairingGrowth D w δ b = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  have hl : lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hep : ArithmeticCore.DiophantineExamples.pairValuationSup D w b = w (b 1 / b 3 * lam D b ^ 7) := by
    rw [small_parameter_estimate D w hb hsum hVal01Eq3 h23 h3 hs hL hFineThree hnn,
      large_parameter_estimate D w hb h3]
  have hDegreeEq22 := valuation_bound_of_large_b w hVal01Eq3 h23 h3
  have hControlledIff : LocalConfiguration D w b ↔ w (b 0 + b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [hControlledEq (hControlledIff.2 hc), hDegreeEq22, hep]
    have hVal01Eq4 : w (b 0) = w (b 1) := by
      refine le_antisymm hVal01Eq3 (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have hSmallB := valuation_bound_of_small_b w hsum h23 h3 hs
    have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ b = w (b 1 * b 1 * b 3 * b 3 * scaledPairSumHalfSymbol D δ b ^ 7 * b 3 ^ 3) := by
      unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
      rw [if_pos (hControlledIff.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, hVal01Eq4, hSmallB]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn : ¬ LocalConfiguration D w b := fun h => hc (hControlledIff.1 h)
    rw [hNotControlledEq hn, hDegreeEq22, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring

theorem valuation_coordinate_product {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (orderWithinPairs w u 0) ≤ w (orderWithinPairs w u 1) ∧ w (orderWithinPairs w u 2) ≤ w (orderWithinPairs w u 3) := by
  unfold orderWithinPairs
  split_ifs with h1 h2 h2 <;> simp only [Function.comp, Perm.coe_one, id,
      swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt ‹_› | exact not_lt.1 ‹_›

theorem valuation_coordinate_difference {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    orderWithinPairs w u 0 + orderWithinPairs w u 1 = u 0 + u 1 := by
  unfold orderWithinPairs
  split_ifs <;> simp [swap_apply_of_ne_of_ne, add_comm]

theorem coordinate_approximation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) :
    lam D (swapPairs3 b) = -lam D b := by
  show logDeriv2 D (b 3 / b 1) = -logDeriv2 D (b 1 / b 3)
  rw [local_difference_estimate D (hb 3) (hb 1), local_difference_estimate D (hb 1) (hb 3)]; ring

theorem approximable_family_of_coordinate_est : LocalAndDirectionalHypotheses → ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F) (Θ : Γ),
    w 2 < 1 → IsApproximateDerivation2 2 w δ → QuadraticCorrectionBounds w δ q → AuxiliaryValuesBelowRadius D w δ q u → ArithmeticCore.DiophantineExamples.pairValuationMax D w u < ArithmeticCore.DiophantineExamples.pairValuationSup D w u →
    w (u 0 + u 1) < maxCoordValuation w u → w (lam D (orderWithinPairs w u)) ≠ 0 → Θ ≠ 0 → Θ ≤ w 2 →
    (∀ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], w (b 3) = maxCoordValuation w b → Θ ≤ w (b 1 / b 3) ∧
      w ((b 0 + b 1) / b 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
      w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (b 1 / b 3) ^ 3) (Θ ^ 7)) →
    ∀ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], w (b 3) = maxCoordValuation w b →
      if w (b 0 + b 1) < w (b 1) then
        ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u * w (b 1 / b 3) ^ 28 = w (b 1 * scaledPairSumHalfSymbol D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
      else ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  intro G K F _ _ _ _ _ D u hu w δ q Θ h2 hap hFrob2 hValBound32 hnn hs hLamValNe _ hThetaLeT2 hThetaBound b hbMem49 h3
  have hsy := (G.1.2.1 K F D u hu w δ q h2 hap hFrob2).2.1
  have hNonzero := hu.ne
  obtain ⟨c1, -, hFineThree⟩ := hThetaBound b hbMem49 h3
  have hOrderCases : b = orderWithinPairs w u ∨ b = swapPairs3 (orderWithinPairs w u) := by simpa using hbMem49
  obtain ⟨σ, hbEq16, hVal01Eq3, h23, hDegreeMul2, hPermProp, hOrdPerm⟩ : ∃ σ : Perm (Fin 4), b = u ∘ σ ∧
      w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (b 0 + b 1) < maxCoordValuation w u ∧ w (lam D b) ≠ 0 ∧
      ArithmeticCore.DiophantineExamples.pairValuationMax D w b = ArithmeticCore.DiophantineExamples.pairValuationMax D w u := by
    have hDegreeLeOne3 := valuation_coordinate_product w u
    rcases hOrderCases with h | h <;> rw [h]
    · exact ⟨_, valuation_swap_pairs_bound w u, hDegreeLeOne3.1, hDegreeLeOne3.2, by rw [valuation_coordinate_difference]; exact hs,
        hLamValNe, swap_pairs_height_bound D w hNonzero⟩
    · have hsn : ∀ i, orderWithinPairs w u i ≠ 0 := by
        rw [valuation_swap_pairs_bound]; exact fun i => hNonzero _
      have hss : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (orderWithinPairs w u) := by
        rw [valuation_swap_pairs_bound]; exact local_height_estimate2 hu _
      have e : swapPairs3 (orderWithinPairs w u) 0 + swapPairs3 (orderWithinPairs w u) 1 = -(orderWithinPairs w u 0 + orderWithinPairs w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show orderWithinPairs w u 2 + orderWithinPairs w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin 4), orderWithinPairs w u = u ∘ π := ⟨_, valuation_swap_pairs_bound w u⟩
      refine ⟨π * (swap 0 2 * swap 1 3), by rw [swap_pairs_eq_comp_perm2, hπ]; rfl, hDegreeLeOne3.2, hDegreeLeOne3.1,
        ?_, ?_, ?_⟩
      · rw [e, Valuation.map_neg, valuation_coordinate_difference]; exact hs
      · rw [coordinate_approximation_bound D hsn, Valuation.map_neg]; exact hLamValNe
      · rw [swap_pairs_coordinate_bound, swap_pairs_height_bound D w hNonzero]
  subst hbEq16
  have hbs : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) := local_height_estimate2 hu σ
  have hb := hbs.ne
  have hActivePerm : AuxiliaryValuesBelowRadius D w δ q (u ∘ σ) := coordinate_pair_bound hsy hValBound32 σ
  have hnn' : ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ σ) := by
    rw [hOrdPerm, coordinate_scale_bound]; exact hnn
  have T := G.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap hFrob2 hActivePerm hnn'
  have hs0 : w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hb 1) (hb 3))
  have hPowerMap := hFineThree.trans (bound_of_theta_le_lt_one h2 hThetaLeT2 c1 hs0)
  have := parameter_cases_bound D w δ hb hbs.eq hVal01Eq3 h23 h3
    (by rw [valuation_coordinate_max]; exact hDegreeMul2) hPermProp hPowerMap hnn' (fun h => (T.2.1 h).2)
    (fun h => (T.2.2 h).1)
  rwa [hsy σ] at this

def projectDimension : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem project_dimension_coe (a : Multiplicative (ℝ ×ₗ ℤ)) :
    projectDimension (a : Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd a)).1, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem project_dimension_ne_zero_and_dim (x : Γ) (hx : x ≠ 0) :
    projectDimension x ≠ 0 ∧ size2 (projectDimension x) = size2 x ∧
      secondaryOrder (projectDimension x) = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
    rw [project_dimension_coe]
    refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩
    · unfold size2
      rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
        WithZero.unzero_coe]
      rfl
    · unfold secondaryOrder
      rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
      simp

theorem project_dimension_of_order_zero (x : Γ) (hx : secondaryOrder x = 0) : projectDimension x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact map_zero _
  | coe a =>
    unfold secondaryOrder at hx
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe, neg_eq_zero] at hx
    rw [project_dimension_coe]
    congr 1
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    simp only [toAdd_ofAdd, ofLex_toLex]
    exact Prod.ext rfl hx.symm

theorem project_dimension_monotone : Monotone projectDimension := by
  intro x y h
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_le
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨hx1, hx2, hx3⟩ := project_dimension_ne_zero_and_dim x hx
  obtain ⟨hy1, hy2, hy3⟩ := project_dimension_ne_zero_and_dim y hy
  exact le_of_dim_le_of_order_zero hx1 hy1 hx3 hy3 (by rw [hx2, hy2]; exact dim_le_of_le5 hx h)

theorem projected_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) :
    projectDimension (S.w d g) = S.projectedUnitValuation g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨hr, hlg, hTwoOrderZero⟩ := project_dimension_ne_zero_and_dim _ h1
  apply le_antisymm
  · exact le_of_dim_le_of_order_zero hr h0 hTwoOrderZero (S.real2 g) (by rw [hlg, S.size])
  · exact le_of_dim_le_of_order_zero h0 hr (S.real2 g) hTwoOrderZero (by rw [hlg, S.size])

theorem projected_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  by_cases hg : g = 0
  · simp [logDeriv2, hg]
  unfold logDeriv2
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem projected_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (g h : F) :
    v (g * h * logDeriv2 D (g / h) ^ 7) = v (h * g * logDeriv2 D (h / g) ^ 7) := by
  rw [← inv_div g h, projected_coordinate_bound, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm g h]

theorem valuation_scalar_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hVal01Eq3 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3)) :
    maxCoordValuation w b = max (w (b 1)) (w (b 3)) := by
  unfold maxCoordValuation
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact le_max_of_le_left hVal01Eq3
    · exact le_max_left _ _
    · exact le_max_of_le_right h23
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))

theorem projected_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    (∀ i, ∃ j, orderWithinPairs w u i = u j) ∧
    (orderWithinPairs w u 0 + orderWithinPairs w u 1 = u 0 + u 1 ∧ orderWithinPairs w u 2 + orderWithinPairs w u 3 = u 2 + u 3) ∧
    (∀ v : Valuation F Γ,
      v (orderWithinPairs w u 0 * orderWithinPairs w u 1 * logDeriv2 D (orderWithinPairs w u 0 / orderWithinPairs w u 1) ^ 7) =
        v (u 0 * u 1 * logDeriv2 D (u 0 / u 1) ^ 7) ∧
      v (orderWithinPairs w u 2 * orderWithinPairs w u 3 * logDeriv2 D (orderWithinPairs w u 2 / orderWithinPairs w u 3) ^ 7) =
        v (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7)) ∧
    w (orderWithinPairs w u 0) ≤ w (orderWithinPairs w u 1) ∧ w (orderWithinPairs w u 2) ≤ w (orderWithinPairs w u 3) := by
  unfold orderWithinPairs
  split_ifs with h1 h2 h2
  all_goals simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_def]
  all_goals norm_num
  · exact ⟨⟨add_comm _ _, add_comm _ _⟩,
      fun v => ⟨by simpa using projected_height_bound D v (u 1) (u 0),
      by simpa using projected_height_bound D v (u 3) (u 2)⟩, h1.le, h2.le⟩
  · exact ⟨add_comm _ _, fun v => by simpa using projected_height_bound D v (u 1) (u 0), h1.le,
      not_lt.mp h2⟩
  · exact ⟨add_comm _ _, fun v => by simpa using projected_height_bound D v (u 3) (u 2),
      not_lt.mp h1, h2.le⟩
  · exact ⟨not_lt.mp h1, not_lt.mp h2⟩

theorem pow_succ_lt_one {a : Γ} (h : a < 1) (n : ℕ) : a ^ (n + 1) < 1 := by
  rw [pow_succ']
  exact mul_lt_of_lt_of_le_one h (Right.pow_le_one_of_le h.le)

theorem small_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (Θ : Γ)
    (hsum : b 0 + b 1 + b 2 + b 3 = 0) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hl : lam D b ≠ 0) (hVal01Eq3 : v (b 0) ≤ v (b 1)) (h13 : v (b 1) ≤ v (b 3))
    (h2 : v 2 < 1) (hΘ : Θ ≠ 0) (hThetaLeT2 : Θ ≤ v 2) (c1 : Θ ≤ v (b 1 / b 3))
    (c2 : v ((b 0 + b 1) / b 3) ^ 7 ≤ max (v 2 ^ 7 * Θ ^ 4) (Θ ^ 7))
    (hFineThree : v (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ max (v 2 ^ 7 * Θ ^ 4 / v (b 1 / b 3) ^ 3) (Θ ^ 7)) :
    v (b 0 + b 1) < v (b 3) ∧
    v (b 0 * b 1 * logDeriv2 D (b 0 / b 1) ^ 7) < v (b 1 * b 3 * logDeriv2 D (b 1 / b 3) ^ 7) ∧
    v (b 2 * b 3 * logDeriv2 D (b 2 / b 3) ^ 7) < v (b 1 * b 3 * logDeriv2 D (b 1 / b 3) ^ 7) := by
  have hLamNe15 : logDeriv2 D (b 1 / b 3) ≠ 0 := hl
  have hValPos18 : 0 < v (b 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h3)
  have hThetaPos4 : 0 < Θ := zero_lt_iff.mpr hΘ
  have hThetaLeOne4 : Θ < 1 := lt_of_le_of_lt hThetaLeT2 h2
  have hM : max (v 2 ^ 7 * Θ ^ 4) (Θ ^ 7) < Θ := by
    apply max_lt
    · have : v 2 ^ 7 * Θ ^ 3 < 1 := mul_lt_of_lt_of_le_one (pow_succ_lt_one h2 6)
        (Right.pow_le_one_of_le hThetaLeOne4.le)
      calc v 2 ^ 7 * Θ ^ 4 = v 2 ^ 7 * Θ ^ 3 * Θ := by rw [pow_succ Θ 3, mul_assoc]
        _ < Θ := mul_lt_of_lt_one_left hThetaPos4 this
    · calc Θ ^ 7 = Θ ^ 6 * Θ := pow_succ Θ 6
        _ < Θ := mul_lt_of_lt_one_left hThetaPos4 (pow_succ_lt_one hThetaLeOne4 5)
  have he : v ((b 0 + b 1) / b 3) < 1 := by
    by_contra hcon
    have := one_le_pow₀ (n := 7) (not_lt.mp hcon)
    exact lt_irrefl (1 : Γ) (lt_of_le_of_lt (this.trans c2) (hM.trans hThetaLeOne4))
  have hA : v (b 0 + b 1) < v (b 3) := by
    have : v (b 0 + b 1) = v ((b 0 + b 1) / b 3) * v (b 3) := by
      rw [← Valuation.map_mul, div_mul_cancel₀ _ h3]
    rw [this]
    exact mul_lt_of_lt_one_left hValPos18 he
  have hX1 : v (b 1 / b 3) ≤ 1 := by rw [map_div₀]; exact (div_le_one₀ hValPos18).mpr h13
  have hRatioPos2 : 0 < v (b 1 / b 3) := lt_of_lt_of_le hThetaPos4 c1
  have hrX : v (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) * v (b 1 / b 3) < 1 := by
    rcases le_max_iff.mp hFineThree with hr | hr
    · have hRatioCubePos : 0 < v (b 1 / b 3) ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hRatioPos2.ne')
      have hX2 : 0 < v (b 1 / b 3) ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hRatioPos2.ne')
      have hRatioBound24 : v (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) * v (b 1 / b 3) ^ 3 ≤ v 2 ^ 7 * Θ ^ 4 :=
        (le_div_iff₀ hRatioCubePos).mp hr
      have hThetaLtRatio : v 2 ^ 7 * Θ ^ 4 < v (b 1 / b 3) ^ 2 := by
        have : v 2 ^ 7 * Θ ^ 2 < 1 := mul_lt_of_lt_of_le_one (pow_succ_lt_one h2 6)
          (Right.pow_le_one_of_le hThetaLeOne4.le)
        calc v 2 ^ 7 * Θ ^ 4 = v 2 ^ 7 * Θ ^ 2 * Θ ^ 2 := by rw [mul_assoc, ← pow_add]
          _ < Θ ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hΘ)) this
          _ ≤ v (b 1 / b 3) ^ 2 := pow_le_pow_left' c1 2
      have hSwapRight : v (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) * v (b 1 / b 3) * v (b 1 / b 3) ^ 2 <
          1 * v (b 1 / b 3) ^ 2 := by
        rw [one_mul, mul_assoc, ← pow_succ']
        exact lt_of_le_of_lt hRatioBound24 hThetaLtRatio
      exact lt_of_mul_lt_mul_right' hSwapRight
    · calc v (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) * v (b 1 / b 3) ≤ Θ ^ 7 * 1 := mul_le_mul' hr hX1
        _ < 1 := by rw [mul_one]; exact pow_succ_lt_one hThetaLeOne4 6
  have hProdPos2 : 0 < v (b 1 * b 3 * logDeriv2 D (b 1 / b 3) ^ 7) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ hLamNe15)
  refine ⟨hA, ?_, ?_⟩
  · have e : b 0 * b 1 * logDeriv2 D (b 0 / b 1) ^ 7 =
        (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7 * (b 1 / b 3)) * (b 1 * b 3 * logDeriv2 D (b 1 / b 3) ^ 7) := by
      unfold normalizedLogDerivRatio lam
      field_simp
    rw [e, Valuation.map_mul v _ (b 1 * b 3 * logDeriv2 D (b 1 / b 3) ^ 7),
      Valuation.map_mul v (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) (b 1 / b 3)]
    exact mul_lt_of_lt_one_left hProdPos2 hrX
  have hb2 : b 2 = -(b 0 + b 1) + -b 3 := by linear_combination hsum
  have hThirdEq3 : v (b 2) = v (b 3) := by
    rw [hb2, Valuation.map_add_eq_of_lt_right v
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact hA), Valuation.map_neg]
  have hTwoNe15 : b 2 ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hThirdEq3
    exact h3 ((Valuation.zero_iff v).1 hThirdEq3.symm)
  have hD : D (b 2 / b 3) =
      -(b 0 / b 3 * logDeriv2 D (b 0 / b 1) + (b 0 + b 1) / b 3 * logDeriv2 D (b 1 / b 3)) := by
    have e1 : b 2 / b 3 = -(b 0 / b 1 * (b 1 / b 3)) - b 1 / b 3 - 1 := by
      rw [hb2]; field_simp; ring
    rw [e1, map_sub, map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero]
    unfold logDeriv2
    simp only [smul_eq_mul]
    field_simp
    ring
  have hΛ : 0 < v (lam D b) ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl))
  have hRatioLamPos : 0 < v (b 1 / b 3) * v (lam D b) ^ 7 :=
    zero_lt_iff.mpr (mul_ne_zero hRatioPos2.ne' (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl)))
  have hDLt : v (D (b 2 / b 3)) ^ 7 < v (b 1 / b 3) * v (lam D b) ^ 7 := by
    rw [hD, Valuation.map_neg]
    rcases le_max_iff.mp (Valuation.map_add v (b 0 / b 3 * logDeriv2 D (b 0 / b 1))
      ((b 0 + b 1) / b 3 * logDeriv2 D (b 1 / b 3))) with h | h
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      have key : (b 0 / b 3 * logDeriv2 D (b 0 / b 1)) ^ 7 = ((b 0 / b 1) ^ 6 * (b 1 / b 3) ^ 5) *
          ((b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) * (b 1 / b 3)) * (b 1 / b 3 * lam D b ^ 7) := by
        unfold normalizedLogDerivRatio
        field_simp
      have hq : v (b 0 / b 1) ≤ 1 := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h1))).mpr hVal01Eq3
      rw [← Valuation.map_pow, key, Valuation.map_mul v (_ * _) (b 1 / b 3 * lam D b ^ 7),
        Valuation.map_mul v ((b 0 / b 1) ^ 6 * (b 1 / b 3) ^ 5) _,
        Valuation.map_mul v (b 1 / b 3) (lam D b ^ 7), Valuation.map_pow v (lam D b),
        Valuation.map_mul v (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) (b 1 / b 3)]
      apply mul_lt_of_lt_one_left hRatioLamPos
      rw [mul_comm]
      refine mul_lt_of_lt_of_le_one hrX ?_
      rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
      exact mul_le_one' (Right.pow_le_one_of_le hq) (Right.pow_le_one_of_le hX1)
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      rw [Valuation.map_mul, mul_pow]
      exact MulPosStrictMono.mul_lt_mul_of_pos_right hΛ
        (lt_of_le_of_lt c2 (lt_of_lt_of_le hM c1))
  have e2 : b 2 * b 3 * logDeriv2 D (b 2 / b 3) ^ 7 = (b 3 / b 2) ^ 6 * (D (b 2 / b 3) ^ 7 * b 3 ^ 2) := by
    unfold logDeriv2
    field_simp
  have hValFactor : b 1 * b 3 * logDeriv2 D (b 1 / b 3) ^ 7 = (b 1 / b 3 * lam D b ^ 7) * b 3 ^ 2 := by
    unfold lam
    field_simp
  have h32 : v (b 3 / b 2) = 1 := by rw [map_div₀, hThirdEq3, div_self hValPos18.ne']
  rw [e2, hValFactor, Valuation.map_mul v ((b 3 / b 2) ^ 6), Valuation.map_pow v (b 3 / b 2), h32, one_pow,
    one_mul, Valuation.map_mul, Valuation.map_mul v (b 1 / b 3 * lam D b ^ 7),
    Valuation.map_pow v (D (b 2 / b 3)), Valuation.map_mul v (b 1 / b 3),
    Valuation.map_pow v (lam D b)]
  exact MulPosStrictMono.mul_lt_mul_of_pos_right
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 (pow_ne_zero 2 h3))) hDLt

theorem valuation_coordinate_power_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (j : Fin 4) : w (u j) ≤ maxCoordValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)

theorem coordinate_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) (i j : Fin 4)
    (hVal01Eq3 : w (u 0 * u 1 * logDeriv2 D (u 0 / u 1) ^ 7) < w (u i * u j * logDeriv2 D (u i / u j) ^ 7))
    (h23 : w (u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7) < w (u i * u j * logDeriv2 D (u i / u j) ^ 7)) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D w u < ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
  have hA : 0 < maxCoordValuation w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).2 (hNonzero 0)))
    (valuation_coordinate_power_bound w u 0)
  have hinv : 0 < (maxCoordValuation w u ^ 2)⁻¹ := zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 2 hA.ne'))
  unfold ArithmeticCore.DiophantineExamples.pairValuationMax ArithmeticCore.DiophantineExamples.pairValuationSup
  refine lt_of_lt_of_le ?_
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  apply max_lt
  · simp only [pp]
    rw [div_eq_mul_inv _ (maxCoordValuation w u ^ 2), div_eq_mul_inv _ (maxCoordValuation w u ^ 2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv hVal01Eq3
  · simp only [pp]
    rw [div_eq_mul_inv _ (maxCoordValuation w u ^ 2), div_eq_mul_inv _ (maxCoordValuation w u ^ 2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv h23

theorem projected_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hNonzero : ∀ i, u i ≠ 0) (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (L Θ : Γ) (hL : L ≠ 0) (hΘ : Θ ≠ 0)
    (hThetaOrder : secondaryOrder Θ = 0) (h2 : Θ ≤ S.projectedUnitValuation 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.projectedUnitValuation (u 0 + u 1) < maxCoordValuation S.projectedUnitValuation u ∧ ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u := by
  obtain ⟨hLamNe14, -, hFiltration13, hFiltrationSwap⟩ := h1
  obtain ⟨pairIdx, ⟨hQuad, hPair23Lt3⟩, hP, hPairLeOuter, hOuterBound⟩ := projected_product_bound D (S.w d) u
  have hTwoValEq2 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  have hLamEq11 : lam D (orderWithinPairs (S.w d) u) ≠ 0 := fun h => hL (by rw [← hLamNe14, h, Valuation.map_zero])
  have hLamNe15 : lam D (swapPairs3 (orderWithinPairs (S.w d) u)) ≠ 0 := by
    have e : lam D (swapPairs3 (orderWithinPairs (S.w d) u)) = -lam D (orderWithinPairs (S.w d) u) := by
      unfold lam
      rw [← projected_coordinate_bound, inv_div]
      rfl
    rw [e]
    exact neg_ne_zero.mpr hLamEq11
  have hsum' : orderWithinPairs (S.w d) u 0 + orderWithinPairs (S.w d) u 1 + orderWithinPairs (S.w d) u 2 + orderWithinPairs (S.w d) u 3 = 0 := by
    rw [add_assoc (orderWithinPairs (S.w d) u 0 + orderWithinPairs (S.w d) u 1), hQuad, hPair23Lt3, ← add_assoc]
    exact hsum
  have key : ∀ b : Fin 4 → F, (∀ i, ∃ j, b i = u j) → lam D b ≠ 0 →
      b 0 + b 1 + b 2 + b 3 = 0 → S.w d (b 0) ≤ S.w d (b 1) → S.w d (b 3) = maxCoordValuation (S.w d) b →
      LocalRadiusBounds D (S.w d) (S.δ d) b Θ →
      S.projectedUnitValuation (b 0 + b 1) < S.projectedUnitValuation (b 3) ∧
      S.projectedUnitValuation (b 0 * b 1 * logDeriv2 D (b 0 / b 1) ^ 7) < S.projectedUnitValuation (b 1 * b 3 * logDeriv2 D (b 1 / b 3) ^ 7) ∧
      S.projectedUnitValuation (b 2 * b 3 * logDeriv2 D (b 2 / b 3) ^ 7) < S.projectedUnitValuation (b 1 * b 3 * logDeriv2 D (b 1 / b 3) ^ 7) := by
    intro b hbu hl hbs hVal01Eq3 h3 hH
    obtain ⟨c1, c2, hFineThree, -, -⟩ := hH h3
    have hbNe30 : ∀ i, b i ≠ 0 := fun i => by
      obtain ⟨j, hj⟩ := hbu i
      rw [hj]
      exact hNonzero j
    have h13 : S.w d (b 1) ≤ S.w d (b 3) := h3 ▸ valuation_coordinate_power_bound (S.w d) b 1
    have hThetaLeRatio2 := project_dimension_monotone c1
    have hC2 := project_dimension_monotone c2
    have hPowerMap := project_dimension_monotone hFineThree
    simp only [map_pow, map_mul, map_div₀, project_dimension_monotone.map_max,
      project_dimension_of_order_zero Θ hThetaOrder, projected_valuation_bound] at hThetaLeRatio2 hC2 hPowerMap
    exact small_power_estimate D S.projectedUnitValuation b Θ hbs (hbNe30 0) (hbNe30 1) (hbNe30 3) hl
      (coordinate_order_bound S d hVal01Eq3) (coordinate_order_bound S d h13) hTwoValEq2 hΘ h2
      (by simpa only [map_div₀] using hThetaLeRatio2) (by simpa only [map_pow, map_mul, map_div₀] using hC2)
      (by simpa only [map_pow, map_mul, map_div₀] using hPowerMap)
  rcases le_total (S.w d (orderWithinPairs (S.w d) u 1)) (S.w d (orderWithinPairs (S.w d) u 3)) with hc | hc
  · obtain ⟨hRatioBound24, hThetaLtRatio, hSwapRight⟩ := key (orderWithinPairs (S.w d) u) pairIdx hLamEq11 hsum' hPairLeOuter
      (by rw [valuation_scalar_bound (S.w d) _ hPairLeOuter hOuterBound, max_eq_right hc]) (hFiltration13)
    obtain ⟨i, hi⟩ := pairIdx 1
    obtain ⟨j, hj⟩ := pairIdx 3
    refine ⟨?_, ?_⟩
    · rw [← hQuad]
      exact lt_of_lt_of_le hRatioBound24 (hj ▸ valuation_coordinate_power_bound S.projectedUnitValuation u j)
    · apply coordinate_power_estimate D S.projectedUnitValuation u hNonzero i j
      · rw [← (hP S.projectedUnitValuation).1, ← hi, ← hj]
        exact hThetaLtRatio
      · rw [← (hP S.projectedUnitValuation).2, ← hi, ← hj]
        exact hSwapRight
  · have hnA : maxCoordValuation (S.w d) (swapPairs3 (orderWithinPairs (S.w d) u)) =
        max (S.w d (orderWithinPairs (S.w d) u 3)) (S.w d (orderWithinPairs (S.w d) u 1)) :=
      valuation_scalar_bound (S.w d) (swapPairs3 (orderWithinPairs (S.w d) u)) hOuterBound hPairLeOuter
    have hbu : ∀ i, ∃ j, swapPairs3 (orderWithinPairs (S.w d) u) i = u j := by
      intro i
      fin_cases i
      · exact pairIdx 2
      · exact pairIdx 3
      · exact pairIdx 0
      · exact pairIdx 1
    obtain ⟨hRatioBound24, hThetaLtRatio, hSwapRight⟩ := key (swapPairs3 (orderWithinPairs (S.w d) u)) hbu hLamNe15
      (by
        change orderWithinPairs (S.w d) u 2 + orderWithinPairs (S.w d) u 3 + orderWithinPairs (S.w d) u 0 + orderWithinPairs (S.w d) u 1 = 0
        rw [← hsum']
        ring)
      hOuterBound (by rw [hnA, max_eq_right hc]; rfl) hFiltrationSwap
    change S.projectedUnitValuation (orderWithinPairs (S.w d) u 2 + orderWithinPairs (S.w d) u 3) < S.projectedUnitValuation (orderWithinPairs (S.w d) u 1) at hRatioBound24
    change S.projectedUnitValuation (orderWithinPairs (S.w d) u 2 * orderWithinPairs (S.w d) u 3 * logDeriv2 D (orderWithinPairs (S.w d) u 2 / orderWithinPairs (S.w d) u 3) ^ 7) <
      S.projectedUnitValuation (orderWithinPairs (S.w d) u 3 * orderWithinPairs (S.w d) u 1 * logDeriv2 D (orderWithinPairs (S.w d) u 3 / orderWithinPairs (S.w d) u 1) ^ 7) at hThetaLtRatio
    change S.projectedUnitValuation (orderWithinPairs (S.w d) u 0 * orderWithinPairs (S.w d) u 1 * logDeriv2 D (orderWithinPairs (S.w d) u 0 / orderWithinPairs (S.w d) u 1) ^ 7) <
      S.projectedUnitValuation (orderWithinPairs (S.w d) u 3 * orderWithinPairs (S.w d) u 1 * logDeriv2 D (orderWithinPairs (S.w d) u 3 / orderWithinPairs (S.w d) u 1) ^ 7) at hSwapRight
    obtain ⟨i, hi⟩ := pairIdx 3
    obtain ⟨j, hj⟩ := pairIdx 1
    refine ⟨?_, ?_⟩
    · have e : u 0 + u 1 = -(orderWithinPairs (S.w d) u 2 + orderWithinPairs (S.w d) u 3) := by
        rw [hPair23Lt3]
        linear_combination hsum
      rw [e, Valuation.map_neg]
      exact lt_of_lt_of_le hRatioBound24 (hj ▸ valuation_coordinate_power_bound S.projectedUnitValuation u j)
    · apply coordinate_power_estimate D S.projectedUnitValuation u hNonzero i j
      · rw [← (hP S.projectedUnitValuation).1, ← hi, ← hj]
        exact hSwapRight
      · rw [← (hP S.projectedUnitValuation).2, ← hi, ← hj]
        exact hThetaLtRatio

theorem estimates_imply_power_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → secondaryOrder L = 0 → Θ ≠ 0 → secondaryOrder Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).projectedUnitValuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).projectedUnitValuation (u 0 + u 1) < maxCoordValuation (C.S y).projectedUnitValuation u ∧ ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S y).projectedUnitValuation u := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := huAdm.eq
    rwa [Fin.sum_univ_four] at this
  exact projected_power_estimate u hsum huAdm.ne (C.S y) d L Θ hL hΘ hThetaOrder h2 h1

theorem valuation_order_coe7 (c : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (c : Γ) = -(ofLex (Multiplicative.toAdd c)).2 := by
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem valuation_order_mul_eq_zero4 {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (x * y) = 0 := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]; exact hx0 ▸ hx
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]; exact hy0 ▸ hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy0
  rw [← WithZero.coe_mul, valuation_order_coe7]
  rw [valuation_order_coe7] at hx hy
  rw [toAdd_mul, ofLex_add, Prod.snd_add]
  omega

theorem valuation_order_pow_eq_zero3 {x : Γ} (hx : secondaryOrder x = 0) (n : ℕ) : secondaryOrder (x ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, ← WithZero.coe_one, valuation_order_coe7]; simp
  | succ n ih => rw [pow_succ]; exact valuation_order_mul_eq_zero4 ih hx

theorem valuation_order_div_eq_zero4 {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem coordinate_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) : S.projectedUnitValuation 2 < 1 := by
  have := S.small
  simpa using this

theorem coordinate_product_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : secondaryOrder M = 0)
    (h : S.w d g ≤ M) : S.projectedUnitValuation g ≤ M := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hMNe12 : M ≠ 0 := fun h0 => hgd (le_antisymm (h0 ▸ h) zero_le)
  apply le_of_dim_le_of_order_zero ((Valuation.ne_zero_iff _).2 hg) hMNe12 (S.real2 g) hM
  rw [← S.size d g]
  exact dim_le_of_le5 hgd h

theorem coordinate_ratio_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : secondaryOrder M = 0)
    (h : M ≤ S.w d g) : M ≤ S.projectedUnitValuation g := by
  by_cases hMNe12 : M = 0
  · rw [hMNe12]; exact zero_le
  have hg : g ≠ 0 := fun hg =>
    hMNe12 (le_antisymm (by rw [hg, Valuation.map_zero] at h; exact h) zero_le)
  apply le_of_dim_le_of_order_zero hMNe12 ((Valuation.ne_zero_iff _).2 hg) hM (S.real2 g)
  rw [← S.size d g]
  exact dim_le_of_le5 hMNe12 h

theorem coordinate_power_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : secondaryOrder M = 0)
    (h : S.w d g = M) : S.projectedUnitValuation g = M :=
  le_antisymm (coordinate_product_order_zero S d hM h.le) (coordinate_ratio_order_zero S d hM h.ge)

theorem coordinate_max_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 = S.projectedUnitValuation 2 := by
  have h := S.const d 2
  rw [map_ofNat] at h
  exact (coordinate_power_order_zero S d h rfl).symm

theorem valuation_element_order_bound {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    maxCoordValuation w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  simp [maxCoordValuation, Fin.univ_succ, Finset.sup_insert, max_assoc]

theorem valuation_tuple_order_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    orderWithinPairs w u 0 = (if w (u 1) < w (u 0) then u 1 else u 0) ∧
    orderWithinPairs w u 1 = (if w (u 1) < w (u 0) then u 0 else u 1) ∧
    orderWithinPairs w u 2 = (if w (u 3) < w (u 2) then u 3 else u 2) ∧
    orderWithinPairs w u 3 = (if w (u 3) < w (u 2) then u 2 else u 3) := by
  unfold orderWithinPairs
  split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem swap_pairs_apply_zero {F : Type} (a : Fin 4 → F) :
    swapPairs3 a 0 = a 2 ∧ swapPairs3 a 1 = a 3 ∧ swapPairs3 a 2 = a 0 ∧ swapPairs3 a 3 = a 1 := by
  simp [swapPairs3]

theorem valuation_swap_pairs_left {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (orderWithinPairs w u 1) = max (w (u 0)) (w (u 1)) := by
  rw [(valuation_tuple_order_bound w u).2.1]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

theorem valuation_swap_pairs_right {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (orderWithinPairs w u 3) = max (w (u 2)) (w (u 3)) := by
  rw [(valuation_tuple_order_bound w u).2.2.2]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

theorem valuation_swap_pairs_product {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (orderWithinPairs w u 0) ≤ w (orderWithinPairs w u 1) := by
  obtain ⟨e0, e1, -, -⟩ := valuation_tuple_order_bound w u
  rw [e0, e1]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem valuation_swap_pairs_difference {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (orderWithinPairs w u 2) ≤ w (orderWithinPairs w u 3) := by
  obtain ⟨-, -, e2, hValFactor⟩ := valuation_tuple_order_bound w u
  rw [e2, hValFactor]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem valuation_swap_pairs_ratio {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    orderWithinPairs w u 0 + orderWithinPairs w u 1 = u 0 + u 1 ∧ orderWithinPairs w u 2 + orderWithinPairs w u 3 = u 2 + u 3 := by
  obtain ⟨e0, e1, e2, hValFactor⟩ := valuation_tuple_order_bound w u
  rw [e0, e1, e2, hValFactor]
  constructor <;> split_ifs <;> ring

theorem valuation_swap_pairs_power {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hNonzero : ∀ i, u i ≠ 0) (i : Fin 4) : orderWithinPairs w u i ≠ 0 := by
  simp only [orderWithinPairs, Function.comp]
  exact hNonzero _

theorem valuation_swap_pairs_height {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    maxCoordValuation w (orderWithinPairs w u) = max (w (orderWithinPairs w u 1)) (w (orderWithinPairs w u 3)) ∧
    maxCoordValuation w (swapPairs3 (orderWithinPairs w u)) = max (w (orderWithinPairs w u 3)) (w (orderWithinPairs w u 1)) := by
  obtain ⟨a0, a1, a2, a3⟩ := swap_pairs_apply_zero (orderWithinPairs w u)
  rw [valuation_element_order_bound, valuation_element_order_bound, a0, a1, a2, a3,
    max_eq_right (valuation_swap_pairs_product w u), max_eq_right (valuation_swap_pairs_difference w u)]
  exact ⟨rfl, rfl⟩

theorem swapped_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) :
    S.projectedUnitValuation (orderWithinPairs (S.w d) u 1) = max (S.projectedUnitValuation (u 0)) (S.projectedUnitValuation (u 1)) ∧
    S.projectedUnitValuation (orderWithinPairs (S.w d) u 3) = max (S.projectedUnitValuation (u 2)) (S.projectedUnitValuation (u 3)) := by
  obtain ⟨-, e1, -, hValFactor⟩ := valuation_tuple_order_bound (S.w d) u
  rw [e1, hValFactor]
  constructor
  · split_ifs with h
    · exact (max_eq_left (coordinate_order_bound S d h.le)).symm
    · exact (max_eq_right (coordinate_order_bound S d (not_lt.1 h))).symm
  · split_ifs with h
    · exact (max_eq_left (coordinate_order_bound S d h.le)).symm
    · exact (max_eq_right (coordinate_order_bound S d (not_lt.1 h))).symm

theorem swapped_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g / h) = logDeriv2 D g - logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem swapped_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (a : Fin 4 → F) (L Θ : Γ)
    (hNonzero : ∀ i, a i ≠ 0) (hL : L ≠ 0) (hLOrder : secondaryOrder L = 0) (h2 : Θ ≤ S.projectedUnitValuation 2)
    (h23 : S.w d (a 2) ≤ S.w d (a 3)) (hs : S.w d (a 0 + a 1) < maxCoordValuation (S.w d) a)
    (hH : LocalRadiusBounds D (S.w d) (S.δ d) a Θ) (hLamNe14 : S.w d (lam D a) = L)
    (hdist : S.w d (a 0) ≠ S.w d (a 1)) (hVal01Eq2 : S.projectedUnitValuation (a 0) = S.projectedUnitValuation (a 1)) :
    S.projectedUnitValuation (logDeriv2 D (a 0 / a 1)) < L := by
  have hsum : S.w d (a 0 + a 1) = max (S.w d (a 0)) (S.w d (a 1)) :=
    Valuation.map_add_of_distinct_val _ hdist
  have hFirstMax3 : S.w d (a 3) = maxCoordValuation (S.w d) a := by
    rw [valuation_element_order_bound] at hs ⊢
    rw [hsum, max_eq_right h23] at hs
    rw [max_eq_right h23]
    rcases lt_max_iff.1 hs with h | h
    · exact absurd h (lt_irrefl _)
    · exact (max_eq_right h.le).symm
  obtain ⟨c1, -, hFineThree, -⟩ := hH hFirstMax3
  have hTwoValLt2 := coordinate_order_zero S
  have hThetaLeOne4 : Θ ≤ 1 := h2.trans hTwoValLt2.le
  have hs0 : S.w d (a 1 / a 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hNonzero 1) (hNonzero 3))
  have hb : S.w d (a 0 / a 1 * normalizedLogDerivRatio D a ^ 7) ≤ S.w d (2 ^ 7) := by
    refine hFineThree.trans (max_le ?_ ?_)
    · rw [map_pow, mul_div_assoc]
      refine (mul_le_mul_right ?_ _).trans (mul_one _).le
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hs0)), one_mul]
      calc Θ ^ 4 = Θ ^ 3 * Θ := pow_succ _ _
        _ ≤ Θ ^ 3 * 1 := mul_le_mul_right hThetaLeOne4 _
        _ = Θ ^ 3 := mul_one _
        _ ≤ _ := pow_le_pow_left' c1 3
    · rw [map_pow, coordinate_max_order_zero]
      exact pow_le_pow_left' h2 7
  have h0 := coordinate_order_bound S d hb
  have hLamNe17 : S.projectedUnitValuation (lam D a) = L := coordinate_power_order_zero S d hLOrder hLamNe14
  have hq : S.projectedUnitValuation (a 0 / a 1) = 1 := by
    rw [map_div₀, hVal01Eq2, div_self ((Valuation.ne_zero_iff _).2 (hNonzero 1))]
  rw [map_mul, hq, one_mul, map_pow, map_pow, normalizedLogDerivRatio, map_div₀, hLamNe17] at h0
  have h7 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h0
  by_contra hc
  have h1 : 1 ≤ S.projectedUnitValuation (logDeriv2 D (a 0 / a 1)) / L := by
    rw [le_div_iff₀ (zero_lt_iff.2 hL), one_mul]
    exact not_lt.1 hc
  exact absurd (h1.trans h7) (not_le.2 hTwoValLt2)

theorem swapped_scale_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g / h) = -logDeriv2 D (h / g) := by
  rw [swapped_pair_estimate hg hh, swapped_pair_estimate hh hg]
  ring

theorem swapped_max_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (hNonzero : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hL : L ≠ 0) (hLOrder : secondaryOrder L = 0)
    (h2 : Θ ≤ S.projectedUnitValuation 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.projectedUnitValuation (logDeriv2 D (orderWithinPairs S.projectedUnitValuation u 1 / orderWithinPairs (S.w d) u 1)) < L ∧
      S.projectedUnitValuation (logDeriv2 D (orderWithinPairs S.projectedUnitValuation u 3 / orderWithinPairs (S.w d) u 3)) < L := by
  obtain ⟨hl, hs, hNbImp, hLast19⟩ := h1
  have hbNe30 := valuation_swap_pairs_power (S.w d) u hNonzero
  obtain ⟨hb01, hSwapRatio2⟩ := valuation_swap_pairs_ratio (S.w d) u
  obtain ⟨hnb, hna⟩ := valuation_swap_pairs_height (S.w d) u
  have hNuEq10 : maxCoordValuation (S.w d) u = max (S.w d (orderWithinPairs (S.w d) u 1)) (S.w d (orderWithinPairs (S.w d) u 3)) := by
    rw [valuation_element_order_bound, valuation_swap_pairs_left, valuation_swap_pairs_right]
  obtain ⟨c0, c1, c2, hFineThree⟩ := valuation_tuple_order_bound S.projectedUnitValuation u
  obtain ⟨e0, e1, e2, hValFactor⟩ := valuation_tuple_order_bound (S.w d) u
  obtain ⟨a0, a1, a2, a3⟩ := swap_pairs_apply_zero (orderWithinPairs (S.w d) u)
  have hom1 : logDeriv2 D (1 : F) = 0 := by simp [logDeriv2]
  have hpos : (0 : Γ) < L := zero_lt_iff.2 hL
  constructor
  · rw [c1, e1]
    by_cases h0 : S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 0) <;> by_cases hd : S.w d (u 1) < S.w d (u 0)
    · rw [if_pos h0, if_pos hd, div_self (hNonzero 0), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (coordinate_order_bound S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have ht := swapped_ratio_estimate S d (orderWithinPairs (S.w d) u) L Θ hbNe30 hL hLOrder h2
        (valuation_swap_pairs_difference (S.w d) u) (by rw [hb01, hnb, ← hNuEq10]; exact hs) hNbImp hl
        (by rw [e0, e1, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [e0, e1, if_pos hd, if_pos hd]
            exact le_antisymm (coordinate_order_bound S d hd.le) (not_lt.1 h0))
      rwa [e0, e1, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (hNonzero 1), hom1, Valuation.map_zero]; exact hpos
  · rw [hFineThree, hValFactor]
    by_cases h0 : S.projectedUnitValuation (u 3) < S.projectedUnitValuation (u 2) <;> by_cases hd : S.w d (u 3) < S.w d (u 2)
    · rw [if_pos h0, if_pos hd, div_self (hNonzero 2), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (coordinate_order_bound S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have hane : ∀ i, swapPairs3 (orderWithinPairs (S.w d) u) i ≠ 0 := by
        intro i
        fin_cases i
        · exact a0 ▸ hbNe30 2
        · exact a1 ▸ hbNe30 3
        · exact a2 ▸ hbNe30 0
        · exact a3 ▸ hbNe30 1
      have hLamNe14 : S.w d (lam D (swapPairs3 (orderWithinPairs (S.w d) u))) = L := by
        rw [← hl]
        simp only [lam]
        rw [a1, a3, swapped_scale_estimate (hbNe30 3) (hbNe30 1), Valuation.map_neg]
      have ht := swapped_ratio_estimate S d (swapPairs3 (orderWithinPairs (S.w d) u)) L Θ hane hL hLOrder h2
        (by rw [a2, a3]; exact valuation_swap_pairs_product (S.w d) u)
        (by rw [a0, a1, hSwapRatio2, hsum, Valuation.map_neg, hna, max_comm, ← hNuEq10]; exact hs) hLast19 hLamNe14
        (by rw [a0, a1, e2, hValFactor, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [a0, a1, e2, hValFactor, if_pos hd, if_pos hd]
            exact le_antisymm (coordinate_order_bound S d hd.le) (not_lt.1 h0))
      rwa [a0, a1, e2, hValFactor, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (hNonzero 3), hom1, Valuation.map_zero]; exact hpos

theorem swapped_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (hNonzero : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hL : L ≠ 0) (hLOrder : secondaryOrder L = 0)
    (h2 : Θ ≤ S.projectedUnitValuation 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.projectedUnitValuation (lam D (orderWithinPairs S.projectedUnitValuation u)) = L := by
  obtain ⟨hx, hy⟩ := swapped_max_estimate S d u L Θ hNonzero hsum hL hLOrder h2 h1
  have hlb : S.projectedUnitValuation (lam D (orderWithinPairs (S.w d) u)) = L := coordinate_power_order_zero S d hLOrder h1.1
  have hbNe30 := valuation_swap_pairs_power (S.w d) u hNonzero
  have hSwapPower := valuation_swap_pairs_power S.projectedUnitValuation u hNonzero
  have key : lam D (orderWithinPairs S.projectedUnitValuation u) = lam D (orderWithinPairs (S.w d) u) +
      (logDeriv2 D (orderWithinPairs S.projectedUnitValuation u 1 / orderWithinPairs (S.w d) u 1) - logDeriv2 D (orderWithinPairs S.projectedUnitValuation u 3 / orderWithinPairs (S.w d) u 3)) := by
    simp only [lam]
    rw [swapped_pair_estimate (hSwapPower 1) (hSwapPower 3), swapped_pair_estimate (hbNe30 1) (hbNe30 3),
      swapped_pair_estimate (hSwapPower 1) (hbNe30 1), swapped_pair_estimate (hSwapPower 3) (hbNe30 3)]
    ring
  rw [key, Valuation.map_add_eq_of_lt_left _ ?_, hlb]
  rw [hlb]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)

theorem swapped_order_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (x1 denomElem shift17 fourthCoord : F) (Θ : Γ)
    (hThetaOrder : secondaryOrder Θ = 0) (h2 : Θ ≤ S.projectedUnitValuation 2) (hx3 : denomElem ≠ 0) (e1 : S.projectedUnitValuation x1 = S.projectedUnitValuation shift17)
    (hValFactor : S.projectedUnitValuation denomElem = S.projectedUnitValuation fourthCoord) (hd : S.w d fourthCoord = max (S.w d shift17) (S.w d fourthCoord) → Θ ≤ S.w d (shift17 / fourthCoord))
    (hc : S.projectedUnitValuation denomElem = max (S.projectedUnitValuation x1) (S.projectedUnitValuation denomElem)) : Θ ≤ S.projectedUnitValuation (x1 / denomElem) := by
  rcases lt_or_ge (S.w d fourthCoord) (S.w d shift17) with h | h
  · have h' := coordinate_order_bound S d h.le
    have heq : S.projectedUnitValuation x1 = S.projectedUnitValuation denomElem :=
      le_antisymm ((le_max_left _ _).trans hc.ge) (by rw [e1, hValFactor]; exact h')
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 hx3)]
    exact h2.trans (coordinate_order_zero S).le
  · have := coordinate_ratio_order_zero S d hThetaOrder (hd (max_eq_right h).symm)
    rw [map_div₀, e1, hValFactor, ← map_div₀]
    exact this

theorem swapped_dimension_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (s r t x : F) (M : Γ)
    (hM : secondaryOrder M = 0) (hd : S.w d (s / r) ^ 7 ≤ M) (hs : S.projectedUnitValuation t = S.projectedUnitValuation s) (hr : S.projectedUnitValuation x = S.projectedUnitValuation r) :
    S.projectedUnitValuation (t / x) ^ 7 ≤ M := by
  rw [map_div₀, hs, hr, ← map_div₀, ← map_pow]
  exact coordinate_product_order_zero S d hM (by rw [map_pow]; exact hd)

theorem swapped_approximation_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (hNonzero : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hThetaOrder : secondaryOrder Θ = 0)
    (h2 : Θ ≤ S.projectedUnitValuation 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    ∀ b ∈ [orderWithinPairs S.projectedUnitValuation u, swapPairs3 (orderWithinPairs S.projectedUnitValuation u)], S.projectedUnitValuation (b 3) = maxCoordValuation S.projectedUnitValuation b →
      Θ ≤ S.projectedUnitValuation (b 1 / b 3) ∧ S.projectedUnitValuation ((b 0 + b 1) / b 3) ^ 7 ≤ max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  obtain ⟨-, -, hNbImp, hLast19⟩ := h1
  have hSwapPower := valuation_swap_pairs_power S.projectedUnitValuation u hNonzero
  obtain ⟨hRatioA, hRatioB⟩ := valuation_swap_pairs_ratio S.projectedUnitValuation u
  obtain ⟨hb01, hSwapRatio2⟩ := valuation_swap_pairs_ratio (S.w d) u
  obtain ⟨hnb, hna⟩ := valuation_swap_pairs_height (S.w d) u
  obtain ⟨hnc, hnca⟩ := valuation_swap_pairs_height S.projectedUnitValuation u
  obtain ⟨a0, a1, a2, a3⟩ := swap_pairs_apply_zero (orderWithinPairs (S.w d) u)
  obtain ⟨hFZero14, f1, f2, hOrdered⟩ := swap_pairs_apply_zero (orderWithinPairs S.projectedUnitValuation u)
  obtain ⟨g1, hSpec⟩ := swapped_coordinate_estimate S d u
  have hRatioBound24 := valuation_swap_pairs_left S.projectedUnitValuation u
  have hSwapRight := valuation_swap_pairs_right S.projectedUnitValuation u
  have hM : secondaryOrder (max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7)) = 0 :=
    valuation_order_div_eq_zero4 (valuation_order_mul_eq_zero4 (valuation_order_pow_eq_zero3 (S.real2 2) 7)
      (valuation_order_pow_eq_zero3 hThetaOrder 4)) (valuation_order_pow_eq_zero3 hThetaOrder 7)
  have h23 : S.projectedUnitValuation (u 2 + u 3) = S.projectedUnitValuation (u 0 + u 1) := by rw [hsum, Valuation.map_neg]
  have hNuEq10 : maxCoordValuation S.projectedUnitValuation u = max (S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation u 1)) (S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation u 3)) := by
    rw [valuation_element_order_bound, hRatioBound24, hSwapRight]
  have hD : ∃ s r : F, S.projectedUnitValuation s = S.projectedUnitValuation (u 0 + u 1) ∧ S.projectedUnitValuation r = maxCoordValuation S.projectedUnitValuation u ∧
      S.w d (s / r) ^ 7 ≤ max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
    rw [← coordinate_max_order_zero S d]
    rcases le_total (S.w d (orderWithinPairs (S.w d) u 1)) (S.w d (orderWithinPairs (S.w d) u 3)) with h | h
    · refine ⟨_, _, by rw [hb01], ?_, (hNbImp (by rw [hnb, max_eq_right h])).2.1⟩
      have h' := coordinate_order_bound S d h
      rw [hNuEq10, hRatioBound24, hSwapRight, ← g1, ← hSpec, max_eq_right h']
    · refine ⟨_, _, by rw [a0, a1, hSwapRatio2, h23], ?_, (hLast19 (by rw [a3, hna, max_eq_right h])).2.1⟩
      have h' := coordinate_order_bound S d h
      rw [a3, hNuEq10, hRatioBound24, hSwapRight, ← g1, ← hSpec, max_eq_left h']
  obtain ⟨s, r, hs, hr, hsr⟩ := hD
  intro b hb hThreeMax
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨?_, swapped_dimension_estimate S d s r _ _ _ hM hsr (by rw [hRatioA, hs])
      (by rw [hThreeMax, hr, hnc, hNuEq10])⟩
    refine swapped_order_estimate S d _ _ (orderWithinPairs (S.w d) u 1) (orderWithinPairs (S.w d) u 3) Θ hThetaOrder h2 (hSwapPower 3)
      (by rw [hRatioBound24, g1]) (by rw [hSwapRight, hSpec]) (fun h => (hNbImp (by rw [hnb]; exact h)).1) (hThreeMax.trans hnc)
  · refine ⟨?_, swapped_dimension_estimate S d s r _ _ _ hM hsr (by rw [hFZero14, f1, hRatioB, h23, hs])
      (by rw [hThreeMax, hr, hnca, hNuEq10]; exact max_comm _ _)⟩
    rw [f1, hOrdered]
    refine swapped_order_estimate S d _ _ (orderWithinPairs (S.w d) u 3) (orderWithinPairs (S.w d) u 1) Θ hThetaOrder h2 (hSwapPower 1)
      (by rw [hSwapRight, hSpec]) (by rw [hRatioBound24, g1])
      (fun h => by have := (hLast19 (by rw [a3, hna]; exact h)).1; rwa [a1, a3] at this)
      (by have h := hThreeMax.trans hnca; rwa [hOrdered] at h)

theorem estimates_imply_swapped_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → secondaryOrder L = 0 → Θ ≠ 0 → secondaryOrder Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).projectedUnitValuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).projectedUnitValuation (lam D (orderWithinPairs (C.S y).projectedUnitValuation u)) = L ∧
      ∀ b ∈ [orderWithinPairs (C.S y).projectedUnitValuation u, swapPairs3 (orderWithinPairs (C.S y).projectedUnitValuation u)], (C.S y).projectedUnitValuation (b 3) = maxCoordValuation (C.S y).projectedUnitValuation b →
        Θ ≤ (C.S y).projectedUnitValuation (b 1 / b 3) ∧ (C.S y).projectedUnitValuation ((b 0 + b 1) / b 3) ^ 7 ≤ max ((C.S y).projectedUnitValuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := huAdm.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  exact ⟨swapped_power_estimate (C.S y) d u L Θ huAdm.ne hsum hL hLOrder h2 h1,
    swapped_approximation_estimate (C.S y) d u L Θ huAdm.ne hsum hThetaOrder h2 h1⟩

def eraseValuationOrder3 : Γ →*₀ Γ :=
  WithZero.map'
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        apply ofLex.injective
        ext
        · rfl
        · simp }

theorem erase_valuation_order_of_ne_zero {γ : Γ} (h : γ ≠ 0) :
    eraseValuationOrder3 γ =
      ((Multiplicative.ofAdd (toLex (size2 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [← WithZero.coe_unzero h]
  unfold eraseValuationOrder3 size2
  rw [WithZero.map'_coe, dif_neg h]
  rfl

theorem erase_valuation_order_monotone2 : Monotone eraseValuationOrder3 := by
  intro a b hab
  by_cases ha : a = 0
  · rw [ha, map_zero]; exact zero_le'
  have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ hab) zero_le')
  have hl := dim_le_of_le5 ha hab
  rw [erase_valuation_order_of_ne_zero ha, erase_valuation_order_of_ne_zero hb, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases hl.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem erase_valuation_order_of_zero_order {γ : Γ} (h : secondaryOrder γ = 0) : eraseValuationOrder3 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [erase_valuation_order_of_ne_zero h0]
  unfold size2
  unfold secondaryOrder at h
  rw [dif_neg h0, neg_eq_zero] at h
  rw [dif_neg h0]
  conv_rhs => rw [← WithZero.coe_unzero h0]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · rfl
  · exact h.symm

theorem erase_valuation_order_max (a b : Γ) :
    eraseValuationOrder3 (max a b) = max (eraseValuationOrder3 a) (eraseValuationOrder3 b) :=
  erase_valuation_order_monotone2.map_max

theorem erased_valuation_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) :
    eraseValuationOrder3 (S.w d g) = S.projectedUnitValuation g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h2 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  rw [← erase_valuation_order_of_zero_order (S.real2 g), erase_valuation_order_of_ne_zero h1,
    erase_valuation_order_of_ne_zero h2, S.size]

theorem erased_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logDeriv2 D (a / b) = (D a * b - a * D b) / (a * b) := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem erased_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : logDeriv2 D (b / a) = -logDeriv2 D (a / b) := by
  rw [erased_coordinate_estimate D hb ha, erased_coordinate_estimate D ha hb]
  field_simp
  ring

theorem erased_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : Fin 4 → F) (h1 : x 1 ≠ 0) (h3 : x 3 ≠ 0) :
    lam D (swapPairs3 x) = -lam D x := by
  unfold lam
  exact erased_height_estimate D h1 h3

theorem swap_pairs_involutive3 {F : Type} (x : Fin 4 → F) : swapPairs3 (swapPairs3 x) = x := by
  funext i
  fin_cases i <;> rfl

theorem valuation_swap_pairs_invariant {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    orderWithinPairs w (swapPairs3 u) = swapPairs3 (orderWithinPairs w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [orderWithinPairs, swapPairs3, h1, h2, swap_apply_def]

theorem valuation_vector_dim_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    maxCoordValuation w v = max (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · have h : ∀ i, w (v i) ≤ maxCoordValuation w v := fun i =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem valuation_vector_order_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordValuation w (v ∘ σ) = maxCoordValuation w v := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem valuation_vector_comparison {F : Type} [Field F] (w w' : Valuation F Γ) (v : Fin 4 → F) :
    maxCoordValuation w (orderWithinPairs w' v) = maxCoordValuation w v := by
  unfold orderWithinPairs
  rw [← Equiv.Perm.coe_mul]
  exact valuation_vector_order_bound w v _

theorem valuation_vector_product_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    maxCoordValuation w (swapPairs3 v) = maxCoordValuation w v := by
  rw [valuation_vector_dim_bound, valuation_vector_dim_bound]
  exact max_comm _ _

theorem valuation_vector_difference_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (h : ∀ i, v i ≠ 0) (i : Fin 4) : orderWithinPairs w v i ≠ 0 := by
  unfold orderWithinPairs
  exact h _

theorem valuation_pair_comparison2 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w b = w a := by
  have e : b = (a + b) + -a := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]

theorem valuation_comparison_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h := by
  by_contra hc
  exact absurd (coordinate_order_bound S d (not_lt.1 hc)) (not_le.2 hgh)

theorem coordinate_comparison_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (v : Fin 4 → F) (i : Fin 4)
    (h : S.w d (v i) = maxCoordValuation (S.w d) v) : S.projectedUnitValuation (v i) = maxCoordValuation S.projectedUnitValuation v := by
  apply le_antisymm (Finset.le_sup (f := fun i => S.projectedUnitValuation (v i)) (Finset.mem_univ i))
  refine Finset.sup_le fun j _ => coordinate_order_bound S d ?_
  rw [h]
  exact Finset.le_sup (f := fun i => S.w d (v i)) (Finset.mem_univ j)

theorem bound_of_theta_le_a_sq {A2 Θ X : Γ} (hΘ : Θ ≠ 0) (hThetaLeT2 : Θ ≤ A2) (h2 : A2 < 1)
    (hX : Θ ≤ X) : max (A2 ^ 7 * Θ ^ 4 / X ^ 3) (Θ ^ 7) < 1 := by
  have hThetaPos2 : 0 < Θ := zero_lt_iff.2 hΘ
  have hThetaLeOne4 : Θ < 1 := lt_of_le_of_lt hThetaLeT2 h2
  have hXCubePos : 0 < X ^ 3 := pow_pos (lt_of_lt_of_le hThetaPos2 hX) 3
  apply max_lt
  · rw [div_lt_one₀ hXCubePos]
    have h7 : A2 ^ 7 ≤ 1 := pow_le_one₀ zero_le h2.le
    calc A2 ^ 7 * Θ ^ 4 = (A2 ^ 7 * Θ) * Θ ^ 3 := by rw [mul_assoc, ← pow_succ']
      _ < Θ ^ 3 := mul_lt_of_lt_one_left (pow_pos hThetaPos2 3)
          (lt_of_le_of_lt (mul_le_of_le_one_left zero_le h7) hThetaLeOne4)
      _ ≤ X ^ 3 := pow_le_pow_left₀ zero_le hX 3
  · exact pow_lt_one₀ zero_le hThetaLeOne4 (by norm_num)

theorem theta_coordinate_estimate2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) (Θ : Γ)
    (hThetaOrder : secondaryOrder Θ = 0) (hH : LocalRadiusBounds D (S.w d) (S.δ d) b Θ) (hThreeMax : S.w d (b 3) = maxCoordValuation (S.w d) b) :
    Θ ≤ S.projectedUnitValuation (b 1 / b 3) ∧ S.projectedUnitValuation ((b 0 + b 1) / b 3) ^ 7 ≤ max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
      S.projectedUnitValuation (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4 / S.projectedUnitValuation (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  obtain ⟨h1, h2, h3, -⟩ := hH hThreeMax
  have hw := erased_valuation_estimate S d
  have hSqEq7 := erase_valuation_order_of_zero_order hThetaOrder
  refine ⟨?_, ?_, ?_⟩
  · have := erase_valuation_order_monotone2 h1
    rwa [hSqEq7, hw] at this
  · have := erase_valuation_order_monotone2 h2
    simp only [erase_valuation_order_max, map_div₀, map_mul, map_pow, hw, hSqEq7] at this
    simpa only [map_mul, map_pow, map_div₀] using this
  · have := erase_valuation_order_monotone2 h3
    simp only [erase_valuation_order_max, map_div₀, map_mul, map_pow, hw, hSqEq7] at this
    simpa only [map_mul, map_pow, map_div₀] using this

theorem theta_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b b' : Fin 4 → F) (h0 : b' 0 = b 1)
    (h1 : b' 1 = b 0) (h3 : b' 3 = b 3) (hb : ∀ i, b i ≠ 0) (hVal01Eq2 : w (b 0) = w (b 1))
    (hLamNe14 : lam D b' ≠ 0) {M : Γ} (hM : M < 1) (h : w (b' 0 / b' 1 * normalizedLogDerivRatio D b' ^ 7) ≤ M) :
    w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ M := by
  unfold normalizedLogDerivRatio lam at *
  simp only [h0, h1, h3] at h hLamNe14
  have hx : logDeriv2 D (b 1 / b 0) = -logDeriv2 D (b 0 / b 1) := erased_height_estimate D (hb 0) (hb 1)
  have hxy : logDeriv2 D (b 0 / b 3) = logDeriv2 D (b 0 / b 1) + logDeriv2 D (b 1 / b 3) := by
    rw [erased_coordinate_estimate D (hb 0) (hb 3), erased_coordinate_estimate D (hb 0) (hb 1),
      erased_coordinate_estimate D (hb 1) (hb 3)]
    have := hb 0
    have := hb 1
    have := hb 3
    field_simp
    ring
  rw [hx, hxy] at h
  rw [hxy] at hLamNe14
  have hw01 : w (b 0 / b 1) = 1 := by
    rw [map_div₀, hVal01Eq2, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  have hRatio10One : w (b 1 / b 0) = 1 := by
    rw [map_div₀, hVal01Eq2, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  rw [map_mul, hRatio10One, one_mul, map_pow] at h
  rw [map_mul, hw01, one_mul, map_pow]
  generalize logDeriv2 D (b 0 / b 1) = x at h hLamNe14 ⊢
  generalize logDeriv2 D (b 1 / b 3) = y at h hLamNe14 ⊢
  have hlt : w (-x / (x + y)) < 1 := by
    by_contra hc
    exact absurd (lt_of_le_of_lt (le_trans (one_le_pow₀ (not_lt.1 hc)) h) hM) (lt_irrefl _)
  have hpos : 0 < w (x + y) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hLamNe14)
  rw [map_div₀, Valuation.map_neg, div_lt_one₀ hpos] at hlt
  have hy : w y = w (x + y) := by
    have e : y = (x + y) + -x := by ring
    rw [e, Valuation.map_add_eq_of_lt_left w (by rwa [Valuation.map_neg])]
    congr 1
    ring
  have heq : w (x / y) = w (-x / (x + y)) := by
    rw [map_div₀, map_div₀, Valuation.map_neg, hy]
  rw [heq]
  exact h

theorem theta_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (p q : F) (hp : p ≠ 0) (hq : q ≠ 0) (hr : -1 - q * (1 + p) ≠ 0)
    (hDerivNe26 : D q ≠ 0) :
    D (-1 - q * (1 + p)) / (-1 - q * (1 + p)) / -(D q / q) * (-1 - q * (1 + p)) =
      q * (1 + p) + q * p * (D p / p / (D q / q)) := by
  have hD : D (-1 - q * (1 + p)) = -(D q * (1 + p) + q * D p) := by
    simp only [map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero, map_add,
      smul_eq_mul]
    ring
  rw [hD]
  generalize -1 - q * (1 + p) = r at hr ⊢
  field_simp

theorem theta_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (hWitness : ∀ i, v i ≠ 0) (h0 : w (v 0) = w (v 3))
    (h1 : w (v 1) = w (v 3)) (h2 : w (v 2) = w (v 3)) {M : Γ}
    (hA : w (v 0 / v 1 * normalizedLogDerivRatio D v ^ 7) ≤ M) (hE : w ((v 0 + v 1) / v 3) ^ 7 ≤ M) :
    w (swapPairs3 v 0 / swapPairs3 v 1 * normalizedLogDerivRatio D (swapPairs3 v) ^ 7) ≤ M := by
  have e0 : swapPairs3 v 0 = v 2 := rfl
  have e1 : swapPairs3 v 1 = v 3 := rfl
  have hValFactor : swapPairs3 v 3 = v 1 := rfl
  have hValThreeNe : w (v 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (hWitness 3)
  have hw01 : w (v 0 / v 1) = 1 := by rw [map_div₀, h0, h1, div_self hValThreeNe]
  have hRatio03Unit : w (v 0 / v 3) = 1 := by rw [map_div₀, h0, div_self hValThreeNe]
  have hRatio23One : w (v 2 / v 3) = 1 := by rw [map_div₀, h2, div_self hValThreeNe]
  unfold normalizedLogDerivRatio lam at hA ⊢
  rw [e0, e1, hValFactor]
  rw [map_mul, hw01, one_mul, map_pow] at hA
  rw [map_mul, hRatio23One, one_mul, map_pow]
  by_cases hl : logDeriv2 D (v 1 / v 3) = 0
  · rw [erased_height_estimate D (hWitness 1) (hWitness 3), hl, neg_zero, div_zero, Valuation.map_zero,
      zero_pow (by norm_num)]
    exact zero_le
  have key : logDeriv2 D (v 2 / v 3) / logDeriv2 D (v 3 / v 1) * (v 2 / v 3) =
      (v 0 + v 1) / v 3 + v 0 / v 3 * (logDeriv2 D (v 0 / v 1) / logDeriv2 D (v 1 / v 3)) := by
    have := hWitness 0
    have := hWitness 1
    have := hWitness 3
    have hThirdEq3 : v 2 = -(v 0 + v 1 + v 3) := by linear_combination hsum
    have hr : v 2 / v 3 = -1 - v 1 / v 3 * (1 + v 0 / v 1) := by
      rw [hThirdEq3]
      field_simp
      ring
    have he : (v 0 + v 1) / v 3 = v 1 / v 3 * (1 + v 0 / v 1) := by
      field_simp
      ring
    have hVal03Le : v 0 / v 3 = v 1 / v 3 * (v 0 / v 1) := by
      field_simp
    have hr0 : -1 - v 1 / v 3 * (1 + v 0 / v 1) ≠ 0 := hr ▸ div_ne_zero (hWitness 2) (hWitness 3)
    have hDerivNe26 : D (v 1 / v 3) ≠ 0 := fun h => hl (by unfold logDeriv2; rw [h, zero_div])
    rw [erased_height_estimate D (hWitness 1) (hWitness 3), he, hVal03Le]
    unfold logDeriv2
    rw [hr]
    exact theta_ratio_estimate D _ _ (div_ne_zero (hWitness 0) (hWitness 1)) (div_ne_zero (hWitness 1) (hWitness 3)) hr0 hDerivNe26
  have hT : w (logDeriv2 D (v 2 / v 3) / logDeriv2 D (v 3 / v 1)) ≤
      max (w ((v 0 + v 1) / v 3)) (w (logDeriv2 D (v 0 / v 1) / logDeriv2 D (v 1 / v 3))) := by
    have := congrArg w key
    rw [map_mul, hRatio23One, mul_one] at this
    rw [this]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
    rw [map_mul, hRatio03Unit, one_mul]
  refine le_trans (pow_le_pow_left₀ zero_le hT 7) ?_
  rcases le_total (w ((v 0 + v 1) / v 3)) (w (logDeriv2 D (v 0 / v 1) / logDeriv2 D (v 1 / v 3))) with h | h
  · rw [max_eq_right h]; exact hA
  · rw [max_eq_left h]; exact hE

theorem theta_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) (Θ : Γ)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (hNonzero : ∀ i, u i ≠ 0) (hΘ : Θ ≠ 0) (hThetaOrder : secondaryOrder Θ = 0)
    (hThetaLeT2 : Θ ≤ S.projectedUnitValuation 2) (hc : S.projectedUnitValuation (u 0 + u 1) < maxCoordValuation S.projectedUnitValuation u)
    (hd : S.w d (u 0 + u 1) < maxCoordValuation (S.w d) u) (hLamNe14 : lam D (orderWithinPairs (S.w d) u) ≠ 0)
    (hFiltration13 : LocalRadiusBounds D (S.w d) (S.δ d) (orderWithinPairs (S.w d) u) Θ)
    (hFiltrationSwap : LocalRadiusBounds D (S.w d) (S.δ d) (swapPairs3 (orderWithinPairs (S.w d) u)) Θ)
    (h3 : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation u 3) = maxCoordValuation S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation u)) :
    S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation u 0 / orderWithinPairs S.projectedUnitValuation u 1 * normalizedLogDerivRatio D (orderWithinPairs S.projectedUnitValuation u) ^ 7) ≤
      max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4 / S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation u 1 / orderWithinPairs S.projectedUnitValuation u 3) ^ 3) (Θ ^ 7) := by
  have h2 : S.projectedUnitValuation 2 < 1 := S.small
  have hSum23Neg : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hPair23Lt5 : S.projectedUnitValuation (u 2 + u 3) < maxCoordValuation S.projectedUnitValuation u := by rw [hSum23Neg, Valuation.map_neg]; exact hc
  have hW23LtMax : S.w d (u 2 + u 3) < maxCoordValuation (S.w d) u := by rw [hSum23Neg, Valuation.map_neg]; exact hd
  rw [valuation_vector_comparison] at h3
  have hn3 : ¬ S.projectedUnitValuation (u 3) < S.projectedUnitValuation (u 2) := by
    intro hlt
    have hs : orderWithinPairs S.projectedUnitValuation u 3 = u 2 := by
      unfold orderWithinPairs
      rw [if_pos hlt]
      split_ifs <;> simp [swap_apply_def]
    rw [hs] at h3
    have e : S.projectedUnitValuation (u 2 + u 3) = S.projectedUnitValuation (u 2) := Valuation.map_add_eq_of_lt_left _ hlt
    rw [e, h3] at hPair23Lt5
    exact lt_irrefl _ hPair23Lt5
  have hOrderedThree : orderWithinPairs S.projectedUnitValuation u 3 = u 3 := by
    unfold orderWithinPairs
    rw [if_neg hn3]
    split_ifs <;> simp [swap_apply_def]
  rw [hOrderedThree] at h3
  have hW2EqW3_2 : S.projectedUnitValuation (u 2) = S.projectedUnitValuation (u 3) :=
    valuation_pair_comparison2 _ (by rw [add_comm, h3]; exact hPair23Lt5)
  have hnz : ∀ (w : Valuation F Γ) i, w (u i) ≠ 0 := fun w i => (Valuation.ne_zero_iff _).2 (hNonzero i)
  by_cases hThreeIsMax : S.w d (u 3) = maxCoordValuation (S.w d) u
  · have hW2EqW3 : S.w d (u 2) = S.w d (u 3) :=
      valuation_pair_comparison2 _ (by rw [add_comm, hThreeIsMax]; exact hW23LtMax)
    have hNotLt32 : ¬ S.w d (u 3) < S.w d (u 2) := by rw [hW2EqW3]; exact lt_irrefl _
    rcases lt_trichotomy (S.projectedUnitValuation (u 0)) (S.projectedUnitValuation (u 1)) with hVal01Eq3 | hVal01Eq3 | hVal01Eq3
    · have hn : ¬ S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 0) := not_lt.2 hVal01Eq3.le
      have hnd : ¬ S.w d (u 1) < S.w d (u 0) := not_lt.2 (valuation_comparison_estimate S d hVal01Eq3).le
      have hsA : orderWithinPairs S.projectedUnitValuation u = u := by unfold orderWithinPairs; rw [if_neg hn, if_neg hn3]; rfl
      have hsB : orderWithinPairs (S.w d) u = u := by unfold orderWithinPairs; rw [if_neg hnd, if_neg hNotLt32]; rfl
      rw [hsB] at hFiltration13
      rw [hsA]
      exact (theta_coordinate_estimate2 S d u Θ hThetaOrder hFiltration13 hThreeIsMax).2.2
    · have hn : ¬ S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 0) := by rw [hVal01Eq3]; exact lt_irrefl _
      have hsA : orderWithinPairs S.projectedUnitValuation u = u := by unfold orderWithinPairs; rw [if_neg hn, if_neg hn3]; rfl
      rw [hsA]
      by_cases hb : S.w d (u 1) < S.w d (u 0)
      · have hsB : orderWithinPairs (S.w d) u = u ∘ swap 0 1 :=     by unfold orderWithinPairs; rw [if_pos hb, if_neg hNotLt32]; rfl
        rw [hsB] at hFiltration13 hLamNe14
        have hThreeMax : S.w d ((u ∘ swap 0 1) 3) = maxCoordValuation  (S.w d) (u ∘ swap 0 1) := by
          rw [valuation_vector_order_bound]
          simpa [swap_apply_def] using hThreeIsMax
        obtain ⟨c1, -, hFineThree⟩ := theta_coordinate_estimate2                 S d _ Θ hThetaOrder hFiltration13 hThreeMax
        have hX : S.projectedUnitValuation ((u ∘ swap 0 1) 1 / (u ∘ swap  0   1) 3) = S.projectedUnitValuation (u 1 / u 3) := by
          simp only [Function.comp_apply, swap_apply_right,    map_div₀, hVal01Eq3]
          rw [show swap (0 : Fin 4) 1 3 = 3 by decide]
        rw [hX] at c1 hFineThree
        exact theta_product_estimate D S.projectedUnitValuation u (u ∘                   swap 0 1) (by simp) (by simp)
          (by simp [swap_apply_def]) hNonzero hVal01Eq3 hLamNe14 (bound_of_theta_le_a_sq hΘ hThetaLeT2 h2 c1) hFineThree
      · have hsB : orderWithinPairs (S.w d) u = u := by unfold      orderWithinPairs; rw [if_neg hb, if_neg hNotLt32]; rfl
        rw [hsB] at hFiltration13
        exact (theta_coordinate_estimate2 S d u Θ hThetaOrder          hFiltration13             hThreeIsMax).2.2
    · have hPair01Lt : S.w d (u 1) < S.w d (u 0) := valuation_comparison_estimate S d hVal01Eq3
      have hsA : orderWithinPairs S.projectedUnitValuation u = u ∘ swap 0 1 := by unfold orderWithinPairs; rw [if_pos hVal01Eq3, if_neg hn3]; rfl
      have hsB : orderWithinPairs (S.w d) u = u ∘ swap 0 1 := by unfold orderWithinPairs; rw [if_pos hPair01Lt, if_neg hNotLt32]; rfl
      rw [hsB] at hFiltration13
      rw [hsA]
      have hThreeMax : S.w d ((u ∘ swap 0 1) 3) = maxCoordValuation (S.w d) (u ∘ swap 0 1) := by
        rw [valuation_vector_order_bound]
        simpa [swap_apply_def] using hThreeIsMax
      exact (theta_coordinate_estimate2 S d _ Θ hThetaOrder hFiltration13 hThreeMax).2.2
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    have hi' : S.w d (u i) = maxCoordValuation (S.w d) u := hi.symm
    have hW01Max2 : S.w d (u 0) = maxCoordValuation (S.w d) u ∧ S.w d (u 1) = maxCoordValuation (S.w d) u := by
      fin_cases i
      · have h1 := valuation_pair_comparison2 (S.w d) (a := u 0) (b := u 1)
          (by simp only [Fin.zero_eta] at hi'; rw [hi']; exact hd)
        simp only [Fin.zero_eta] at hi'
        exact ⟨hi', h1.trans hi'⟩
      · have h1 := valuation_pair_comparison2 (S.w d) (a := u 1) (b := u 0)
          (by simp only [Fin.mk_one] at hi'; rw [add_comm, hi']; exact hd)
        simp only [Fin.mk_one] at hi'
        exact ⟨h1.trans hi', hi'⟩
      · have h1 := valuation_pair_comparison2 (S.w d) (a := u 2) (b := u 3)
          (by rw [show u 2 = u ⟨2, by norm_num⟩ from rfl, hi']; exact hW23LtMax)
        exact absurd (h1.trans hi') hThreeIsMax
      · exact absurd hi' hThreeIsMax
    have hFirstMax4 : S.projectedUnitValuation (u 0) = maxCoordValuation S.projectedUnitValuation u := coordinate_comparison_estimate S d u 0 hW01Max2.1
    have hA1 : S.projectedUnitValuation (u 1) = maxCoordValuation S.projectedUnitValuation u := coordinate_comparison_estimate S d u 1 hW01Max2.2
    have hn : ¬ S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 0) := by rw [hFirstMax4, hA1]; exact lt_irrefl _
    have hsA : orderWithinPairs S.projectedUnitValuation u = u := by unfold orderWithinPairs; rw [if_neg hn, if_neg hn3]; rfl
    rw [hsA]
    have hnA : maxCoordValuation S.projectedUnitValuation u ≠ 0 := by rw [← h3]; exact hnz _ 3
    have hRatio31One : S.projectedUnitValuation (u 3 / u 1) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have hRatio13One : S.projectedUnitValuation (u 1 / u 3) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have hUnitVal10 : S.projectedUnitValuation (u 2 / u 1) = 1 := by rw [map_div₀, hW2EqW3_2, h3, hA1, div_self hnA]
    have hnd : ¬ S.w d (u 1) < S.w d (u 0) := by rw [hW01Max2.1, hW01Max2.2]; exact lt_irrefl _
    have key : S.projectedUnitValuation (swapPairs3 u 0 / swapPairs3 u 1 * normalizedLogDerivRatio D (swapPairs3 u) ^ 7) ≤
        max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
        S.projectedUnitValuation ((u 2 + u 3) / u 1) ^ 7 ≤ max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
      by_cases hb : S.w d (u 3) < S.w d (u 2)
      · have hsB : orderWithinPairs (S.w d) u = u ∘ swap 2 3 := by unfold orderWithinPairs; rw [if_neg hnd, if_pos hb]; rfl
        rw [hsB] at hFiltrationSwap hLamNe14
        have hThreeMax : S.w d (swapPairs3 (u ∘ swap 2 3) 3) = maxCoordValuation (S.w d) (swapPairs3 (u ∘ swap 2 3)) := by
          rw [valuation_vector_product_bound, valuation_vector_order_bound]
          simpa [swapPairs3, swap_apply_def] using hW01Max2.2
        obtain ⟨c1, c2, hFineThree⟩ := theta_coordinate_estimate2 S d            _ Θ hThetaOrder hFiltrationSwap hThreeMax
        have e0 : swapPairs3 (u ∘ swap 2 3) 0 = u 3 := by simp [swapPairs3, swap_apply_def]
        have e1 : swapPairs3 (u ∘ swap 2 3) 1 = u 2 := by simp [swapPairs3, swap_apply_def]
        have hValFactor : swapPairs3 (u ∘ swap 2 3) 3 = u 1 := by simp [swapPairs3, swap_apply_def]
        rw [e0, e1, hValFactor, hUnitVal10, one_pow, div_one] at hFineThree
        rw [e0, e1, hValFactor, add_comm] at c2
        refine ⟨?_, c2⟩
        have hl' : lam D (swapPairs3 (u ∘ swap 2 3)) ≠ 0 :=   by
          rw [erased_product_estimate D _ (by simpa                        [swap_apply_def] using hNonzero 1)
            (by simpa [swap_apply_def] using hNonzero 2)]
          exact neg_ne_zero.2 hLamNe14
        have hM : max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) < 1 := by
          have := bound_of_theta_le_a_sq (X := 1) hΘ hThetaLeT2              h2 (le_trans hThetaLeT2 h2.le)
          rwa [one_pow, div_one] at this
        exact theta_product_estimate D S.projectedUnitValuation (swapPairs3 u) (swapPairs3     (u ∘ swap 2 3))
          (by simp [swapPairs3, swap_apply_def]) (by simp [swapPairs3, swap_apply_def])
          (by simp [swapPairs3, swap_apply_def]) (fun j =>    by fin_cases j <;> exact hNonzero _)
          (by simpa [swapPairs3] using hW2EqW3_2) hl' hM hFineThree
      · have hsB : orderWithinPairs (S.w d) u = u := by unfold orderWithinPairs; rw [if_neg hnd, if_neg hb]; rfl
        rw [hsB] at hFiltrationSwap
        have hThreeMax : S.w d (swapPairs3 u 3) = maxCoordValuation (S.w d) (swapPairs3 u) := by
          rw [valuation_vector_product_bound]
          exact hW01Max2.2
        obtain ⟨-, c2, hFineThree⟩ := theta_coordinate_estimate2      S d _ Θ hThetaOrder hFiltrationSwap hThreeMax
        have e1 : swapPairs3 u 1 = u 3 := rfl
        have hValFactor : swapPairs3 u 3 = u 1 := rfl
        have e0 : swapPairs3 u 0 = u 2 := rfl
        rw [e1, hValFactor, hRatio31One, one_pow, div_one] at hFineThree
        rw [e0, e1, hValFactor] at c2
        exact ⟨hFineThree, c2⟩
    have hWitness := theta_power_estimate D S.projectedUnitValuation (swapPairs3 u)
      (by show u 2 + u 3 + u 0 + u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact hNonzero _)
      (show S.projectedUnitValuation (u 2) = S.projectedUnitValuation (u 1) by rw [hW2EqW3_2, h3, hA1])
      (show S.projectedUnitValuation (u 3) = S.projectedUnitValuation (u 1) by rw [h3, hA1])
      (show S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1) by rw [hFirstMax4, hA1]) key.1 key.2
    rw [swap_pairs_involutive3] at hWitness
    rw [hRatio13One, one_pow, div_one]
    exact hWitness

theorem estimates_imply_theta_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → secondaryOrder L = 0 → Θ ≠ 0 → secondaryOrder Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).projectedUnitValuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [orderWithinPairs (C.S y).projectedUnitValuation u, swapPairs3 (orderWithinPairs (C.S y).projectedUnitValuation u)], (C.S y).projectedUnitValuation (b 3) = maxCoordValuation (C.S y).projectedUnitValuation b →
        (C.S y).projectedUnitValuation (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ max ((C.S y).projectedUnitValuation 2 ^ 7 * Θ ^ 4 / (C.S y).projectedUnitValuation (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1
  have hE := estimates_imply_power_bound hG hQ K F D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1
  obtain ⟨hLamValEq, hPart, hFiltration13, hFiltrationSwap⟩ := h1
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := huAdm.eq
    rwa [Fin.sum_univ_four] at this
  have hNonzero := huAdm.ne
  have hLamNe14 : lam D (orderWithinPairs ((C.S y).w d) u) ≠ 0 := fun h => hL (by rw [← hLamValEq, h, Valuation.map_zero])
  intro b hb h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact theta_height_estimate (C.S y) d u Θ hsum hNonzero hΘ hThetaOrder h2 hE.1 hPart hLamNe14 hFiltration13 hFiltrationSwap h3
  · have hSum23Neg : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    have hm := theta_height_estimate (C.S y) d                   (swapPairs3 u) Θ
      (by show u 2 + u 3 + u 0 + u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact hNonzero _) hΘ hThetaOrder h2
      (by
        show (C.S y).projectedUnitValuation (u 2 + u 3) < _
        rw [hSum23Neg, Valuation.map_neg, valuation_vector_product_bound]
        exact hE.1)
      (by
        show (C.S y).w d (u 2 + u 3) < _
        rw [hSum23Neg, Valuation.map_neg, valuation_vector_product_bound]
        exact hPart)
      (by
        rw [valuation_swap_pairs_invariant, erased_product_estimate                       D _
          (valuation_vector_difference_bound _ u hNonzero 1) (valuation_vector_difference_bound         _ u hNonzero 3)]
        exact neg_ne_zero.2 hLamNe14)
      (by rw [valuation_swap_pairs_invariant]; exact                      hFiltrationSwap)
      (by rw [valuation_swap_pairs_invariant, swap_pairs_involutive3];                   exact hFiltration13)
      (by rw [valuation_swap_pairs_invariant]; exact                      h3)
    rw [valuation_swap_pairs_invariant] at hm
    exact hm

theorem valuation_delta_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h1
  have h2 : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h1 zero_le')
  linear_combination -h2

theorem valuation_delta_product_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 := by
  have h1 := h.mul 1 1
  simp only [one_mul, map_one, mul_one] at h1
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg, Nat.cast_ofNat] at h1

theorem valuation_delta_difference_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsApproximateDerivation2 2 w δ) {x y z : F} (hs : x + y + z + 1 = 0) (hx : w x ≤ 1) (hy : w y ≤ 1)
    (hz : w z ≤ 1) : w (δ x + δ y + δ z) ≤ w 2 := by
  have h2 : ∀ a b : F, w a ≤ 1 → w b ≤ 1 → w (δ (a + b) - δ a - δ b) ≤ w 2 := fun a b ha hb => by
    have := h.add a b
    rw [Nat.cast_ofNat] at this
    exact this.trans (mul_le_of_le_one_right' (max_le ha hb))
  have hxy : w (x + y) ≤ 1 := (w.map_add x y).trans (max_le hx hy)
  have hxyz : w (x + y + z) ≤ 1 := (w.map_add _ z).trans (max_le hxy hz)
  have e1 := h2 _ _ hxyz (le_of_eq (map_one w))
  have e2 := h2 _ _ hxy hz
  have hValFactor := h2 _ _ hx hy
  have hRatio32One := valuation_delta_product_bound h
  rw [hs, valuation_delta_bound h] at e1
  have key : δ x + δ y + δ z = -(0 - δ (x + y + z) - δ 1) - (δ (x + y + z) - δ (x + y) - δ z) -
      (δ (x + y) - δ x - δ y) - δ 1 := by ring
  rw [key]
  refine w.map_sub_le (w.map_sub_le (w.map_sub_le ?_ e2) hValFactor) hRatio32One
  rw [Valuation.map_neg]; exact e1

theorem delta_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g * h) = logDeriv2 D g + logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem delta_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) {g1 g2 k : F}
    (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k) ≤ w 2 * w (logDeriv2 D k) := by
  have e : symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k =
      (δ (g1 * g2) - g1 * δ g2 - g2 * δ g1) / (g1 * g2) * logDeriv2 D k := by
    unfold symbol logDeriv2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_mul]
  refine mul_le_mul' ?_ le_rfl
  have hm := h.mul g1 g2
  rw [Nat.cast_ofNat] at hm
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero h1 h2)), map_mul]
  exact hm

theorem delta_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (k : F) :
    w (symbol D δ 1 k) ≤ w 2 * w (logDeriv2 D k) := by
  have e : symbol D δ 1 k = δ 1 * logDeriv2 D k := by
    unfold symbol logDeriv2
    rw [Derivation.map_one_eq_zero]
    ring
  rw [e, map_mul]
  exact mul_le_mul' (valuation_delta_product_bound h) le_rfl

theorem delta_difference_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g k : F) : symbol D δ g k = -symbol D δ k g := by
  unfold symbol
  rw [mul_comm k g]
  ring

theorem delta_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : symbol D δ g g = 0 := by
  unfold symbol
  ring

theorem delta_scale_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (hTwoValEq2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    w (halfSymbol D δ' g k - halfSymbol D δ g k) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D k)) := by
  have h2 : (2 : F) ≠ 0 := fun h => hTwoValEq2 (by rw [h, map_zero])
  have e : halfSymbol D δ' g k - halfSymbol D δ g k = ((δ' g - δ g - φ * D g) / g * logDeriv2 D k -
      (δ' k - δ k - φ * D k) / k * logDeriv2 D g) / 2 := by
    unfold halfSymbol symbol logDeriv2; field_simp; ring
  have hq : ∀ x, x ≠ 0 → w ((δ' x - δ x - φ * D x) / x) ≤ w 2 := fun x hx => by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]; exact hc x
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 hTwoValEq2)]
  apply w.map_sub_le
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_left _ _) (hq k hk)

theorem delta_max_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (hTwoValEq2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0) :
    w (normalizedHalfSymbol D δ' v - normalizedHalfSymbol D δ v) ≤ max 1 (w (normalizedLogDerivRatio D v)) := by
  unfold normalizedHalfSymbol normalizedLogDerivRatio lam
  by_cases hl : logDeriv2 D (v 1 / v 3) = 0
  · simp [hl]
  have hp : 0 < w (logDeriv2 D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  rw [← sub_div, map_div₀, map_div₀, div_le_iff₀ hp]
  refine (delta_scale_estimate D φ hTwoValEq2 hc (div_ne_zero (hWitness 0) (hWitness 1))
    (div_ne_zero (hWitness 1) (hWitness 3))).trans (max_le ?_ ?_)
  · calc w (logDeriv2 D (v 0 / v 1)) = w (logDeriv2 D (v 0 / v 1)) / w (logDeriv2 D (v 1 / v 3)) *
          w (logDeriv2 D (v 1 / v 3)) := (div_mul_cancel₀ _ hp.ne').symm
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  · calc w (logDeriv2 D (v 1 / v 3)) = 1 * w (logDeriv2 D (v 1 / v 3)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl

theorem delta_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hTwoValEq2 : w 2 ≠ 0)
    (v v' : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0) (h0 : v' 0 = v 1) (h1 : v' 1 = v 0) (h3 : v' 3 = v 3)
    (ht : w (normalizedLogDerivRatio D v) < 1) : w (normalizedHalfSymbol D δ v) ≤ max 1 (w (normalizedHalfSymbol D δ v')) := by
  have h2 : (2 : F) ≠ 0 := fun h => hTwoValEq2 (by rw [h, map_zero])
  have hg : v 0 / v 1 ≠ 0 := div_ne_zero (hWitness 0) (hWitness 1)
  have hk : v 1 / v 3 ≠ 0 := div_ne_zero (hWitness 1) (hWitness 3)
  have eg : v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
  have hRatioEq19 : v' 1 / v' 3 = v 0 / v 1 * (v 1 / v 3) := by
    rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (hWitness 1)]
  unfold normalizedHalfSymbol lam at ⊢
  unfold normalizedLogDerivRatio lam at ht
  rw [eg, hRatioEq19]
  generalize v 0 / v 1 = g at hg ht ⊢
  generalize v 1 / v 3 = k at hk ht ⊢
  by_cases hl : logDeriv2 D k = 0
  · simp [hl]
  have hp : 0 < w (logDeriv2 D k) := (Valuation.pos_iff w).2 hl
  have hgk := delta_coordinate_estimate D hg hk
  have hBlockLt : w (logDeriv2 D g) < w (logDeriv2 D k) := by
    rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have hBlockMulVal : w (logDeriv2 D (g * k)) = w (logDeriv2 D k) := by
    rw [hgk]; exact w.map_add_eq_of_lt_right hBlockLt
  have hBlockMulNe : logDeriv2 D (g * k) ≠ 0 := by
    intro e; rw [e, map_zero] at hBlockMulVal; exact hl ((Valuation.zero_iff w).1 hBlockMulVal.symm)
  have A1 := delta_pair_estimate D h (inv_ne_zero hg) hg (mul_ne_zero hg hk)
  have A2 := delta_product_estimate D h (g * k)
  have quadTerm := delta_pair_estimate D h hg hk hg
  rw [inv_mul_cancel₀ hg] at A1
  rw [delta_ratio_estimate, delta_difference_estimate D δ k g] at quadTerm
  have hJetSumEq : halfSymbol D δ g k + halfSymbol D δ g⁻¹ (g * k) = (symbol D δ 1 (g * k) -
      (symbol D δ 1 (g * k) - symbol D δ g⁻¹ (g * k) - symbol D δ g (g * k)) +
      (symbol D δ (g * k) g - 0 - -symbol D δ g k)) / 2 := by
    unfold halfSymbol
    rw [delta_difference_estimate D δ g (g * k)]
    ring
  have hE : w (halfSymbol D δ g k + halfSymbol D δ g⁻¹ (g * k)) ≤ w (logDeriv2 D k) := by
    rw [hJetSumEq, map_div₀, div_le_iff₀ (zero_lt_iff.2 hTwoValEq2)]
    refine le_trans ?_ (le_of_eq (mul_comm (w 2) _))
    have hb : w 2 * w (logDeriv2 D (g * k)) ≤ w 2 * w (logDeriv2 D k) := by rw [hBlockMulVal]
    have hc : w 2 * w (logDeriv2 D g) ≤ w 2 * w (logDeriv2 D k) := mul_le_mul' le_rfl hBlockLt.le
    exact w.map_add_le (w.map_sub_le (A2.trans hb) (A1.trans hb)) (quadTerm.trans hc)
  have eq : halfSymbol D δ g k / logDeriv2 D k = (halfSymbol D δ g k + halfSymbol D δ g⁻¹ (g * k)) / logDeriv2 D k -
      halfSymbol D δ g⁻¹ (g * k) / logDeriv2 D (g * k) * (logDeriv2 D (g * k) / logDeriv2 D k) := by
    field_simp; ring
  rw [eq]
  refine (w.map_sub _ _).trans (max_le_max ?_ ?_)
  · rw [map_div₀, div_le_one₀ hp]; exact hE
  · rw [map_mul, map_div₀ w (logDeriv2 D (g * k)), hBlockMulVal, div_self hp.ne', mul_one]

theorem delta_order_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hTwoValEq2 : w 2 ≠ 0)
    (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0) (hs : v 0 + v 1 + v 2 + v 3 = 0)
    (he : ∀ i, w (v i) = w (v 3)) (ht : w (normalizedLogDerivRatio D v) ≤ 1) :
    w (normalizedHalfSymbol D δ v) ≤ max 1 (w (normalizedHalfSymbol D δ (swapPairs3 v))) ∧
      w (normalizedHalfSymbol D δ (swapPairs3 v)) ≤ max 1 (w (normalizedHalfSymbol D δ v)) := by
  have h2 : (2 : F) ≠ 0 := fun h => hTwoValEq2 (by rw [h, map_zero])
  have hFormEq8 : normalizedHalfSymbol D δ (swapPairs3 v) = halfSymbol D δ (v 2 / v 3) (v 3 / v 1) / logDeriv2 D (v 3 / v 1) := rfl
  have e1 : v 3 / v 1 = (v 1 / v 3)⁻¹ := (inv_div _ _).symm
  have e0 : v 0 / v 1 = v 0 / v 3 * (v 1 / v 3)⁻¹ := by
    rw [inv_div, div_mul_div_comm, mul_comm (v 3) (v 1), mul_div_mul_right _ _ (hWitness 3)]
  have hs' : v 0 / v 3 + v 1 / v 3 + v 2 / v 3 + 1 = 0 := by
    field_simp [hWitness 3]; linear_combination hs
  have hw : ∀ i, w (v i / v 3) = 1 := fun i => by
    rw [map_div₀, he i, div_self ((Valuation.ne_zero_iff w).2 (hWitness 3))]
  have hx0 : v 0 / v 3 ≠ 0 := div_ne_zero (hWitness 0) (hWitness 3)
  have hy0 : v 1 / v 3 ≠ 0 := div_ne_zero (hWitness 1) (hWitness 3)
  have hRatio23Ne : v 2 / v 3 ≠ 0 := div_ne_zero (hWitness 2) (hWitness 3)
  have hx1 := hw 0
  have hy1 := hw 1
  have hw2 := hw 2
  unfold normalizedLogDerivRatio lam at ht
  rw [hFormEq8]
  unfold normalizedHalfSymbol lam
  rw [e1, e0]
  rw [e0] at ht
  generalize v 0 / v 3 = x at hx0 hx1 hs' ht ⊢
  generalize v 1 / v 3 = y at hy0 hy1 hs' ht ⊢
  generalize v 2 / v 3 = z at hRatio23Ne hw2 hs' ht ⊢
  have hBlockInv : logDeriv2 D y⁻¹ = -logDeriv2 D y := by
    have := delta_coordinate_estimate D hy0 (inv_ne_zero hy0)
    rw [mul_inv_cancel₀ hy0] at this
    have h1 : logDeriv2 D 1 = 0 := by unfold logDeriv2; rw [Derivation.map_one_eq_zero, zero_div]
    linear_combination -this + h1
  rw [hBlockInv]
  by_cases hl : logDeriv2 D y = 0
  · simp [hl]
  have hp : 0 < w (logDeriv2 D y) := (Valuation.pos_iff w).2 hl
  have hD : D x + D y + D z = 0 := by
    have := congrArg D hs'
    rw [map_add, map_add, map_add, Derivation.map_one_eq_zero, map_zero] at this
    linear_combination this
  have hxy := delta_coordinate_estimate D (mul_ne_zero hx0 (inv_ne_zero hy0)) hy0
  rw [inv_mul_cancel_right₀ hy0] at hxy
  have hwx : w (logDeriv2 D x) ≤ w (logDeriv2 D y) := by
    rw [hxy]
    refine w.map_add_le ?_ le_rfl
    rw [map_div₀, div_le_one₀ hp] at ht
    exact ht
  have hwz : w (logDeriv2 D z) ≤ w (logDeriv2 D y) := by
    have hBlockZEq : logDeriv2 D z = -(x * logDeriv2 D x + y * logDeriv2 D y) / z := by
      unfold logDeriv2; field_simp; linear_combination hD
    rw [hBlockZEq, map_div₀, hw2, div_one, Valuation.map_neg]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, hx1, one_mul]; exact hwx
    · rw [map_mul, hy1, one_mul]
  have hFactorNe7 := delta_pair_estimate D h hx0 (inv_ne_zero hy0) hy0
  have hXPowNe2 := delta_pair_estimate D h hy0 (inv_ne_zero hy0) hy0
  have hInvRel := delta_pair_estimate D h hy0 (inv_ne_zero hy0) hRatio23Ne
  rw [mul_inv_cancel₀ hy0, delta_ratio_estimate] at hXPowNe2
  rw [mul_inv_cancel₀ hy0] at hInvRel
  have S1 := delta_product_estimate D h y
  have hSymbolRel := delta_product_estimate D h z
  have hSymbolSum : x * symbol D δ x y + z * symbol D δ z y = (δ x + δ y + δ z) * logDeriv2 D y := by
    have hDerivEq39 : D x = -D y - D z := by linear_combination hD
    unfold symbol logDeriv2
    rw [hDerivEq39]
    field_simp
    ring
  have hSumBound : w ((δ x + δ y + δ z) * logDeriv2 D y) ≤ w 2 * w (logDeriv2 D y) := by
    rw [map_mul]
    exact mul_le_mul' (valuation_delta_difference_bound h hs' hx1.le hy1.le hw2.le) le_rfl
  have hJetIdentity : x * (halfSymbol D δ (x * y⁻¹) y / logDeriv2 D y) + z * (halfSymbol D δ z y⁻¹ / -logDeriv2 D y) =
      ((δ x + δ y + δ z) * logDeriv2 D y + x * (symbol D δ (x * y⁻¹) y - symbol D δ x y -
        symbol D δ y⁻¹ y) + x * symbol D δ 1 y - x * (symbol D δ 1 y - 0 - symbol D δ y⁻¹ y) +
        z * symbol D δ 1 z - z * (symbol D δ 1 z - symbol D δ y z - symbol D δ y⁻¹ z)) /
        (2 * logDeriv2 D y) := by
    rw [← hSymbolSum]
    unfold halfSymbol
    rw [delta_difference_estimate D δ z y⁻¹, delta_difference_estimate D δ y z]
    field_simp
    ring
  have hR : w (x * (halfSymbol D δ (x * y⁻¹) y / logDeriv2 D y) + z * (halfSymbol D δ z y⁻¹ / -logDeriv2 D y)) ≤ 1 := by
    rw [hJetIdentity, map_div₀, div_le_one₀ (by rw [map_mul]; exact mul_pos (zero_lt_iff.2 hTwoValEq2) hp),
      map_mul]
    have hb : w 2 * w (logDeriv2 D z) ≤ w 2 * w (logDeriv2 D y) := mul_le_mul' le_rfl hwz
    have hxm : ∀ t, w t ≤ w 2 * w (logDeriv2 D y) → w (x * t) ≤ w 2 * w (logDeriv2 D y) := fun t ht' => by
      rw [map_mul, hx1, one_mul]; exact ht'
    have hMulBound : ∀ t, w t ≤ w 2 * w (logDeriv2 D y) → w (z * t) ≤ w 2 * w (logDeriv2 D y) := fun t ht' => by
      rw [map_mul, hw2, one_mul]; exact ht'
    refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le hSumBound
      (hxm _ hFactorNe7)) (hxm _ S1)) (hxm _ hXPowNe2)) (hMulBound _ (hSymbolRel.trans hb))) (hMulBound _ (hInvRel.trans hb))
  constructor
  · have ex : halfSymbol D δ (x * y⁻¹) y / logDeriv2 D y = x⁻¹ * ((x * (halfSymbol D δ (x * y⁻¹) y / logDeriv2 D y) +
        z * (halfSymbol D δ z y⁻¹ / -logDeriv2 D y)) - z * (halfSymbol D δ z y⁻¹ / -logDeriv2 D y)) := by
      field_simp; ring
    rw [ex, map_mul, map_inv₀, hx1, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, hw2, one_mul]
  · have hBlockZEq : halfSymbol D δ z y⁻¹ / -logDeriv2 D y = z⁻¹ * ((x * (halfSymbol D δ (x * y⁻¹) y / logDeriv2 D y) +
        z * (halfSymbol D δ z y⁻¹ / -logDeriv2 D y)) - x * (halfSymbol D δ (x * y⁻¹) y / logDeriv2 D y)) := by
      field_simp; ring
    rw [hBlockZEq, map_mul, map_inv₀, hw2, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, hx1, one_mul]

theorem delta_dimension_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  have := delta_coordinate_estimate D hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at this
  have h1 : logDeriv2 D 1 = 0 := by unfold logDeriv2; rw [Derivation.map_one_eq_zero, zero_div]
  linear_combination -this + h1

theorem delta_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (hTwoValEq2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0)
    (ht : w (normalizedLogDerivRatio D v) ≤ 1) (hd : w (normalizedHalfSymbol D δ' v) ≤ 1) : w (normalizedHalfSymbol D δ v) ≤ 1 := by
  have h1 := delta_max_estimate D φ hTwoValEq2 hc v hWitness
  rw [max_eq_left ht] at h1
  have e : normalizedHalfSymbol D δ v = normalizedHalfSymbol D δ' v - (normalizedHalfSymbol D δ' v - normalizedHalfSymbol D δ v) := by ring
  rw [e]
  exact w.map_sub_le hd h1

theorem delta_approximation_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (h : IsApproximateDerivation2 2 w δ) (φ : F)
    (hTwoValEq2 : w 2 ≠ 0) (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v v' : Fin 4 → F)
    (hWitness : ∀ i, v i ≠ 0) (hv' : ∀ i, v' i ≠ 0) (h0 : v' 0 = v 1) (h1 : v' 1 = v 0)
    (h3 : v' 3 = v 3) (ht : w (normalizedLogDerivRatio D v) < 1) (hd : w (normalizedHalfSymbol D δ' v') ≤ 1) : w (normalizedHalfSymbol D δ v) ≤ 1 := by
  by_cases hl : logDeriv2 D (v 1 / v 3) = 0
  · unfold normalizedHalfSymbol lam; rw [hl, div_zero, map_zero]; exact zero_le'
  have hp : 0 < w (logDeriv2 D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  have hg : v 0 / v 1 ≠ 0 := div_ne_zero (hWitness 0) (hWitness 1)
  have hk : v 1 / v 3 ≠ 0 := div_ne_zero (hWitness 1) (hWitness 3)
  have hBlockLt : w (logDeriv2 D (v 0 / v 1)) < w (logDeriv2 D (v 1 / v 3)) := by
    unfold normalizedLogDerivRatio lam at ht; rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have ht' : w (normalizedLogDerivRatio D v') ≤ 1 := by
    have eg : v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
    have hRatioEq19 : v' 1 / v' 3 = v 0 / v 1 * (v 1 / v 3) := by
      rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (hWitness 1)]
    unfold normalizedLogDerivRatio lam
    rw [eg, hRatioEq19, delta_dimension_estimate D hg, delta_coordinate_estimate D hg hk, map_div₀,
      Valuation.map_neg, w.map_add_eq_of_lt_right hBlockLt]
    exact (div_le_one₀ hp).2 hBlockLt.le
  have hj' := delta_height_estimate D φ hTwoValEq2 hc v' hv' ht' hd
  exact (delta_power_estimate D h hTwoValEq2 v v' hWitness h0 h1 h3 ht).trans (max_le le_rfl hj')

theorem bound_of_j_le_nested_max {a j midBound3 t c : Γ} (hj : j ≤ max midBound3 (max 1 t))
    (hA : a ^ 2 * midBound3 ^ 14 ≤ c) (hT : a ^ 2 * t ^ 14 ≤ c) (ha : a ^ 2 ≤ c) :
    a ^ 2 * j ^ 14 ≤ c := by
  rcases le_max_iff.1 hj with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hA
  · rcases le_max_iff.1 h with h | h
    · exact (mul_le_mul' le_rfl (pow_le_one' h 14)).trans (by rw [mul_one]; exact ha)
    · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hT

theorem bound_of_x_le_theta_power_max {X s Θ two : Γ} (hX : X ≤ max (two ^ 7 * Θ ^ 4 / s ^ 3) (Θ ^ 7))
    (h1 : Θ ≤ s) (h2 : Θ ≤ two) (h0 : Θ ≠ 0) (h21 : two < 1) : X ^ 2 ≤ two ^ 7 := by
  have hThetaLeOne4 : Θ ≤ 1 := h2.trans h21.le
  have hs : 0 < s := lt_of_lt_of_le (zero_lt_iff.2 h0) h1
  have hA : two ^ 7 * Θ ^ 4 / s ^ 3 ≤ two ^ 7 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hs.ne'))]
    refine mul_le_mul' le_rfl ?_
    calc Θ ^ 4 = Θ ^ 3 * Θ := pow_succ _ _
      _ ≤ s ^ 3 * 1 := mul_le_mul' (pow_le_pow_left' h1 3) hThetaLeOne4
      _ = s ^ 3 := mul_one _
  have hX' : X ≤ two ^ 7 := hX.trans (max_le hA (pow_le_pow_left' h2 7))
  have hTwoPowLe11 : two ^ 7 ≤ 1 := pow_le_one' h21.le 7
  calc X ^ 2 = X * X := sq X
    _ ≤ two ^ 7 * 1 := mul_le_mul' hX' (hX'.trans hTwoPowLe11)
    _ = two ^ 7 := mul_one _

theorem nested_max_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F)
    (h : S.w d ((v 0 / v 1) ^ 2 * normalizedHalfSymbol D δ v ^ 14) ≤ max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.projectedUnitValuation ((v 0 / v 1) ^ 2 * normalizedHalfSymbol D δ v ^ 14) ≤ max (S.projectedUnitValuation 2 ^ 7) (S.projectedUnitValuation (v 0 / v 1) ^ 2) := by
  rcases le_max_iff.1 h with h | h
  · rw [← map_pow] at h
    exact le_max_of_le_left (by rw [← map_pow]; exact coordinate_order_bound S d h)
  · rw [← map_pow] at h
    exact le_max_of_le_right (by rw [← map_pow]; exact coordinate_order_bound S d h)

theorem nested_max_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F)
    (hv1 : v 1 ≠ 0) (he : S.projectedUnitValuation (v 0) = S.projectedUnitValuation (v 1)) (h21 : S.projectedUnitValuation 2 < 1)
    (h : S.w d ((v 0 / v 1) ^ 2 * normalizedHalfSymbol D δ v ^ 14) ≤ max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.projectedUnitValuation (normalizedHalfSymbol D δ v) ≤ 1 := by
  have h' := nested_max_coordinate_bound S d δ v h
  have e1 : S.projectedUnitValuation (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, map_pow, e1, one_pow, one_mul,
    max_eq_right (pow_le_one' h21.le 7)] at h'
  by_contra hc
  exact absurd h' (not_le.2 (one_lt_pow' (not_le.1 hc) (by norm_num)))

theorem nested_max_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} (v : Fin 4 → F) {Θ : Γ} (hv1 : v 1 ≠ 0)
    (he : w (v 0) = w (v 1)) (h21 : w 2 < 1) (h1 : Θ ≤ w (v 1 / v 3)) (h2 : Θ ≤ w 2)
    (h0 : Θ ≠ 0) (hG : w (v 0 / v 1 * normalizedLogDerivRatio D v ^ 7) ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (v 1 / v 3) ^ 3) (Θ ^ 7)) : w (normalizedLogDerivRatio D v) < 1 := by
  have h := bound_of_x_le_theta_power_max hG h1 h2 h0 h21
  have e1 : w (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, e1, one_mul, ← pow_mul] at h
  by_contra hc
  have h7 : (1 : Γ) ≤ w 2 ^ 7 := by
    calc (1 : Γ) = 1 ^ (7 * 2) := (one_pow _).symm
      _ ≤ w (normalizedLogDerivRatio D v) ^ (7 * 2) := pow_le_pow_left' (not_lt.1 hc) _
      _ ≤ _ := h
  exact absurd h7 (not_le.2 (pow_lt_one' h21 (by norm_num)))

theorem nested_max_power_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0)
    {Θ : Γ} (hTwoValEq2 : S.projectedUnitValuation 2 ≠ 0) (h21 : S.projectedUnitValuation 2 < 1) (h1 : Θ ≤ S.projectedUnitValuation (v 1 / v 3))
    (h2 : Θ ≤ S.projectedUnitValuation 2) (h0 : Θ ≠ 0)
    (hG : S.projectedUnitValuation (v 0 / v 1 * normalizedLogDerivRatio D v ^ 7) ≤
      max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4 / S.projectedUnitValuation (v 1 / v 3) ^ 3) (Θ ^ 7))
    (hd : S.w d ((v 0 / v 1) ^ 2 * normalizedHalfSymbol D (S.δ d) v ^ 14) ≤
      max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.projectedUnitValuation ((v 0 / v 1) ^ 2 * normalizedHalfSymbol D S.δ0 v ^ 14) ≤ max (S.projectedUnitValuation 2 ^ 7) (S.projectedUnitValuation (v 0 / v 1) ^ 2) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hA := nested_max_coordinate_bound S d (S.δ d) v hd
  have hT := bound_of_x_le_theta_power_max hG h1 h2 h0 h21
  have hj := delta_max_estimate D φ hTwoValEq2 hc v hWitness
  have hj' : S.projectedUnitValuation (normalizedHalfSymbol D S.δ0 v) ≤ max (S.projectedUnitValuation (normalizedHalfSymbol D (S.δ d) v)) (max 1 (S.projectedUnitValuation (normalizedLogDerivRatio D v))) := by
    have e : normalizedHalfSymbol D S.δ0 v = normalizedHalfSymbol D (S.δ d) v - (normalizedHalfSymbol D (S.δ d) v - normalizedHalfSymbol D S.δ0 v) := by ring
    rw [e]
    exact (S.projectedUnitValuation.map_sub _ _).trans (max_le_max le_rfl hj)
  rw [map_mul, map_pow, map_pow] at hA ⊢
  rw [map_mul, map_pow, mul_pow, ← pow_mul, show 7 * 2 = 14 from rfl] at hT
  exact bound_of_j_le_nested_max hj' hA (hT.trans (le_max_left _ _)) (le_max_right _ _)

theorem valuation_algebra_estimate {K F : Type} [Field F] {w : Valuation F Γ} [Field K]
    [Algebra K F] {D : Derivation K F F} {δ : F → F} (v : Fin 4 → F) (h : w (normalizedHalfSymbol D δ v) ≤ 1) :
    w ((v 0 / v 1) ^ 2 * normalizedHalfSymbol D δ v ^ 14) ≤ max (w 2 ^ 7) (w (v 0 / v 1) ^ 2) := by
  rw [map_mul, map_pow, map_pow]
  exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h 14)).trans_eq (mul_one _))

theorem valuation_vector_permutation_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (f : Fin 4 → Fin 4) (hf : Function.Surjective f) : maxCoordValuation w (v ∘ f) = maxCoordValuation w v := by
  unfold maxCoordValuation
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i))
    (Finset.mem_univ (f i))) (Finset.sup_le fun i _ => ?_)
  obtain ⟨j, rfl⟩ := hf i
  exact Finset.le_sup (f := fun j => w ((v ∘ f) j)) (Finset.mem_univ j)

theorem swap_pairs_eq_comp_vector {F : Type} (v : Fin 4 → F) :
    swapPairs3 v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

theorem valuation_vector_swap_left {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    maxCoordValuation w (swapPairs3 v) = maxCoordValuation w v := by
  rw [swap_pairs_eq_comp_vector]
  exact valuation_vector_permutation_bound w v _ (by decide)

theorem valuation_vector_swap_right {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (i : Fin 4) : w (v i) ≤ maxCoordValuation w v :=
  Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)

theorem valuation_pair_max_bound {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w b = w a := by
  rcases lt_trichotomy (w b) (w a) with hl | he | hg
  · rw [w.map_add_eq_of_lt_left hl] at h; exact absurd h (lt_irrefl _)
  · exact he
  · rw [w.map_add_eq_of_lt_right hg] at h; exact absurd (h.trans hg) (lt_irrefl _)

theorem pair_max_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h := by
  by_contra hc
  exact absurd (coordinate_order_bound S d (not_lt.1 hc)) (not_le.2 hgh)

theorem valuation_tuple_left_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hVal01Eq3 : ¬ w (u 1) < w (u 0)) (h23 : ¬ w (u 3) < w (u 2)) : orderWithinPairs w u = u := by
  unfold orderWithinPairs; rw [if_neg hVal01Eq3, if_neg h23]; rfl

theorem valuation_tuple_right_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hVal01Eq3 : w (u 1) < w (u 0)) (h23 : ¬ w (u 3) < w (u 2)) : orderWithinPairs w u = u ∘ swap 0 1 := by
  unfold orderWithinPairs; rw [if_pos hVal01Eq3, if_neg h23]; rfl

theorem valuation_tuple_pair_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hVal01Eq3 : ¬ w (u 1) < w (u 0)) (h23 : w (u 3) < w (u 2)) : orderWithinPairs w u = u ∘ swap 2 3 := by
  unfold orderWithinPairs; rw [if_neg hVal01Eq3, if_pos h23]; rfl

theorem valuation_tuple_max_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h23 : ¬ w (u 3) < w (u 2)) : orderWithinPairs w u 3 = u 3 := by
  unfold orderWithinPairs; rw [if_neg h23]; split_ifs <;> rfl

theorem valuation_tuple_product_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h23 : w (u 3) < w (u 2)) : orderWithinPairs w u 3 = u 2 := by
  unfold orderWithinPairs; rw [if_pos h23]; split_ifs <;> rfl

theorem valuation_tuple_ratio_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    orderWithinPairs w (swapPairs3 u) = swapPairs3 (orderWithinPairs w u) := by
  have e0 : swapPairs3 u 0 = u 2 := rfl
  have e1 : swapPairs3 u 1 = u 3 := rfl
  have e2 : swapPairs3 u 2 = u 0 := rfl
  have hValFactor : swapPairs3 u 3 = u 1 := rfl
  unfold orderWithinPairs
  rw [e0, e1, e2, hValFactor]
  funext i
  split_ifs <;> fin_cases i <;> rfl

theorem swap_pairs_swap_pairs2 {F : Type} (v : Fin 4 → F) : swapPairs3 (swapPairs3 v) = v := by
  funext i; fin_cases i <;> rfl

theorem pair_symmetry_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hs : u 0 + u 1 + u 2 + u 3 = 0) (hTwoValEq2 : S.projectedUnitValuation 2 ≠ 0) {Θ : Γ} (hΘ : Θ ≠ 0)
    (hThetaLeT2 : Θ ≤ S.projectedUnitValuation 2) (hc0 : S.projectedUnitValuation (u 2 + u 3) < maxCoordValuation S.projectedUnitValuation u)
    (hPair01Lt : S.w d (u 0 + u 1) < maxCoordValuation (S.w d) u) (hPair23Lt4 : S.w d (u 2 + u 3) < maxCoordValuation (S.w d) u)
    (hFiltOrdered : LocalRadiusBounds D (S.w d) (S.δ d) (orderWithinPairs (S.w d) u) Θ)
    (hCoeffEq27 : LocalRadiusBounds D (S.w d) (S.δ d) (swapPairs3 (orderWithinPairs (S.w d) u)) Θ)
    (hG : ∀ b ∈ [orderWithinPairs S.projectedUnitValuation u, swapPairs3 (orderWithinPairs S.projectedUnitValuation u)], S.projectedUnitValuation (b 3) = maxCoordValuation S.projectedUnitValuation b →
      S.projectedUnitValuation (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ max (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4 / S.projectedUnitValuation (b 1 / b 3) ^ 3) (Θ ^ 7))
    (hF : ∀ b ∈ [orderWithinPairs S.projectedUnitValuation u, swapPairs3 (orderWithinPairs S.projectedUnitValuation u)], S.projectedUnitValuation (b 3) = maxCoordValuation S.projectedUnitValuation b →
      Θ ≤ S.projectedUnitValuation (b 1 / b 3))
    (hFirstMax3 : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation u 3) = maxCoordValuation S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation u)) :
    S.projectedUnitValuation ((orderWithinPairs S.projectedUnitValuation u 0 / orderWithinPairs S.projectedUnitValuation u 1) ^ 2 * normalizedHalfSymbol D S.δ0 (orderWithinPairs S.projectedUnitValuation u) ^ 14) ≤
      max (S.projectedUnitValuation 2 ^ 7) (S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation u 0 / orderWithinPairs S.projectedUnitValuation u 1) ^ 2) := by
  have h21 : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hap : IsApproximateDerivation2 2 S.projectedUnitValuation S.δ0 := S.generatorPencil2
  have hGc := hG _ (by simp) hFirstMax3
  have hFc := hF _ (by simp) hFirstMax3
  have hGa := hG (swapPairs3 (orderWithinPairs S.projectedUnitValuation u)) (by simp)
  have hFa := hF (swapPairs3 (orderWithinPairs S.projectedUnitValuation u)) (by simp)
  have hSwapSurj : ∀ a b : Fin 4, Function.Surjective (swap a b) := fun a b => (swap a b).surjective
  have hBaseBound32 : ¬ S.projectedUnitValuation (u 3) < S.projectedUnitValuation (u 2) := by
    intro hP
    rw [valuation_tuple_product_bound _ _ hP, orderWithinPairs, valuation_vector_permutation_bound _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at hFirstMax3
    rw [S.projectedUnitValuation.map_add_eq_of_lt_left hP, hFirstMax3] at hc0
    exact lt_irrefl _ hc0
  have hW3Max : S.projectedUnitValuation (u 3) = maxCoordValuation S.projectedUnitValuation u := by
    have := hFirstMax3
    rw [valuation_tuple_max_bound _ _ hBaseBound32, orderWithinPairs, valuation_vector_permutation_bound _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at this
    exact this
  have hW2EqW3_3 : S.projectedUnitValuation (u 2) = S.projectedUnitValuation (u 3) := by
    apply valuation_pair_max_bound S.projectedUnitValuation (a := u 3)
    rw [add_comm, hW3Max]; exact hc0
  by_cases hfd : S.w d (u 3) = maxCoordValuation (S.w d) u
  ·
    have hTwoValLt3 : S.w d (u 2) = S.w d (u 3) := by
      apply valuation_pair_max_bound (S.w d) (a := u 3)
      rw [add_comm, hfd]; exact hPair23Lt4
    have hNotLt : ¬ S.w d (u 3) < S.w d (u 2) := by rw [hTwoValLt3]; exact lt_irrefl _
    by_cases hZeroOne : S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 0)
    · have hNotSwapLt := pair_max_coordinate_estimate S d hZeroOne
      rw [valuation_tuple_right_bound _ _ hZeroOne hBaseBound32] at hGc hFc ⊢
      rw [valuation_tuple_right_bound _ _ hNotSwapLt hNotLt] at hFiltOrdered
      have hd := (hFiltOrdered (by
        rw [valuation_vector_permutation_bound _ _ _ (hSwapSurj 0 1)]; exact hfd)).2.2.2.1
      exact nested_max_power_bound S d _ (fun i => hu _) hTwoValEq2 h21 hFc hThetaLeT2 hΘ hGc hd
    · rw [valuation_tuple_left_bound _ _ hZeroOne hBaseBound32] at hGc hFc ⊢
      by_cases hNotSwapLt : S.w d (u 1) < S.w d (u 0)
      ·
        have he : S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1) := by
          rcases lt_trichotomy (S.projectedUnitValuation (u 0)) (S.projectedUnitValuation (u 1)) with hl | he | hg
          · exact absurd (pair_max_coordinate_estimate S d hl) (not_lt.2 hNotSwapLt.le)
          · exact he
          · exact absurd hg hZeroOne
        rw [valuation_tuple_right_bound _ _ hNotSwapLt hNotLt] at hFiltOrdered
        have hd := (hFiltOrdered (by
          rw [valuation_vector_permutation_bound _ _ _ (hSwapSurj 0 1)]; exact hfd)).2.2.2.1
        have hj := nested_max_product_bound S d (S.δ d) (u ∘ swap 0 1) (hu _)
          (show S.projectedUnitValuation (u 1) = S.projectedUnitValuation (u 0) from he.symm) h21 hd
        have ht := nested_max_height_bound u (hu 1) he h21 hFc hThetaLeT2 hΘ hGc
        exact valuation_algebra_estimate u (delta_approximation_estimate D hap φ hTwoValEq2 hc u
          (u ∘ swap 0 1) hu (fun i => hu _) rfl rfl rfl ht hj)
      · rw [valuation_tuple_left_bound _ _ hNotSwapLt hNotLt] at hFiltOrdered
        have hd := (hFiltOrdered hfd).2.2.2.1
        exact nested_max_power_bound S d _ hu hTwoValEq2 h21 hFc hThetaLeT2 hΘ hGc hd
  ·
    have hW01Max : S.w d (u 0) = maxCoordValuation (S.w d) u ∧ S.w d (u 1) = maxCoordValuation (S.w d) u := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d (u i))
      have hi' : maxCoordValuation (S.w d) u = S.w d (u i) := hi
      fin_cases i
      · have := valuation_pair_max_bound (S.w d) (a := u 0) (b := u 1)
          (by rw [← show maxCoordValuation (S.w d) u = S.w d (u 0) from hi']; exact hPair01Lt)
        exact ⟨hi'.symm, this.trans hi'.symm⟩
      · have := valuation_pair_max_bound (S.w d) (a := u 1) (b := u 0)
          (by rw [add_comm, ← show maxCoordValuation (S.w d) u = S.w d (u 1) from hi']; exact hPair01Lt)
        exact ⟨this.trans hi'.symm, hi'.symm⟩
      · have := valuation_pair_max_bound (S.w d) (a := u 2) (b := u 3)
          (by rw [← show maxCoordValuation (S.w d) u = S.w d (u 2) from hi']; exact hPair23Lt4)
        exact absurd (this.trans hi'.symm) hfd
      · exact absurd hi'.symm hfd
    have hAllEqW3 : ∀ i, S.projectedUnitValuation (u i) = S.projectedUnitValuation (u 3) := by
      have hAllLeW3 : ∀ j, S.projectedUnitValuation (u j) ≤ S.projectedUnitValuation (u 3) := fun j => hW3Max ▸ valuation_vector_swap_right _ _ j
      have hXLeSup : ∀ j, S.w d (u j) = maxCoordValuation (S.w d) u → S.projectedUnitValuation (u j) = S.projectedUnitValuation (u 3) := fun j hj =>
        le_antisymm (hAllLeW3 j) (coordinate_order_bound S d
          (hj ▸ valuation_vector_swap_right (S.w d) u 3))
      intro i; fin_cases i
      · exact hXLeSup 0 hW01Max.1
      · exact hXLeSup 1 hW01Max.2
      · exact hW2EqW3_3
      · rfl
    have hZeroOne : ¬ S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 0) := by
      rw [hAllEqW3 0, hAllEqW3 1]; exact lt_irrefl _
    have hNotSwapLt : ¬ S.w d (u 1) < S.w d (u 0) := by
      rw [hW01Max.1, hW01Max.2]; exact lt_irrefl _
    rw [valuation_tuple_left_bound _ _ hZeroOne hBaseBound32] at hGc hFc hGa hFa ⊢
    have hReducedMax : S.projectedUnitValuation (swapPairs3 u 3) = maxCoordValuation S.projectedUnitValuation (swapPairs3 u) := by
      rw [valuation_vector_swap_left, ← hW3Max]; exact hAllEqW3 1
    have hFbAux := hGa hReducedMax
    have hFaAux := hFa hReducedMax
    have hW0EqW1 : S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1) := (hAllEqW3 0).trans (hAllEqW3 1).symm
    have hReduce := nested_max_height_bound (swapPairs3 u) (hu 3) hW2EqW3_3 h21 hFaAux hThetaLeT2 hΘ hFbAux
    have htu := nested_max_height_bound u (hu 1) hW0EqW1 h21 hFc hThetaLeT2 hΘ hGc
    suffices hDeltaLeOne : S.projectedUnitValuation (normalizedHalfSymbol D S.δ0 (swapPairs3 u)) ≤ 1 by
      refine valuation_algebra_estimate u ?_
      exact ((delta_order_estimate D hap hTwoValEq2 u hu hs hAllEqW3 htu.le).1).trans (max_le le_rfl hDeltaLeOne)
    by_cases hNotLt : S.w d (u 3) < S.w d (u 2)
    · rw [valuation_tuple_pair_bound _ _ hNotSwapLt hNotLt] at hCoeffEq27
      have hd := (hCoeffEq27 (by
        rw [valuation_vector_swap_left, valuation_vector_permutation_bound _ _ _ (hSwapSurj 2 3)]
        exact hW01Max.2)).2.2.2.1
      have hj := nested_max_product_bound S d (S.δ d) (swapPairs3 (u ∘ swap 2 3)) (hu _)
        (show S.projectedUnitValuation (u 3) = S.projectedUnitValuation (u 2) from hW2EqW3_3.symm) h21 hd
      exact delta_approximation_estimate D hap φ hTwoValEq2 hc (swapPairs3 u) (swapPairs3 (u ∘ swap 2 3))
        (fun i => by
        rw [swap_pairs_eq_comp_vector]; exact hu _) (fun i => by
        rw [swap_pairs_eq_comp_vector]; exact hu _) rfl rfl rfl hReduce hj
    · rw [valuation_tuple_left_bound _ _ hNotSwapLt hNotLt] at hCoeffEq27
      have hd := (hCoeffEq27 (by rw [valuation_vector_swap_left]; exact hW01Max.2)).2.2.2.1
      have hj := nested_max_product_bound S d (S.δ d) (swapPairs3 u) (hu _)
        (show S.projectedUnitValuation (u 2) = S.projectedUnitValuation (u 3) from hW2EqW3_3) h21 hd
      exact delta_height_estimate D φ hTwoValEq2 hc (swapPairs3 u) (fun i => by
        rw [swap_pairs_eq_comp_vector]; exact hu _) hReduce.le hj

theorem estimates_imply_pair_symmetry_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → secondaryOrder L = 0 → Θ ≠ 0 → secondaryOrder Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).projectedUnitValuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [orderWithinPairs (C.S y).projectedUnitValuation u, swapPairs3 (orderWithinPairs (C.S y).projectedUnitValuation u)], (C.S y).projectedUnitValuation (b 3) = maxCoordValuation (C.S y).projectedUnitValuation b →
        (C.S y).projectedUnitValuation ((b 0 / b 1) ^ 2 * normalizedHalfSymbol D (C.S y).δ0 b ^ 14) ≤ max ((C.S y).projectedUnitValuation 2 ^ 7) ((C.S y).projectedUnitValuation (b 0 / b 1) ^ 2) := by
  intro hGlobal hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1 b hb h3
  have hE := estimates_imply_power_bound hGlobal hQ K F D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1
  have hBranch := estimates_imply_swapped_bound hGlobal hQ K F D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1
  have hBranchAlt := estimates_imply_theta_bound hGlobal hQ K F D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1
  obtain ⟨-, hPair01Lt, hFiltration13, hFiltrationSwap⟩ := h1
  have hu := huAdm.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by have := huAdm.eq; rwa [Fin.sum_univ_four] at this
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hTwoValEq2 : (C.S y).projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 hTwoNe2
  have hSmallB : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hc0 : (C.S y).projectedUnitValuation (u 2 + u 3) < maxCoordValuation (C.S y).projectedUnitValuation u := by
    rw [hSmallB, Valuation.map_neg]; exact hE.1
  have hPair23Lt4 : (C.S y).w d (u 2 + u 3) < maxCoordValuation ((C.S y).w d) u := by
    rw [hSmallB, Valuation.map_neg]; exact hPair01Lt
  have hF' := fun b hb h => (hBranch.2 b hb h).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact pair_symmetry_estimate (C.S y) d u hu hsum hTwoValEq2 hΘ h2 hc0 hPair01Lt hPair23Lt4 hFiltration13 hFiltrationSwap hBranchAlt hF' h3
  · have hua : ∀ i, swapPairs3 u i ≠ 0 := fun i => by rw [swap_pairs_eq_comp_vector]; exact hu _
    have hsa : swapPairs3 u 0 + swapPairs3 u 1 + swapPairs3 u 2 + swapPairs3 u 3 = 0 := by
      show u 2 + u 3 + u 0 + u 1 = 0
      linear_combination hsum
    have hSwapBaseSum23Lt : (C.S y).projectedUnitValuation (swapPairs3 u 2 + swapPairs3 u 3) < maxCoordValuation (C.S y).projectedUnitValuation (swapPairs3 u) := by
      rw [valuation_vector_swap_left]; exact hE.1
    have hSwapSum01Lt : (C.S y).w d (swapPairs3 u 0 + swapPairs3 u 1) < maxCoordValuation ((C.S y).w d) (swapPairs3 u) := by
      rw [valuation_vector_swap_left]; exact hPair23Lt4
    have hSwapSum23Lt : (C.S y).w d (swapPairs3 u 2 + swapPairs3 u 3) < maxCoordValuation ((C.S y).w d) (swapPairs3 u) := by
      rw [valuation_vector_swap_left]; exact hPair01Lt
    have hmem : ∀ b, b ∈ [orderWithinPairs (C.S y).projectedUnitValuation (swapPairs3 u), swapPairs3 (orderWithinPairs (C.S y).projectedUnitValuation (swapPairs3 u))] →
        b ∈ [orderWithinPairs (C.S y).projectedUnitValuation u, swapPairs3 (orderWithinPairs (C.S y).projectedUnitValuation u)] := by
      intro b hb
      rw [valuation_tuple_ratio_bound, swap_pairs_swap_pairs2] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      exact hb.symm
    have := pair_symmetry_estimate (C.S y) d (swapPairs3 u) hua hsa hTwoValEq2 hΘ h2 hSwapBaseSum23Lt hSwapSum01Lt hSwapSum23Lt
      (by rw [valuation_tuple_ratio_bound]; exact hFiltrationSwap)
      (by rw [valuation_tuple_ratio_bound, swap_pairs_swap_pairs2]; exact hFiltration13)
      (fun b hb => hBranchAlt b (hmem b hb)) (fun b hb => hF' b (hmem b hb))
      (by rw [valuation_tuple_ratio_bound]; exact h3)
    rwa [valuation_tuple_ratio_bound] at this

theorem coordinate_dim_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) (h : secondaryOrder (S.w d g) = 0) :
    S.w d g = S.projectedUnitValuation g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero]
  have h1 := (Valuation.ne_zero_iff (S.w d)).2 hg
  have h0 := (Valuation.ne_zero_iff S.projectedUnitValuation).2 hg
  exact le_antisymm (le_of_dim_le_of_order_zero h1 h0 h (S.real2 g) (S.size d g).le)
    (le_of_dim_le_of_order_zero h0 h1 (S.real2 g) h (S.size d g).ge)

theorem coordinate_strict_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 = S.projectedUnitValuation 2 := by
  apply coordinate_dim_comparison
  have h := S.const d 2
  rwa [map_ofNat] at h

theorem lt_of_dim_lt10 {x y : Γ} (hy : y ≠ 0) (h : size2 x < size2 y) : x < y := by
  by_contra hc
  exact absurd (dim_le_of_le5 hy (not_lt.1 hc)) (not_le.2 h)

theorem strict_dim_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hgh
    exact not_lt_zero' hgh
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh)
  apply lt_of_dim_lt10 ((Valuation.ne_zero_iff _).2 hh)
  rw [S.size, S.size]
  by_contra hc
  exact absurd (le_of_dim_le_of_order_zero ((Valuation.ne_zero_iff _).2 hh)
    ((Valuation.ne_zero_iff _).2 hg) (S.real2 h) (S.real2 g) (not_lt.1 hc)) (not_le.2 hgh)

theorem div_le_div_right3 {a b : Γ} (n : Γ) (h : a ≤ b) : a / n ≤ b / n := by
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact mul_le_mul_right h _

theorem le_of_div_le_div_right {a b n : Γ} (hn : n ≠ 0) (h : a / n ≤ b / n) : a ≤ b := by
  have h' := mul_le_mul_right h n
  rwa [div_eq_inv_mul, div_eq_inv_mul, mul_inv_cancel_left₀ hn, mul_inv_cancel_left₀ hn] at h'

theorem coordinate_division_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : u 0 ≠ 0)
    (h : ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D (S.w d) u < ArithmeticCore.DiophantineExamples.pairValuationSup D (S.w d) u := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.1 h
  have hn : maxCoordValuation (S.w d) u ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0))))
  have key : ∀ i j, ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u i j < ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u c.1 c.2 →
      ArithmeticCore.DiophantineExamples.pp D (S.w d) u i j < ArithmeticCore.DiophantineExamples.pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    unfold ArithmeticCore.DiophantineExamples.pp at hij ⊢
    have h1 : S.projectedUnitValuation (u i * u j * logDeriv2 D (u i / u j) ^ 7) <
        S.projectedUnitValuation (u c.1 * u c.2 * logDeriv2 D (u c.1 / u c.2) ^ 7) := by
      by_contra hh
      exact absurd (div_le_div_right3 (maxCoordValuation S.projectedUnitValuation u ^ 2) (not_lt.1 hh)) (not_le.2 hij)
    have h2 := strict_dim_coordinate_estimate S d h1
    by_contra hle
    exact absurd (le_of_div_le_div_right hn (not_lt.1 hle)) (not_le.2 h2)
  unfold ArithmeticCore.DiophantineExamples.pairValuationMax at hc ⊢
  exact lt_of_lt_of_le (max_lt (key 0 1 (lt_of_le_of_lt (le_max_left _ _) hc))
    (key 2 3 (lt_of_le_of_lt (le_max_right _ _) hc)))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem height_division_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    w (lam D (swapPairs3 b)) = w (lam D b) := by
  have key : ∀ g : F, D g⁻¹ / g⁻¹ = -(D g / g) := by
    intro g
    by_cases hg : g = 0
    · simp [hg]
    have h := D.leibniz g g⁻¹
    rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    rw [div_inv_eq_mul, mul_comm, div_eq_inv_mul]
    linear_combination -h
  have e : swapPairs3 b 1 / swapPairs3 b 3 = (b 1 / b 3)⁻¹ := by
    rw [inv_div]
    simp [swapPairs3]
  simp only [lam, logDeriv2]
  rw [e, key, Valuation.map_neg]

theorem valuation_tuple_division_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], ∀ i, ∃ j, b i = u j := by
  intro b hb i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨_, rfl⟩
  · fin_cases i
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem valuation_tuple_scale_bound {F : Type} [Field F] (w : Valuation F Γ)
    (u : Fin 4 → F) : ∃ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], w (b 3) = maxCoordValuation w b := by
  obtain ⟨i0, -, hSupEq14⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => w (u i)
  have hValFactor : w (orderWithinPairs w u 3) = max (w (u 2)) (w (u 3)) := by
    unfold orderWithinPairs
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
  have e1 : w (orderWithinPairs w u 1) = max (w (u 0)) (w (u 1)) := by
    unfold orderWithinPairs
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
  have full : ∀ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], w (u i0) ≤ w (b 3) → w (b 3) = maxCoordValuation w b := by
    intro b hb hle
    refine le_antisymm (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := valuation_tuple_division_bound w u b hb i
    rw [hj]
    refine le_trans ?_ hle
    rw [← hSupEq14]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)
  fin_cases i0
  · exact ⟨swapPairs3 (orderWithinPairs w u), by simp, full _ (by simp) (by
      show w (u 0) ≤ w (orderWithinPairs w u 1)
      rw [e1]; exact le_max_left _ _)⟩
  · exact ⟨swapPairs3 (orderWithinPairs w u), by simp, full _ (by simp) (by
      show w (u 1) ≤ w (orderWithinPairs w u 1)
      rw [e1]; exact le_max_right _ _)⟩
  · exact ⟨orderWithinPairs w u, by simp, full (orderWithinPairs w u) (by simp) (by
      show w (u 2) ≤ w (orderWithinPairs w u 3)
      rw [hValFactor]; exact le_max_left _ _)⟩
  · exact ⟨orderWithinPairs w u, by simp, full (orderWithinPairs w u) (by simp) (by
      show w (u 3) ≤ w (orderWithinPairs w u 3)
      rw [hValFactor]; exact le_max_right _ _)⟩

theorem estimates_imply_division_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → secondaryOrder L = 0 → Θ ≠ 0 → secondaryOrder Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).projectedUnitValuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [orderWithinPairs (C.S y).projectedUnitValuation u, swapPairs3 (orderWithinPairs (C.S y).projectedUnitValuation u)], (C.S y).projectedUnitValuation (b 3) = maxCoordValuation (C.S y).projectedUnitValuation b →
        if (C.S y).projectedUnitValuation (b 0 + b 1) < (C.S y).projectedUnitValuation (b 1) then
          (C.S y).projectedUnitValuation (b 1 * scaledPairSumHalfSymbol D (C.S y).δ0 b / lam D b) ^ 2 = Θ * (C.S y).projectedUnitValuation (b 1 / b 3)
        else (C.S y).projectedUnitValuation (b 1 / b 3) = Θ := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1 b hb h3
  have hE := estimates_imply_power_bound hG hQ K F D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1
  have hF := estimates_imply_swapped_bound hG hQ K F D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1
  have hThetaBound21 := estimates_imply_theta_bound hG hQ K F D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1
  obtain ⟨⟨q0, hFrobBound2⟩, hB0⟩ := estimates_imply_valuation_bound hG hQ K F D u huAdm hNormalized12 B hB C y
  have hC := (estimates_imply_product_bound hG hQ K F D u huAdm hNormalized12 B hB C y d).1
  have hA := estimates_imply_coordinate_bound hG hQ K F D u huAdm hNormalized12 B hB C y d
  have hTwoValEq2 := coordinate_strict_dim_bound (C.S y) d
  obtain ⟨hLamValEq, hHeight, hHs, hLast19⟩ := h1
  have hRadiusEq10 : ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u = Θ ^ 28 * L ^ 98 := by
    have hDirBound := coordinate_division_bound (C.S y) d u (huAdm.ne 0) hE.2
    have hApproxAtD := approximable_family_of_coordinate_est hG K F D u huAdm ((C.S y).w d) ((C.S y).δ d) (C.q y d) Θ
      (hTwoValEq2 ▸ (C.S y).small) ((C.S y).ap d) (C.frob y d) hC hDirBound hHeight (hLamValEq ▸ hL) hΘ (hTwoValEq2 ▸ h2)
      (by
        intro b' hb' hSumLt10
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl
        · exact ⟨(hHs hSumLt10).1, (hHs hSumLt10).2.1, (hHs hSumLt10).2.2.1⟩
        · exact ⟨(hLast19 hSumLt10).1, (hLast19 hSumLt10).2.1, (hLast19 hSumLt10).2.2.1⟩)
    obtain ⟨b', hb', hSumLt10⟩ := valuation_tuple_scale_bound ((C.S y).w d) u
    have hH : LocalRadiusBounds D ((C.S y).w d) ((C.S y).δ d) b' Θ ∧ (C.S y).w d (lam D b') = L := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact ⟨hHs, hLamValEq⟩
      · exact ⟨hLast19, (height_division_bound D _ _).trans hLamValEq⟩
    have hr := hApproxAtD b' hb' hSumLt10
    have h5 := (hH.1 hSumLt10).2.2.2.2
    have hX : (C.S y).w d (b' 1 / b' 3) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) (hH.1 hSumLt10).1)
    by_cases hc : (C.S y).w d (b' 0 + b' 1) < (C.S y).w d (b' 1)
    · rw [if_pos hc] at hr h5
      rw [hH.2, show ∀ z : Γ, z ^ 56 = (z ^ 2) ^ 28 from fun z => by rw [← pow_mul], h5,
        mul_pow] at hr
      apply mul_right_cancel₀ (pow_ne_zero 28 hX)
      rw [hr]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [if_neg hc] at hr h5
      rw [hr, h5, hH.2]
  have hApproxBase3 := approximable_family_of_coordinate_est hG K F D u huAdm (C.S y).projectedUnitValuation (C.S y).δ0 q0 Θ (C.S y).small
    (C.S y).generatorPencil2 hFrobBound2 (hB0 q0 hFrobBound2).1 hE.2 hE.1 (hF.1 ▸ hL) hΘ h2
    (fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, hThetaBound21 b hb h3⟩)
  have hLamNe14 : (C.S y).projectedUnitValuation (lam D b) = L := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hF.1
    · exact (height_division_bound D _ _).trans hF.1
  have hr := hApproxBase3 b hb h3
  rw [← hA.1, hRadiusEq10, hLamNe14] at hr
  have hLPow98Ne : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
  have hThetaPowLe24 : (28 : ℕ) ≠ 0 := by norm_num
  by_cases hc : (C.S y).projectedUnitValuation (b 0 + b 1) < (C.S y).projectedUnitValuation (b 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' hThetaPowLe24).1 ?_
    apply mul_right_cancel₀ hLPow98Ne
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' hThetaPowLe24).1 ?_
    apply mul_right_cancel₀ hLPow98Ne
    rw [← hr]

end estimates_imply_dimension_bound

theorem estimates_imply_dimension_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → secondaryOrder L = 0 → Θ ≠ 0 → secondaryOrder Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).projectedUnitValuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      One D (C.S y).projectedUnitValuation (C.S y).δ0 u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1
  have hE := estimates_imply_dimension_bound.estimates_imply_power_bound hG hQ K F D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1
  have hF := estimates_imply_dimension_bound.estimates_imply_swapped_bound hG hQ K F D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1
  have hThetaBound21 := estimates_imply_dimension_bound.estimates_imply_theta_bound hG hQ K F D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1
  have hH := estimates_imply_dimension_bound.estimates_imply_pair_symmetry_bound hG hQ K F D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1
  have hI := estimates_imply_dimension_bound.estimates_imply_division_bound hG hQ K F D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d h2 h1
  have hFiltrationList : ∀ b ∈ [orderWithinPairs (C.S y).projectedUnitValuation u, swapPairs3 (orderWithinPairs (C.S y).projectedUnitValuation u)], LocalRadiusBounds D (C.S y).projectedUnitValuation (C.S y).δ0 b Θ :=
    fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, hThetaBound21 b hb h3, hH b hb h3, hI b hb h3⟩
  exact ⟨hF.1, hE.1, hFiltrationList _ (by simp), hFiltrationList _ (by simp)⟩
theorem compare_of_dim_le {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : size2 a = size2 b)
    (ho : secondaryOrder a = secondaryOrder b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

def ValuationsAgreeOn {F : Type} [Field F] (w w' : Valuation F Γ) (T : Set F) (len : ℝ) : Prop :=
  ∀ g ∈ T, secondaryOrder (w' g) = -secondaryOrder (w g) ∧ size2 (w' g) = size2 (w g) - len * secondaryOrder (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1)

theorem valuations_agree_on_apply {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (h : ValuationsAgreeOn w w' T len) {g : F} (hg : g ∈ T) (ho : secondaryOrder (w g) = 0) :
    w' g = w g := by
  by_cases hGNe23 : g = 0
  · simp [hGNe23]
  obtain ⟨h1, h2, -⟩ := h g hg
  exact compare_of_dim_le (by simpa using hGNe23) (by simpa using hGNe23) (by rw [h2, ho]; simp)
    (by rw [h1, ho]; simp)

theorem valuations_agree_on_mono {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (h : ValuationsAgreeOn w w' T len) {a b : F} (hb : b ≠ 0) (hab : a / b ∈ T) :
    w a ≤ w b ↔ w' a ≤ w' b := by
  have := (h _ hab).2.2
  rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using hb)),
    div_le_one₀ (zero_lt_iff.mpr (by simpa using hb))] at this
  exact this

theorem valuations_agree_on_subset {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (hT : ValuationsAgreeOn w w' T len) {A hFactorNe7 hXPowNe2 : F} (h1 : hFactorNe7 ≠ 0) (h2 : hXPowNe2 ≠ 0)
    (hm : A ≠ 0 → A / hFactorNe7 ∈ T ∧ A / hXPowNe2 ∈ T) (h : w A ≤ max (w hFactorNe7) (w hXPowNe2)) :
    w' A ≤ max (w' hFactorNe7) (w' hXPowNe2) := by
  by_cases hA : A = 0
  · simp [hA]
  obtain ⟨m1, hM1_2⟩ := hm hA
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left ((valuations_agree_on_mono hT h1 m1).mp h)
  · exact le_max_of_le_right ((valuations_agree_on_mono hT h2 hM1_2).mp h)

theorem list_member_expression_bound {F : Type} [Field F] (L : List F) {x : F} (hx : x ∈ L) :
    x = 0 ∨ x ∈ boundedLaurentProducts 1 L := by
  right
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · show |(if j = i then (1 : ℤ) else 0)| ≤ 1
    split_ifs <;> simp
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem list_expression_bound_mono {F : Type} [Field F] {L : List F} {N M : ℕ} (h : N ≤ M) {a : F}
    (ha : a = 0 ∨ a ∈ boundedLaurentProducts N L) : a = 0 ∨ a ∈ boundedLaurentProducts M L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · exact Or.inl ha
  · exact Or.inr ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩

theorem list_expression_mul_bound {F : Type} [Field F] {L : List F} {N M : ℕ} {a b : F}
    (ha : a = 0 ∨ a ∈ boundedLaurentProducts N L) (hb : b = 0 ∨ b ∈ boundedLaurentProducts M L) :
    a * b = 0 ∨ a * b ∈ boundedLaurentProducts (N + M) L := by
  by_cases a0 : a = 0
  · simp [a0]
  by_cases hbZeroNe : b = 0
  · simp [hbZeroNe]
  right
  obtain ⟨e, he, rfl⟩ := ha.resolve_left a0
  obtain ⟨f, hf, rfl⟩ := hb.resolve_left hbZeroNe
  refine ⟨e + f, fun i => ?_, ?_⟩
  · push_cast; exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : L.get i = 0
  · have e0 : e i = 0 := by
      by_contra hc
      exact a0 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    have hFZero14 : f i = 0 := by
      by_contra hc
      exact hbZeroNe (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    simp [e0, hFZero14]
  · rw [Pi.add_apply, zpow_add₀ hz]

theorem list_expression_inv_bound {F : Type} [Field F] {L : List F} {N : ℕ} {a : F}
    (ha : a = 0 ∨ a ∈ boundedLaurentProducts N L) : a⁻¹ = 0 ∨ a⁻¹ ∈ boundedLaurentProducts N L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · simp [ha]
  · exact Or.inr ⟨-e, fun i => by simpa using he i, by simp [zpow_neg, Finset.prod_inv_distrib]⟩

theorem list_expression_add_bound {F : Type} [Field F] {L : List F} {N M : ℕ} {a b : F}
    (ha : a = 0 ∨ a ∈ boundedLaurentProducts N L) (hb : b = 0 ∨ b ∈ boundedLaurentProducts M L) :
    a / b = 0 ∨ a / b ∈ boundedLaurentProducts (N + M) L := by
  rw [div_eq_mul_inv]; exact list_expression_mul_bound ha (list_expression_inv_bound hb)

theorem list_expression_neg_bound {F : Type} [Field F] {L : List F} {N : ℕ} {a : F}
    (ha : a = 0 ∨ a ∈ boundedLaurentProducts N L) (n : ℕ) : a ^ n = 0 ∨ a ^ n ∈ boundedLaurentProducts (n * N) L := by
  induction n with
  | zero => exact Or.inr ⟨0, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]; exact list_expression_mul_bound ih ha

theorem coordinate_list_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {δ q : F → F} {u : Fin 4 → F} {N : ℕ} {x : F}
    (hx : x = 0 ∨ x ∈ boundedLaurentProducts N (ArithmeticCore.DiophantineExamples.comparisonList D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ)))
    (hN : N ≤ 400) (x0 : x ≠ 0) : x ∈ extendedComparisonSet D δ q u :=
  ((list_expression_bound_mono hN hx).resolve_left x0)

theorem coordinate_expression_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {δ q : F → F} {u : Fin 4 → F} {x : F} (hx : x ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u) :
    x = 0 ∨ x ∈ boundedLaurentProducts 1 (ArithmeticCore.DiophantineExamples.comparisonList D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ)) :=
  list_member_expression_bound _ (List.mem_append_left _ hx)

theorem height_expression_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i j k : Fin 4) :
    (2 : F) ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u ∧ u i ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u ∧ u i + u j ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u ∧
    logDeriv2 D (u i / u j) ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u ∧ halfSymbol D δ (u i / u k) (u j / u k) ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u ∧
    scaledPairSumHalfSymbol D δ u ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u := by
  have hA : ∀ x, x ∈ (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i + u j) ++
      List.ofFn (fun j => logDeriv2 D (u i / u j)) ++ (List.finRange 4).flatMap fun j =>
        List.ofFn fun k => halfSymbol D δ (u i / u k) (u j / u k)) → x ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u := fun x hx =>
    List.mem_append_left _ (List.mem_append_right _ hx)
  refine ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_ofFn.mpr ⟨i, rfl⟩))), hA _ ?_, hA _ ?_, hA _ ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩
  · refine List.mem_append_right _ (List.mem_ofFn.mpr ⟨0, ?_⟩)
    simp [permutePairing]

def coordinateTestSet {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) : List F :=
  ArithmeticCore.DiophantineExamples.comparisonList D δ u ++
    (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ)

theorem coordinate_test_set_finite {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g k : F} (hGNe23 : g ≠ 0) (hKNe3 : k ≠ 0) :
    halfSymbol D δ (g * k) k - halfSymbol D δ g k = (δ (g * k) - g * δ k - k * δ g) * D k / (g * k * k) / 2 := by
  simp only [halfSymbol, symbol, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem coordinate_mem_test_set {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hPathApprox6 : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) :
    w (normalizedHalfSymbol D δ b - halfSymbol D δ (b 0 / b 3) (b 1 / b 3) / lam D b) ≤ 1 := by
  set g := b 0 / b 1
  set k := b 1 / b 3
  have hGNe23 : g ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hKNe3 : k ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have hgk : b 0 / b 3 = g * k := by
    have := hb 1; have := hb 3; simp only [g, k]; field_simp
  have hl : lam D b = D k / k := rfl
  rw [normalizedHalfSymbol, hgk, ← sub_div, ← neg_sub, neg_div, Valuation.map_neg, coordinate_test_set_finite D δ hGNe23 hKNe3, hl]
  by_cases hD : D k = 0
  · simp [hD]
  have e : (δ (g * k) - g * δ k - k * δ g) * D k / (g * k * k) / 2 / (D k / k) =
      (δ (g * k) - g * δ k - k * δ g) / (2 * (g * k)) := by field_simp
  rw [e, map_div₀, map_mul, map_mul]
  have hW2Ne : w 2 ≠ 0 := by simpa using h2
  have hWgNe : w g ≠ 0 := by simpa using hGNe23
  have hWkNe : w k ≠ 0 := by simpa using hKNe3
  rw [div_le_one₀ (zero_lt_iff.mpr (mul_ne_zero hW2Ne (mul_ne_zero hWgNe hWkNe)))]
  exact hPathApprox6.mul g k

theorem valuation_difference_comparison {F : Type} [Field F] {w : Valuation F Γ} {x y r : F} {c : Γ}
    (hxy : w (x - y) ≤ 1) (h : w (r ^ 2 * x ^ 14) ≤ max c (w r ^ 2)) :
    w (r ^ 2 * y ^ 14) ≤ max c (w r ^ 2) := by
  by_cases hy : w y ≤ 1
  · simp only [map_mul, map_pow]
    exact le_max_of_le_right (mul_le_of_le_one_right' (pow_le_one' hy 14))
  · rw [not_le] at hy
    have e : w x = w y := by
      have := w.map_add_eq_of_lt_left (x := y) (y := x - y) (lt_of_le_of_lt hxy hy)
      rwa [add_sub_cancel] at this
    simp only [map_mul, map_pow] at h ⊢
    rwa [e] at h

theorem valuation_scalar_comparison {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) :
    v (b k) = maxCoordValuation v b ↔ ∀ i, v (b i) ≤ v (b k) := by
  constructor
  · intro h i; rw [h]; exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ i)
  · intro h
    exact le_antisymm (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k))
      (Finset.sup_le fun i _ => h i)

theorem test_set_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : ValuationsAgreeOn w w' (extendedComparisonSet D δ q u) len) (hu : ∀ i, u i ≠ 0) :
    orderWithinPairs w' u = orderWithinPairs w u := by
  have key : ∀ i j, (w (u i) < w (u j) ↔ w' (u i) < w' (u j)) := fun i j => by
    rw [← not_le, ← not_le, valuations_agree_on_mono hT (hu i) (coordinate_list_bound
      (list_expression_add_bound (coordinate_expression_bound (height_expression_bound D δ u j 0 0).2.1)
        (coordinate_expression_bound (height_expression_bound D δ u i 0 0).2.1)) (by norm_num)
      (div_ne_zero (hu j) (hu i)))]
  simp only [orderWithinPairs, key]

theorem test_set_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ} (π : Perm (Fin 4))
    (hT : ValuationsAgreeOn w w' (extendedComparisonSet D δ q u) len) (huAdm : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (hTwoNe16 : (2 : F) ≠ 0)
    (hPathApprox6 : IsApproximateDerivation2 2 w δ) (hApproxOther : IsApproximateDerivation2 2 w' δ) (hThetaOrder : secondaryOrder Θ = 0)
    (hX : w (u (π 3)) = maxCoordValuation w (u ∘ π) → LocalRadiusBounds D w δ (u ∘ π) Θ → ∃ X : F,
      (X = 0 ∨ X ∈ boundedLaurentProducts 8 (coordinateTestSet D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0) + u (π 1)) < w' (u (π 1)) then
        w' (u (π 1) * scaledPairSumHalfSymbol D δ (u ∘ π) / lam D (u ∘ π)) ^ 2 = Θ * w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ))
    (h : LocalRadiusBounds D w δ (u ∘ π) Θ) : LocalRadiusBounds D w' δ (u ∘ π) Θ := by
  have hb : ∀ i, u (π i) ≠ 0 := fun i => huAdm.ne _
  have hCoordMem19 : ∀ i, u (π i) = 0 ∨ u (π i) ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) := fun i =>
    coordinate_expression_bound (height_expression_bound D δ u (π i) 0 0).2.1
  have hTwoZeroOrMem : (2 : F) = 0 ∨ (2 : F) ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) :=
    coordinate_expression_bound (height_expression_bound D δ u 0 0 0).1
  have hSumMem21 : u (π 0) + u (π 1) = 0 ∨ u (π 0) + u (π 1) ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) :=
    coordinate_expression_bound (height_expression_bound D δ u (π 0) (π 1) 0).2.2.1
  have hPermBlockCases : ∀ i j, logDeriv2 D (u (π i) / u (π j)) = 0 ∨
      logDeriv2 D (u (π i) / u (π j)) ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) := fun i j =>
    coordinate_expression_bound (height_expression_bound D δ u (π i) (π j) 0).2.2.2.1
  have hPermRankCases : halfSymbol D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) = 0 ∨
      halfSymbol D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) :=
    coordinate_expression_bound (height_expression_bound D δ u (π 0) (π 1) (π 3)).2.2.2.2.1
  simp only [LocalRadiusBounds, Function.comp_apply] at h ⊢
  intro hP'
  have hP : w (u (π 3)) = maxCoordValuation w (u ∘ π) := by
    have e := (valuation_scalar_comparison w' (u ∘ π) 3).mp hP'
    refine (valuation_scalar_comparison w (u ∘ π) 3).mpr fun i => ?_
    exact (valuations_agree_on_mono hT (hb 3) (coordinate_list_bound (list_expression_add_bound (hCoordMem19 i) (hCoordMem19 3))
      (by norm_num) (div_ne_zero (hb i) (hb 3)))).mpr (e i)
  obtain ⟨X, hXm, hXBound, hXVal, hXProp⟩ := hX hP (by simpa only [LocalRadiusBounds, Function.comp_apply] using h)
  obtain ⟨c1, c2, hFineThree, hDetail, -⟩ := h hP
  have SideFactorFamily : X ∈ extendedComparisonSet D δ q u := coordinate_list_bound hXm (by norm_num) hXBound
  have hWXEq : w' X = Θ := (valuations_agree_on_apply hT SideFactorFamily (hXVal ▸ hThetaOrder)).trans hXVal
  have hRatioNe18 : u (π 1) / u (π 3) ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have HeightBudgetEstimates := list_expression_add_bound (hCoordMem19 1) (hCoordMem19 3)
  refine ⟨?_, ?_, ?_, ?_, hXProp hWXEq⟩
  · rw [← hWXEq]
    refine (valuations_agree_on_mono hT hRatioNe18 (coordinate_list_bound (list_expression_add_bound hXm HeightBudgetEstimates) (by norm_num)
      (div_ne_zero hXBound hRatioNe18))).mp ?_
    rw [hXVal]; exact c1
  · have hFactorNe7 : (2 : F) ^ 7 * X ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero _ hTwoNe16) (pow_ne_zero _ hXBound)
    have hXPowNe2 : X ^ 7 ≠ 0 := pow_ne_zero _ hXBound
    have hExprBound3 := list_expression_neg_bound (list_expression_add_bound hSumMem21 (hCoordMem19 3)) 7
    have := valuations_agree_on_subset hT (A := ((u (π 0) + u (π 1)) / u (π 3)) ^ 7) hFactorNe7 hXPowNe2
      (fun hA => ⟨coordinate_list_bound (list_expression_add_bound hExprBound3 (list_expression_mul_bound
        (list_expression_neg_bound hTwoZeroOrMem 7) (list_expression_neg_bound hXm 4))) (by norm_num) (div_ne_zero hA hFactorNe7),
        coordinate_list_bound (list_expression_add_bound hExprBound3 (list_expression_neg_bound hXm 7)) (by norm_num)
          (div_ne_zero hA hXPowNe2)⟩)
      (by simpa only [map_pow, map_mul, hXVal] using c2)
    simpa only [map_pow, map_mul, hWXEq] using this
  · have hFactorNe7 : (2 : F) ^ 7 * X ^ 4 / (u (π 1) / u (π 3)) ^ 3 ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ hTwoNe16) (pow_ne_zero _ hXBound)) (pow_ne_zero _ hRatioNe18)
    have hXPowNe2 : X ^ 7 ≠ 0 := pow_ne_zero _ hXBound
    have hPermTestCases : normalizedLogDerivRatio D (u ∘ π) = 0 ∨ normalizedLogDerivRatio D (u ∘ π) ∈ boundedLaurentProducts 2 (coordinateTestSet D δ q u) :=
      list_expression_add_bound (hPermBlockCases 0 1) (hPermBlockCases 1 3)
    have hExprBound3 := list_expression_mul_bound (list_expression_add_bound (hCoordMem19 0) (hCoordMem19 1)) (list_expression_neg_bound hPermTestCases 7)
    have := valuations_agree_on_subset hT (A := u (π 0) / u (π 1) * normalizedLogDerivRatio D (u ∘ π) ^ 7) hFactorNe7 hXPowNe2
      (fun hA => ⟨coordinate_list_bound (list_expression_add_bound hExprBound3 (list_expression_add_bound (list_expression_mul_bound
        (list_expression_neg_bound hTwoZeroOrMem 7) (list_expression_neg_bound hXm 4)) (list_expression_neg_bound HeightBudgetEstimates 3)))
          (by norm_num) (div_ne_zero hA hFactorNe7),
        coordinate_list_bound (list_expression_add_bound hExprBound3 (list_expression_neg_bound hXm 7)) (by norm_num)
          (div_ne_zero hA hXPowNe2)⟩)
      (by simpa only [map_pow, map_mul, map_div₀, hXVal] using hFineThree)
    simpa only [map_pow, map_mul, map_div₀, hWXEq] using this
  · have e1 := coordinate_mem_test_set D hPathApprox6 hTwoNe16 (u ∘ π) hb
    have hPerm := coordinate_mem_test_set D hApproxOther hTwoNe16 (u ∘ π) hb
    simp only [Function.comp_apply] at e1 hPerm
    set M := halfSymbol D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) / lam D (u ∘ π)
    have EntrywiseBound : M = 0 ∨ M ∈ boundedLaurentProducts 2 (coordinateTestSet D δ q u) := list_expression_add_bound hPermRankCases (hPermBlockCases 1 3)
    have hEqAux6 := valuation_difference_comparison e1 hDetail
    have hFactorNe7 : (2 : F) ^ 7 ≠ 0 := pow_ne_zero _ hTwoNe16
    have hXPowNe2 : (u (π 0) / u (π 1)) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero (hb 0) (hb 1))
    have hPairAtTwo := list_expression_neg_bound (list_expression_add_bound (hCoordMem19 0) (hCoordMem19 1)) 2
    have hExprBound3 := list_expression_mul_bound hPairAtTwo (list_expression_neg_bound EntrywiseBound 14)
    have := valuations_agree_on_subset hT (A := (u (π 0) / u (π 1)) ^ 2 * M ^ 14) hFactorNe7 hXPowNe2
      (fun hA => ⟨coordinate_list_bound (list_expression_add_bound hExprBound3 (list_expression_neg_bound hTwoZeroOrMem 7)) (by norm_num)
          (div_ne_zero hA hFactorNe7),
        coordinate_list_bound (list_expression_add_bound hExprBound3 hPairAtTwo) (by norm_num) (div_ne_zero hA hXPowNe2)⟩)
      (by simpa only [map_pow] using hEqAux6)
    refine valuation_difference_comparison (x := M) ?_ (by simpa only [map_pow] using this)
    rw [Valuation.map_sub_swap]; exact hPerm

theorem valuation_sum_max_bound {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w b) : w a = w b := by
  by_contra hNonzero
  rw [w.map_add_of_distinct_val hNonzero] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))

theorem test_set_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (huAdm : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ)
    (hc : w (orderWithinPairs w u 0 + orderWithinPairs w u 1) < w (orderWithinPairs w u 1)) (hP : ∀ i, w (orderWithinPairs w u i) ≤ w (orderWithinPairs w u 3)) :
    orderWithinPairs w u = u := by
  have hSmallB : u 2 + u 3 = -(u 0 + u 1) := by
    have := huAdm.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases hVal01Eq3 : w (u 1) < w (u 0)
  · have hc' : w (u 1 + u 0) < w (u 0) := by
      by_cases h23 : w (u 3) < w (u 2) <;> simpa [orderWithinPairs, hVal01Eq3, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (valuation_sum_max_bound w hc') (ne_of_lt hVal01Eq3)
  by_cases h23 : w (u 3) < w (u 2)
  · have hc' : w (u 0 + u 1) < w (u 1) := by simpa [orderWithinPairs, hVal01Eq3, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 1) ≤ w (u 2) := by simpa [orderWithinPairs, hVal01Eq3, h23, swap_apply_of_ne_of_ne] using hP 1
    have e : w (u 2 + u 3) = w (u 2) := w.map_add_eq_of_lt_left h23
    rw [hSmallB, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [orderWithinPairs, hVal01Eq3, h23]

theorem test_set_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (huAdm : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ)
    (hc : w (orderWithinPairs w u 2 + orderWithinPairs w u 3) < w (orderWithinPairs w u 3)) (hP : ∀ i, w (orderWithinPairs w u i) ≤ w (orderWithinPairs w u 1)) :
    orderWithinPairs w u = u := by
  have hSmallB : u 2 + u 3 = -(u 0 + u 1) := by
    have := huAdm.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases h23 : w (u 3) < w (u 2)
  · have hc' : w (u 3 + u 2) < w (u 2) := by
      by_cases hVal01Eq3 : w (u 1) < w (u 0) <;> simpa [orderWithinPairs, hVal01Eq3, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (valuation_sum_max_bound w hc') (ne_of_lt h23)
  by_cases hVal01Eq3 : w (u 1) < w (u 0)
  · have hc' : w (u 2 + u 3) < w (u 3) := by simpa [orderWithinPairs, hVal01Eq3, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 3) ≤ w (u 0) := by simpa [orderWithinPairs, hVal01Eq3, h23, swap_apply_of_ne_of_ne] using hP 3
    have e : w (u 0 + u 1) = w (u 0) := w.map_add_eq_of_lt_left hVal01Eq3
    rw [← neg_neg (u 0 + u 1), ← hSmallB, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [orderWithinPairs, hVal01Eq3, h23]

theorem test_set_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ} (π : Perm (Fin 4))
    (hT : ValuationsAgreeOn w w' (extendedComparisonSet D δ q u) len) (huAdm : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hn : ¬ w (u (π 0) + u (π 1)) < w (u (π 1))) (h5 : w (u (π 1) / u (π 3)) = Θ) :
    ∃ X : F, (X = 0 ∨ X ∈ boundedLaurentProducts 8 (coordinateTestSet D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0) + u (π 1)) < w' (u (π 1)) then
        w' (u (π 1) * scaledPairSumHalfSymbol D δ (u ∘ π) / lam D (u ∘ π)) ^ 2 = Θ * w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ) := by
  have hb : ∀ i, u (π i) ≠ 0 := fun i => huAdm.ne _
  have hCoordMem19 : ∀ i, u (π i) = 0 ∨ u (π i) ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) := fun i =>
    coordinate_expression_bound (height_expression_bound D δ u (π i) 0 0).2.1
  have hSumMem21 : u (π 0) + u (π 1) = 0 ∨ u (π 0) + u (π 1) ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) :=
    coordinate_expression_bound (height_expression_bound D δ u (π 0) (π 1) 0).2.2.1
  refine ⟨u (π 1) / u (π 3), list_expression_bound_mono (by norm_num) (list_expression_add_bound (hCoordMem19 1) (hCoordMem19 3)),
    div_ne_zero (hb 1) (hb 3), h5, fun h' => ?_⟩
  have s0 : u (π 0) + u (π 1) ≠ 0 := huAdm.off _ _ (π.injective.ne (by decide))
  have hn' : ¬ w' (u (π 0) + u (π 1)) < w' (u (π 1)) := by
    rw [not_lt] at hn ⊢
    exact (valuations_agree_on_mono hT s0 (coordinate_list_bound (list_expression_add_bound (hCoordMem19 1) hSumMem21) (by norm_num)
      (div_ne_zero (hb 1) s0))).mp hn
  rw [if_neg hn']; exact h'

theorem test_set_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ}
    (hT : ValuationsAgreeOn w w' (extendedComparisonSet D δ q u) len) (huAdm : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (hΘ : Θ ≠ 0)
    (hc : w (u 0 + u 1) < w (u 1)) (h5 : w (u 1 * scaledPairSumHalfSymbol D δ u / lam D u) ^ 2 = Θ * w (u 1 / u 3)) :
    ∃ X : F, (X = 0 ∨ X ∈ boundedLaurentProducts 8 (coordinateTestSet D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u 0 + u 1) < w' (u 1) then
        w' (u 1 * scaledPairSumHalfSymbol D δ u / lam D u) ^ 2 = Θ * w' (u 1 / u 3)
      else w' (u 1 / u 3) = Θ) := by
  have hb : ∀ i, u i ≠ 0 := huAdm.ne
  have hCoordMem19 : ∀ i, u i = 0 ∨ u i ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) := fun i =>
    coordinate_expression_bound (height_expression_bound D δ u i 0 0).2.1
  have hSumMem21 : u 0 + u 1 = 0 ∨ u 0 + u 1 ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) :=
    coordinate_expression_bound (height_expression_bound D δ u 0 1 0).2.2.1
  have hPairSymbolCases : scaledPairSumHalfSymbol D δ u = 0 ∨ scaledPairSumHalfSymbol D δ u ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) :=
    coordinate_expression_bound (height_expression_bound D δ u 0 0 0).2.2.2.2.2
  have hLamMem5 : lam D u = 0 ∨ lam D u ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) :=
    coordinate_expression_bound (height_expression_bound D δ u 1 3 0).2.2.2.1
  have hRatioNe18 : w (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have hRatio13Ne2 : w' (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have hThetaVal3 : w ((u 1 * scaledPairSumHalfSymbol D δ u / lam D u) ^ 2 / (u 1 / u 3)) = Θ := by
    rw [map_div₀, map_pow, h5, mul_div_assoc, div_self hRatioNe18, mul_one]
  refine ⟨(u 1 * scaledPairSumHalfSymbol D δ u / lam D u) ^ 2 / (u 1 / u 3), list_expression_add_bound (list_expression_neg_bound
    (list_expression_add_bound (list_expression_mul_bound (hCoordMem19 1) hPairSymbolCases) hLamMem5) 2) (list_expression_add_bound (hCoordMem19 1) (hCoordMem19 3)),
    fun h0 => hΘ (by rw [← hThetaVal3, h0, map_zero]), hThetaVal3, fun h' => ?_⟩
  have s0 : u 0 + u 1 ≠ 0 := huAdm.off 0 1 (by decide)
  have hc' : w' (u 0 + u 1) < w' (u 1) := by
    rw [← not_le] at hc ⊢
    rwa [← valuations_agree_on_mono hT s0 (coordinate_list_bound (list_expression_add_bound (hCoordMem19 1) hSumMem21) (by norm_num)
      (div_ne_zero (hb 1) s0))]
  rw [if_pos hc']
  rw [map_div₀, map_pow] at h'
  rw [← h', div_mul_cancel₀ _ hRatio13Ne2]

theorem test_set_height_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {L Θ : Γ}
    (hT : ValuationsAgreeOn w w' (extendedComparisonSet D δ q u) len) (huAdm : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (hTwoNe16 : (2 : F) ≠ 0)
    (hPathApprox6 : IsApproximateDerivation2 2 w δ) (hApproxOther : IsApproximateDerivation2 2 w' δ) (hL : L ≠ 0) (hLOrder : secondaryOrder L = 0) (hΘ : Θ ≠ 0)
    (hThetaOrder : secondaryOrder Θ = 0)
    (hopen : orderWithinPairs w u = u → w (u 1) = maxCoordValuation w u → w (u 2 + u 3) < w (u 3) →
      LocalRadiusBounds D w' δ (swapPairs3 u) Θ)
    (h : One D w δ u L Θ) : One D w' δ u L Θ := by
  have hu := huAdm.ne
  unfold ArithmeticCore.DiophantineExamples.One at h ⊢
  obtain ⟨hLamVal3, hs, hFiltration13, hFiltrationSwap⟩ := h
  have hReindexEq3 := test_set_valuation_bound hT hu
  rw [hReindexEq3]
  set π : Perm (Fin 4) := (if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1) with hPiDef
  have hπ : orderWithinPairs w u = u ∘ π := by simp only [orderWithinPairs, hPiDef, Perm.coe_mul]
  have hCoordMem19 : ∀ i, u i = 0 ∨ u i ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) := fun i =>
    coordinate_expression_bound (height_expression_bound D δ u i 0 0).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hπ] at hLamVal3 ⊢
    have hLamNe16 : lam D (u ∘ π) ≠ 0 := fun h0 => hL (by rw [← hLamVal3, h0, map_zero])
    have hPermLamMem : lam D (u ∘ π) ∈ extendedComparisonSet D δ q u := coordinate_list_bound (x := lam D (u ∘ π))
      (coordinate_expression_bound (height_expression_bound D δ u (π 1) (π 3) 0).2.2.2.1) (by norm_num) hLamNe16
    exact (valuations_agree_on_apply hT hPermLamMem (by rw [hLamVal3]; exact hLOrder)).trans hLamVal3
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hs' : w (u 0 + u 1) < w (u k) := by unfold maxCoordValuation at hs; rwa [hk] at hs
    have s0 : u 0 + u 1 ≠ 0 := huAdm.off 0 1 (by decide)
    have hSumMem21 : u 0 + u 1 = 0 ∨ u 0 + u 1 ∈ boundedLaurentProducts 1 (coordinateTestSet D δ q u) :=
      coordinate_expression_bound (height_expression_bound D δ u 0 1 0).2.2.1
    have h' : w' (u 0 + u 1) < w' (u k) := by
      rw [← not_le] at hs' ⊢
      rwa [← valuations_agree_on_mono hT s0 (coordinate_list_bound (list_expression_add_bound (hCoordMem19 k) hSumMem21)
        (by norm_num) (div_ne_zero (hu k) s0))]
    exact lt_of_lt_of_le h' (Finset.le_sup (f := fun i => w' (u i)) (Finset.mem_univ k))
  · rw [hπ] at hFiltration13 ⊢
    refine test_set_coordinate_bound π hT huAdm hTwoNe16 hPathApprox6 hApproxOther hThetaOrder (fun hP hh => ?_) hFiltration13
    obtain ⟨-, -, -, -, hDerivedBound5⟩ := hh hP
    simp only [Function.comp_apply] at hDerivedBound5
    by_cases hNotLt15 : w (u (π 0) + u (π 1)) < w (u (π 1))
    · rw [if_pos hNotLt15] at hDerivedBound5
      have e : orderWithinPairs w u = u := test_set_product_bound huAdm w (by rw [hπ]; exact hNotLt15)
        (by rw [hπ]; exact (valuation_scalar_comparison w (u ∘ π) 3).mp hP)
      have hu' : u ∘ π = u := hπ.symm.trans e
      have hUPerm : ∀ i, u (π i) = u i := fun i => congrFun hu' i
      simp only [hUPerm, hu'] at hNotLt15 hDerivedBound5 ⊢
      exact test_set_power_bound hT huAdm hΘ hNotLt15 hDerivedBound5
    · rw [if_neg hNotLt15] at hDerivedBound5
      exact test_set_ratio_bound π hT huAdm hNotLt15 hDerivedBound5
  · set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with hcDef17
    have hc0 : (π * c) 0 = π 2 := by simp [hcDef17, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc1 : (π * c) 1 = π 3 := by simp [hcDef17, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hCTwo2 : (π * c) 2 = π 0 := by simp [hcDef17, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc3 : (π * c) 3 = π 1 := by simp [hcDef17, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc : swapPairs3 (u ∘ π) = u ∘ ⇑(π * c) := by
      funext i; fin_cases i <;> simp [swapPairs3, hcDef17, swap_apply_of_ne_of_ne]
    by_cases hO : w (orderWithinPairs w u 2 + orderWithinPairs w u 3) < w (orderWithinPairs w u 3) ∧
        ∀ i, w (orderWithinPairs w u i) ≤ w (orderWithinPairs w u 1)
    · have e := test_set_difference_bound huAdm w hO.1 hO.2
      rw [e] at hO ⊢
      exact hopen e ((valuation_scalar_comparison w u 1).mpr hO.2) hO.1
    · rw [hπ, hc] at hFiltrationSwap ⊢
      refine test_set_coordinate_bound (π * c) hT huAdm hTwoNe16 hPathApprox6 hApproxOther hThetaOrder (fun hP hh => ?_) hFiltrationSwap
      obtain ⟨-, -, -, -, hDerivedBound5⟩ := hh hP
      simp only [Function.comp_apply] at hDerivedBound5
      have hP' := (valuation_scalar_comparison w (u ∘ ⇑(π * c)) 3).mp hP
      simp only [Function.comp_apply, hc0, hc1, hc3] at hP' hDerivedBound5 ⊢
      have hNotLt15 : ¬ w (u (π 2) + u (π 3)) < w (u (π 3)) := by
        intro hNotLt15
        apply hO
        rw [hπ]
        refine ⟨hNotLt15, fun i => ?_⟩
        fin_cases i
        · exact hP' 2
        · exact hP' 3
        · exact hP' 0
        · exact hP' 1
      rw [if_neg hNotLt15] at hDerivedBound5
      have := test_set_ratio_bound (Θ := Θ) (w' := w') (π * c) hT huAdm
        (by simpa only [hc0, hc1] using hNotLt15) (by simpa only [hc1, hc3] using hDerivedBound5)
      simpa only [hc0, hc1, hc3] using this

namespace estimates_imply_approximation_bound

theorem test_set_approximation_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (huAdm : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (δ : F → F) (Θ : Γ) (h2 : w 2 < 1)
    (hThetaLeT2 : Θ ≤ w 2) (hl : w (lam D u) ≠ 0) (hP : w (u 1) = maxCoordValuation w u)
    (hc : w (u 2 + u 3) < w (u 3)) (h : LocalRadiusBounds D w δ (swapPairs3 u) Θ) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D w u < ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
  have hu : ∀ i, u i ≠ 0 := huAdm.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := huAdm.eq
    simpa [Fin.sum_univ_four] using this
  have hle : ∀ i, w (u i) ≤ w (u 1) := (valuation_scalar_comparison w u 1).mp hP
  have h23 : w (u 2) = w (u 3) := valuation_sum_max_bound w hc
  have hs : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hsum
  have hVal01Eq3 : w (u 0) = w (u 1) := by
    apply valuation_sum_max_bound w
    rw [hs, Valuation.map_neg]
    exact lt_of_lt_of_le hc (hle 3)
  have hPa : w (swapPairs3 u 3) = maxCoordValuation w (swapPairs3 u) := by
    refine (valuation_scalar_comparison w (swapPairs3 u) 3).mpr fun i => ?_
    fin_cases i <;> simp [swapPairs3, hle]
  obtain ⟨c1, -, hFineThree, -, -⟩ := h hPa
  have hThetaLeRatio2 : Θ ≤ w (u 3 / u 1) := c1
  have hPowerMap : w (u 2 / u 3 * (logDeriv2 D (u 2 / u 3) / logDeriv2 D (u 3 / u 1)) ^ 7) ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (u 3 / u 1) ^ 3) (Θ ^ 7) := hFineThree
  set ratioTerm := logDeriv2 D (u 2 / u 3) / logDeriv2 D (u 3 / u 1) with htc
  have hLamNe14 : lam D u ≠ 0 := fun h0 => hl (by rw [h0, map_zero])
  have hDNe : D (u 1 / u 3) ≠ 0 := by
    intro h0; apply hLamNe14; simp [lam, logDeriv2, h0]
  have hBlock31Eq : logDeriv2 D (u 3 / u 1) = -lam D u := by
    have h1 := hu 1
    have h3 := hu 3
    have e1 : (u 1 / u 3) * (u 3 / u 1) = 1 := by field_simp
    have e2 := congrArg D e1
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e2
    simp only [lam, logDeriv2]
    field_simp
    field_simp at e2
    linear_combination e2
  have hBlock23Eq : logDeriv2 D (u 2 / u 3) = -(ratioTerm * lam D u) := by
    rw [htc, hBlock31Eq]; field_simp
  have h0 := hu 0
  have h1 := hu 1
  have h2' := hu 2
  have h3 := hu 3
  have hD31 : D (u 3 / u 1) = -(u 3 / u 1 * lam D u) := by
    have e : D (u 3 / u 1) = u 3 / u 1 * logDeriv2 D (u 3 / u 1) := by simp only [logDeriv2]; field_simp
    rw [hBlock31Eq] at e
    linear_combination e
  have hD23 : D (u 2 / u 3) = -(u 2 / u 3 * (ratioTerm * lam D u)) := by
    have e : D (u 2 / u 3) = u 2 / u 3 * logDeriv2 D (u 2 / u 3) := by simp only [logDeriv2]; field_simp
    rw [hBlock23Eq] at e
    linear_combination e
  set Z := (u 2 + u 3) / u 3 + u 2 / u 3 * ratioTerm with hDataZ
  have e0 : u 0 / u 1 = -1 - u 2 / u 3 * (u 3 / u 1) - u 3 / u 1 := by
    field_simp; linear_combination hsum
  have hD01Eq : D (u 0 / u 1) = u 3 / u 1 * lam D u * Z := by
    rw [e0, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, hD31, hD23, hDataZ]
    field_simp; ring
  have hBlock01 : logDeriv2 D (u 0 / u 1) = u 3 / u 0 * lam D u * Z := by
    simp only [logDeriv2]; rw [hD01Eq]; field_simp
  have hRatioPos : 0 < w (u 3 / u 1) := by
    rw [zero_lt_iff]; simpa using div_ne_zero h3 h1
  have hRatioLe : w (u 3 / u 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using h1))]; exact hle 3
  have hPowSevenLtOne : w ratioTerm ^ 7 < 1 := by
    have e : w (u 2 / u 3 * ratioTerm ^ 7) = w ratioTerm ^ 7 := by
      rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul, map_pow]
    rw [e] at hPowerMap
    refine lt_of_le_of_lt hPowerMap (max_lt ?_ ?_)
    · rw [mul_div_assoc]
      have hq : Θ ^ 4 / w (u 3 / u 1) ^ 3 ≤ 1 := by
        rw [div_le_one₀ (pow_pos hRatioPos 3)]
        calc Θ ^ 4 ≤ w (u 3 / u 1) ^ 4 := pow_le_pow_left₀ zero_le hThetaLeRatio2 4
          _ = w (u 3 / u 1) ^ 3 * w (u 3 / u 1) := pow_succ _ 3
          _ ≤ w (u 3 / u 1) ^ 3 * 1 := mul_le_mul_of_nonneg_left hRatioLe zero_le
          _ = _ := mul_one _
      calc w 2 ^ 7 * (Θ ^ 4 / w (u 3 / u 1) ^ 3) ≤ w 2 ^ 7 * 1 :=
            mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2 ^ 7 := mul_one _
        _ < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hThetaLeT2 7) (pow_lt_one₀ zero_le h2 (by norm_num))
  have hWLt : w ratioTerm < 1 := by
    by_contra hh
    exact absurd hPowSevenLtOne (not_lt.mpr (one_le_pow₀ (not_lt.mp hh)))
  have hQuotPos : 0 < w (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7) / maxCoordValuation w u ^ 2 := by
    have hn : maxCoordValuation w u ≠ 0 := by rw [← hP]; simpa using h1
    have hp : u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7 ≠ 0 := by
      have : logDeriv2 D (u 1 / u 3) ≠ 0 := hLamNe14
      exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ this)
    rw [zero_lt_iff]
    exact div_ne_zero (by simpa using hp) (pow_ne_zero _ hn)
  have hSmallB : u 2 * u 3 * logDeriv2 D (u 2 / u 3) ^ 7 =
      (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7) * (-(u 2 / u 1) * ratioTerm ^ 7) := by
    rw [hBlock23Eq]; simp only [lam]; field_simp
  have hRatio23 : w (-(u 2 / u 1) * ratioTerm ^ 7) < 1 := by
    rw [map_mul, Valuation.map_neg, map_div₀, h23, map_pow]
    calc w (u 3) / w (u 1) * w ratioTerm ^ 7 ≤ 1 * w ratioTerm ^ 7 :=
          mul_le_mul_of_nonneg_right (by rw [← map_div₀]; exact hRatioLe) zero_le
      _ = w ratioTerm ^ 7 := one_mul _
      _ < 1 := hPowSevenLtOne
  have hPairTwoThree3 : pp D w u 2 3 < pp D w u 1 3 := by
    unfold pp
    rw [hSmallB, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right hQuotPos hRatio23
  have hVal01Eq4 : u 0 * u 1 * logDeriv2 D (u 0 / u 1) ^ 7 =
      (u 1 * u 3 * logDeriv2 D (u 1 / u 3) ^ 7) * ((u 3 / u 0) ^ 6 * Z ^ 7) := by
    rw [hBlock01]; simp only [lam]; field_simp
  have hWZLt : w Z < 1 := by
    calc w Z ≤ max (w ((u 2 + u 3) / u 3)) (w (u 2 / u 3 * ratioTerm)) := Valuation.map_add _ _ _
      _ < 1 := by
        refine max_lt ?_ ?_
        · rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (by simpa using h3))]; exact hc
        · rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul]; exact hWLt
  have hRatio01One : w ((u 3 / u 0) ^ 6 * Z ^ 7) < 1 := by
    rw [map_mul, map_pow, map_pow]
    have : w (u 3 / u 0) ≤ 1 := by rw [map_div₀, hVal01Eq3, ← map_div₀]; exact hRatioLe
    calc w (u 3 / u 0) ^ 6 * w Z ^ 7 ≤ 1 * w Z ^ 7 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le this) zero_le
      _ = w Z ^ 7 := one_mul _
      _ < 1 := pow_lt_one₀ zero_le hWZLt (by norm_num)
  have hPair01Bound2 : pp D w u 0 1 < pp D w u 1 3 := by
    unfold pp
    rw [hVal01Eq4, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right hQuotPos hRatio01One
  unfold ArithmeticCore.DiophantineExamples.pairValuationMax ArithmeticCore.DiophantineExamples.pairValuationSup
  exact lt_of_lt_of_le (max_lt hPair01Bound2 hPairTwoThree3)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))

theorem char_zero_coordinate_estimate {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have hTwoNe16 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hs : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have e : S.w d 2 = S.projectedUnitValuation 2 := by
    apply compare_of_dim_le ((Valuation.ne_zero_iff _).mpr hTwoNe16)
      ((Valuation.ne_zero_iff _).mpr hTwoNe16) (S.size d 2)
    rw [S.real2]
    simpa [map_ofNat] using S.const d 2
  rw [e]
  exact hs

theorem coordinate_test_set_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (π : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ π) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp π u
  ne i := h.ne (π i)
  off i j hij := h.off (π i) (π j) (π.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, hij⟩ := h.exists_nondegenerate_index
    exact ⟨π.symm i, π.symm j, by simpa using hij⟩

theorem valuation_vector_test_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (E E' : F) :
    ArithmeticCore.DiophantineExamples.nu2 w v E ≤ max (ArithmeticCore.DiophantineExamples.nu2 w v E') (ArithmeticCore.DiophantineExamples.nu2 w v (E - E')) := by
  have key : ∀ X, ArithmeticCore.DiophantineExamples.nu2 w v X = (w ((∏ i, v i) ^ 2 / v 0) * w X ^ 7) ^ 7 := by
    intro X
    unfold ArithmeticCore.DiophantineExamples.nu2
    rw [mul_div_right_comm, map_mul, map_pow]
  have hm : Monotone fun x : Γ => (w ((∏ i, v i) ^ 2 / v 0) * x ^ 7) ^ 7 := by
    intro a b hab
    dsimp only
    gcongr
  have hE : w E ≤ max (w E') (w (E - E')) := by
    have := w.map_add E' (E - E')
    rwa [add_sub_cancel] at this
  rw [key, key, key]
  exact (hm hE).trans hm.map_max.le


theorem estimates_imply_test_set_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d : (C.S y).Dir) (σ : Perm (Fin 4)),
      AuxiliaryValuesBelowRadius D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C y d σ τ E hE
  have h2 := char_zero_coordinate_estimate (C.S y) d
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have hπ : (u ∘ ⇑σ) ∘ ⇑τ = u ∘ ⇑(σ * τ) := rfl
  rw [hπ] at hE ⊢
  have hS := hG.1.2.1 K F D u huAdm _ _ _ h2 hap hfr
  rw [hS.2.1 σ]
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = (σ * τ) 0 ∧
      ArithmeticCore.DiophantineExamples.IsAdmissibleAuxiliaryValue D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ ⇑c.1) c.2 :=
    ⟨(σ * τ, E), rfl, hE⟩
  have hEncodeEq2 := (hQ K F D u huAdm hNormalized12 B hB C).2 y d ((σ * τ) 0)
  unfold ArithmeticCore.DiophantineExamples.to_absolute_value_apply at hEncodeEq2
  rw [dif_pos hex] at hEncodeEq2
  obtain ⟨hc0, hc⟩ := hex.choose_spec
  have hN := (hG.1.2.2.2.1 K F D (u ∘ ⇑(σ * τ)) (coordinate_test_set_estimate huAdm _) _ _ _ h2 hap
    hfr).2 E hE
  have hρ : ((σ * τ)⁻¹ * hex.choose.1) 0 = 0 := by
    rw [Perm.mul_apply, hc0]
    exact Equiv.symm_apply_apply (σ * τ) 0
  have hcomp :
      (u ∘ ⇑(σ * τ)) ∘ ⇑((σ * τ)⁻¹ * hex.choose.1) = u ∘ ⇑hex.choose.1 := by
    funext i
    simp [Perm.mul_apply]
  have h1 := hN.2 ((σ * τ)⁻¹ * hex.choose.1) hex.choose.2 hρ (by rw [hcomp]; exact hc)
  rw [hS.2.1 (σ * τ)] at h1
  have heq : ArithmeticCore.DiophantineExamples.nu2 ((C.S y).w d) (u ∘ ⇑(σ * τ)) hex.choose.2 =
      ArithmeticCore.DiophantineExamples.nu2 ((C.S y).w d) (u ∘ ⇑hex.choose.1) hex.choose.2 := by
    simp only [ArithmeticCore.DiophantineExamples.nu2, Function.comp_apply, Equiv.prod_comp, hc0]
  have hpos : 0 < ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.mpr hS.1
  calc _ ≤ max (ArithmeticCore.DiophantineExamples.nu2 ((C.S y).w d) (u ∘ ⇑(σ * τ)) hex.choose.2)
        (ArithmeticCore.DiophantineExamples.nu2 ((C.S y).w d) (u ∘ ⇑(σ * τ)) (E - hex.choose.2)) :=
        valuation_vector_test_bound _ _ _ _
    _ ≤ (C.S y).w d 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u :=
        max_le (heq ▸ hEncodeEq2) h1
    _ < _ := mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le' h2 (by norm_num))

theorem permuted_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (huAdm : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) := by
  obtain ⟨heq, hNonzero, hoff, i, j, hij⟩ := huAdm
  refine ⟨?_, fun k => hNonzero (σ k), fun k l h => hoff (σ k) (σ l) (σ.injective.ne h),
    σ.symm i, σ.symm j, by simpa using hij⟩
  show ∑ k, u (σ k) = 0
  rw [Equiv.sum_comp σ u]
  exact heq

theorem fin_four_sup_comp_perm (f : Fin 4 → Γ) (σ : Perm (Fin 4)) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem fin_four_double_sup_comp_perm (g : Fin 4 → Fin 4 → Γ) (σ : Perm (Fin 4)) :
    (Finset.univ.sup fun c : Fin 4 × Fin 4 => g (σ c.1) (σ c.2)) =
      Finset.univ.sup fun c : Fin 4 × Fin 4 => g c.1 c.2 := by
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => g c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => g (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem valuation_tuple_perm_invariant {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordValuation w (u ∘ σ) = maxCoordValuation w u :=
  fin_four_sup_comp_perm (fun i => w (u i)) σ

theorem permuted_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    ArithmeticCore.DiophantineExamples.pp D w (u ∘ σ) i j = ArithmeticCore.DiophantineExamples.pp D w u (σ i) (σ j) := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [valuation_tuple_perm_invariant]
  rfl

theorem permuted_approximation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ σ) = ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  simp only [permuted_height_bound]
  exact fin_four_double_sup_comp_perm (fun i j => ArithmeticCore.DiophantineExamples.pp D w u i j) σ

theorem approximable_family_of_permutation : LocalAndDirectionalHypotheses → ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → IsApproximateDerivation2 2 w δ → QuadraticCorrectionBounds w δ q → AuxiliaryValuesBelowRadius D w δ q u → AuxiliaryValuesBelowRadius D w δ q (swapPairs3 u) →
    ArithmeticCore.DiophantineExamples.LocalConfiguration D w u → w (scaledPairSumHalfSymbol D δ (swapPairs3 u)) = w (scaledPairSumHalfSymbol D δ u) := by
  intro hG K F _ _ _ _ _ D u huAdm w δ q h2 hA hF hLOrder hNondeg17 hN
  have hGlobalEstimate2 := hG.1.2.2.2.2.2
  have hGInput4 := hG.1.2.1
  set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with hcDef17
  have hac : swapPairs3 u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [swapPairs3, hcDef17, swap_apply_of_ne_of_ne]
  have hc0 : c 0 = 2 := by simp [hcDef17, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1 : c 1 = 3 := by simp [hcDef17, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hCTwo2 : c 2 = 0 := by simp [hcDef17, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3 : c 3 = 1 := by simp [hcDef17, Perm.mul_apply, swap_apply_of_ne_of_ne]
  rw [hac] at hNondeg17 ⊢
  have hCompatPerm : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ c) := permuted_coordinate_bound huAdm c
  have hSmallB : u 2 + u 3 = -(u 0 + u 1) := by
    have := huAdm.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have hnA : maxCoordValuation w (u ∘ c) = maxCoordValuation w u := valuation_tuple_perm_invariant w u c
  have hep : ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ c) = ArithmeticCore.DiophantineExamples.pairValuationSup D w u := permuted_approximation_bound D w u c
  have hnn : ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ c) = ArithmeticCore.DiophantineExamples.pairValuationMax D w u := by
    unfold ArithmeticCore.DiophantineExamples.pairValuationMax
    rw [permuted_height_bound, permuted_height_bound, hc0, hc1, hCTwo2, hc3]
    exact max_comm _ _
  have hDegreeEq22 : pairMaxRatio w (u ∘ c) = pairMaxRatio w u := by
    unfold pairMaxRatio
    rw [hnA]
    simp only [Function.comp_apply, hc0, hc1, hCTwo2, hc3]
    rw [min_comm]
  have hNormalized : ArithmeticCore.DiophantineExamples.LocalConfiguration D w (u ∘ c) := by
    obtain ⟨h1, h2', h3⟩ := hN
    refine ⟨by rw [hnn, hep]; exact h1, ?_, ?_⟩
    · simp only [Function.comp_apply, hc0, hc1]
      rw [hSmallB, Valuation.map_neg]; exact h3
    · simp only [Function.comp_apply, hc0, hc1, hc3]
      rw [hSmallB, Valuation.map_neg]; exact h2'
  obtain ⟨hR, -⟩ := (hGlobalEstimate2 K F D u huAdm w δ q h2 hA hF hLOrder hN.1).2.2 hN
  obtain ⟨hRA, -⟩ := (hGlobalEstimate2 K F D (u ∘ c) hCompatPerm w δ q h2 hA hF hNondeg17
    (by rw [hnn, hep]; exact hN.1)).2.2 hNormalized
  obtain ⟨hRNe14, hLocal2, -⟩ := hGInput4 K F D u huAdm w δ q h2 hA hF
  have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u = ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ (u ∘ c) := by
    have e : (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.pairValuationSup D w u) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u ^ 8 =
        (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.pairValuationSup D w u) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ (u ∘ c) ^ 8 := by
      rw [← hR, ← hLocal2 c, hRA, hDegreeEq22, hep]
    have h0 : (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.pairValuationSup D w u) ^ 6 ≠ 0 := by
      intro h0; apply hRNe14; rw [hR, h0, zero_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (mul_left_cancel₀ h0 e)
  unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize at hjs
  rw [if_pos hN, if_pos hNormalized, hnA] at hjs
  have hP : (∏ i, (u ∘ c) i) = ∏ i, u i := Equiv.prod_comp c u
  rw [hP, map_mul, map_mul, map_pow, map_pow] at hjs
  have hMaxCubeNe : maxCoordValuation w u ^ 3 ≠ 0 := by
    refine pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))))
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (huAdm.ne 0))
  have hpr : w (∏ i, u i) ≠ 0 :=
    (Valuation.ne_zero_iff w).mpr (Finset.prod_ne_zero_iff.mpr fun i _ => huAdm.ne i)
  have hCancel := mul_left_cancel₀ hpr (mul_right_cancel₀ hMaxCubeNe hjs)
  exact ((pow_left_inj₀ zero_le zero_le (by norm_num)).mp hCancel).symm

theorem pair_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (a b : Fin 4 × Fin 4)
    (ha : u a.1 * u a.2 * logDeriv2 D (u a.1 / u a.2) ^ 7 ≠ 0)
    (hb : u b.1 * u b.2 * logDeriv2 D (u b.1 / u b.2) ^ 7 ≠ 0) :
    u b.1 * u b.2 * logDeriv2 D (u b.1 / u b.2) ^ 7 / (u a.1 * u a.2 * logDeriv2 D (u a.1 / u a.2) ^ 7) ∈
      extendedComparisonSet D δ q u := by
  have hCoordMem19 := fun i => coordinate_expression_bound (q := q) (height_expression_bound D δ u i 0 0).2.1
  have hPairTest := fun i j => coordinate_expression_bound (q := q) (height_expression_bound D δ u i j 0).2.2.2.1
  have hPairs := fun i j => list_expression_mul_bound (list_expression_mul_bound (hCoordMem19 i) (hCoordMem19 j))
    (list_expression_neg_bound (hPairTest i j) 7)
  exact coordinate_list_bound (list_expression_add_bound (hPairs b.1 b.2) (hPairs a.1 a.2)) (by norm_num)
    (div_ne_zero hb ha)

theorem pair_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : ValuationsAgreeOn w w' (extendedComparisonSet D δ q u) len) (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4 × Fin 4) (h : ArithmeticCore.DiophantineExamples.pp D w u a.1 a.2 < ArithmeticCore.DiophantineExamples.pp D w u b.1 b.2) :
    ArithmeticCore.DiophantineExamples.pp D w' u a.1 a.2 < ArithmeticCore.DiophantineExamples.pp D w' u b.1 b.2 := by
  have key : ∀ v : Valuation F Γ, ArithmeticCore.DiophantineExamples.pp D v u a.1 a.2 < ArithmeticCore.DiophantineExamples.pp D v u b.1 b.2 ↔
      v (u a.1 * u a.2 * logDeriv2 D (u a.1 / u a.2) ^ 7) <
        v (u b.1 * u b.2 * logDeriv2 D (u b.1 / u b.2) ^ 7) := by
    intro v
    unfold ArithmeticCore.DiophantineExamples.pp
    have h0 : 0 < maxCoordValuation v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  have hb : u b.1 * u b.2 * logDeriv2 D (u b.1 / u b.2) ^ 7 ≠ 0 := by
    intro e
    rw [e, map_zero] at h
    exact not_lt_zero h
  by_cases ha : u a.1 * u a.2 * logDeriv2 D (u a.1 / u a.2) ^ 7 = 0
  · rw [ha, map_zero]
    exact zero_lt_iff.mpr (by simpa using hb)
  · rw [← not_le] at h ⊢
    rwa [← valuations_agree_on_mono hT ha (pair_product_estimate D δ q u a b ha hb)]

theorem pair_scale_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : ValuationsAgreeOn w w' (extendedComparisonSet D δ q u) len) (huAdm : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (h : ArithmeticCore.DiophantineExamples.LocalConfiguration D w u) : ArithmeticCore.DiophantineExamples.LocalConfiguration D w' u := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu := huAdm.ne
  have hSum01Ne2 : u 0 + u 1 ≠ 0 := huAdm.off 0 1 (by decide)
  have hSumMem21 := coordinate_expression_bound (q := q) (height_expression_bound D δ u 0 1 0).2.2.1
  have tr : ∀ i, w (u 0 + u 1) < w (u i) → w' (u 0 + u 1) < w' (u i) := by
    intro i hi
    rw [← not_le] at hi ⊢
    rwa [← valuations_agree_on_mono hT hSum01Ne2 (coordinate_list_bound (list_expression_add_bound
      (coordinate_expression_bound (q := q) (height_expression_bound D δ u i 0 0).2.1) hSumMem21) (by norm_num)
      (div_ne_zero (hu i) hSum01Ne2))]
  refine ⟨?_, tr 1 h2, tr 3 h3⟩
  unfold ArithmeticCore.DiophantineExamples.pairValuationMax ArithmeticCore.DiophantineExamples.pairValuationSup at h1 ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h1
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (pair_ratio_estimate hT hu (0, 1) c hc.1)
    (pair_ratio_estimate hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w' u c.1 c.2)
      (Finset.mem_univ c))

theorem pair_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 = S.projectedUnitValuation 2 ∧ S.projectedUnitValuation 2 < 1 := by
  refine ⟨?_, ?_⟩
  · by_cases h0 : (2 : F) = 0
    · simp [h0]
    have hc : secondaryOrder (S.w d 2) = 0 := by
      have := S.const d 2
      rwa [map_ofNat] at this
    exact compare_of_dim_le (by simpa using h0) (by simpa using h0) (S.size d 2)
      (by rw [hc, S.real2])
  · have := S.small
    simpa [Nat.cast_ofNat] using this

theorem pair_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x : F} (hx : x ≠ 0) : logDeriv2 D x⁻¹ = -logDeriv2 D x := by
  unfold logDeriv2
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem pair_ratio_product_identity (a b J L Θ : Γ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (b * J / L) ^ 2 = Θ * (b / a) ↔ (a * J / L) ^ 2 / (a / b) = Θ := by
  rw [div_eq_iff (div_ne_zero ha hb)]
  constructor <;> intro h <;> field_simp at h ⊢ <;> exact h

theorem pair_ratio_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (Θ : Γ)
    (hj : w (scaledPairSumHalfSymbol D δ (swapPairs3 u)) = w (scaledPairSumHalfSymbol D δ u)) :
    w (u 3 * scaledPairSumHalfSymbol D δ (swapPairs3 u) / lam D (swapPairs3 u)) ^ 2 = Θ * w (u 3 / u 1) ↔
      w ((u 1 * scaledPairSumHalfSymbol D δ u / lam D u) ^ 2 / (u 1 / u 3)) = Θ := by
  have h13 : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hl : lam D (swapPairs3 u) = -lam D u := by
    show logDeriv2 D (u 3 / u 1) = -logDeriv2 D (u 1 / u 3)
    rw [← inv_div]
    exact pair_height_estimate D h13
  rw [hl, div_neg, Valuation.map_neg]
  simp only [map_div₀, map_mul, map_pow, hj]
  exact pair_ratio_product_identity _ _ _ _ _ ((Valuation.ne_zero_iff w).mpr (hu 1))
    ((Valuation.ne_zero_iff w).mpr (hu 3))

end estimates_imply_approximation_bound

theorem estimates_imply_pair_product_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → secondaryOrder L = 0 → Θ ≠ 0 → secondaryOrder Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).projectedUnitValuation 2 → Θ ≤ (C.S y').projectedUnitValuation 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → orderWithinPairs ((C.S y).w d) u = u →
      (C.S y).w d (u 1) = maxCoordValuation ((C.S y).w d) u → (C.S y).w d (u 2 + u 3) < (C.S y).w d (u 3) →
      LocalRadiusBounds D ((C.S y').w d') ((C.S y').δ d') (swapPairs3 u) Θ := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d y' d' hE h2 h2' h1 e hP hc
  obtain ⟨hδ, hq, len, -, hEdgeRel⟩ := C.edge _ _ hE
  have hT : ValuationsAgreeOn ((C.S y).w d) ((C.S y').w d')
      (extendedComparisonSet D ((C.S y).δ d) (C.q y d) u) len := hEdgeRel
  have hDeltaEq19 : (C.S y).δ d = (C.S y').δ d' := hδ
  have hq' : C.q y d = C.q y' d' := hq
  have hTwoNe16 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  obtain ⟨hTwoEq2, hPairPower⟩ := estimates_imply_approximation_bound.pair_power_estimate (C.S y) d
  obtain ⟨hTwoEqPrime, hPairPowerPrime⟩ := estimates_imply_approximation_bound.pair_power_estimate (C.S y') d'
  have hTwoValEq2 : (C.S y).w d 2 < 1 := hTwoEq2 ▸ hPairPower
  have hWLt2 : (C.S y').w d' 2 < 1 := hTwoEqPrime ▸ hPairPowerPrime
  have hThetaLe : Θ ≤ (C.S y).w d 2 := hTwoEq2 ▸ h2
  have hOne := h1
  unfold ArithmeticCore.DiophantineExamples.One at hOne
  rw [e] at hOne
  obtain ⟨hLamVal3, -, -, hLast19⟩ := hOne
  have hl : (C.S y).w d (lam D u) ≠ 0 := fun h0 => hL (by rw [← hLamVal3, h0])
  have hnn := estimates_imply_approximation_bound.test_set_approximation_bound huAdm ((C.S y).w d) ((C.S y).δ d) Θ hTwoValEq2 hThetaLe hl hP hc hLast19
  have hVal01Eq4 : u 0 + u 1 = -(u 2 + u 3) := by
    have := huAdm.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have h31 : (C.S y).w d (u 3) ≤ (C.S y).w d (u 1) := (valuation_scalar_comparison _ u 1).mp hP 3
  have hN : ArithmeticCore.DiophantineExamples.LocalConfiguration D ((C.S y).w d) u :=
    ⟨hnn, by rw [hVal01Eq4, Valuation.map_neg]; exact lt_of_lt_of_le hc h31,
      by rw [hVal01Eq4, Valuation.map_neg]; exact hc⟩
  have hN' : ArithmeticCore.DiophantineExamples.LocalConfiguration D ((C.S y').w d') u := estimates_imply_approximation_bound.pair_scale_estimate hT huAdm hN
  set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with hcDef17
  have hac : swapPairs3 u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [swapPairs3, hcDef17, swap_apply_of_ne_of_ne]
  have hc0 : c 0 = 2 := by simp [hcDef17, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1 : c 1 = 3 := by simp [hcDef17, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3 : c 3 = 1 := by simp [hcDef17, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hTestOne := estimates_imply_approximation_bound.estimates_imply_test_set_bound hG hQ K F D u huAdm hNormalized12 B hB C y d 1
  have hTestC := estimates_imply_approximation_bound.estimates_imply_test_set_bound hG hQ K F D u huAdm hNormalized12 B hB C y d c
  have hTestOnePrime := estimates_imply_approximation_bound.estimates_imply_test_set_bound hG hQ K F D u huAdm hNormalized12 B hB C y' d' 1
  have hTestCPrime := estimates_imply_approximation_bound.estimates_imply_test_set_bound hG hQ K F D u huAdm hNormalized12 B hB C y' d' c
  rw [← hac] at hTestC hTestCPrime
  simp only [Perm.coe_one, Function.comp_id] at hTestOne hTestOnePrime
  have hIndexJ := estimates_imply_approximation_bound.approximable_family_of_permutation hG K F D u huAdm ((C.S y).w d) ((C.S y).δ d) (C.q y d)
    hTwoValEq2 ((C.S y).ap d) (C.frob y d) hTestOne hTestC hN
  have hJ' := estimates_imply_approximation_bound.approximable_family_of_permutation hG K F D u huAdm ((C.S y').w d') ((C.S y').δ d')
    (C.q y' d') hWLt2 ((C.S y').ap d') (C.frob y' d') hTestOnePrime hTestCPrime hN'
  rw [← hDeltaEq19] at hJ'
  have hApproxOther : IsApproximateDerivation2 2 ((C.S y').w d') ((C.S y).δ d) := by rw [hDeltaEq19]; exact (C.S y').ap d'
  rw [← hDeltaEq19, hac]
  refine test_set_coordinate_bound c hT huAdm hTwoNe16 ((C.S y).ap d) hApproxOther hThetaOrder (fun hPc hh => ?_)
    (by rw [← hac]; exact hLast19)
  obtain ⟨-, -, -, -, hDerivedBound5⟩ := hh hPc
  simp only [Function.comp_apply, hc0, hc1, hc3, ← hac] at hDerivedBound5 ⊢
  rw [if_pos hc] at hDerivedBound5
  have hb : ∀ i, u i ≠ 0 := huAdm.ne
  have hCoordMem19 : ∀ i, u i = 0 ∨ u i ∈ boundedLaurentProducts 1 (coordinateTestSet D ((C.S y).δ d) (C.q y d) u) := fun i =>
    coordinate_expression_bound (height_expression_bound D _ u i 0 0).2.1
  have hPairSymbolCases : scaledPairSumHalfSymbol D ((C.S y).δ d) u = 0 ∨
      scaledPairSumHalfSymbol D ((C.S y).δ d) u ∈ boundedLaurentProducts 1 (coordinateTestSet D ((C.S y).δ d) (C.q y d) u) :=
    coordinate_expression_bound (height_expression_bound D _ u 0 0 0).2.2.2.2.2
  have hLamMem5 : lam D u = 0 ∨ lam D u ∈ boundedLaurentProducts 1 (coordinateTestSet D ((C.S y).δ d) (C.q y d) u) :=
    coordinate_expression_bound (height_expression_bound D _ u 1 3 0).2.2.2.1
  have hThetaVal3 := (estimates_imply_approximation_bound.pair_ratio_product_estimate D _ _ hb Θ hIndexJ).mp hDerivedBound5
  refine ⟨(u 1 * scaledPairSumHalfSymbol D ((C.S y).δ d) u / lam D u) ^ 2 / (u 1 / u 3), list_expression_add_bound
    (list_expression_neg_bound (list_expression_add_bound (list_expression_mul_bound (hCoordMem19 1) hPairSymbolCases) hLamMem5) 2)
    (list_expression_add_bound (hCoordMem19 1) (hCoordMem19 3)), fun h0 => hΘ (by rw [← hThetaVal3, h0, map_zero]), hThetaVal3,
    fun hX' => ?_⟩
  have hc' : (C.S y').w d' (u 2 + u 3) < (C.S y').w d' (u 3) := by
    have := hN'.2.2; rwa [hVal01Eq4, Valuation.map_neg] at this
  rw [if_pos hc']
  exact (estimates_imply_approximation_bound.pair_ratio_product_estimate D _ _ hb Θ hJ').mpr hX'

theorem estimates_imply_approximation_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → secondaryOrder L = 0 → Θ ≠ 0 → secondaryOrder Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).projectedUnitValuation 2 → Θ ≤ (C.S y').projectedUnitValuation 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → One D ((C.S y').w d') ((C.S y').δ d') u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d y' d' hE h2 h2' h1
  obtain ⟨hδ, -, len, -, hEdgeRel⟩ := C.edge _ _ hE
  have hT : ValuationsAgreeOn ((C.S y).w d) ((C.S y').w d')
      (extendedComparisonSet D ((C.S y).δ d) (C.q y d) u) len := hEdgeRel
  have hDeltaEq19 : (C.S y).δ d = (C.S y').δ d' := hδ
  have hTwoNe16 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hApproxOther : IsApproximateDerivation2 2 ((C.S y').w d') ((C.S y).δ d) := by rw [hDeltaEq19]; exact (C.S y').ap d'
  rw [← hDeltaEq19]
  refine test_set_height_bound hT huAdm hTwoNe16 ((C.S y).ap d) hApproxOther hL hLOrder hΘ hThetaOrder (fun e hP hc => ?_) h1
  rw [hDeltaEq19]
  exact estimates_imply_pair_product_bound hG hQ K F D u huAdm hNormalized12 B hB C hx L Θ hL hLOrder hΘ hThetaOrder y d y' d' hE
    h2 h2' h1 e hP hc

theorem expression_bound_of_one_le {F : Type} [Field F] (N : ℕ) (hN : 1 ≤ N) (a : F) (l : List F) :
    a ∈ boundedLaurentProducts N (a :: l) := by
  refine ⟨fun i => if i.val = 0 then 1 else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp <;> exact_mod_cast hN
  · rw [Finset.prod_eq_single (⟨0, by simp⟩ : Fin (a :: l).length)]
    · simp
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem positive_degree_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) : (2 : F) ∈ extendedComparisonSet D δ q u := by
  unfold extendedComparisonSet ArithmeticCore.DiophantineExamples.comparisonList
  rw [List.cons_append]
  exact expression_bound_of_one_le 400 (by norm_num) 2 _

theorem value_comparison_of_dim_le (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : size2 a = size2 b)
    (ho : secondaryOrder a = secondaryOrder b) : a = b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have h1 : (ofLex (Multiplicative.toAdd a')).1 = (ofLex (Multiplicative.toAdd b')).1 := by
    simpa [size2] using hl
  have h2 : (ofLex (Multiplicative.toAdd a')).2 = (ofLex (Multiplicative.toAdd b')).2 := by
    simpa [secondaryOrder] using ho
  have h3 : a' = b' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext h1 h2
  rw [h3]

theorem closed_char_zero_coordinate_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) {B : Set F} (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (x y : C.V) :
    (C.S x).projectedUnitValuation 2 = (C.S y).projectedUnitValuation 2 := by
  have h2K : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have h2 : (2 : F) ≠ 0 := by
    rw [h2K]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hTwoOrderZero : ∀ (z : C.V) d, secondaryOrder ((C.S z).w d 2) = 0 := fun z d => by
    rw [h2K]
    exact (C.S z).const d 2
  have hlg : ∀ z, size2 ((C.S z).projectedUnitValuation 2) = size2 ((C.S C.root).projectedUnitValuation 2) := by
    intro z
    induction C.conn z with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨e, e', he⟩ := hst
      obtain ⟨_, _, len, _, hT⟩ := C.edge _ _ he
      have hE := (hT 2 (positive_degree_coordinate_bound D _ _ u)).2.1
      simp only [hTwoOrderZero, Int.cast_zero, mul_zero, sub_zero] at hE
      rw [← ih, ← (C.S _).size e' 2, hE, (C.S _).size e 2]
  apply value_comparison_of_dim_le _ _ ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
  · rw [hlg x, hlg y]
  · rw [(C.S x).real2 2, (C.S y).real2 2]


theorem coordinate_contraction_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem bound_of_contracting_coefficients {c α β x y t z : Γ} (hc : c < 1) (hα : α ≤ c) (hβ : β ≤ c)
    (ht : t ≤ max x y) (hz : z ≤ max (α * x) (β * y)) :
    max (α * β * t ^ 7) (z ^ 7) ≤ c * max (α * x ^ 7) (β * y ^ 7) := by
  have hPowLe : c ^ 6 ≤ c := by
    rw [pow_succ]
    exact mul_le_of_le_one_left' (pow_le_one' hc.le 5)
  apply max_le
  · rcases le_total y x with h | h
    · rw [max_eq_left h] at ht
      calc α * β * t ^ 7 ≤ α * c * x ^ 7 :=
            mul_le_mul' (mul_le_mul_right hβ α) (pow_le_pow_left' ht 7)
        _ = c * (α * x ^ 7) := by rw [mul_comm α c, mul_assoc]
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at ht
      calc α * β * t ^ 7 ≤ c * β * y ^ 7 :=
            mul_le_mul' (mul_le_mul_left hα β) (pow_le_pow_left' ht 7)
        _ = c * (β * y ^ 7) := by rw [mul_assoc]
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_right _ _) c
  · rcases le_total (β * y) (α * x) with h | h
    · rw [max_eq_left h] at hz
      calc z ^ 7 ≤ (α * x) ^ 7 := pow_le_pow_left' hz 7
        _ = α ^ 6 * (α * x ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c ^ 6 * (α * x ^ 7) := mul_le_mul_left (pow_le_pow_left' hα 6) _
        _ ≤ c * (α * x ^ 7) := mul_le_mul_left hPowLe _
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at hz
      calc z ^ 7 ≤ (β * y) ^ 7 := pow_le_pow_left' hz 7
        _ = β ^ 6 * (β * y ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c ^ 6 * (β * y ^ 7) := mul_le_mul_left (pow_le_pow_left' hβ 6) _
        _ ≤ c * (β * y ^ 7) := mul_le_mul_left hPowLe _
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_right _ _) c

theorem contracting_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (h2 : w 2 < 1)
    (hs : max (w (u 0)) (w (u 1)) ≤ w 2 * maxCoordValuation w u) : ArithmeticCore.DiophantineExamples.pairValuationMax D w u < ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
  have ha0 := hu.ne 0
  have hRatioLeOne7 := hu.ne 1
  have hu2Ne := hu.ne 2
  have hu3Ne := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hle : ∀ i, w (u i) ≤ maxCoordValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpos : 0 < maxCoordValuation w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 ha0) (hle 0)
  have h0 : w (u 0) ≤ w 2 * maxCoordValuation w u := le_trans (le_max_left _ _) hs
  have h1 : w (u 1) ≤ w 2 * maxCoordValuation w u := le_trans (le_max_right _ _) hs
  have hScaledLt : w 2 * maxCoordValuation w u < maxCoordValuation w u := mul_lt_of_lt_one_left hpos h2
  have hVal01Eq3 : w (u 0 + u 1) < maxCoordValuation w u := lt_of_le_of_lt (le_trans (w.map_add _ _) hs) hScaledLt
  have h23 : w (u 2 + u 3) < maxCoordValuation w u := by
    have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    rw [this, Valuation.map_neg]
    exact hVal01Eq3
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (u i))
  have hi' : maxCoordValuation w u = w (u i) := hi
  have hW23Max : w (u 2) = maxCoordValuation w u ∧ w (u 3) = maxCoordValuation w u := by
    fin_cases i
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h0) hScaledLt) (lt_irrefl _)
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h1) hScaledLt) (lt_irrefl _)
    · have a : w (u 2) = maxCoordValuation w u := hi'.symm
      refine ⟨a, le_antisymm (hle 3) ?_⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_left (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
    · have a : w (u 3) = maxCoordValuation w u := hi'.symm
      refine ⟨le_antisymm (hle 2) ?_, a⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_right (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
  obtain ⟨hTwoValEq2, hValThreeNe⟩ := hW23Max
  have hα : w (u 0 / u 3) ≤ w 2 := by
    rw [map_div₀, hValThreeNe, div_le_iff₀ hpos]
    exact h0
  have hβ : w (u 1 / u 3) ≤ w 2 := by
    rw [map_div₀, hValThreeNe, div_le_iff₀ hpos]
    exact h1
  have hRatio23One : w (u 2 / u 3) = 1 := by rw [map_div₀, hTwoValEq2, hValThreeNe, div_self hpos.ne']
  have hRatio32One2 : w (u 3 / u 2) = 1 := by rw [map_div₀, hTwoValEq2, hValThreeNe, div_self hpos.ne']
  have hBlock01 : logDeriv2 D (u 0 / u 1) = logDeriv2 D (u 0 / u 3) - logDeriv2 D (u 1 / u 3) := by
    rw [coordinate_contraction_bound D ha0 hRatioLeOne7, coordinate_contraction_bound D ha0 hu3Ne,
      coordinate_contraction_bound D hRatioLeOne7 hu3Ne]
    ring
  have hBlock23Eq : logDeriv2 D (u 2 / u 3) =
      -((u 0 / u 3) * logDeriv2 D (u 0 / u 3) + (u 1 / u 3) * logDeriv2 D (u 1 / u 3)) * (u 3 / u 2) := by
    rw [coordinate_contraction_bound D hu2Ne hu3Ne, coordinate_contraction_bound D ha0 hu3Ne,
      coordinate_contraction_bound D hRatioLeOne7 hu3Ne]
    unfold logDeriv2
    have key : (D (u 2) / u 2 - D (u 3) / u 3) - (-((u 0 / u 3) * (D (u 0) / u 0 - D (u 3) / u 3) +
        (u 1 / u 3) * (D (u 1) / u 1 - D (u 3) / u 3)) * (u 3 / u 2)) =
        (D (u 0) + D (u 1) + D (u 2) + D (u 3)) / u 2 -
          D (u 3) * (u 0 + u 1 + u 2 + u 3) / (u 2 * u 3) := by
      field_simp
      ring
    rw [hD, hsum, zero_div, mul_zero, zero_div, sub_zero, sub_eq_zero] at key
    exact key
  have ht : w (logDeriv2 D (u 0 / u 1)) ≤ max (w (logDeriv2 D (u 0 / u 3))) (w (logDeriv2 D (u 1 / u 3))) := by
    rw [hBlock01]
    exact w.map_sub _ _
  have hz : w (logDeriv2 D (u 2 / u 3)) ≤ max (w (u 0 / u 3) * w (logDeriv2 D (u 0 / u 3)))
      (w (u 1 / u 3) * w (logDeriv2 D (u 1 / u 3))) := by
    rw [hBlock23Eq, map_mul, hRatio32One2, mul_one, Valuation.map_neg]
    have := w.map_add (u 0 / u 3 * logDeriv2 D (u 0 / u 3)) (u 1 / u 3 * logDeriv2 D (u 1 / u 3))
    rwa [map_mul, map_mul] at this
  have hb := bound_of_contracting_coefficients h2 hα hβ ht hz
  have hVal01Eq4 : pp D w u 0 1 = w (u 0 / u 3 * (u 1 / u 3) * logDeriv2 D (u 0 / u 1) ^ 7) := by
    unfold pp
    rw [← hValThreeNe, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    ring
  have hSmallB : pp D w u 2 3 = w (u 2 / u 3 * logDeriv2 D (u 2 / u 3) ^ 7) := by
    unfold pp
    rw [← hValThreeNe, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have hPair03 : pp D w u 0 3 = w (u 0 / u 3 * logDeriv2 D (u 0 / u 3) ^ 7) := by
    unfold pp
    rw [← hValThreeNe, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have hPair13 : pp D w u 1 3 = w (u 1 / u 3 * logDeriv2 D (u 1 / u 3) ^ 7) := by
    unfold pp
    rw [← hValThreeNe, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  rw [map_mul, map_mul, map_pow] at hVal01Eq4
  rw [map_mul, map_pow, hRatio23One, one_mul] at hSmallB
  rw [map_mul, map_pow] at hPair03 hPair13
  have hM : 0 < max (w (u 0 / u 3) * w (logDeriv2 D (u 0 / u 3)) ^ 7)
      (w (u 1 / u 3) * w (logDeriv2 D (u 1 / u 3)) ^ 7) := by
    rcases hu.exists_nondegenerate_index with ⟨j, k, hjk⟩
    by_contra hMaxLeZero
    push Not at hMaxLeZero
    have hg0 : logDeriv2 D (u 0 / u 3) = 0 := by
      have h := le_antisymm ((le_max_left _ _).trans hMaxLeZero) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left hu3Ne)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left ha0
    have hg1 : logDeriv2 D (u 1 / u 3) = 0 := by
      have h := le_antisymm ((le_max_right _ _).trans hMaxLeZero) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left hu3Ne)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left hRatioLeOne7
    have hg2 : logDeriv2 D (u 2 / u 3) = 0 := by rw [hBlock23Eq, hg0, hg1]; ring
    have he : ∀ m, logDeriv2 D (u m) = logDeriv2 D (u 3) := by
      intro m
      fin_cases m
      · rw [coordinate_contraction_bound D ha0 hu3Ne, sub_eq_zero] at hg0; exact hg0
      · rw [coordinate_contraction_bound D hRatioLeOne7 hu3Ne, sub_eq_zero] at hg1; exact hg1
      · rw [coordinate_contraction_bound D hu2Ne hu3Ne, sub_eq_zero] at hg2; exact hg2
      · rfl
    have hq : u j / u k ≠ 0 := div_ne_zero (hu.ne j) (hu.ne k)
    have : D (u j / u k) = logDeriv2 D (u j / u k) * (u j / u k) := (div_mul_cancel₀ _ hq).symm
    rw [coordinate_contraction_bound D (hu.ne j) (hu.ne k), he j, he k, sub_self, zero_mul] at this
    exact hjk this
  show max (pp D w u 0 1) (pp D w u 2 3) <
    Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  have hep : max (pp D w u 0 3) (pp D w u 1 3) ≤
      Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2 :=
    max_le
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
  rw [hPair03, hPair13] at hep
  rw [hVal01Eq4, hSmallB]
  exact lt_of_le_of_lt hb (lt_of_lt_of_le (mul_lt_of_lt_one_left hM h2) hep)

def approximationTestSet {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (L Θ : Γ) : Prop :=
  w 2 < 1 ∧ IsApproximateDerivation2 2 w δ ∧ QuadraticCorrectionBounds w δ q ∧ AuxiliaryValuesBelowRadius D w δ q u ∧
  (∀ (σ : Perm (Fin 4)) E, IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E → nu2 w (u ∘ σ) E ≤ w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u) ∧
  ArithmeticCore.DiophantineExamples.pairValuationMax D w u < ArithmeticCore.DiophantineExamples.pairValuationSup D w u ∧ w (lam D (orderWithinPairs w u)) = L ∧ L ≠ 0 ∧ secondaryOrder L = 0 ∧
  ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u = Θ ^ 28 * L ^ 98 ∧ Θ ≠ 0 ∧ secondaryOrder Θ = 0 ∧ Θ < 1

theorem approximation_test_set_finite {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (d : Fin 4)
    (h : ∀ b, b ≠ d → w (u b) < maxCoordValuation w u) : False := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN : maxCoordValuation w u = w (u m) := hm
  have hNuNe6 : maxCoordValuation w u ≠ 0 := by rw [hN]; exact (Valuation.ne_zero_iff w).2 (hu.ne m)
  have hd : w (u d) < maxCoordValuation w u := by
    have hs := Finset.add_sum_erase Finset.univ u (Finset.mem_univ d)
    rw [hu.eq] at hs
    have he : u d = -∑ b ∈ Finset.univ.erase d, u b := eq_neg_of_add_eq_zero_left hs
    rw [he, Valuation.map_neg]
    exact Valuation.map_sum_lt w hNuNe6 fun b hb => h b (Finset.ne_of_mem_erase hb)
  by_cases hMEqD : m = d
  · subst hMEqD
    rw [hN] at hd
    exact lt_irrefl _ hd
  · have hm' := h m hMEqD
    rw [hN] at hm'
    exact lt_irrefl _ hm'

theorem valuation_vector_contraction_bound {F : Type} [Field F] (w : Valuation F Γ) {v : Fin 4 → F}
    (hWitness : v 0 ≠ 0) (h : pairMaxRatio w v < 1) :
    (w (v 0) < maxCoordValuation w v ∧ w (v 1) < maxCoordValuation w v) ∨ (w (v 2) < maxCoordValuation w v ∧ w (v 3) < maxCoordValuation w v) := by
  have hN : 0 < maxCoordValuation w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 hWitness)
    (estimates_imply_dimension_bound.valuation_swap_pairs_max w v 0)
  unfold pairMaxRatio at h
  rw [div_lt_one₀ hN, min_lt_iff, max_lt_iff, max_lt_iff] at h
  exact h

theorem approximation_test_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {v : Fin 4 → F} (hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) (w : Valuation F Γ)
    (hT : ¬ LocalConfiguration D w v → pairMaxRatio w v < 1) :
    pairMaxRatio w v < 1 ∨ ∀ a, w (v a) = maxCoordValuation w v := by
  by_cases hn : LocalConfiguration D w v
  · obtain ⟨-, h1, h3⟩ := hn
    have hVal01Eq4 : w (v 0) = w (v 1) := by
      by_contra hNonzero
      rw [Valuation.map_add_of_distinct_val w hNonzero] at h1
      exact absurd h1 (not_lt.2 (le_max_right _ _))
    have hs : v 2 + v 3 = -(v 0 + v 1) := by
      have := hWitness.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    have hSumLt10 : w (v 2 + v 3) < w (v 3) := by rw [hs, Valuation.map_neg]; exact h3
    have hSmallB : w (v 2) = w (v 3) := by
      by_contra hNonzero
      rw [Valuation.map_add_of_distinct_val w hNonzero] at hSumLt10
      exact absurd hSumLt10 (not_lt.2 (le_max_right _ _))
    have hN : 0 < maxCoordValuation w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hWitness.ne 0))
      (estimates_imply_dimension_bound.valuation_swap_pairs_max w v 0)
    by_cases hb : w (v 1) = maxCoordValuation w v ∧ w (v 3) = maxCoordValuation w v
    · right
      intro a
      fin_cases a
      · exact hVal01Eq4.trans hb.1
      · exact hb.1
      · exact hSmallB.trans hb.2
      · exact hb.2
    · left
      unfold pairMaxRatio
      rw [div_lt_one₀ hN, hVal01Eq4, hSmallB, max_self, max_self, min_lt_iff]
      rcases not_and_or.1 hb with h | h
      · exact Or.inl (lt_of_le_of_ne (estimates_imply_dimension_bound.valuation_swap_pairs_max w v 1) h)
      · exact Or.inr (lt_of_le_of_ne (estimates_imply_dimension_bound.valuation_swap_pairs_max w v 3) h)
  · exact Or.inl (hT hn)

theorem approximation_test_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = maxCoordValuation w u) (a b c : Fin 4) :
    pp D w u a c ≤ max (pp D w u a b) (pp D w u b c) := by
  unfold pp
  rw [estimates_imply_dimension_bound.local_max_estimate D (hu a) (hu b) (hu c)]
  simp only [Valuation.map_mul, Valuation.map_pow, hN]
  rcases le_total (w (logDeriv2 D (u a / u b))) (w (logDeriv2 D (u b / u c))) with h | h
  · refine le_trans ?_ (le_max_right _ _)
    have : w (logDeriv2 D (u a / u b) + logDeriv2 D (u b / u c)) ≤ w (logDeriv2 D (u b / u c)) :=
      (Valuation.map_add _ _ _).trans (max_le h le_rfl)
    gcongr
    exact zero_le
  · refine le_trans ?_ (le_max_left _ _)
    have : w (logDeriv2 D (u a / u b) + logDeriv2 D (u b / u c)) ≤ w (logDeriv2 D (u a / u b)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl h)
    gcongr
    exact zero_le

theorem approximation_test_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = maxCoordValuation w u)
    (h1 : pp D w u 0 1 < ArithmeticCore.DiophantineExamples.pairValuationSup D w u) (h2 : pp D w u 0 2 < ArithmeticCore.DiophantineExamples.pairValuationSup D w u)
    (h3 : pp D w u 0 3 < ArithmeticCore.DiophantineExamples.pairValuationSup D w u) : False := by
  have h0 : ∀ a, pp D w u 0 a < ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
    have hPair00Lt : pp D w u 0 0 < ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
      rw [estimates_imply_dimension_bound.swap_pairs_product_bound D w hu]; exact lt_of_le_of_lt zero_le h1
    intro a
    fin_cases a
    exacts [hPair00Lt, h1, h2, h3]
  have hlt : ∀ a b, pp D w u a b < ArithmeticCore.DiophantineExamples.pairValuationSup D w u := fun a b =>
    lt_of_le_of_lt (approximation_test_pair_bound D w hu hN a 0 b)
      (max_lt (by rw [estimates_imply_dimension_bound.coordinate_ratio_bound D w hu]; exact h0 a) (h0 b))
  have hpos : ⊥ < ArithmeticCore.DiophantineExamples.pairValuationSup D w u := lt_of_le_of_lt bot_le h1
  have hs : ArithmeticCore.DiophantineExamples.pairValuationSup D w u < ArithmeticCore.DiophantineExamples.pairValuationSup D w u :=
    (Finset.sup_lt_iff (s := Finset.univ) hpos).2 fun (c : Fin 4 × Fin 4) _ => hlt c.1 c.2
  exact lt_irrefl _ hs

theorem approximation_test_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = maxCoordValuation w u) {i j : Fin 3} (hij : i ≠ j)
    (hi : ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing i u) < ArithmeticCore.DiophantineExamples.pairValuationSup D w u)
    (hj : ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing j u) < ArithmeticCore.DiophantineExamples.pairValuationSup D w u) : False := by
  have hT : ∀ a b c, pp D w u a b < ArithmeticCore.DiophantineExamples.pairValuationSup D w u → pp D w u b c < ArithmeticCore.DiophantineExamples.pairValuationSup D w u →
      pp D w u a c < ArithmeticCore.DiophantineExamples.pairValuationSup D w u := fun a b c h h' =>
    lt_of_le_of_lt (approximation_test_pair_bound D w hu hN a b c) (max_lt h h')
  have hS : ∀ a b, pp D w u a b < ArithmeticCore.DiophantineExamples.pairValuationSup D w u → pp D w u b a < ArithmeticCore.DiophantineExamples.pairValuationSup D w u :=
    fun a b h => by rw [estimates_imply_dimension_bound.coordinate_ratio_bound D w hu]; exact h
  fin_cases i <;> fin_cases j <;>
    simp [ArithmeticCore.DiophantineExamples.pairValuationMax, permutePairing, estimates_imply_dimension_bound.coordinate_max_bound, swap_apply_def] at hi hj hij
  · exact approximation_test_product_bound D w hu hN hi.1 hj.1 (hT 0 2 3 hj.1 hi.2)
  · exact approximation_test_product_bound D w hu hN hi.1 (hT 0 3 2 hj.1 (hS 2 3 hi.2)) hj.1
  · exact approximation_test_product_bound D w hu hN hj.1 hi.1 (hT 0 2 3 hi.1 hj.2)
  · exact approximation_test_product_bound D w hu hN (hT 0 2 1 hi.1 hj.2) hi.1 hj.1
  · exact approximation_test_product_bound D w hu hN hj.1 (hT 0 3 2 hi.1 (hS 2 3 hj.2)) hi.1
  · exact approximation_test_product_bound D w hu hN (hT 0 2 1 hj.1 hi.2) hj.1 hi.1

theorem approximation_test_set_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) {i j : Fin 3}
    (hij : i ≠ j) (hi : pairMaxRatio w (permutePairing i u) < 1) (hj : pairMaxRatio w (permutePairing j u) < 1) : False := by
  have hi' := valuation_vector_contraction_bound w ((estimates_imply_dimension_bound.local_height_estimate2 hu (swap 1 i.succ)).ne 0) hi
  have hj' := valuation_vector_contraction_bound w ((estimates_imply_dimension_bound.local_height_estimate2 hu (swap 1 j.succ)).ne 0) hj
  have key := approximation_test_set_finite hu w
  rw [estimates_imply_dimension_bound.valuation_coordinate_max] at hi' hj'
  fin_cases i <;> fin_cases j <;> simp [swap_apply_def] at hi' hj' hij <;>
    rcases hi' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hj' with ⟨c, d⟩ | ⟨c, d⟩ <;>
    first
    | (refine key 0 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 1 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 2 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 3 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)

theorem approximable_family_of_test_set : LocalAndDirectionalHypotheses → ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → IsApproximateDerivation2 2 w δ → QuadraticCorrectionBounds w δ q → AuxiliaryValuesBelowRadius D w δ q u → ∀ i j : Fin 3,
    ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing i u) < ArithmeticCore.DiophantineExamples.pairValuationSup D w u →
    ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing j u) < ArithmeticCore.DiophantineExamples.pairValuationSup D w u → i = j := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 hA hF hL i j hi hj
  by_contra hij
  have hR : ∀ σ : Perm (Fin 4), ArithmeticCore.DiophantineExamples.pairingGrowth D w δ (u ∘ σ) = ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 hA hF).2.1
  have key : ∀ k : Fin 3, ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing k u) < ArithmeticCore.DiophantineExamples.pairValuationSup D w u →
      pairMaxRatio w (permutePairing k u) < 1 ∨ ∀ a, w (u a) = maxCoordValuation w u := by
    intro k hk
    have hs : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (permutePairing k u) := estimates_imply_dimension_bound.local_height_estimate2 hu (swap 1 k.succ)
    have hep : ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing k u) = ArithmeticCore.DiophantineExamples.pairValuationSup D w u :=
      estimates_imply_dimension_bound.coordinate_scale_bound D w u _
    have ht := hG.1.2.2.2.2.2 K F D (permutePairing k u) hs w δ q h2 hA hF
      (estimates_imply_dimension_bound.coordinate_pair_bound hR hL (swap 1 k.succ)) (by rw [hep]; exact hk)
    rcases approximation_test_coordinate_bound hs w (fun hn => (ht.2.1 hn).1) with h | h
    · exact Or.inl h
    · refine Or.inr fun a => ?_
      have e := h (swap 1 k.succ a)
      rw [show maxCoordValuation w (permutePairing k u) = maxCoordValuation w u from estimates_imply_dimension_bound.valuation_coordinate_max w u _] at e
      simpa only [permutePairing, Function.comp_apply, swap_apply_self] using e
  rcases key i hi with hsi | hRewrite12
  · rcases key j hj with hsj | hIndexBound17
    · exact approximation_test_set_estimate hu w hij hsi hsj
    · exact approximation_test_height_bound D w hu.ne hIndexBound17 hij hi hj
  · exact approximation_test_height_bound D w hu.ne hRewrite12 hij hi hj

theorem fine_coordinates_zero2 {F : Type} (u : Fin 4 → F) : permutePairing 0 u = u := by
  funext i
  simp [permutePairing]

theorem fine_coordinates_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4 × Fin 4)
    (h : ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u a.1 a.2 < ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u b.1 b.2) :
    ArithmeticCore.DiophantineExamples.pp D (S.w d) u a.1 a.2 < ArithmeticCore.DiophantineExamples.pp D (S.w d) u b.1 b.2 := by
  have key : ∀ v : Valuation F Γ, ArithmeticCore.DiophantineExamples.pp D v u a.1 a.2 < ArithmeticCore.DiophantineExamples.pp D v u b.1 b.2 ↔
      v (u a.1 * u a.2 * logDeriv2 D (u a.1 / u a.2) ^ 7) <
        v (u b.1 * u b.2 * logDeriv2 D (u b.1 / u b.2) ^ 7) := by
    intro v
    unfold ArithmeticCore.DiophantineExamples.pp
    have h0 : 0 < maxCoordValuation v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  exact estimates_imply_dimension_bound.valuation_comparison_estimate S d h

theorem fine_coordinates_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) (h : ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D (S.w d) (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (S.w d) u := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationMax ArithmeticCore.DiophantineExamples.pairValuationSup at h ⊢
  rw [estimates_imply_approximation_bound.permuted_height_bound, estimates_imply_approximation_bound.permuted_height_bound] at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (fine_coordinates_bound S d hu (σ 0, σ 1) c hc.1)
    (fine_coordinates_bound S d hu (σ 2, σ 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem fine_coordinates_approximation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (h2 : w 2 < 1) (hs : pairMaxRatio w u ≤ w 2) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D w u < ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
  have h0 : 0 < maxCoordValuation w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu.ne 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold pairMaxRatio at hs
  rw [div_le_iff₀ h0] at hs
  rcases min_le_iff.mp hs with h | h
  · exact contracting_pair_estimate hu w h2 h
  · have hA : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (swapPairs3 u) := by
      rw [estimates_imply_dimension_bound.swap_pairs_eq_comp_perm2]
      exact estimates_imply_dimension_bound.coordinate_product_bound hu _
    have hm : max (w (swapPairs3 u 0)) (w (swapPairs3 u 1)) ≤ w 2 * maxCoordValuation w (swapPairs3 u) := by
      rw [estimates_imply_dimension_bound.valuation_vector_product_bound]
      exact h
    have := contracting_pair_estimate hA w h2 hm
    rwa [estimates_imply_dimension_bound.swap_pairs_coordinate_bound, estimates_imply_dimension_bound.swap_pairs_eq_comp_perm2,
      estimates_imply_dimension_bound.coordinate_scale_bound] at this

theorem fine_coordinates_of_estimates (hG : LocalAndDirectionalHypotheses) (hQ : EmptyIndexAndAuxiliaryBounds) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hNormalized12 : AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B : Set F} (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (y : C.V) (d0 : (C.S y).Dir)
    (h0 : ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S y).w d0) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y).w d0) u) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y).w d) u := by
  obtain ⟨q0, hFrobBound2⟩ := (estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u hu hNormalized12 B hB C y).1
  have hValBound32 := ((estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u hu hNormalized12 B hB C y).2 q0 hFrobBound2).1
  obtain ⟨t, ht, -⟩ := C.localSpec y
  have hFlat3 : Flat u (C.S y) := ((hQ K F D u hu hNormalized12 B hB C).1.2 y).1
  have hz : HasSubmaximalPairing D (C.S y).projectedUnitValuation u := by
    by_contra hn
    have hFiltrationList : ∀ d, ¬ HasSubmaximalPairing D ((C.S y).w d) u := by
      by_cases hO : AllPairSumsBelowMax (C.S y).projectedUnitValuation u
      · exact (hG.2.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ hFrobBound2 (C.frob y) hValBound32 hn
          hO).2 hFlat3
      · exact ((hG.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ hFrobBound2 (C.frob y) hValBound32 hn
          hO).2 hFlat3).1
    exact hFiltrationList d0 ⟨0, by rw [fine_coordinates_zero2]; exact h0⟩
  obtain ⟨j, hj⟩ := hz
  have hSwap2 := fine_coordinates_height_bound (C.S y) d0 hu.ne (swap 1 j.succ) hj
  have hTwoValLt2 := estimates_imply_dimension_bound.coordinate_difference_bound (C.S y) d0
  have hLocalEstimate16 := (estimates_imply_dimension_bound.estimates_imply_product_bound hG hQ K F D u hu hNormalized12 B hB C y d0).1
  have hj0 : j = 0 := approximable_family_of_test_set hG K F D u hu ((C.S y).w d0) ((C.S y).δ d0) (C.q y d0) hTwoValLt2
    ((C.S y).ap d0) (C.frob y d0) hLocalEstimate16 j 0 hSwap2 (by rw [fine_coordinates_zero2]; exact h0)
  subst hj0
  rw [fine_coordinates_zero2] at hj
  refine ⟨hj, fun d => ?_⟩
  have := fine_coordinates_height_bound (C.S y) d hu.ne 1 (by simpa using hj)
  simpa using this

theorem fine_coordinates_uniform_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {B : Set F} (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u)
    {y y' : C.V} {d : (C.S y).Dir} {d' : (C.S y').Dir} (hE : C.Edge ⟨y, d⟩ ⟨y', d'⟩)
    (h : ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y).w d) u) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S y').w d') u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y').w d') u := by
  obtain ⟨-, -, len, -, hEdgeRel⟩ := C.edge _ _ hE
  have hT : ValuationsAgreeOn ((C.S y).w d) ((C.S y').w d')
      (extendedComparisonSet D ((C.S y).δ d) (C.q y d) u) len := hEdgeRel
  unfold ArithmeticCore.DiophantineExamples.pairValuationMax ArithmeticCore.DiophantineExamples.pairValuationSup at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (estimates_imply_approximation_bound.pair_ratio_estimate hT hu (0, 1) c hc.1)
    (estimates_imply_approximation_bound.pair_ratio_estimate hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D ((C.S y').w d') u c.1 c.2)
      (Finset.mem_univ c))

theorem estimates_imply_fine_coordinate_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ y,
      ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C hx y
  obtain ⟨x, d, hxd⟩ := hx
  have hEdgeStep : ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S a).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S a).projectedUnitValuation u ∧
        ∀ e, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S a).w e) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S a).w e) u) →
      (ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S b).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S b).projectedUnitValuation u ∧
        ∀ e, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S b).w e) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact fine_coordinates_of_estimates hG hQ huAdm hNormalized12 hB C b e' (fine_coordinates_uniform_bound huAdm.ne C hE (ha.2 e))
  have hReachTransfer : ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S a).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S a).projectedUnitValuation u ∧
        ∀ e, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S a).w e) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S a).w e) u) →
      (ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S b).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S b).projectedUnitValuation u ∧
        ∀ e, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S b).w e) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact hEdgeStep _ _ hbc ih
  have hReachRoot : ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx := fine_coordinates_of_estimates hG hQ huAdm hNormalized12 hB C x d
    (fine_coordinates_approximation huAdm _ (estimates_imply_dimension_bound.coordinate_difference_bound (C.S x) d) hxd)
  have hReachRoot2 := hReachTransfer x C.root (hReachRoot x (C.conn x)) hPx
  exact hReachTransfer C.root y (C.conn y) hReachRoot2

theorem seventh_power_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g * h) = logDeriv2 D g + logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring

theorem seventh_power_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g / h) = logDeriv2 D g - logDeriv2 D h := by
  have h1 : logDeriv2 D (g / h * h) = logDeriv2 D (g / h) + logDeriv2 D h :=
    seventh_power_coordinate_bound D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring

theorem seventh_power_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (logDeriv2 D (g / h)) = w (logDeriv2 D (h / g)) := by
  rw [seventh_power_pair_bound D hg hh, seventh_power_pair_bound D hh hg, ← Valuation.map_neg, neg_sub]

theorem seventh_power_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) : w (logDeriv2 D (a / c)) ≤ max (w (logDeriv2 D (a / b))) (w (logDeriv2 D (b / c))) := by
  have e : logDeriv2 D (a / c) = logDeriv2 D (a / b) + logDeriv2 D (b / c) := by
    rw [seventh_power_pair_bound D ha hc, seventh_power_pair_bound D ha hb, seventh_power_pair_bound D hb hc]; ring
  rw [e]
  exact Valuation.map_add _ _ _

theorem le_of_mul_le_mul_left2 {a b c : Γ} (hc : c ≠ 0) (h : c * a ≤ c * b) : a ≤ b := by
  have h' : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at h'

theorem mul_lt_mul_left_of_ne_zero3 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : c * a < c * b :=
  lt_of_le_of_ne (by gcongr) fun e =>
    h.ne (le_of_mul_le_mul_left2 hc e.le |>.antisymm (le_of_mul_le_mul_left2 hc e.ge))

theorem pow_succ_lt_pow_succ {a b : Γ} (h : a < b) (n : ℕ) : a ^ (n + 1) < b ^ (n + 1) := by
  have hb : b ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  induction n with
  | zero => simpa using h
  | succ n ih =>
    calc a ^ (n + 1 + 1) = a ^ (n + 1) * a := pow_succ _ _
      _ ≤ b ^ (n + 1) * a := by gcongr
      _ < b ^ (n + 1) * b := mul_lt_mul_left_of_ne_zero3 (pow_ne_zero _ hb) h
      _ = b ^ (n + 1 + 1) := (pow_succ _ _).symm

theorem le_of_pow_seven_le_pow_seven {a b : Γ} (h : a ^ 7 ≤ b ^ 7) : a ≤ b :=
  not_lt.1 fun hc => not_le.2 (pow_succ_lt_pow_succ hc 6) h

theorem seventh_power_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : ArithmeticCore.DiophantineExamples.pp D w u i j = ArithmeticCore.DiophantineExamples.pp D w u j i := by
  unfold ArithmeticCore.DiophantineExamples.pp
  simp only [Valuation.map_mul, Valuation.map_pow, seventh_power_product_bound D w (hu i) (hu j)]
  rw [mul_comm (w (u i)) (w (u j))]

theorem seventh_power_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (i : Fin 4) : ArithmeticCore.DiophantineExamples.pp D w u i i = 0 := by
  unfold ArithmeticCore.DiophantineExamples.pp logDeriv2
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp

theorem seventh_power_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    {i j : Fin 4} (h : ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1)) ∨ ((i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3))) :
    ArithmeticCore.DiophantineExamples.pp D w u i j ≤ ArithmeticCore.DiophantineExamples.pairValuationMax D w u := by
  rcases h with ⟨hi | hi, hj | hj⟩ | ⟨hi | hi, hj | hj⟩ <;> subst hi hj <;>
    first
    | (rw [seventh_power_scale_bound D w hu]; exact zero_le)
    | exact le_max_left _ _
    | exact le_max_right _ _
    | (rw [seventh_power_ratio_bound D w hu]; exact le_max_left _ _)
    | (rw [seventh_power_ratio_bound D w hu]; exact le_max_right _ _)

theorem seventh_power_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {i k i' k' : Fin 4}
    (hi : w (u i) ≤ w (u i')) (hk : w (u k) ≤ w (u k'))
    (ho : w (logDeriv2 D (u i / u k)) ≤ w (logDeriv2 D (u i' / u k'))) :
    ArithmeticCore.DiophantineExamples.pp D w u i k ≤ ArithmeticCore.DiophantineExamples.pp D w u i' k' := by
  unfold ArithmeticCore.DiophantineExamples.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  gcongr

theorem seventh_power_approximation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {i j k : Fin 4}
    (h : w (logDeriv2 D (u i / u k)) ≤ w (logDeriv2 D (u i / u j))) :
    ArithmeticCore.DiophantineExamples.pp D w u i k * w (u j) ≤ maxCoordValuation w u * ArithmeticCore.DiophantineExamples.pp D w u i j := by
  unfold ArithmeticCore.DiophantineExamples.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  rw [div_mul_eq_mul_div, mul_div_assoc']
  apply div_le_div_of_nonneg_right ?_ zero_le
  have hk : w (u k) ≤ maxCoordValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  calc w (u i) * w (u k) * w (logDeriv2 D (u i / u k)) ^ 7 * w (u j)
      = w (u k) * (w (u i) * w (u j) * w (logDeriv2 D (u i / u k)) ^ 7) := by ac_rfl
    _ ≤ maxCoordValuation w u * (w (u i) * w (u j) * w (logDeriv2 D (u i / u j)) ^ 7) := by gcongr

theorem bound_of_mul_le_and_factor_bound {x p e s M a : Γ} (h1 : x * a ≤ M * p) (h2 : p < s ^ 2 * e)
    (h3 : s * M ≤ a) (h4 : s ≤ 1) (ha : a ≠ 0) : x < e := by
  by_contra hx
  push Not at hx
  have he : e ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h2
    exact not_lt.2 zero_le h2
  have hae : a * e ≤ M * p := by
    rw [mul_comm a e]
    exact (by gcongr : e * a ≤ x * a).trans h1
  have hM : M ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hae
    exact mul_ne_zero ha he (le_antisymm hae zero_le)
  have key : M * (s ^ 2 * e) ≤ M * p :=
    calc M * (s ^ 2 * e) = (s * M) * (s * e) := by rw [pow_two]; ac_rfl
      _ ≤ a * (1 * e) := by gcongr
      _ ≤ M * p := by rw [one_mul]; exact hae
  exact not_le.2 h2 (le_of_mul_le_mul_left2 hM key)

theorem factor_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    {i i0 k hKNe3 : Fin 4} {s : Γ}
    (hpi : ArithmeticCore.DiophantineExamples.pp D w u i i0 < s ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D w u)
    (hpk : ArithmeticCore.DiophantineExamples.pp D w u k hKNe3 < s ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D w u)
    (hia : w (u i) ≤ w (u i0)) (hValKLe : w (u k) ≤ w (u hKNe3))
    (hsa : s * maxCoordValuation w u ≤ w (u i0)) (hDegreeMul2 : s * maxCoordValuation w u ≤ w (u hKNe3)) (hs1 : s ≤ 1) :
    ArithmeticCore.DiophantineExamples.pp D w u i k < ArithmeticCore.DiophantineExamples.pairValuationSup D w u ∨
      ArithmeticCore.DiophantineExamples.pp D w u i k ≤ ArithmeticCore.DiophantineExamples.pp D w u i0 hKNe3 := by
  have t1 := seventh_power_height_bound D w (hu i) (hu i0) (hu k)
  have t2 := seventh_power_height_bound D w (hu i0) (hu hKNe3) (hu k)
  rcases le_max_iff.1 t1 with h1 | h1
  · exact Or.inl (bound_of_mul_le_and_factor_bound (seventh_power_approximation_bound D w u h1) hpi hsa hs1
      ((Valuation.ne_zero_iff w).2 (hu i0)))
  · rcases le_max_iff.1 (h1.trans t2) with h2 | h2
    · exact Or.inr (seventh_power_difference_bound D w u hia hValKLe h2)
    · left
      rw [seventh_power_ratio_bound D w hu i k]
      have h3 : w (logDeriv2 D (u k / u i)) ≤ w (logDeriv2 D (u k / u hKNe3)) := by
        rw [seventh_power_product_bound D w (hu k) (hu i), seventh_power_product_bound D w (hu k) (hu hKNe3)]
        exact h2
      exact bound_of_mul_le_and_factor_bound (seventh_power_approximation_bound D w u h3) hpk hDegreeMul2 hs1
        ((Valuation.ne_zero_iff w).2 (hu hKNe3))

theorem factor_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {j srcIdx : Fin 4} {s L : Γ}
    (hj : w (u j) = w (u srcIdx)) (hc : w (u srcIdx) ≠ 0) (hs : s * maxCoordValuation w u ≤ w (u srcIdx)) (hs1 : s ≤ 1)
    (hlt : ArithmeticCore.DiophantineExamples.pp D w u srcIdx j < s ^ 2 * (s * L ^ 7)) : w (logDeriv2 D (u srcIdx / u j)) < L := by
  by_contra hx
  push Not at hx
  have hM : maxCoordValuation w u ≠ 0 := fun h =>
    hc (le_antisymm ((Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ srcIdx)).trans
      h.le) zero_le)
  have hpp : s ^ 2 * w (logDeriv2 D (u srcIdx / u j)) ^ 7 ≤ ArithmeticCore.DiophantineExamples.pp D w u srcIdx j := by
    unfold ArithmeticCore.DiophantineExamples.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hj]
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hM))]
    calc s ^ 2 * w (logDeriv2 D (u srcIdx / u j)) ^ 7 * maxCoordValuation w u ^ 2
        = (s * maxCoordValuation w u) * (s * maxCoordValuation w u) * w (logDeriv2 D (u srcIdx / u j)) ^ 7 := by
          rw [pow_two, pow_two]; ac_rfl
      _ ≤ w (u srcIdx) * w (u srcIdx) * w (logDeriv2 D (u srcIdx / u j)) ^ 7 := by gcongr
  have h7 : s ^ 2 * (s * L ^ 7) ≤ s ^ 2 * w (logDeriv2 D (u srcIdx / u j)) ^ 7 := by
    gcongr
    calc s * L ^ 7 ≤ 1 * L ^ 7 := by gcongr
      _ = L ^ 7 := one_mul _
      _ ≤ _ := by gcongr
  exact not_le.2 hlt (h7.trans hpp)

theorem product_pow_seven_div_max_sq (a b L : Γ) :
    a * b * L ^ 7 / max a b ^ 2 = min a b / max a b * L ^ 7 := by
  rcases eq_or_ne (max a b) 0 with hM | hM
  · rw [hM]; simp
  rw [div_eq_iff (pow_ne_zero 2 hM), ← min_mul_max a b]
  calc min a b * max a b * L ^ 7 = (min a b / max a b * max a b) * (max a b * L ^ 7) := by
        rw [div_mul_cancel₀ _ hM]; ac_rfl
    _ = min a b / max a b * L ^ 7 * max a b ^ 2 := by rw [pow_two]; ac_rfl

theorem valuation_tuple_min_max_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ i0 : Fin 4, (i0 = 0 ∨ i0 = 1) ∧ orderWithinPairs w u 1 = u i0 ∧ w (u 0) ≤ w (u i0) ∧
      w (u 1) ≤ w (u i0) := by
  by_cases h : w (u 1) < w (u 0)
  · refine ⟨0, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [orderWithinPairs, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨1, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [orderWithinPairs, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem valuation_tuple_seventh_power_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ hKNe3 : Fin 4, (hKNe3 = 2 ∨ hKNe3 = 3) ∧ orderWithinPairs w u 3 = u hKNe3 ∧ w (u 2) ≤ w (u hKNe3) ∧
      w (u 3) ≤ w (u hKNe3) := by
  by_cases h : w (u 3) < w (u 2)
  · refine ⟨2, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [orderWithinPairs, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨3, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [orderWithinPairs, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem approximable_family_of_power_bound : LocalAndDirectionalHypotheses → ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → IsApproximateDerivation2 2 w δ → QuadraticCorrectionBounds w δ q → AuxiliaryValuesBelowRadius D w δ q u →
    ArithmeticCore.DiophantineExamples.pairValuationMax D w u < ArithmeticCore.DiophantineExamples.pairValuationSup D w u →
    w (lam D (orderWithinPairs w u)) ≠ 0 ∧
    (∀ i k : Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      w (u 0) ≤ w (u i) → w (u 1) ≤ w (u i) → w (u 2) ≤ w (u k) → w (u 3) ≤ w (u k) →
      w (logDeriv2 D (u i / u k)) = w (lam D (orderWithinPairs w u))) ∧
    ArithmeticCore.DiophantineExamples.pairValuationSup D w u = pairMaxRatio w u * w (lam D (orderWithinPairs w u)) ^ 7 ∧
    ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u ≤ pairMaxRatio w u ^ 28 * w (lam D (orderWithinPairs w u)) ^ 98 := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 hAp2 hFrob7 hAuxBound30 hnn
  obtain ⟨hNotControlledEq, hControlledEq, hRestClaims⟩ := hG.1.2.2.2.2.2 K F D u hu w δ q h2 hAp2 hFrob7 hAuxBound30 hnn
  have hNonzero := hu.ne
  obtain ⟨i0, hSupEq14, hs1, hFirstMax4, hA1⟩ := valuation_tuple_min_max_bound w u
  obtain ⟨hKNe3, hIdxCases, hLastNe4, hSumRatioNe, hU3Le⟩ := valuation_tuple_seventh_power_bound w u
  have hLamNe14 : lam D (orderWithinPairs w u) = logDeriv2 D (u i0 / u hKNe3) := by
    show logDeriv2 D (orderWithinPairs w u 1 / orderWithinPairs w u 3) = _
    rw [hs1, hLastNe4]
  rw [hLamNe14]
  have ha0 : w (u i0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNonzero i0)
  have hRatioNe16 : w (u hKNe3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNonzero hKNe3)
  have hMax01_2 : max (w (u 0)) (w (u 1)) = w (u i0) :=
    le_antisymm (max_le hFirstMax4 hA1) (by rcases hSupEq14 with h | h <;> rw [h] <;> simp)
  have hMax23 : max (w (u 2)) (w (u 3)) = w (u hKNe3) :=
    le_antisymm (max_le hSumRatioNe hU3Le) (by rcases hIdxCases with h | h <;> rw [h] <;> simp)
  have hM : maxCoordValuation w u = max (w (u i0)) (w (u hKNe3)) := by
    rw [← hMax01_2, ← hMax23]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp
    · have h : ∀ i, w (u i) ≤ maxCoordValuation w u := fun i =>
        Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
      exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))
  have hMaxNe : maxCoordValuation w u ≠ 0 := by
    rw [hM]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have hDegreeEq22 : pairMaxRatio w u = min (w (u i0)) (w (u hKNe3)) / maxCoordValuation w u := by
    unfold pairMaxRatio; rw [hMax01_2, hMax23]
  have hMinNe : min (w (u i0)) (w (u hKNe3)) ≠ 0 := by
    rcases min_choice (w (u i0)) (w (u hKNe3)) with h | h <;> rw [h] <;> assumption
  have hsa : pairMaxRatio w u * maxCoordValuation w u ≤ w (u i0) := by
    rw [hDegreeEq22, div_mul_cancel₀ _ hMaxNe]; exact min_le_left _ _
  have hDegreeMul2 : pairMaxRatio w u * maxCoordValuation w u ≤ w (u hKNe3) := by
    rw [hDegreeEq22, div_mul_cancel₀ _ hMaxNe]; exact min_le_right _ _
  have hDegreeLeOne3 : pairMaxRatio w u ≤ 1 := by
    rw [hDegreeEq22, div_le_iff₀ (zero_lt_iff.2 hMaxNe), one_mul, hM]; exact min_le_max
  have hsne : pairMaxRatio w u ≠ 0 := by rw [hDegreeEq22]; exact div_ne_zero hMinNe hMaxNe
  have hSameValPair : ∀ i k, w (u i) = w (u i0) → w (u k) = w (u hKNe3) →
      ArithmeticCore.DiophantineExamples.pp D w u i k = pairMaxRatio w u * w (logDeriv2 D (u i / u k)) ^ 7 := by
    intro i k hi hk
    unfold ArithmeticCore.DiophantineExamples.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hi, hk]
    rw [hDegreeEq22, hM]
    exact product_pow_seven_div_max_sq _ _ _
  have hLeLeftMax : ∀ i, (i = 0 ∨ i = 1) → w (u i) ≤ w (u i0) := by
    rintro i (h | h) <;> rw [h] <;> assumption
  have hLeRightMax : ∀ k, (k = 2 ∨ k = 3) → w (u k) ≤ w (u hKNe3) := by
    rintro k (h | h) <;> rw [h] <;> assumption
  have hCross : ∀ i k, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      ArithmeticCore.DiophantineExamples.pp D w u i k < ArithmeticCore.DiophantineExamples.pairValuationSup D w u ∨
        ArithmeticCore.DiophantineExamples.pp D w u i k ≤ ArithmeticCore.DiophantineExamples.pp D w u i0 hKNe3 := fun i k hi hk =>
    factor_coordinate_estimate D w hNonzero
      (lt_of_le_of_lt (seventh_power_max_bound D w hNonzero (Or.inl ⟨hi, hSupEq14⟩)) hNotControlledEq)
      (lt_of_le_of_lt (seventh_power_max_bound D w hNonzero (Or.inr ⟨hk, hIdxCases⟩)) hNotControlledEq)
      (hLeLeftMax i hi) (hLeRightMax k hk) hsa hDegreeMul2 hDegreeLeOne3
  have hSplit : ∀ j : Fin 4, (j = 0 ∨ j = 1) ∨ (j = 2 ∨ j = 3) := by decide
  have hFiltrationList : ∀ c : Fin 4 × Fin 4, ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2 < ArithmeticCore.DiophantineExamples.pairValuationSup D w u ∨
      ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2 ≤ ArithmeticCore.DiophantineExamples.pp D w u i0 hKNe3 := by
    rintro ⟨i, k⟩
    rcases hSplit i with hi | hi <;> rcases hSplit k with hk | hk
    · exact Or.inl (lt_of_le_of_lt (seventh_power_max_bound D w hNonzero (Or.inl ⟨hi, hk⟩)) hnn)
    · exact hCross i k hi hk
    · rw [seventh_power_ratio_bound D w hNonzero]; exact hCross k i hk hi
    · exact Or.inl (lt_of_le_of_lt (seventh_power_max_bound D w hNonzero (Or.inr ⟨hi, hk⟩)) hnn)
  have hep : ArithmeticCore.DiophantineExamples.pairValuationSup D w u = ArithmeticCore.DiophantineExamples.pp D w u i0 hKNe3 := by
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2)
      have hc' : ArithmeticCore.DiophantineExamples.pairValuationSup D w u = ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2 := hc
      rcases hFiltrationList c with h | h
      · rw [hc'] at h; exact absurd h (lt_irrefl _)
      · rw [hc']; exact h
    · exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2)
        (Finset.mem_univ (i0, hKNe3))
  have hHeightEq : ArithmeticCore.DiophantineExamples.pairValuationSup D w u = pairMaxRatio w u * w (logDeriv2 D (u i0 / u hKNe3)) ^ 7 := by
    rw [hep]; exact hSameValPair i0 hKNe3 rfl rfl
  have hL : w (logDeriv2 D (u i0 / u hKNe3)) ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero] at hHeightEq
    rw [hHeightEq] at hnn
    exact not_lt.2 zero_le hnn
  refine ⟨hL, ?_, hHeightEq, ?_⟩
  · intro i k hi hk h0 h1 h2' hSumLt10
    have hia : w (u i) = w (u i0) :=
      le_antisymm (hLeLeftMax i hi) (by rcases hSupEq14 with h | h <;> rw [h] <;> assumption)
    have hValKLe : w (u k) = w (u hKNe3) :=
      le_antisymm (hLeRightMax k hk) (by rcases hIdxCases with h | h <;> rw [h] <;> assumption)
    apply le_antisymm
    · apply le_of_pow_seven_le_pow_seven
      apply le_of_mul_le_mul_left2 hsne
      rw [← hSameValPair i k hia hValKLe, ← hHeightEq]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2)
        (Finset.mem_univ (i, k))
    · have hx : w (logDeriv2 D (u i0 / u i)) < w (logDeriv2 D (u i0 / u hKNe3)) := by
        apply factor_height_estimate D w u hia ha0 hsa hDegreeLeOne3
        rw [← hHeightEq]
        exact lt_of_le_of_lt (seventh_power_max_bound D w hNonzero (Or.inl ⟨hSupEq14, hi⟩)) hNotControlledEq
      have hy : w (logDeriv2 D (u hKNe3 / u k)) < w (logDeriv2 D (u i0 / u hKNe3)) := by
        apply factor_height_estimate D w u hValKLe hRatioNe16 hDegreeMul2 hDegreeLeOne3
        rw [← hHeightEq]
        exact lt_of_le_of_lt (seventh_power_max_bound D w hNonzero (Or.inr ⟨hIdxCases, hk⟩)) hNotControlledEq
      have t1 := seventh_power_height_bound D w (hNonzero i0) (hNonzero i) (hNonzero hKNe3)
      have t2 := seventh_power_height_bound D w (hNonzero i) (hNonzero k) (hNonzero hKNe3)
      rw [seventh_power_product_bound D w (hNonzero k) (hNonzero hKNe3)] at t2
      rcases le_max_iff.1 t1 with h | h
      · exact absurd hx (not_lt.2 h)
      · rcases le_max_iff.1 (h.trans t2) with h' | h'
        · exact h'
        · exact absurd hy (not_lt.2 h')
  · have hR : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u ≤ (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.pairValuationSup D w u) ^ 14 := by
      by_cases hN : ArithmeticCore.DiophantineExamples.LocalConfiguration D w u
      · obtain ⟨hR, hjs, -, -⟩ := hRestClaims hN
        rw [hR]
        calc (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.pairValuationSup D w u) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u ^ 8
            ≤ (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.pairValuationSup D w u) ^ 6 * (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.pairValuationSup D w u) ^ 8 := by
              gcongr
          _ = (pairMaxRatio w u * ArithmeticCore.DiophantineExamples.pairValuationSup D w u) ^ 14 := by rw [← pow_add]
      · exact ((hControlledEq hN).2).le
    rw [hHeightEq] at hR
    refine hR.trans (le_of_eq ?_)
    rw [← mul_assoc, ← pow_two, mul_pow, ← pow_mul, ← pow_mul]

theorem min_max_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b : F} {s N L : Γ}
    (hab : w a = w b) (hs1 : s ≤ 1) (hDegreeMul2 : s ≤ w b / N)
    (h : w (a * b * logDeriv2 D (a / b) ^ 7) / N ^ 2 < s ^ 2 * (s * L ^ 7)) :
    w (logDeriv2 D (a / b)) < L := by
  by_contra hc
  push Not at hc
  have e : w (a * b * logDeriv2 D (a / b) ^ 7) / N ^ 2 = (w b / N) ^ 2 * w (logDeriv2 D (a / b)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, hab]
    simp only [div_eq_mul_inv, pow_two, mul_inv]
    ac_rfl
  have h1 : s ^ 2 * (s * L ^ 7) ≤ (w b / N) ^ 2 * L ^ 7 :=
    mul_le_mul' (pow_le_pow_left' hDegreeMul2 2) (mul_le_of_le_one_left' hs1)
  have h2 : (w b / N) ^ 2 * L ^ 7 ≤ (w b / N) ^ 2 * w (logDeriv2 D (a / b)) ^ 7 :=
    mul_le_mul_right (pow_le_pow_left' hc 7) _
  rw [e] at h
  exact absurd (h.trans_le (h1.trans h2)) (lt_irrefl _)

theorem min_max_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {X : Γ} (hX : X ≠ 0) (ht : S.projectedUnitValuation a = S.projectedUnitValuation b → S.projectedUnitValuation (logDeriv2 D (a / b)) < X) :
    S.projectedUnitValuation (logDeriv2 D ((if S.projectedUnitValuation b < S.projectedUnitValuation a then a else b) /
      (if S.w d b < S.w d a then a else b))) < X := by
  have h0 : (0 : Γ) < X := zero_lt_iff.2 hX
  have hJetSelfZero : ∀ g : F, g ≠ 0 → S.projectedUnitValuation (logDeriv2 D (g / g)) < X := by
    intro g hg
    rw [div_self hg]
    simp [logDeriv2, h0]
  by_cases h1 : S.projectedUnitValuation b < S.projectedUnitValuation a
  · rw [if_pos h1, if_pos (estimates_imply_dimension_bound.strict_dim_coordinate_estimate S d h1)]
    exact hJetSelfZero a ha
  · rw [if_neg h1]
    by_cases h2 : S.w d b < S.w d a
    · rw [if_pos h2]
      have hab : S.projectedUnitValuation a = S.projectedUnitValuation b :=
        le_antisymm (not_lt.1 h1) (coordinate_order_bound S d h2.le)
      have e : logDeriv2 D (b / a) = -logDeriv2 D (a / b) := by
        rw [estimates_imply_dimension_bound.swapped_pair_estimate hb ha, estimates_imply_dimension_bound.swapped_pair_estimate ha hb]
        ring
      rw [e, Valuation.map_neg]
      exact ht hab
    · rw [if_neg h2]
      exact hJetSelfZero b hb


theorem valuation_tuple_approximation_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (h0 : u 0 ≠ 0) :
    pairMaxRatio w u ≤ 1 ∧ pairMaxRatio w u ≤ max (w (u 0)) (w (u 1)) / maxCoordValuation w u ∧
      pairMaxRatio w u ≤ max (w (u 2)) (w (u 3)) / maxCoordValuation w u := by
  have hN : maxCoordValuation w u ≠ 0 := by
    intro hN
    have h := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    change w (u 0) ≤ maxCoordValuation w u at h
    rw [hN] at h
    exact (Valuation.ne_zero_iff _).2 h0 (le_antisymm h zero_le)
  have h1 : pairMaxRatio w u ≤ max (w (u 0)) (w (u 1)) / maxCoordValuation w u :=
    estimates_imply_dimension_bound.div_le_div_right3 _ (min_le_left _ _)
  refine ⟨h1.trans ?_, h1, estimates_imply_dimension_bound.div_le_div_right3 _ (min_le_right _ _)⟩
  calc max (w (u 0)) (w (u 1)) / maxCoordValuation w u ≤ maxCoordValuation w u / maxCoordValuation w u := by
        apply estimates_imply_dimension_bound.div_le_div_right3
        rw [estimates_imply_dimension_bound.valuation_element_order_bound]
        exact le_max_left _ _
    _ = 1 := div_self hN

theorem valuation_agreement_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0)
    (hL : S.projectedUnitValuation (lam D (orderWithinPairs S.projectedUnitValuation u)) ≠ 0)
    (hVal01Eq3 : S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1) → S.projectedUnitValuation (logDeriv2 D (u 0 / u 1)) < S.projectedUnitValuation (lam D (orderWithinPairs S.projectedUnitValuation u)))
    (h23 : S.projectedUnitValuation (u 2) = S.projectedUnitValuation (u 3) → S.projectedUnitValuation (logDeriv2 D (u 2 / u 3)) < S.projectedUnitValuation (lam D (orderWithinPairs S.projectedUnitValuation u))) :
    S.w d (lam D (orderWithinPairs S.projectedUnitValuation u)) = S.w d (lam D (orderWithinPairs (S.w d) u)) := by
  obtain ⟨-, a1, -, a3⟩ := estimates_imply_dimension_bound.valuation_tuple_order_bound S.projectedUnitValuation u
  obtain ⟨-, valuation_second_log_deriv_diff_eq_one, -, hSwap6⟩ := estimates_imply_dimension_bound.valuation_tuple_order_bound (S.w d) u
  have s1 := min_max_height_estimate S d (hNonzero 0) (hNonzero 1) hL hVal01Eq3
  have hRel := min_max_height_estimate S d (hNonzero 2) (hNonzero 3) hL h23
  rw [← a1, ← valuation_second_log_deriv_diff_eq_one] at s1
  rw [← a3, ← hSwap6] at hRel
  have nz := estimates_imply_dimension_bound.valuation_swap_pairs_power S.projectedUnitValuation u hNonzero
  have hOrderRel := estimates_imply_dimension_bound.valuation_swap_pairs_power (S.w d) u hNonzero
  have key : lam D (orderWithinPairs (S.w d) u) = lam D (orderWithinPairs S.projectedUnitValuation u) -
      (logDeriv2 D (orderWithinPairs S.projectedUnitValuation u 1 / orderWithinPairs (S.w d) u 1) - logDeriv2 D (orderWithinPairs S.projectedUnitValuation u 3 / orderWithinPairs (S.w d) u 3)) := by
    simp only [lam]
    rw [estimates_imply_dimension_bound.swapped_pair_estimate (hOrderRel 1) (hOrderRel 3),
      estimates_imply_dimension_bound.swapped_pair_estimate (nz 1) (nz 3),
      estimates_imply_dimension_bound.swapped_pair_estimate (nz 1) (hOrderRel 1),
      estimates_imply_dimension_bound.swapped_pair_estimate (nz 3) (hOrderRel 3)]
    ring
  have hE := estimates_imply_dimension_bound.strict_dim_coordinate_estimate S d (Valuation.map_sub_lt _ s1 hRel)
  rw [key, Valuation.map_sub_eq_of_lt_left _ hE]

theorem valuations_agree_on_expression {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F}
    (hT : ∀ g ∈ T, (w g ≤ 1 ↔ w' g ≤ 1)) {a b : F} (hb : b ≠ 0) (hm : a / b ∈ T)
    (h : w a ≤ w b) : w' a ≤ w' b := by
  have h1 : w (a / b) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))]
    exact h
  have h2 := (hT _ hm).1 h1
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))] at h2

theorem estimates_imply_agreement_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y).w d) u) →
    (∀ y d, (C.S y).w d (lam D (orderWithinPairs (C.S y).projectedUnitValuation u)) = (C.S y).w d (lam D (orderWithinPairs ((C.S y).w d) u))) ∧
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ extendedComparisonSet D ((C.S y).δ d) (C.q y d) u,
      (C.S y).w d h = (C.S y).w d (lam D (orderWithinPairs (C.S y).projectedUnitValuation u)) ∧
      (C.S y').w d' h = (C.S y').w d' (lam D (orderWithinPairs (C.S y').projectedUnitValuation u)) := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C hz
  have hNonzero := huAdm.ne
  have hGlobalEstimate2 := hG.1.2.2.2.2.2
  have first : ∀ y d, (C.S y).w d (lam D (orderWithinPairs (C.S y).projectedUnitValuation u)) =
      (C.S y).w d (lam D (orderWithinPairs ((C.S y).w d) u)) := by
    intro y d
    obtain ⟨⟨q0, hFrobBound2⟩, hValBound32⟩ := estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u huAdm hNormalized12 B hB C y
    have hAuxBound30 := (hValBound32 q0 hFrobBound2).1
    have hTwoValLt2 : (C.S y).projectedUnitValuation 2 < 1 := estimates_imply_dimension_bound.coordinate_order_zero (C.S y)
    have hnn := (hz y).1
    have hT := (hGlobalEstimate2 K F D u huAdm (C.S y).projectedUnitValuation (C.S y).δ0 q0 hTwoValLt2 (C.S y).generatorPencil2 hFrobBound2 hAuxBound30 hnn).1
    obtain ⟨hL, -, hep, -⟩ :=
      approximable_family_of_power_bound hG K F D u huAdm (C.S y).projectedUnitValuation (C.S y).δ0 q0 hTwoValLt2 (C.S y).generatorPencil2 hFrobBound2 hAuxBound30 hnn
    rw [hep] at hT
    obtain ⟨hs1, hsa, hDegreeMul2⟩ := valuation_tuple_approximation_bound (C.S y).projectedUnitValuation u (hNonzero 0)
    apply valuation_agreement_estimate (C.S y) d u hNonzero hL
    · intro ht
      refine min_max_coordinate_estimate D _ ht hs1 (hsa.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_left _ _) hT
    · intro ht
      refine min_max_coordinate_estimate D _ ht hs1 (hDegreeMul2.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_right _ _) hT
  refine ⟨first, ?_⟩
  have hCrossAll : ∀ y (d : (C.S y).Dir) (i k : Fin 4), (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      (C.S y).w d (logDeriv2 D (u i / u k)) = (C.S y).w d (lam D (orderWithinPairs (C.S y).projectedUnitValuation u)) ∧
        (C.S y).w d (logDeriv2 D (u i / u k)) ≠ 0 := by
    intro y d i k hi hk h0 h1 h2 h3
    have hTwoValLt2 : (C.S y).w d 2 < 1 := by
      rw [estimates_imply_dimension_bound.coordinate_strict_dim_bound]
      exact estimates_imply_dimension_bound.coordinate_order_zero _
    obtain ⟨hL, hom, -, -⟩ := approximable_family_of_power_bound hG K F D u huAdm ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      hTwoValLt2 ((C.S y).ap d) (C.frob y d)
      (estimates_imply_dimension_bound.estimates_imply_product_bound hG hQ K F D u huAdm hNormalized12 B hB C y d).1 ((hz y).2 d)
    have e := hom i k hi hk h0 h1 h2 h3
    exact ⟨e.trans (first y d).symm, e ▸ hL⟩
  intro y d y' d' he
  obtain ⟨-, -, hEdgeAux, -, hE⟩ := C.edge ⟨y, d⟩ ⟨y', d'⟩ he
  have mem : ∀ i j : Fin 4, u j / u i ∈ extendedComparisonSet D ((C.S y).δ d) (C.q y d) u := fun i j =>
    coordinate_list_bound (list_expression_add_bound (coordinate_expression_bound (height_expression_bound D _ u j j j).2.1)
      (coordinate_expression_bound (height_expression_bound D _ u i i i).2.1)) (by norm_num)
      (div_ne_zero (hNonzero j) (hNonzero i))
  have tr : ∀ i j : Fin 4, (C.S y).w d (u j) ≤ (C.S y).w d (u i) →
      (C.S y').w d' (u j) ≤ (C.S y').w d' (u i) := fun i j h =>
    valuations_agree_on_expression (fun g hg => (hE g hg).2.2) (hNonzero i) (mem i j) h
  have go : ∀ i k : Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      ∃ h ∈ extendedComparisonSet D ((C.S y).δ d) (C.q y d) u,
        (C.S y).w d h = (C.S y).w d (lam D (orderWithinPairs (C.S y).projectedUnitValuation u)) ∧
        (C.S y').w d' h = (C.S y').w d' (lam D (orderWithinPairs (C.S y').projectedUnitValuation u)) := by
    intro i k hi hk h0 h1 h2 h3
    obtain ⟨e, ne⟩ := hCrossAll y d i k hi hk h0 h1 h2 h3
    refine ⟨logDeriv2 D (u i / u k), coordinate_list_bound
      (coordinate_expression_bound (height_expression_bound D _ u i k k).2.2.2.1) (by norm_num)
      ((Valuation.ne_zero_iff _).1 ne), e, ?_⟩
    exact (hCrossAll y' d' i k hi hk (tr _ _ h0) (tr _ _ h1) (tr _ _ h2) (tr _ _ h3)).1
  rcases le_total ((C.S y).w d (u 0)) ((C.S y).w d (u 1)) with hVal01Eq3 | hVal01Eq3 <;>
    rcases le_total ((C.S y).w d (u 2)) ((C.S y).w d (u 3)) with h23 | h23
  · exact go 1 3 (Or.inr rfl) (Or.inr rfl) hVal01Eq3 le_rfl h23 le_rfl
  · exact go 1 2 (Or.inr rfl) (Or.inl rfl) hVal01Eq3 le_rfl le_rfl h23
  · exact go 0 3 (Or.inl rfl) (Or.inr rfl) le_rfl hVal01Eq3 h23 le_rfl
  · exact go 0 2 (Or.inl rfl) (Or.inl rfl) le_rfl hVal01Eq3 le_rfl h23

def BoundedExpression {F : Type} [Field F] (N : ℕ) (L : List F) (g : F) : Prop :=
  ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i ^ e i

theorem bounded_expression_eval {F : Type} [Field F] {N : ℕ} {L : List F} {g : F}
    (h : BoundedExpression N L g) : g ∈ boundedLaurentProducts N L := by
  obtain ⟨e, he, -, hg⟩ := h
  exact ⟨e, he, hg⟩

theorem bounded_expression_mono {F : Type} [Field F] {a b : ℕ} {L : List F} {g : F} (hab : a ≤ b)
    (h : BoundedExpression a L g) : BoundedExpression b L g := by
  obtain ⟨e, he, hz, hg⟩ := h
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), hz, hg⟩

theorem bounded_expression_of_mem {F : Type} [Field F] {L : List F} {x : F} (hx : x ∈ L) (h0 : x ≠ 0) :
    BoundedExpression 1 L x := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.1 hx
  refine ⟨Pi.single n 1, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases h : i = n
    · subst h; simp
    · simp [h]
  · by_cases h : i = n
    · subst h; exact absurd (hn ▸ hi) h0
    · simp [h]
  · rw [Fintype.prod_eq_single n (fun i hi => by simp [hi]), ← hn]
    simp

theorem bounded_expression_mul {F : Type} [Field F] {a b : ℕ} {L : List F} {g h : F}
    (hg : BoundedExpression a L g) (hh : BoundedExpression b L h) : BoundedExpression (a + b) L (g * h) := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  obtain ⟨f, hf, hz', rfl⟩ := hh
  refine ⟨e + f, fun i => ?_, fun i hi => by simp [hz i hi, hz' i hi], ?_⟩
  · simp only [Pi.add_apply]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0 : L.get i = 0
    · simp [hz i h0, hz' i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]

theorem bounded_expression_inv {F : Type} [Field F] {a : ℕ} {L : List F} {g : F}
    (hg : BoundedExpression a L g) : BoundedExpression a L g⁻¹ := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa [abs_neg] using he i, fun i hi => by simp [hz i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

theorem bounded_expression_add {F : Type} [Field F] {a b : ℕ} {L : List F} {g h : F}
    (hg : BoundedExpression a L g) (hh : BoundedExpression b L h) : BoundedExpression (a + b) L (g / h) := by
  rw [div_eq_mul_inv]
  exact bounded_expression_mul hg (bounded_expression_inv hh)

theorem bounded_expression_neg {F : Type} [Field F] {a : ℕ} {L : List F} {g : F}
    (hg : BoundedExpression a L g) (n : ℕ) : BoundedExpression (n * a) L (g ^ n) := by
  induction n with
  | zero => exact ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact bounded_expression_mul ih hg

theorem bounded_coordinate_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u := by
  simp only [ArithmeticCore.DiophantineExamples.comparisonList, List.mem_append, List.mem_cons, List.mem_ofFn]
  exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))

theorem bounded_pair_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : logDeriv2 D (u i / u j) ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u := by
  simp only [ArithmeticCore.DiophantineExamples.comparisonList, List.mem_append, List.mem_cons, List.mem_ofFn, List.mem_flatMap,
    List.mem_finRange, true_and]
  exact Or.inl (Or.inr ⟨i, Or.inl (Or.inr ⟨j, rfl⟩)⟩)

theorem bounded_height_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) : scaledPairSumHalfSymbol D δ u ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u := by
  simp only [ArithmeticCore.DiophantineExamples.comparisonList, List.mem_append, List.mem_ofFn]
  exact Or.inr ⟨0, rfl⟩

theorem valuation_order_one11 : secondaryOrder (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, estimates_imply_dimension_bound.valuation_order_coe7]
  simp

theorem order_nonneg_of_dim_zero_of_le_one {x : Γ} (hx : size2 x = 0) (h : x ≤ 1) : 0 ≤ secondaryOrder x := by
  by_cases h0 : x = 0
  · rw [h0]; simp [secondaryOrder]
  unfold size2 at hx
  unfold secondaryOrder
  rw [dif_neg h0] at hx ⊢
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_one, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp at h
  rcases h with h | ⟨_, h⟩
  · linarith
  · linarith

theorem valuation_order_mul10 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b :=
  (estimates_imply_dimension_bound.dim_mul7 ha hb).2

theorem valuation_order_inv9 {a : Γ} (ha : a ≠ 0) : secondaryOrder a⁻¹ = -secondaryOrder a := by
  have h := valuation_order_mul10 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valuation_order_one11] at h
  linarith

theorem valuation_order_div8 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a / b) = secondaryOrder a - secondaryOrder b := by
  rw [div_eq_mul_inv, valuation_order_mul10 ha (inv_ne_zero hb), valuation_order_inv9 hb]
  ring

theorem valuation_order_pow7 {a : Γ} (ha : a ≠ 0) (n : ℕ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero => rw [pow_zero, valuation_order_one11]; simp
  | succ n ih =>
    rw [pow_succ, valuation_order_mul10 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem coordinate_valuation_order_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {B : Set F} (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B) (S : DirectionalValuationSystem 2 K F D)
    (derivMap : F → F) (d : S.Dir) (h : HasStableBoundarySubalgebra S derivMap B d) (w' : Valuation F Γ) :
    0 ≤ secondaryOrder (S.w d (lam D (orderWithinPairs w' u))) := by
  obtain ⟨R, hR, hLamR⟩ := h
  obtain ⟨a, ha⟩ : ∃ i, orderWithinPairs w' u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, orderWithinPairs w' u 3 = u i := ⟨_, rfl⟩
  have hl : lam D (orderWithinPairs w' u) = D (u a / u b) * (u b / u a) := by
    rw [show lam D (orderWithinPairs w' u) = D (orderWithinPairs w' u 1 / orderWithinPairs w' u 3) / (orderWithinPairs w' u 1 / orderWithinPairs w' u 3) from rfl,
      ha, hb, div_eq_mul_inv (D _), inv_div]
  have mem : ∀ i, u i ∈ R ∧ (u i)⁻¹ ∈ R := fun i => hR (u i) (hB (Or.inl ⟨i, rfl⟩))
  have hU : u a / u b ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem a).1 (mem b).2
  have hU' : u b / u a ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem b).1 (mem a).2
  have hLamMem : lam D (orderWithinPairs w' u) ∈ R := by rw [hl]; exact R.mul_mem (hLamR _ hU).1 hU'
  exact (hLamR _ hLamMem).2.2.2

theorem order_bound_of_global_estimate (hG : LocalAndDirectionalHypotheses) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (huAdm : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hNormalized12 : AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e)) {w : Valuation F Γ} {δ q : F → F}
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q) (hValBound32 : AuxiliaryValuesBelowRadius D w δ q u)
    (hnn : ArithmeticCore.DiophantineExamples.pairValuationMax D w u < ArithmeticCore.DiophantineExamples.pairValuationSup D w u) (hFlat3 : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u) = 0)
    (v : Valuation F Γ) (hWitness : IsGeometricValuation K v) (ht : ∃ t, secondaryOrder (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ secondaryOrder (v g) → 0 ≤ secondaryOrder (v (D g))) ∧ -1 ≤ secondaryOrder (v (D g)) - secondaryOrder (v g))
    (hT : ∀ g ∈ extendedComparisonSet D δ q u, secondaryOrder (w g) = secondaryOrder (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ secondaryOrder (w (lam D (orderWithinPairs w u))) := by
  have hNonzero := huAdm.ne
  have hQ : ∀ {N : ℕ} {g : F}, BoundedExpression N (ArithmeticCore.DiophantineExamples.comparisonList D δ u ++
      (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ)) g →
      N ≤ 400 → g ∈ extendedComparisonSet D δ q u := fun h hN => bounded_expression_eval (bounded_expression_mono hN h)
  have hBounded : ∀ i, BoundedExpression 1 (ArithmeticCore.DiophantineExamples.comparisonList D δ u ++
      (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ)) (u i) :=
    fun i => bounded_expression_of_mem (List.mem_append_left _ (bounded_coordinate_expression D δ u i)) (hNonzero i)
  have hRatiosMem2 : ∀ i j, u i / u j ∈ extendedComparisonSet D δ q u := fun i j =>
    hQ (bounded_expression_add (hBounded i) (hBounded j)) (by norm_num)
  have hWNe : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun h => (Valuation.ne_zero_iff w).2 h
  have hVNe : ∀ {x : F}, x ≠ 0 → v x ≠ 0 := fun h => (Valuation.ne_zero_iff v).2 h
  obtain ⟨a, ha⟩ : ∃ i, orderWithinPairs w u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, orderWithinPairs w u 3 = u i := ⟨_, rfl⟩
  have hLamNe14 : lam D (orderWithinPairs w u) = logDeriv2 D (u a / u b) := by
    rw [show lam D (orderWithinPairs w u) = logDeriv2 D (orderWithinPairs w u 1 / orderWithinPairs w u 3) from rfl, ha, hb]
  obtain ⟨hTotal, -, hep, -⟩ := approximable_family_of_power_bound hG K F D u huAdm w δ q h2 hap hfr hValBound32 hnn
  rw [hLamNe14] at hTotal hep ⊢
  have hTotalNe : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u ≠ 0 := (hG.1.2.1 K F D u huAdm w δ q h2 hap hfr).1
  have hGlobalEstimate2 := hG.1.2.2.2.2.2 K F D u huAdm w δ q h2 hap hfr hValBound32 hnn
  have hnA : maxCoordValuation w u = max (w (u a)) (w (u b)) := by
    rw [estimates_imply_dimension_bound.valuation_element_order_bound, ← estimates_imply_dimension_bound.valuation_swap_pairs_left w u,
      ← estimates_imply_dimension_bound.valuation_swap_pairs_right w u, ha, hb]
  have hDegreeEq22 : pairMaxRatio w u = min (w (u a)) (w (u b)) / max (w (u a)) (w (u b)) := by
    unfold pairMaxRatio
    rw [hnA, ← estimates_imply_dimension_bound.valuation_swap_pairs_left w u, ← estimates_imply_dimension_bound.valuation_swap_pairs_right w u,
      ha, hb]
  obtain ⟨k, l, hKL, hRatioEq10, hKlOrder⟩ : ∃ k l, ((k = a ∧ l = b) ∨ (k = b ∧ l = a)) ∧
      pairMaxRatio w u = w (u k / u l) ∧ maxCoordValuation w u = w (u l) := by
    rcases le_total (w (u a)) (w (u b)) with h | h
    · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, by rw [hDegreeEq22, min_eq_left h, max_eq_right h, map_div₀],
        by rw [hnA, max_eq_right h]⟩
    · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, by rw [hDegreeEq22, min_eq_right h, max_eq_left h, map_div₀],
        by rw [hnA, max_eq_left h]⟩
  have hAllLe : ∀ i, v (u i) ≤ v (u l) := by
    intro i
    have hw : w (u i / u l) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (hNonzero l)), ← hKlOrder]
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have hv1 := (hT _ (hRatiosMem2 i l)).2 hw
    rwa [map_div₀, div_le_one₀ ((Valuation.pos_iff v).2 (hNonzero l))] at hv1
  have hMaxEq : maxCoordValuation v u = v (u l) :=
    le_antisymm (Finset.sup_le fun i _ => hAllLe i) (Finset.le_sup (f := fun i => v (u i))
      (Finset.mem_univ l))
  have hRatioOrderEq : secondaryOrder (pairMaxRatio w u) = secondaryOrder (v (u k)) - secondaryOrder (v (u l)) := by
    rw [hRatioEq10, (hT _ (hRatiosMem2 k l)).1, map_div₀, valuation_order_div8 (hVNe (hNonzero k)) (hVNe (hNonzero l))]
  have hOrderCases2 : secondaryOrder (pairMaxRatio w u) = 0 ∨ 7 ≤ secondaryOrder (pairMaxRatio w u) := by
    have h := hNormalized12 v hWitness (by obtain ⟨t, ht⟩ := ht; exact ⟨t, by rw [ht]⟩) k
    rw [hRatioOrderEq, ← hMaxEq]
    exact h
  have hRatioNe17 : u a / u b ≠ 0 := div_ne_zero (hNonzero a) (hNonzero b)
  have hBlockNe : logDeriv2 D (u a / u b) ≠ 0 := fun h => hTotal (by rw [h, map_zero])
  have hDNe2 : D (u a / u b) ≠ 0 := fun h => hBlockNe (by simp [logDeriv2, h])
  have hBlockMem : logDeriv2 D (u a / u b) ∈ extendedComparisonSet D δ q u :=
    hQ (bounded_expression_of_mem (List.mem_append_left _ (bounded_pair_expression D δ u a b)) hBlockNe)
      (by norm_num)
  have hOrderBlock : secondaryOrder (w (logDeriv2 D (u a / u b))) = secondaryOrder (v (D (u a / u b))) - secondaryOrder (v (u a / u b)) := by
    rw [(hT _ hBlockMem).1, show logDeriv2 D (u a / u b) = D (u a / u b) / (u a / u b) from rfl, map_div₀,
      valuation_order_div8 (hVNe hDNe2) (hVNe hRatioNe17)]
  have hvU : secondaryOrder (v (u a / u b)) = secondaryOrder (v (u a)) - secondaryOrder (v (u b)) := by
    rw [map_div₀, valuation_order_div8 (hVNe (hNonzero a)) (hVNe (hNonzero b))]
  have hDegNe : pairMaxRatio w u ≠ 0 := by rw [hRatioEq10]; exact hWNe (div_ne_zero (hNonzero k) (hNonzero l))
  have hBlockValNe : w (logDeriv2 D (u a / u b)) ≠ 0 := hTotal
  set P := pairMaxRatio w u * (pairMaxRatio w u * w (logDeriv2 D (u a / u b)) ^ 7) with hP
  have hProdEq : pairMaxRatio w u * ArithmeticCore.DiophantineExamples.pairValuationSup D w u = P := by rw [hep]
  have hP0 : P ≠ 0 := mul_ne_zero hDegNe (mul_ne_zero hDegNe (pow_ne_zero _ hBlockValNe))
  have hOrderP : secondaryOrder P = 2 * secondaryOrder (pairMaxRatio w u) + 7 * secondaryOrder (w (logDeriv2 D (u a / u b))) := by
    rw [hP, valuation_order_mul10 hDegNe (mul_ne_zero hDegNe (pow_ne_zero _ hBlockValNe)),
      valuation_order_mul10 hDegNe (pow_ne_zero _ hBlockValNe), valuation_order_pow7 hBlockValNe]
    push_cast
    ring
  have hOrderNonpos5 : secondaryOrder P ≤ 0 := by
    by_cases hN : LocalConfiguration D w u
    · obtain ⟨hR, hjs, -, -⟩ := hGlobalEstimate2.2.2 hN
      rw [hProdEq] at hR hjs
      have hSymbolVal : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u =
          w ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7 * u l ^ 3) := by
        unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
        rw [if_pos hN, hKlOrder, map_mul w _ (u l ^ 3), map_pow w (u l)]
      rw [hSymbolVal] at hR hjs
      have hNuNe6 : w ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7 * u l ^ 3) ≠ 0 := by
        intro h0
        apply hTotalNe
        rw [hR, h0]
        simp
      have hHalfSymbolNe : scaledPairSumHalfSymbol D δ u ≠ 0 := by
        intro h0
        apply hNuNe6
        simp [h0]
      have hBoundedFourteen : BoundedExpression 14 (ArithmeticCore.DiophantineExamples.comparisonList D δ u ++
          (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ))
          ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7 * u l ^ 3) := by
        rw [Fin.prod_univ_four]
        exact bounded_expression_mul (bounded_expression_mul (bounded_expression_mul (bounded_expression_mul
          (bounded_expression_mul (hBounded 0) (hBounded 1)) (hBounded 2)) (hBounded 3))
          (bounded_expression_neg (bounded_expression_of_mem (List.mem_append_left _ (bounded_height_expression D δ u))
            hHalfSymbolNe) 7)) (bounded_expression_neg (hBounded l) 3)
      have hBoundedEleven : BoundedExpression 11 (ArithmeticCore.DiophantineExamples.comparisonList D δ u ++
          (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ))
          (u k / u l * (u k / u l * logDeriv2 D (u a / u b) ^ 7)) :=
        bounded_expression_mul (bounded_expression_add (hBounded k) (hBounded l)) (bounded_expression_mul
          (bounded_expression_add (hBounded k) (hBounded l)) (bounded_expression_neg (bounded_expression_of_mem
            (List.mem_append_left _ (bounded_pair_expression D δ u a b)) hBlockNe) 7))
      have hwP : w (u k / u l * (u k / u l * logDeriv2 D (u a / u b) ^ 7)) = P := by
        rw [hP, map_mul, map_mul, map_pow, ← hRatioEq10]
      have gg := hQ (bounded_expression_add hBoundedFourteen hBoundedEleven) (by norm_num)
      have hlt : w ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7 * u l ^ 3 /
          (u k / u l * (u k / u l * logDeriv2 D (u a / u b) ^ 7))) ≤ 1 := by
        rw [map_div₀, hwP]
        exact ((div_lt_one₀ (zero_lt_iff.2 hP0)).2 hjs).le
      have hXLeSup := order_nonneg_of_dim_zero_of_le_one (hWitness.1 _) ((hT _ gg).2 hlt)
      rw [← (hT _ gg).1, map_div₀, hwP, valuation_order_div8 hNuNe6 hP0] at hXLeSup
      have hOrderTotal : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u) =
          6 * secondaryOrder P + 8 * secondaryOrder (w ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7 * u l ^ 3)) := by
        rw [hR, valuation_order_mul10 (pow_ne_zero _ hP0) (pow_ne_zero _ hNuNe6),
          valuation_order_pow7 hP0, valuation_order_pow7 hNuNe6]
        push_cast
        ring
      omega
    · obtain ⟨-, hR⟩ := hGlobalEstimate2.2.1 hN
      rw [hProdEq] at hR
      rw [hR, valuation_order_pow7 hP0] at hFlat3
      omega
  have hRes := (hD _ hDNe2).2
  have hRatioOrderZero2 : secondaryOrder (pairMaxRatio w u) = 0 := by omega
  have hab : secondaryOrder (v (u a)) = secondaryOrder (v (u b)) := by
    rcases hKL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hD0 := (hD _ hDNe2).1 (by omega)
  omega

theorem estimates_imply_order_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y).w d) u) →
    ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ secondaryOrder ((C.S y).w d (lam D (orderWithinPairs (C.S y).projectedUnitValuation u))) := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C hz y d hd
  rcases C.kinds y d with he | hf | ⟨v, hWitness, ht, hD, -, hT⟩
  · exact absurd he hd
  · exact coordinate_valuation_order_bound hB (C.S y) (C.q y d) d hf (C.S y).projectedUnitValuation
  · rw [(estimates_imply_agreement_bound hG hQ K F D u huAdm hNormalized12 B hB C hz).1 y d]
    have hFlat3 : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
      ((hQ K F D u huAdm hNormalized12 B hB C).1.2 y).1 d
    have hTwoValLt2 : (C.S y).w d 2 < 1 := by
      rw [estimates_imply_dimension_bound.coordinate_max_order_zero]
      exact estimates_imply_dimension_bound.coordinate_order_zero (C.S y)
    exact order_bound_of_global_estimate hG huAdm hNormalized12 hTwoValLt2 ((C.S y).ap d) (C.frob y d)
      (estimates_imply_dimension_bound.estimates_imply_product_bound hG hQ K F D u huAdm hNormalized12 B hB C y d).1 ((hz y).2 d) hFlat3
      v hWitness ht hD hT

theorem finite_support_integer_sum_bound {α : Type} (f : α → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (h0 : ∀ d, 0 ≤ f d) (hs : ∑ᶠ d, f d = 0) (d : α) : f d = 0 := by
  have := single_le_finsum d (f := f) hfin h0
  have := h0 d
  omega

theorem coordinate_order_support_finite {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T)
    (g : C.V → F)
    (hEdgeCompat : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (d : (C.S y).Dir) (y' : C.V) (d' : (C.S y').Dir) (he : C.Edge ⟨y, d⟩ ⟨y', d'⟩) :
    ∃ len : ℝ, 0 < len ∧ size2 ((C.S y').projectedUnitValuation (g y')) =
      size2 ((C.S y).projectedUnitValuation (g y)) - len * (secondaryOrder ((C.S y).w d (g y)) : ℝ) := by
  obtain ⟨h, hT, h1, h2⟩ := hEdgeCompat y d y' d' he
  obtain ⟨-, -, len, hlen, hl⟩ := C.edge _ _ he
  have hLamNe15 := (hl h hT).2.1
  simp only at hLamNe15
  rw [h1, h2, (C.S y').size, (C.S y).size] at hLamNe15
  exact ⟨len, hlen, hLamNe15⟩

theorem coordinate_order_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T)
    (g : C.V → F)
    (hLeafOrderNonneg : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ secondaryOrder ((C.S y).w d (g y)))
    (hEdgeCompat : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (hy : ∀ z, size2 ((C.S z).projectedUnitValuation (g z)) ≤ size2 ((C.S y).projectedUnitValuation (g y))) (d : (C.S y).Dir) :
    0 ≤ secondaryOrder ((C.S y).w d (g y)) := by
  by_cases he : ∃ e', C.Edge ⟨y, d⟩ e'
  · obtain ⟨⟨y', d'⟩, he⟩ := he
    obtain ⟨len, hlen, hl⟩ := coordinate_order_support_finite C g hEdgeCompat y d y' d' he
    have hz := hy y'
    have hpos : (0 : ℝ) ≤ len * (secondaryOrder ((C.S y).w d (g y)) : ℝ) := by linarith
    have : (0 : ℝ) ≤ (secondaryOrder ((C.S y).w d (g y)) : ℝ) := (mul_nonneg_iff_of_pos_left hlen).mp hpos
    exact_mod_cast this
  · exact hLeafOrderNonneg y d he

theorem height_order_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T)
    (g : C.V → F)
    (hLeafOrderNonneg : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ secondaryOrder ((C.S y).w d (g y)))
    (hEdgeCompat : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (hy : ∀ z, size2 ((C.S z).projectedUnitValuation (g z)) ≤ size2 ((C.S y).projectedUnitValuation (g y))) :
    (∀ d, secondaryOrder ((C.S y).w d (g y)) = 0) ∧ ∀ d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ →
      size2 ((C.S y').projectedUnitValuation (g y')) = size2 ((C.S y).projectedUnitValuation (g y)) := by
  have h0 : ∀ d, secondaryOrder ((C.S y).w d (g y)) = 0 := fun d =>
    finite_support_integer_sum_bound (fun d => secondaryOrder ((C.S y).w d (g y))) ((C.S y).fin (g y))
      (coordinate_order_sum_bound C g hLeafOrderNonneg hEdgeCompat y hy) ((C.S y).sum (g y)) d
  refine ⟨h0, fun d y' d' he => ?_⟩
  obtain ⟨len, -, hl⟩ := coordinate_order_support_finite C g hEdgeCompat y d y' d' he
  rw [hl, h0 d]
  simp

theorem product_order_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T) (g : C.V → F)
    (hg : ∀ y, g y ≠ 0)
    (hLeafOrderNonneg : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ secondaryOrder ((C.S y).w d (g y)))
    (hEdgeCompat : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y')) :
    ∀ y, size2 ((C.S y).projectedUnitValuation (g y)) = size2 ((C.S C.root).projectedUnitValuation (g C.root)) ∧
      ∀ d, secondaryOrder ((C.S y).w d (g y)) = 0 := by
  haveI : Nonempty C.V := ⟨C.root⟩
  haveI := C.finite
  obtain ⟨maxPoint, hMaxSpec⟩ := Finite.exists_max (fun z => size2 ((C.S z).projectedUnitValuation (g z)))
  have hEdgeStep : ∀ a b, (∃ d d', C.Edge ⟨a, d⟩ ⟨b, d'⟩) →
      (size2 ((C.S a).projectedUnitValuation (g a)) = size2 ((C.S maxPoint).projectedUnitValuation (g maxPoint)) ↔
        size2 ((C.S b).projectedUnitValuation (g b)) = size2 ((C.S maxPoint).projectedUnitValuation (g maxPoint))) := by
    rintro a b ⟨d, d', he⟩
    constructor
    · intro ha
      have hmax : ∀ z, size2 ((C.S z).projectedUnitValuation (g z)) ≤ size2 ((C.S a).projectedUnitValuation (g a)) := fun z => ha ▸ hMaxSpec z
      rw [(height_order_sum_bound C g hLeafOrderNonneg hEdgeCompat a hmax).2 d b d' he, ha]
    · intro hb
      have hmax : ∀ z, size2 ((C.S z).projectedUnitValuation (g z)) ≤ size2 ((C.S b).projectedUnitValuation (g b)) := fun z => hb ▸ hMaxSpec z
      rw [(height_order_sum_bound C g hLeafOrderNonneg hEdgeCompat b hmax).2 d' a d (C.symm _ _ he), hb]
  have hDimIff : ∀ x, (size2 ((C.S C.root).projectedUnitValuation (g C.root)) = size2 ((C.S maxPoint).projectedUnitValuation (g maxPoint)) ↔
      size2 ((C.S x).projectedUnitValuation (g x)) = size2 ((C.S maxPoint).projectedUnitValuation (g maxPoint))) := by
    intro x
    induction C.conn x with
    | refl => exact Iff.rfl
    | tail _ hbc ih => exact ih.trans (hEdgeStep _ _ hbc)
  have hr := (hDimIff maxPoint).mpr rfl
  intro y
  have hy := (hDimIff y).mp hr
  refine ⟨hy.trans hr.symm, ?_⟩
  have hmax : ∀ z, size2 ((C.S z).projectedUnitValuation (g z)) ≤ size2 ((C.S y).projectedUnitValuation (g y)) := fun z => hy ▸ hMaxSpec z
  exact (height_order_sum_bound C g hLeafOrderNonneg hEdgeCompat y hmax).1

theorem dim_div8 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    size2 (a * b) = size2 a + size2 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp [size2]
  rfl

theorem valuation_order_quotient {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero,
    ← neg_add]
  rfl

theorem dim_pow10 {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero => simp [size2]; rfl
  | succ n ih =>
    rw [pow_succ, dim_div8 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_order_nat_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero => simp [secondaryOrder]; rfl
  | succ n ih =>
    rw [pow_succ, valuation_order_quotient (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem compare_powers_of_zero_order {X L : Γ} (hX : X ≠ 0) (hL : L ≠ 0) (hKeyVal : secondaryOrder X = 0)
    (hLamValNe : secondaryOrder L = 0) : ∃ Θ : Γ, Θ ≠ 0 ∧ secondaryOrder Θ = 0 ∧ X = Θ ^ 28 * L ^ 98 ∧
      ∀ M : Γ, M ≠ 0 → secondaryOrder M = 0 → X ≤ M ^ 28 * L ^ 98 → Θ ≤ M := by
  set Θ : Γ := ((Multiplicative.ofAdd (toLex (((size2 X - 98 * size2 L) / 28 : ℝ), (0 : ℤ))) :
    Multiplicative (ℝ ×ₗ ℤ)) : Γ) with hThetaDef5
  have hΘ : Θ ≠ 0 := WithZero.coe_ne_zero
  have hDimTheta : size2 Θ = (size2 X - 98 * size2 L) / 28 := by simp [hThetaDef5, size2]
  have hThetaOrder : secondaryOrder Θ = 0 := by simp [hThetaDef5, secondaryOrder]
  have hP : ∀ M : Γ, M ≠ 0 → M ^ 28 * L ^ 98 ≠ 0 := fun M hM =>
    mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hL)
  have hPl : ∀ M : Γ, M ≠ 0 → size2 (M ^ 28 * L ^ 98) = 28 * size2 M + 98 * size2 L := fun M hM => by
    rw [dim_div8 (pow_ne_zero _ hM) (pow_ne_zero _ hL), dim_pow10 hM,
      dim_pow10 hL]
    push_cast
    ring
  refine ⟨Θ, hΘ, hThetaOrder, ?_, fun M hM hMNe12 hMBound2 => ?_⟩
  · refine value_comparison_of_dim_le _ _ hX (hP Θ hΘ) ?_ ?_
    · rw [hPl Θ hΘ, hDimTheta]; ring
    · rw [valuation_order_quotient (pow_ne_zero _ hΘ) (pow_ne_zero _ hL), valuation_order_nat_pow hΘ,
        valuation_order_nat_pow hL, hThetaOrder, hLamValNe, hKeyVal]
      simp
  · apply UniformParameterProof.le_of_dim_le_of_order_zero hΘ hM hThetaOrder hMNe12
    have h := UniformParameterProof.dim_le_of_le5 hX hMBound2
    rw [hPl M hM] at h
    rw [hDimTheta]
    linarith

theorem estimates_imply_order_comparison : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2) →
    (∀ y, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → secondaryOrder L = 0 → (∀ y, (C.S y).projectedUnitValuation (lam D (orderWithinPairs (C.S y).projectedUnitValuation u)) = L ∧
      ∀ d, (C.S y).w d (lam D (orderWithinPairs ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ secondaryOrder Θ = 0 ∧ Θ ≤ (C.S C.root).projectedUnitValuation 2 ∧
      ∀ y, ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u = Θ ^ 28 * L ^ 98 := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C hx hz L hL hLOrder hTailProps
  obtain ⟨x, d, hxd⟩ := hx
  have hQ' := hQ K F D u huAdm hNormalized12 B hB C
  obtain ⟨X, hXSpec⟩ := hQ'.1.1
  have hBA := estimates_imply_dimension_bound.estimates_imply_coordinate_bound hG hQ K F D u huAdm hNormalized12 B hB C x d
  have hX : X ≠ 0 := by rw [← hXSpec x]; exact hBA.2
  have hKeyVal : secondaryOrder X = 0 := by
    have hodd : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S x).w d) ((C.S x).δ d) u) = 0 := hQ'.1.2 x |>.1 d
    rw [← hXSpec x, ← hBA.1]; exact hodd
  obtain ⟨Θ, hΘ, hThetaOrder, hCubeBound2, hMinMaxEq⟩ := compare_powers_of_zero_order hX hL hKeyVal hLOrder
  have htwo := estimates_imply_dimension_bound.coordinate_max_order_zero (C.S x) d
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hTwoValLt2 : (C.S x).w d 2 < 1 := by
    rw [htwo]; simpa using (C.S x).small
  have hBC := (estimates_imply_dimension_bound.estimates_imply_product_bound hG hQ K F D u huAdm hNormalized12 B hB C x d).1
  have hH := (approximable_family_of_power_bound hG K F D u huAdm ((C.S x).w d) ((C.S x).δ d) (C.q x d) hTwoValLt2
    ((C.S x).ap d) (C.frob x d) hBC ((hz x).2 d)).2.2.2
  rw [(hTailProps x).2 d, hBA.1, hXSpec x] at hH
  have hle : X ≤ ((C.S C.root).projectedUnitValuation 2) ^ 28 * L ^ 98 := by
    refine hH.trans (mul_le_mul_left (pow_le_pow_left' ?_ 28) _)
    rw [closed_char_zero_coordinate_estimate u C C.root x, ← htwo]
    exact hxd
  refine ⟨Θ, hΘ, hThetaOrder, hMinMaxEq _ ((Valuation.ne_zero_iff _).mpr h2) ((C.S C.root).real2 2) hle,
    fun y => ?_⟩
  rw [hXSpec y, hCubeBound2]

theorem valuation_tuple_square_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], pairMaxRatio w b = pairMaxRatio w u := by
  have hl := estimates_imply_dimension_bound.valuation_coordinate_product w u
  have hs : pairMaxRatio w (orderWithinPairs w u) = pairMaxRatio w u := by
    unfold pairMaxRatio
    rw [estimates_imply_dimension_bound.valuation_vector_comparison, max_eq_right hl.1, max_eq_right hl.2,
      estimates_imply_dimension_bound.valuation_swap_pairs_left, estimates_imply_dimension_bound.valuation_swap_pairs_right]
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hs
  · rw [← hs]
    unfold pairMaxRatio
    rw [estimates_imply_dimension_bound.valuation_vector_product_bound]
    show min (max (w (orderWithinPairs w u 2)) (w (orderWithinPairs w u 3))) (max (w (orderWithinPairs w u 0)) (w (orderWithinPairs w u 1))) /
      maxCoordValuation w (orderWithinPairs w u) = _
    rw [min_comm]

theorem square_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (hVal01Eq3 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = maxCoordValuation w b) (hs : w (b 0 + b 1) < maxCoordValuation w b) (hnn : ArithmeticCore.DiophantineExamples.pairValuationMax D w b < ArithmeticCore.DiophantineExamples.pairValuationSup D w b)
    (hep : ArithmeticCore.DiophantineExamples.pairValuationSup D w b = w (b 1 / b 3 * lam D b ^ 7))
    (hNotControlledEq : ¬ LocalConfiguration D w b → ArithmeticCore.DiophantineExamples.pairingGrowth D w δ b = (pairMaxRatio w b * ArithmeticCore.DiophantineExamples.pairValuationSup D w b) ^ 14)
    (hControlledEq : LocalConfiguration D w b → ArithmeticCore.DiophantineExamples.pairingGrowth D w δ b = (pairMaxRatio w b * ArithmeticCore.DiophantineExamples.pairValuationSup D w b) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ b ^ 8) :
    if w (b 0 + b 1) < w (b 1) then
      ArithmeticCore.DiophantineExamples.pairingGrowth D w δ b * w (b 1 / b 3) ^ 28 = w (b 1 * scaledPairSumHalfSymbol D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
    else ArithmeticCore.DiophantineExamples.pairingGrowth D w δ b = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  have hDegreeEq22 := estimates_imply_dimension_bound.valuation_bound_of_large_b w hVal01Eq3 h23 h3
  have hControlledIff : LocalConfiguration D w b ↔ w (b 0 + b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [hControlledEq (hControlledIff.2 hc), hDegreeEq22, hep]
    have hVal01Eq4 : w (b 0) = w (b 1) := by
      refine le_antisymm hVal01Eq3 (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have hSmallB := estimates_imply_dimension_bound.valuation_bound_of_small_b w hsum h23 h3 hs
    have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ b = w (b 1 * b 1 * b 3 * b 3 * scaledPairSumHalfSymbol D δ b ^ 7 * b 3 ^ 3) := by
      unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
      rw [if_pos (hControlledIff.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, hVal01Eq4, hSmallB]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn : ¬ LocalConfiguration D w b := fun h => hc (hControlledIff.1 h)
    rw [hNotControlledEq hn, hDegreeEq22, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring


theorem approximable_family_of_square_bound : LocalAndDirectionalHypotheses → ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), approximationTestSet D w δ q u L Θ → w (u 0 + u 1) < maxCoordValuation w u ∧
    ∀ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], w (b 3) = maxCoordValuation w b → Θ ≤ w (b 1 / b 3) ∧
      if w (b 0 + b 1) < w (b 1) then w (b 1 * scaledPairSumHalfSymbol D δ b / lam D b) ^ 2 = Θ * w (b 1 / b 3)
      else w (b 1 / b 3) = Θ := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h
  obtain ⟨h2, hap, hFrob2, hValBound32, -, hnn, hCocycle3, hL, -, hRadiusEq9, hΘ, -, hThetaLeT2⟩ := id h
  have hNonzero := hu.ne
  have T := hG.1.2.2.2.2.2 K F D u hu w δ q h2 hap hFrob2 hValBound32 hnn
  have hH := approximable_family_of_power_bound hG K F D u hu w δ q h2 hap hFrob2 hValBound32 hnn
  have hsy := (hG.1.2.1 K F D u hu w δ q h2 hap hFrob2).2.1
  have hle := estimates_imply_dimension_bound.valuation_swap_pairs_max w u
  have hnA : maxCoordValuation w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hNonzero 0))) (hle 0))
  have hs : w (u 0 + u 1) < maxCoordValuation w u := by
    by_cases hN : LocalConfiguration D w u
    · exact lt_of_lt_of_le hN.2.1 (hle 1)
    · have hDegreeEq22 := (T.2.1 hN).1
      unfold pairMaxRatio at hDegreeEq22
      rw [div_lt_iff₀ (zero_lt_iff.2 hnA), one_mul] at hDegreeEq22
      rcases min_lt_iff.1 hDegreeEq22 with hVal01Eq3 | h23
      · exact lt_of_le_of_lt (w.map_add _ _) hVal01Eq3
      · have e : u 0 + u 1 = -(u 2 + u 3) := by
          have := hu.eq
          rw [Fin.sum_univ_four] at this
          linear_combination this
        rw [e, Valuation.map_neg]
        exact lt_of_le_of_lt (w.map_add _ _) h23
  have hThetaLeRatio : Θ ≤ pairMaxRatio w u := by
    have hPow98 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
    have hR := hH.2.2.2
    rw [hRadiusEq9, hCocycle3] at hR
    have hThetaPowLe24 : Θ ^ 28 ≤ pairMaxRatio w u ^ 28 := by
      by_contra hlt
      push_neg at hlt
      exact absurd hR (not_le.2 (mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 hPow98)))
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hThetaPowLe24
  have hl := estimates_imply_dimension_bound.valuation_coordinate_product w u
  have hOrderCases2 : ∀ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hl
    · exact ⟨hl.2, hl.1⟩
  have hRatioDeg : ∀ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], w (b 3) = maxCoordValuation w b → w (b 1 / b 3) = pairMaxRatio w u :=
    fun b hb h3 => by
      rw [← estimates_imply_dimension_bound.valuation_bound_of_large_b w (hOrderCases2 b hb).1 (hOrderCases2 b hb).2 h3,
        valuation_tuple_square_bound w u b hb]
  have hLamVal : ∀ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], w (lam D b) = L := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hCocycle3
    · exact (estimates_imply_dimension_bound.height_division_bound D w _).trans hCocycle3
  have hLamValNe : w (lam D (orderWithinPairs w u)) ≠ 0 := hCocycle3 ▸ hL
  refine ⟨hs, fun b hbMem49 h3 => ?_⟩
  have hc1 : Θ ≤ w (b 1 / b 3) := (hRatioDeg b hbMem49 h3).symm ▸ hThetaLeRatio
  refine ⟨hc1, ?_⟩
  have hBRatio := hRatioDeg b hbMem49 h3
  have hlb := hLamVal b hbMem49
  have hOrderedB := hOrderCases2 b hbMem49
  have hOrderCases : b = orderWithinPairs w u ∨ b = swapPairs3 (orderWithinPairs w u) := by simpa using hbMem49
  obtain ⟨σ, hbEq16, hDegreeMul2, hOrdPerm⟩ : ∃ σ : Perm (Fin 4), b = u ∘ σ ∧
      w (b 0 + b 1) < maxCoordValuation w u ∧ ArithmeticCore.DiophantineExamples.pairValuationMax D w b = ArithmeticCore.DiophantineExamples.pairValuationMax D w u := by
    rcases hOrderCases with h | h <;> rw [h]
    · exact ⟨_, estimates_imply_dimension_bound.valuation_swap_pairs_bound w u,
        by rw [estimates_imply_dimension_bound.valuation_coordinate_difference]; exact hs,
        estimates_imply_dimension_bound.swap_pairs_height_bound D w hNonzero⟩
    · have hss : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (orderWithinPairs w u) := by
        rw [estimates_imply_dimension_bound.valuation_swap_pairs_bound]; exact estimates_imply_dimension_bound.local_height_estimate2 hu _
      have e : swapPairs3 (orderWithinPairs w u) 0 + swapPairs3 (orderWithinPairs w u) 1 = -(orderWithinPairs w u 0 + orderWithinPairs w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show orderWithinPairs w u 2 + orderWithinPairs w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin 4), orderWithinPairs w u = u ∘ π :=
        ⟨_, estimates_imply_dimension_bound.valuation_swap_pairs_bound w u⟩
      refine ⟨π * (swap 0 2 * swap 1 3), by rw [estimates_imply_dimension_bound.swap_pairs_eq_comp_perm2, hπ]; rfl,
        ?_, ?_⟩
      · rw [e, Valuation.map_neg, estimates_imply_dimension_bound.valuation_coordinate_difference]; exact hs
      · rw [estimates_imply_dimension_bound.swap_pairs_coordinate_bound, estimates_imply_dimension_bound.swap_pairs_height_bound D w hNonzero]
  subst hbEq16
  have hbs : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) := estimates_imply_dimension_bound.local_height_estimate2 hu σ
  have hActivePerm : AuxiliaryValuesBelowRadius D w δ q (u ∘ σ) := estimates_imply_dimension_bound.coordinate_pair_bound hsy hValBound32 σ
  have hnn' : ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ σ) := by
    rw [hOrdPerm, estimates_imply_dimension_bound.coordinate_scale_bound]; exact hnn
  have T' := hG.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap hFrob2 hActivePerm hnn'
  have hep : ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ σ) = w ((u ∘ σ) 1 / (u ∘ σ) 3 * lam D (u ∘ σ) ^ 7) := by
    rw [estimates_imply_dimension_bound.coordinate_scale_bound, hH.2.2.1, Valuation.map_mul, Valuation.map_pow, hlb,
      hBRatio, hCocycle3]
  have hr := square_coordinate_estimate D w δ hbs.ne hbs.eq hOrderedB.1 hOrderedB.2 h3
    (by rw [estimates_imply_dimension_bound.valuation_coordinate_max]; exact hDegreeMul2) hnn' hep (fun h => (T'.2.1 h).2)
    (fun h => (T'.2.2 h).1)
  rw [hsy σ, hRadiusEq9, hlb] at hr
  have hX : w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) hc1)
  have hLPow98Ne : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
  have hThetaPowLe24 : (28 : ℕ) ≠ 0 := by norm_num
  by_cases hc : w ((u ∘ σ) 0 + (u ∘ σ) 1) < w ((u ∘ σ) 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' hThetaPowLe24).1 ?_
    apply mul_right_cancel₀ hLPow98Ne
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' hThetaPowLe24).1 ?_
    apply mul_right_cancel₀ hLPow98Ne
    rw [← hr]

theorem valuation_error_bound {F : Type} [Field F] (w : Valuation F Γ) {X E A1 A2 quadTerm crossTerm5 extraTerm6 : F}
    {M : Γ} (h : X = E - A1 - A2 - quadTerm - crossTerm5 - extraTerm6) (hE : w E ≤ M) (h1 : w A1 ≤ M)
    (h2 : w A2 ≤ M) (h3 : w quadTerm ≤ M) (h4 : w crossTerm5 ≤ M) (h5 : w extraTerm6 ≤ M) : w X ≤ M := by
  rw [h]
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le hE h1) h2) h3) h4) h5

theorem sq_le_max_sq_of_le_max {a x y : Γ} (h : a ≤ max x y) : a ^ 2 ≤ max (x ^ 2) (y ^ 2) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 2)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 2)

theorem square_max_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (s : Fin 4 → F) {a0 a1 a3 : F} (e0 : s 0 = a0) (e1 : s 1 = a1) (hValFactor : s 3 = a3)
    (hU : -a1 / a3 ≠ 0) (hB : (a0 + a1) / a3 ≠ 0) (h1B : 1 + (a0 + a1) / a3 ≠ 0) :
    hAConditions D δ q s * (1 + (a0 + a1) / a3) ^ 2 =
      ((a0 + a1) / a3 * halfSymbol D δ (-a1 / a3) ((a0 + a1) / a3)) ^ 2 +
      q (-a1 / a3) / (-a1 / a3) ^ 2 * ((a0 + a1) / a3 * logDeriv2 D ((a0 + a1) / a3)) ^ 2 +
      q ((a0 + a1) / a3) * logDeriv2 D (-a1 / a3) ^ 2 +
      (a0 + a1) / a3 * logDeriv2 D (-a1 / a3) * ((a0 + a1) / a3 * logDeriv2 D ((a0 + a1) / a3)) +
      logDeriv2 D (-a1 / a3) * ((a0 + a1) / a3 * logDeriv2 D ((a0 + a1) / a3)) -
      (a0 + a1) / a3 * logDeriv2 D (-a1 / a3) ^ 2 := by
  subst e0 e1 hValFactor
  show (_ / _) * _ = _
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1B)]
  generalize (s 0 + s 1) / s 3 = B at hB ⊢
  generalize -s 1 / s 3 = U at hU ⊢
  unfold quadraticSymbol
  field_simp
  ring

theorem square_max_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (y : F) : logDeriv2 D (-y) = logDeriv2 D y := by
  unfold logDeriv2; rw [map_neg, neg_div_neg_eq]

theorem square_max_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g k : F) : halfSymbol D δ g k = -halfSymbol D δ k g := by
  unfold halfSymbol; rw [estimates_imply_dimension_bound.delta_difference_estimate D δ g k]; ring

theorem square_max_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hTwoValEq2 : w 2 ≠ 0)
    {g1 g2 k : F} (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (halfSymbol D δ (g1 * g2) k - halfSymbol D δ g1 k - halfSymbol D δ g2 k) ≤ w (logDeriv2 D k) := by
  have e : halfSymbol D δ (g1 * g2) k - halfSymbol D δ g1 k - halfSymbol D δ g2 k =
      (symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k) / 2 := by unfold halfSymbol; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 hTwoValEq2)]
  calc _ ≤ w 2 * w (logDeriv2 D k) := estimates_imply_dimension_bound.delta_pair_estimate D h h1 h2 hk
    _ = w (logDeriv2 D k) * w 2 := mul_comm _ _

theorem square_max_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hTwoValEq2 : w 2 ≠ 0)
    {g1 g2 k : F} (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (halfSymbol D δ k (g1 * g2) - halfSymbol D δ k g1 - halfSymbol D δ k g2) ≤ w (logDeriv2 D k) := by
  rw [square_max_product_estimate D δ k (g1 * g2), square_max_product_estimate D δ k g1,
    square_max_product_estimate D δ k g2]
  have e : -halfSymbol D δ (g1 * g2) k - -halfSymbol D δ g1 k - -halfSymbol D δ g2 k =
      -(halfSymbol D δ (g1 * g2) k - halfSymbol D δ g1 k - halfSymbol D δ g2 k) := by ring
  rw [e, Valuation.map_neg]
  exact square_max_ratio_estimate D h hTwoValEq2 h1 h2 hk

theorem error_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hTwoValEq2 : w 2 ≠ 0)
    (k : F) : w (halfSymbol D δ 1 k) ≤ w (logDeriv2 D k) := by
  unfold halfSymbol
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hTwoValEq2)]
  calc _ ≤ w 2 * w (logDeriv2 D k) := estimates_imply_dimension_bound.delta_product_estimate D h k
    _ = w (logDeriv2 D k) * w 2 := mul_comm _ _

theorem error_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hTwoValEq2 : w 2 ≠ 0)
    {k : F} (hk : k ≠ 0) : w (halfSymbol D δ (-1) k) ≤ w (logDeriv2 D k) := by
  have hTwoNe16 : (2 : F) ≠ 0 := fun h0 => hTwoValEq2 (by rw [h0, map_zero])
  have a := h.add 1 (-1)
  simp only [add_neg_cancel, map_one, Valuation.map_neg, max_self, mul_one, Nat.cast_ofNat] at a
  rw [estimates_imply_dimension_bound.valuation_delta_bound h] at a
  have wd : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact a) (estimates_imply_dimension_bound.valuation_delta_product_bound h)
  have e : halfSymbol D δ (-1) k = -δ (-1) * logDeriv2 D k / 2 := by
    unfold halfSymbol symbol logDeriv2
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 hTwoValEq2), map_mul, Valuation.map_neg]
  calc w (δ (-1)) * w (logDeriv2 D k) ≤ w 2 * w (logDeriv2 D k) := mul_le_mul' wd le_rfl
    _ = w (logDeriv2 D k) * w 2 := mul_comm _ _

theorem error_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hTwoValEq2 : w 2 ≠ 0)
    {y k : F} (hy : y ≠ 0) (hk : k ≠ 0) : w (halfSymbol D δ (-y) k - halfSymbol D δ y k) ≤ w (logDeriv2 D k) := by
  have a := square_max_ratio_estimate D h hTwoValEq2 (neg_ne_zero.2 one_ne_zero) hy hk
  rw [neg_one_mul] at a
  have e : halfSymbol D δ (-y) k - halfSymbol D δ y k =
      (halfSymbol D δ (-y) k - halfSymbol D δ (-1) k - halfSymbol D δ y k) + halfSymbol D δ (-1) k := by ring
  rw [e]
  exact w.map_add_le a (error_pair_estimate D h hTwoValEq2 hk)

theorem error_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hTwoValEq2 : w 2 ≠ 0)
    {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) :
    w (halfSymbol D δ x k + halfSymbol D δ (1 / x) k) ≤ w (logDeriv2 D k) := by
  have a := square_max_ratio_estimate D h hTwoValEq2 hx (one_div_ne_zero hx) hk
  rw [mul_one_div_cancel hx] at a
  have e : halfSymbol D δ x k + halfSymbol D δ (1 / x) k =
      halfSymbol D δ 1 k - (halfSymbol D δ 1 k - halfSymbol D δ x k - halfSymbol D δ (1 / x) k) := by ring
  rw [e]
  exact w.map_sub_le (error_coordinate_estimate D h hTwoValEq2 k) a

theorem error_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0) :
    (b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3) - (b 0 + b 1) / b 3 * logDeriv2 D (-b 1 / b 3) =
      b 1 / b 3 * (b 0 / b 1 * logDeriv2 D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  rw [neg_div, square_max_pair_estimate, estimates_imply_dimension_bound.local_difference_estimate D hs0 h3,
    estimates_imply_dimension_bound.local_difference_estimate D h1 h3, estimates_imply_dimension_bound.local_difference_estimate D h0 h1]
  unfold logDeriv2
  rw [map_add]
  field_simp
  ring

theorem error_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0)
    (hsum : b 0 + b 1 + b 2 + b 3 = 0) :
    (b 2 + b 3) / b 1 * logDeriv2 D ((b 2 + b 3) / b 1) = -(b 0 / b 1 * logDeriv2 D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1
  have e : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  rw [e, neg_div, square_max_pair_estimate, estimates_imply_dimension_bound.local_difference_estimate D hs0 h1,
    estimates_imply_dimension_bound.local_difference_estimate D h0 h1]
  unfold logDeriv2
  rw [map_add]
  field_simp
  ring

theorem error_approximation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hPathApprox6 : IsApproximateDerivation2 2 w δ) (hTwoValEq2 : w 2 ≠ 0) {b : Fin 4 → F}
    (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0) :
    w ((b 2 + b 3) / b 1 * halfSymbol D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) -
      b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3)) ≤
      max (w ((b 2 + b 3) / b 1 * logDeriv2 D ((b 2 + b 3) / b 1)))
        (w ((b 2 + b 3) / b 1) * w (logDeriv2 D (b 1 / b 3))) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  have hSum23 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have hSumRatioNe : (b 2 + b 3) / b 1 ≠ 0 := by rw [hSum23]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have hNegRatio : -b 3 / b 1 = -(1 / (b 1 / b 3)) := by field_simp
  have eB : (b 0 + b 1) / b 3 = -(b 1 / b 3) * ((b 2 + b 3) / b 1) := by
    rw [hSum23]; field_simp
  have hScaledEq4 : b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3) =
      -((b 2 + b 3) / b 1) * halfSymbol D δ (b 1 / b 3) ((b 0 + b 1) / b 3) := by
    unfold scaledPairSumHalfSymbol; rw [hSum23]; field_simp
  have hInv := error_product_estimate D hPathApprox6 hTwoValEq2 (one_div_ne_zero hx) hSumRatioNe
  have hBound2 := error_ratio_estimate D hPathApprox6 hTwoValEq2 hx hSumRatioNe
  have hNegPairAux := square_max_height_estimate D hPathApprox6 hTwoValEq2 (neg_ne_zero.2 hx) hSumRatioNe hx
  have hSelfPairAux := error_product_estimate D hPathApprox6 hTwoValEq2 hx hx
  have hJetSelfZero : halfSymbol D δ (b 1 / b 3) (b 1 / b 3) = 0 := by
    unfold halfSymbol; rw [estimates_imply_dimension_bound.delta_ratio_estimate]; simp
  rw [hJetSelfZero, sub_zero] at hSelfPairAux
  have hRankNegSwap : halfSymbol D δ (b 1 / b 3) (-(b 1 / b 3)) = -halfSymbol D δ (-(b 1 / b 3)) (b 1 / b 3) :=
    square_max_product_estimate D δ _ _
  set M := max (w (logDeriv2 D ((b 2 + b 3) / b 1))) (w (logDeriv2 D (b 1 / b 3))) with hM
  have hsum' : w (halfSymbol D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) +
      halfSymbol D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) ≤ M := by
    rw [hNegRatio, eB]
    have e : halfSymbol D δ (-(1 / (b 1 / b 3))) ((b 2 + b 3) / b 1) +
        halfSymbol D δ (b 1 / b 3) (-(b 1 / b 3) * ((b 2 + b 3) / b 1)) =
        (halfSymbol D δ (-(1 / (b 1 / b 3))) ((b 2 + b 3) / b 1) -
          halfSymbol D δ (1 / (b 1 / b 3)) ((b 2 + b 3) / b 1)) +
        (halfSymbol D δ (b 1 / b 3) ((b 2 + b 3) / b 1) + halfSymbol D δ (1 / (b 1 / b 3)) ((b 2 + b 3) / b 1)) +
        (halfSymbol D δ (b 1 / b 3) (-(b 1 / b 3) * ((b 2 + b 3) / b 1)) -
          halfSymbol D δ (b 1 / b 3) (-(b 1 / b 3)) - halfSymbol D δ (b 1 / b 3) ((b 2 + b 3) / b 1)) -
        halfSymbol D δ (-(b 1 / b 3)) (b 1 / b 3) := by
      rw [hRankNegSwap]; ring
    rw [e]
    refine w.map_sub_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
    · exact hInv.trans (le_max_left _ _)
    · exact hBound2.trans (le_max_left _ _)
    · exact hNegPairAux.trans (le_max_right _ _)
    · exact hSelfPairAux.trans (le_max_right _ _)
  have e : (b 2 + b 3) / b 1 * halfSymbol D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) -
      b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3) = (b 2 + b 3) / b 1 * (halfSymbol D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) +
        halfSymbol D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) := by
    rw [hScaledEq4]; ring
  rw [e, map_mul]
  rcases le_max_iff.1 hsum' with h | h
  · refine le_max_of_le_left ?_
    rw [map_mul]; exact mul_le_mul' le_rfl h
  · exact le_max_of_le_right (mul_le_mul' le_rfl h)

theorem combine_step_and_height_bounds {L crossHeight f mu Θ H0 H2 auxHeight4 auxBound17 crossBound2 G seventhBound : Γ} (hL : L ≠ 0) (hFNe6 : f ≠ 0)
    (hf1 : f < 1) (hT : crossHeight < L) (hRatioLeOne8 : mu ≤ 1) (hMuNe11 : mu ≠ 0)
    (hG : (mu * G) ^ 2 = Θ * mu * L ^ 2)
    (hJ2 : auxBound17 ≤ max (G ^ 2) (max (crossHeight ^ 2) ((f * L) ^ 2)))
    (hFLSqBound : f * L ^ 2 ≤ max H2 (max auxBound17 (max (crossHeight ^ 2) (max (f ^ 2 * L ^ 2)
      (max (f * L * crossHeight) (L * crossHeight))))))
    (hDomBound2 : crossBound2 ≤ max (mu * f * L) (mu * crossHeight)) (hHalfSymbolNe : auxHeight4 ≤ max ((mu * G) ^ 2) (crossBound2 ^ 2))
    (hProdBound17 : L * (mu * crossHeight) ≤ max H0 (max auxHeight4 (max (crossBound2 ^ 2) (max ((mu * f) ^ 2 * L ^ 2)
      (mu * f * L * crossBound2)))))
    (hPairSumBound2 : H0 ^ 7 ≤ seventhBound * (L ^ 2) ^ 7 * mu ^ 4) (N2 : mu ^ 4 * H2 ^ 7 ≤ seventhBound * (L ^ 2) ^ 7) :
    (mu * f) ^ 7 ≤ max seventhBound (Θ ^ 7) := by
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hPowNe : (L ^ 2) ^ 7 ≠ 0 := pow_ne_zero 7 hL2
  have hmf : mu * f ≤ f := mul_le_of_le_one_left' hRatioLeOne8
  have hMuFLtOne : mu * f < 1 := lt_of_le_of_lt hmf hf1
  have hMuFPowLe : mu * f ≤ Θ → (mu * f) ^ 7 ≤ max seventhBound (Θ ^ 7) := fun h =>
    le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)
  have hMuFLeOfSq : f * L ^ 2 ≤ G ^ 2 → mu * f ≤ Θ := by
    intro h
    have h' : (mu * f) * (mu * L ^ 2) ≤ Θ * (mu * L ^ 2) := by
      calc (mu * f) * (mu * L ^ 2) = mu ^ 2 * (f * L ^ 2) := by rw [sq mu]; ac_rfl
        _ ≤ mu ^ 2 * G ^ 2 := by gcongr
        _ = (mu * G) ^ 2 := (mul_pow mu G 2).symm
        _ = Θ * (mu * L ^ 2) := by rw [hG, mul_assoc]
    exact le_of_mul_le_mul_right h' (zero_lt_iff.2 (mul_ne_zero hMuNe11 hL2))
  have hCases : f * L ^ 2 ≤ H2 ∨ f * L ^ 2 ≤ G ^ 2 ∨ f * L ^ 2 ≤ L * crossHeight := by
    have hSqLt : f ^ 2 * L ^ 2 < f * L ^ 2 := by
      have : f ^ 2 < f := by
        calc f ^ 2 = f * f := sq f
          _ < f * 1 := mul_lt_mul_of_pos_left hf1 (zero_lt_iff.2 hFNe6)
          _ = f := mul_one f
      exact mul_lt_mul_of_pos_right this (zero_lt_iff.2 hL2)
    have hStepSqLe : crossHeight ^ 2 ≤ L * crossHeight := by
      calc crossHeight ^ 2 = crossHeight * crossHeight := sq crossHeight
        _ ≤ L * crossHeight := mul_le_mul' hT.le le_rfl
    have hFLStepLe : f * L * crossHeight ≤ L * crossHeight := by
      rw [mul_assoc]; exact mul_le_of_le_one_left' hf1.le
    have key : f * L ^ 2 ≤ max (max H2 (max (G ^ 2) (L * crossHeight))) (f ^ 2 * L ^ 2) := by
      refine hFLSqBound.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine hJ2.trans (max_le ?_ (max_le ?_ ?_))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right hStepSqLe))
        · rw [mul_pow]; exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right hStepSqLe))
      · exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right hFLStepLe))
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
    rcases le_max_iff.1 key with h | h
    · rcases le_max_iff.1 h with h | h
      · exact Or.inl h
      · rcases le_max_iff.1 h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · exact absurd (lt_of_le_of_lt h hSqLt) (lt_irrefl _)
  have hCompBound : crossHeight ≠ 0 →
      L * (mu * crossHeight) ≤ max H0 (max ((mu * G) ^ 2) ((mu * f) ^ 2 * L ^ 2)) := by
    intro hStepVal
    have hMuNe : mu * crossHeight ≠ 0 := mul_ne_zero hMuNe11 hStepVal
    have hLMuStepNe : L * (mu * crossHeight) ≠ 0 := mul_ne_zero hL hMuNe
    have valuation_second_log_deriv_diff_eq_one : (mu * crossHeight) ^ 2 < L * (mu * crossHeight) := by
      calc (mu * crossHeight) ^ 2 = (mu * crossHeight) * (mu * crossHeight) := sq _
        _ < (mu * crossHeight) * L := mul_lt_mul_of_pos_left
            (lt_of_le_of_lt (mul_le_of_le_one_left' hRatioLeOne8) hT) (zero_lt_iff.2 hMuNe)
        _ = L * (mu * crossHeight) := mul_comm _ _
    have hSwapFix : mu * f * L * (mu * crossHeight) < L * (mu * crossHeight) := by
      calc mu * f * L * (mu * crossHeight) = (mu * f) * (L * (mu * crossHeight)) := by ac_rfl
        _ < 1 * (L * (mu * crossHeight)) := mul_lt_mul_of_pos_right hMuFLtOne (zero_lt_iff.2 hLMuStepNe)
        _ = L * (mu * crossHeight) := one_mul _
    have hW : max ((mu * crossHeight) ^ 2) (mu * f * L * (mu * crossHeight)) < L * (mu * crossHeight) := max_lt valuation_second_log_deriv_diff_eq_one hSwapFix
    have hMulPow : (mu * f * L) ^ 2 = (mu * f) ^ 2 * L ^ 2 := mul_pow _ _ 2
    have affine_slice_eq : crossBound2 ^ 2 ≤ max ((mu * f) ^ 2 * L ^ 2) ((mu * crossHeight) ^ 2) := by
      rw [← hMulPow]; exact sq_le_max_sq_of_le_max hDomBound2
    have hMaxBound2 : mu * f * L * crossBound2 ≤ max ((mu * f) ^ 2 * L ^ 2) (mu * f * L * (mu * crossHeight)) := by
      rcases le_max_iff.1 hDomBound2 with h | h
      · refine le_max_of_le_left ?_
        calc mu * f * L * crossBound2 ≤ mu * f * L * (mu * f * L) := mul_le_mul' le_rfl h
          _ = (mu * f * L) ^ 2 := (sq _).symm
          _ = _ := hMulPow
      · exact le_max_of_le_right (mul_le_mul' le_rfl h)
    have key : L * (mu * crossHeight) ≤ max (max H0 (max ((mu * G) ^ 2) ((mu * f) ^ 2 * L ^ 2)))
        (max ((mu * crossHeight) ^ 2) (mu * f * L * (mu * crossHeight))) := by
      refine hProdBound17.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine hHalfSymbolNe.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · refine affine_slice_eq.trans (max_le ?_ ?_)
          · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
          · exact le_max_of_le_right (le_max_left _ _)
      · refine affine_slice_eq.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
      · refine hMaxBound2.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_right _ _)
    rcases le_max_iff.1 key with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h hW) (lt_irrefl _)
  rcases hCases with h | h | h
  · have h7 : (mu * f) ^ 7 * (L ^ 2) ^ 7 ≤ seventhBound * (L ^ 2) ^ 7 := by
      calc (mu * f) ^ 7 * (L ^ 2) ^ 7 = (mu * (f * L ^ 2)) ^ 7 := by rw [← mul_pow, mul_assoc]
        _ ≤ (mu * H2) ^ 7 := by gcongr
        _ = mu ^ 3 * (mu ^ 4 * H2 ^ 7) := by
            rw [mul_pow, ← mul_assoc, ← pow_add]
        _ ≤ 1 * (seventhBound * (L ^ 2) ^ 7) := mul_le_mul' (pow_le_one₀ zero_le hRatioLeOne8) N2
        _ = seventhBound * (L ^ 2) ^ 7 := one_mul _
    exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 hPowNe)) (le_max_left _ _)
  · exact hMuFPowLe (hMuFLeOfSq h)
  · have hFLLe : f * L ≤ crossHeight := by
      have : (f * L) * L ≤ crossHeight * L := by
        calc (f * L) * L = f * L ^ 2 := by rw [sq L, mul_assoc]
          _ ≤ L * crossHeight := h
          _ = crossHeight * L := mul_comm _ _
      exact le_of_mul_le_mul_right this (zero_lt_iff.2 hL)
    have hStepVal : crossHeight ≠ 0 := fun h0 => by
      rw [h0] at hFLLe
      exact mul_ne_zero hFNe6 hL (le_antisymm hFLLe zero_le)
    rcases le_max_iff.1 (hCompBound hStepVal) with h' | h'
    · have h7 : (mu * f) ^ 7 * (L ^ 2) ^ 7 ≤ seventhBound * (L ^ 2) ^ 7 := by
        calc (mu * f) ^ 7 * (L ^ 2) ^ 7 = (mu * (f * L) * L) ^ 7 := by
              rw [← mul_pow]; congr 1; rw [sq L]; ac_rfl
          _ ≤ (L * (mu * crossHeight)) ^ 7 := by
              apply pow_le_pow_left₀ zero_le
              calc mu * (f * L) * L ≤ mu * crossHeight * L := by gcongr
                _ = L * (mu * crossHeight) := by ac_rfl
          _ ≤ H0 ^ 7 := pow_le_pow_left₀ zero_le h' 7
          _ ≤ seventhBound * (L ^ 2) ^ 7 * mu ^ 4 := hPairSumBound2
          _ ≤ seventhBound * (L ^ 2) ^ 7 := mul_le_of_le_one_right' (pow_le_one₀ zero_le hRatioLeOne8)
      exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 hPowNe)) (le_max_left _ _)
    · rcases le_max_iff.1 h' with h'' | h''
      · refine hMuFPowLe ?_
        have h3 : crossHeight * (mu * L) ≤ (Θ * L) * (mu * L) := by
          calc crossHeight * (mu * L) = L * (mu * crossHeight) := by ac_rfl
            _ ≤ (mu * G) ^ 2 := h''
            _ = (Θ * L) * (mu * L) := by rw [hG, sq           L]; ac_rfl
        have hLeTheta : crossHeight ≤ Θ * L :=
          le_of_mul_le_mul_right h3 (zero_lt_iff.2 (mul_ne_zero hMuNe11 hL))
        have hf : f ≤ Θ := le_of_mul_le_mul_right (hFLLe.trans hLeTheta) (zero_lt_iff.2 hL)
        exact hmf.trans hf
      · exfalso
        have h4 : (mu * f) ^ 2 * L ^ 2 < L * (mu * crossHeight) := by
          calc (mu * f) ^ 2 * L ^ 2 = (mu * f) * (L * (mu * (f * L))) := by
                rw [sq (mu * f), sq L]; ac_rfl
            _ ≤ (mu * f) * (L * (mu * crossHeight)) := by gcongr
            _ < 1 * (L * (mu * crossHeight)) := mul_lt_mul_of_pos_right hMuFLtOne
                (zero_lt_iff.2 (mul_ne_zero hL (mul_ne_zero hMuNe11 hStepVal)))
            _ = L * (mu * crossHeight) := one_mul _
        exact absurd (lt_of_le_of_lt h'' h4) (lt_irrefl _)

theorem step_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (hPathApprox6 : IsApproximateDerivation2 2 w δ) (frob : QuadraticCorrectionBounds w δ q) (hTwoValEq2 : w 2 ≠ 0)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0)
    (hs0 : b 0 + b 1 ≠ 0) (h13 : w (b 1) ≤ w (b 3)) (hc : w (b 0 + b 1) < w (b 1))
    {L Θ seventhBound : Γ} (hL : w (logDeriv2 D (b 1 / b 3)) = L) (hLamValNe : L ≠ 0)
    (hT : w (logDeriv2 D (b 0 / b 1)) < L)
    (h5 : w (b 1 * scaledPairSumHalfSymbol D δ b / lam D b) ^ 2 = Θ * w (b 1 / b 3))
    (hPairSumBound2 : w (hAConditions D δ q b) ^ 7 ≤ seventhBound * (L ^ 2) ^ 7 * w (b 1 / b 3) ^ 4)
    (N2 : w (b 1 / b 3) ^ 4 * w (hAConditions D δ q (swapPairs3 b)) ^ 7 ≤ seventhBound * (L ^ 2) ^ 7) :
    w ((b 0 + b 1) / b 3) ^ 7 ≤ max seventhBound (Θ ^ 7) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have hVal01Eq4 : w (b 0) = w (b 1) := valuation_sum_max_bound w hc
  have hSum23 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have p1 : 0 < w (b 1) := (Valuation.pos_iff w).2 h1
  have hW3Pos : 0 < w (b 3) := (Valuation.pos_iff w).2 h3
  have hRatio01One : w (b 0 / b 1) = 1 := by rw [map_div₀, hVal01Eq4, div_self p1.ne']
  have hRatioLeOne8 : w (b 1 / b 3) ≤ 1 := by rw [map_div₀, div_le_one₀ hW3Pos]; exact h13
  have hMuNe11 : w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero h1 h3)
  have hFNe6 : w ((b 0 + b 1) / b 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs0 h1)
  have hf1 : w ((b 0 + b 1) / b 1) < 1 := by rw [map_div₀, div_lt_one₀ p1]; exact hc
  have eB : (b 0 + b 1) / b 3 = b 1 / b 3 * ((b 0 + b 1) / b 1) := by field_simp
  have hRatioMul : w ((b 0 + b 1) / b 3) = w (b 1 / b 3) * w ((b 0 + b 1) / b 1) := by rw [eB, map_mul]
  have hLamNe13 : lam D b ≠ 0 := fun h => hLamValNe (by rw [← hL]; show w (lam D b) = 0; rw [h, map_zero])
  have hRewriteA : b 1 * scaledPairSumHalfSymbol D δ b = b 1 / b 3 * (b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3)) := by
    rw [mul_div_cancel₀ _ (div_ne_zero h1 h3)]
  have hRewriteB : b 1 * scaledPairSumHalfSymbol D δ b = b 1 * scaledPairSumHalfSymbol D δ b / lam D b * lam D b := by
    rw [div_mul_cancel₀ _ hLamNe13]
  have hG : (w (b 1 / b 3) * w (b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3))) ^ 2 =
      Θ * w (b 1 / b 3) * L ^ 2 := by
    rw [← map_mul, ← hRewriteA, hRewriteB, map_mul, mul_pow, h5]
    show Θ * w (b 1 / b 3) * w (logDeriv2 D (b 1 / b 3)) ^ 2 = _
    rw [hL]
  have hScaledEq4 : b 1 * scaledPairSumHalfSymbol D δ b = (b 0 + b 1) / b 3 * halfSymbol D δ (b 1 / b 3) ((b 0 + b 1) / b 3) := by
    unfold scaledPairSumHalfSymbol; field_simp
  have hB0 : (b 0 + b 1) / b 3 ≠ 0 := div_ne_zero hs0 h3
  have hRatioNe17 : -b 1 / b 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hSum01Div3Lt : w ((b 0 + b 1) / b 3) < 1 := by
    rw [hRatioMul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hRatioLeOne8) hf1
  have hOneAddSum01Unit : w (1 + (b 0 + b 1) / b 3) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 0 + b 1) / b 3) (by rw [map_one]; exact hSum01Div3Lt)).trans
      (map_one w)
  have hOneAddSum01Ne : 1 + (b 0 + b 1) / b 3 ≠ 0 := fun h => by
    rw [h, map_zero] at hOneAddSum01Unit; exact zero_ne_one hOneAddSum01Unit
  have hBlockNeg13_2 : logDeriv2 D (-b 1 / b 3) = logDeriv2 D (b 1 / b 3) := by rw [neg_div, square_max_pair_estimate]
  have hBlockNeg13Val : w (logDeriv2 D (-b 1 / b 3)) = L := by rw [hBlockNeg13_2, hL]
  have hAux5 := square_max_coordinate_estimate D δ q b (a0 := b 0) (a1 := b 1) (a3 := b 3) rfl rfl rfl hRatioNe17 hB0 hOneAddSum01Ne
  have hAux4 := error_power_estimate D hb hs0
  have hFrobBound2 : w (q (-b 1 / b 3) / (-b 1 / b 3) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      hRatioNe17)))]
    exact frob.bound _
  have hDomBound2 : w ((b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3)) ≤
      max (w (b 1 / b 3) * w ((b 0 + b 1) / b 1) * L) (w (b 1 / b 3) * w (logDeriv2 D (b 0 / b 1))) := by
    have e : (b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3) = (b 0 + b 1) / b 3 * logDeriv2 D (-b 1 / b 3) +
        b 1 / b 3 * (b 0 / b 1 * logDeriv2 D (b 0 / b 1)) := by rw [← hAux4]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [map_mul, hRatioMul, hBlockNeg13Val]
    · rw [map_mul, map_mul, hRatio01One, one_mul]
  have hHalfSymbolNe : w ((b 0 + b 1) / b 3 * halfSymbol D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2 ≤
      max ((w (b 1 / b 3) * w (b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3))) ^ 2)
        (w ((b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3)) ^ 2) := by
    refine sq_le_max_sq_of_le_max ?_
    have j := error_product_estimate D hPathApprox6 hTwoValEq2 (div_ne_zero h1 h3) hB0
    have e : (b 0 + b 1) / b 3 * halfSymbol D δ (-b 1 / b 3) ((b 0 + b 1) / b 3) =
        b 1 * scaledPairSumHalfSymbol D δ b + (b 0 + b 1) / b 3 * (halfSymbol D δ (-(b 1 / b 3)) ((b 0 + b 1) / b 3) -
          halfSymbol D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) := by rw [hScaledEq4, neg_div]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [← map_mul, ← hRewriteA]
    · rw [map_mul, map_mul]; exact mul_le_mul' le_rfl j
  have hProdBound17 : L * (w (b 1 / b 3) * w (logDeriv2 D (b 0 / b 1))) ≤
      max (w (hAConditions D δ q b))
        (max (w ((b 0 + b 1) / b 3 * halfSymbol D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2)
        (max (w ((b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3)) ^ 2)
        (max ((w (b 1 / b 3) * w ((b 0 + b 1) / b 1)) ^ 2 * L ^ 2)
          (w (b 1 / b 3) * w ((b 0 + b 1) / b 1) * L *
            w ((b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3)))))) := by
    have hX : L * (w (b 1 / b 3) * w (logDeriv2 D (b 0 / b 1))) =
        w (logDeriv2 D (-b 1 / b 3) * (b 1 / b 3 * (b 0 / b 1 * logDeriv2 D (b 0 / b 1)))) := by
      rw [map_mul, map_mul, map_mul, hRatio01One, one_mul, hBlockNeg13Val]
    rw [hX]
    refine valuation_error_bound w (E := hAConditions D δ q b * (1 + (b 0 + b 1) / b 3) ^ 2)
      (A1 := ((b 0 + b 1) / b 3 * halfSymbol D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2)
      (A2 := q (-b 1 / b 3) / (-b 1 / b 3) ^ 2 * ((b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3)) ^ 2)
      (quadTerm := q ((b 0 + b 1) / b 3) * logDeriv2 D (-b 1 / b 3) ^ 2)
      (crossTerm5 := (b 0 + b 1) / b 3 * logDeriv2 D (-b 1 / b 3) * ((b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3)))
      (extraTerm6 := 0) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [hAux5, ← hAux4]; ring
    · rw [map_mul, map_pow, hOneAddSum01Unit, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1 * w ((b 0 + b 1) / b 3 * logDeriv2 D ((b 0 + b 1) / b 3)) ^ 2 := mul_le_mul' hFrobBound2 le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, hBlockNeg13Val]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [hRatioMul]
    · rw [map_mul w ((b 0 + b 1) / b 3 * logDeriv2 D (-b 1 / b 3)),
        map_mul w ((b 0 + b 1) / b 3) (logDeriv2 D (-b 1 / b 3)), hRatioMul, hBlockNeg13Val]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    · rw [map_zero]; exact zero_le
  have hSumRatioNe : (b 2 + b 3) / b 1 ≠ 0 := by rw [hSum23]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have hNegRatioNe : -b 3 / b 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h3) h1
  have hSumDiv1Eq : w ((b 2 + b 3) / b 1) = w ((b 0 + b 1) / b 1) := by
    rw [hSum23, neg_div, Valuation.map_neg]
  have hOneAddSum23Unit : w (1 + (b 2 + b 3) / b 1) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 2 + b 3) / b 1)
      (by rw [map_one, hSumDiv1Eq]; exact hf1)).trans
      (map_one w)
  have hOneAddSum23Ne : 1 + (b 2 + b 3) / b 1 ≠ 0 := fun h => by
    rw [h, map_zero] at hOneAddSum23Unit; exact zero_ne_one hOneAddSum23Unit
  have hBlockNeg31 : logDeriv2 D (-b 3 / b 1) = -logDeriv2 D (b 1 / b 3) := by
    rw [neg_div, square_max_pair_estimate, estimates_imply_dimension_bound.local_difference_estimate D h3 h1,
      estimates_imply_dimension_bound.local_difference_estimate D h1 h3]
    ring
  have hBlockNeg31Val : w (logDeriv2 D (-b 3 / b 1)) = L := by rw [hBlockNeg31, Valuation.map_neg, hL]
  have E2 := square_max_coordinate_estimate D δ q (swapPairs3 b) (a0 := b 2) (a1 := b 3) (a3 := b 1) rfl rfl rfl hNegRatioNe
    hSumRatioNe hOneAddSum23Ne
  have hAux3 := error_height_estimate D hb hs0 hsum
  have hSumBlockValEq : w ((b 2 + b 3) / b 1 * logDeriv2 D ((b 2 + b 3) / b 1)) = w (logDeriv2 D (b 0 / b 1)) := by
    rw [hAux3, Valuation.map_neg, map_mul, hRatio01One, one_mul]
  have hQuotLe : w (q (-b 3 / b 1) / (-b 3 / b 1) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      hNegRatioNe)))]
    exact frob.bound _
  have hJ2 : w ((b 2 + b 3) / b 1 * halfSymbol D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ^ 2 ≤
      max (w (b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3)) ^ 2)
        (max (w (logDeriv2 D (b 0 / b 1)) ^ 2) ((w ((b 0 + b 1) / b 1) * L) ^ 2)) := by
    have j := error_approximation_estimate D hPathApprox6 hTwoValEq2 hb hs0 hsum
    rw [hSumBlockValEq, hSumDiv1Eq, hL] at j
    have j' : w ((b 2 + b 3) / b 1 * halfSymbol D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ≤
        max (w (b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3)))
          (max (w (logDeriv2 D (b 0 / b 1))) (w ((b 0 + b 1) / b 1) * L)) := by
      have e : (b 2 + b 3) / b 1 * halfSymbol D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) =
          b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3) + ((b 2 + b 3) / b 1 * halfSymbol D δ (-b 3 / b 1)
            ((b 2 + b 3) / b 1) - b 1 * scaledPairSumHalfSymbol D δ b / (b 1 / b 3)) := by ring
      rw [e]
      exact (w.map_add _ _).trans (max_le_max le_rfl j)
    refine (sq_le_max_sq_of_le_max j').trans (max_le_max le_rfl (sq_le_max_sq_of_le_max le_rfl))
  have hFLSqBound : w ((b 0 + b 1) / b 1) * L ^ 2 ≤
      max (w (hAConditions D δ q (swapPairs3 b))) (max (w ((b 2 + b 3) / b 1 * halfSymbol D δ (-b 3 / b 1)
        ((b 2 + b 3) / b 1)) ^ 2) (max (w (logDeriv2 D (b 0 / b 1)) ^ 2)
        (max (w ((b 0 + b 1) / b 1) ^ 2 * L ^ 2)
          (max (w ((b 0 + b 1) / b 1) * L * w (logDeriv2 D (b 0 / b 1)))
            (L * w (logDeriv2 D (b 0 / b 1))))))) := by
    have hX : w ((b 0 + b 1) / b 1) * L ^ 2 =
        w (-((b 2 + b 3) / b 1 * logDeriv2 D (-b 3 / b 1) ^ 2)) := by
      rw [Valuation.map_neg, map_mul, map_pow, hSumDiv1Eq, hBlockNeg31Val]
    rw [hX]
    refine valuation_error_bound w (E := hAConditions D δ q (swapPairs3 b) * (1 + (b 2 + b 3) / b 1) ^ 2)
      (A1 := ((b 2 + b 3) / b 1 * halfSymbol D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ^ 2)
      (A2 := q (-b 3 / b 1) / (-b 3 / b 1) ^ 2 * ((b 2 + b 3) / b 1 * logDeriv2 D ((b 2 + b 3) / b 1)) ^ 2)
      (quadTerm := q ((b 2 + b 3) / b 1) * logDeriv2 D (-b 3 / b 1) ^ 2)
      (crossTerm5 := (b 2 + b 3) / b 1 * logDeriv2 D (-b 3 / b 1) * ((b 2 + b 3) / b 1 * logDeriv2 D ((b 2 + b 3) / b 1)))
      (extraTerm6 := logDeriv2 D (-b 3 / b 1) * ((b 2 + b 3) / b 1 * logDeriv2 D ((b 2 + b 3) / b 1))) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [E2]; ring
    · rw [map_mul, map_pow, hOneAddSum23Unit, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow, hSumBlockValEq]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1 * w (logDeriv2 D (b 0 / b 1)) ^ 2 := mul_le_mul' hQuotLe le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, hBlockNeg31Val]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [hSumDiv1Eq]
    · rw [map_mul w ((b 2 + b 3) / b 1 * logDeriv2 D (-b 3 / b 1)),
        map_mul w ((b 2 + b 3) / b 1) (logDeriv2 D (-b 3 / b 1)), hSumDiv1Eq, hBlockNeg31Val, hSumBlockValEq]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_left _ _))))
    · rw [map_mul, hBlockNeg31Val, hSumBlockValEq]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_right _ _))))
  rw [hRatioMul]
  exact combine_step_and_height_bounds hLamValNe hFNe6 hf1 hT hRatioLeOne8 hMuNe11 hG hJ2 hFLSqBound hDomBound2 hHalfSymbolNe hProdBound17 hPairSumBound2 N2

theorem approximable_family_of_step_bound : LocalAndDirectionalHypotheses → ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), approximationTestSet D w δ q u L Θ → ∀ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], w (b 3) = maxCoordValuation w b →
      w ((b 0 + b 1) / b 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have hN := approximable_family_of_square_bound hG K F D u hu w δ q L Θ h
  obtain ⟨h2, hPathApprox6, frob, low, hNuEq10, hnn, hTailProps, hLamValNe, -, hRadiusEq9, -, -, -⟩ := h
  have hDerivedBound5 := (hN.2 b hb h3).2
  obtain ⟨π, hs⟩ : ∃ π : Perm (Fin 4), orderWithinPairs w u = u ∘ π :=
    ⟨_, estimates_imply_dimension_bound.valuation_swap_pairs_bound w u⟩
  have hsn : ∀ i, orderWithinPairs w u i ≠ 0 := fun i => by rw [hs]; exact hu.ne _
  have hDegreeLeOne3 := estimates_imply_dimension_bound.valuation_coordinate_product w u
  have hac : swapPairs3 (orderWithinPairs w u) = u ∘ ⇑(π * (swap 0 2 * swap 1 3 : Perm (Fin 4))) := by
    rw [estimates_imply_dimension_bound.swap_pairs_eq_comp_perm2, hs, Perm.coe_mul]; rfl
  have hSwapInv : swapPairs3 (swapPairs3 (orderWithinPairs w u)) = orderWithinPairs w u := by funext i; fin_cases i <;> rfl
  obtain ⟨σ, σ', hbEq16, hPermPrime, hVal01Eq3, h23, hLamNe14, hOrdPerm⟩ : ∃ σ σ' : Perm (Fin 4), b = u ∘ σ ∧
      swapPairs3 b = u ∘ σ' ∧ w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (lam D b) = L ∧
      ArithmeticCore.DiophantineExamples.pairValuationMax D w b = ArithmeticCore.DiophantineExamples.pairValuationMax D w u := by
    simp at hb
    rcases hb with rfl | rfl
    · exact ⟨π, _, hs, hac, hDegreeLeOne3.1, hDegreeLeOne3.2, hTailProps, estimates_imply_dimension_bound.swap_pairs_height_bound D w hu.ne⟩
    · refine ⟨_, π, hac, by rw [hSwapInv, hs], hDegreeLeOne3.2, hDegreeLeOne3.1, ?_, ?_⟩
      · rw [estimates_imply_dimension_bound.coordinate_approximation_bound D hsn, Valuation.map_neg, hTailProps]
      · rw [estimates_imply_dimension_bound.swap_pairs_coordinate_bound, estimates_imply_dimension_bound.swap_pairs_height_bound D w hu.ne]
  have hNorm : ArithmeticCore.DiophantineExamples.NondegenerateSolution D b := by rw [hbEq16]; exact estimates_imply_dimension_bound.local_height_estimate2 hu σ
  have hbNe30 : ∀ i, b i ≠ 0 := hNorm.ne
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by have := hNorm.eq; rwa [Fin.sum_univ_four] at this
  have h13 : w (b 1) ≤ w (b 3) := by rw [h3]; exact estimates_imply_dimension_bound.valuation_swap_pairs_max w b 1
  by_cases hc : w (b 0 + b 1) < w (b 1)
  swap
  · rw [if_neg hc] at hDerivedBound5
    have hle : w ((b 0 + b 1) / b 3) ≤ Θ := by
      rw [← hDerivedBound5, map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right ((w.map_add _ _).trans (max_le hVal01Eq3 le_rfl)) zero_le
    exact (pow_le_pow_left₀ zero_le hle 7).trans (le_max_right _ _)
  rw [if_pos hc] at hDerivedBound5
  have hbZeroNe := hbNe30 0; have valuation_second_log_deriv_diff_eq_one := hbNe30 1; have hSwapFix := hbNe30 2; have hSwap6 := hbNe30 3
  have hTwoNe16 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have hTwoValEq2 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hTwoNe16
  have hs0 : b 0 + b 1 ≠ 0 := hNorm.off 0 1 (by decide)
  have hR : ∀ σ : Perm (Fin 4), ArithmeticCore.DiophantineExamples.pairingGrowth D w δ (u ∘ σ) = ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 hPathApprox6 frob).2.1
  have hActiveB : AuxiliaryValuesBelowRadius D w δ q b := by rw [hbEq16]; exact estimates_imply_dimension_bound.coordinate_pair_bound hR low σ
  have hHeightEq2 : ArithmeticCore.DiophantineExamples.pairValuationSup D w b = ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
    rw [hbEq16]; exact estimates_imply_dimension_bound.coordinate_scale_bound D w u σ
  have hSizeEq4 : ArithmeticCore.DiophantineExamples.pairValuationSup D w (swapPairs3 b) = ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
    rw [hPermPrime]; exact estimates_imply_dimension_bound.coordinate_scale_bound D w u σ'
  have hMaxLt : ArithmeticCore.DiophantineExamples.pairValuationMax D w b < ArithmeticCore.DiophantineExamples.pairValuationSup D w b := by rw [hOrdPerm, hHeightEq2]; exact hnn
  have hVal01Eq4 : w (b 0) = w (b 1) := valuation_sum_max_bound w hc
  have hRatio01One : w (b 0 / b 1) = 1 := by
    rw [map_div₀, hVal01Eq4, div_self ((Valuation.ne_zero_iff w).2 valuation_second_log_deriv_diff_eq_one)]
  have hRatio10One2 : w (b 1 / b 0) = 1 := by
    rw [map_div₀, hVal01Eq4, div_self ((Valuation.ne_zero_iff w).2 valuation_second_log_deriv_diff_eq_one)]
  have hRatioLeOne8 : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 hSwap6)]; exact h13
  have hDegreeMul2 : orderWithinPairs w b = b := by
    unfold orderWithinPairs; simp [not_lt.2 hVal01Eq3, not_lt.2 h23]
  have hT : w (logDeriv2 D (b 0 / b 1)) < L := by
    have hTi := (hG.1.2.2.2.2.2 K F D b hNorm w δ q h2 hPathApprox6 frob hActiveB hMaxLt).1
    have hH := (approximable_family_of_power_bound hG K F D b hNorm w δ q h2 hPathApprox6 frob hActiveB hMaxLt).2.2.1
    rw [hH, hDegreeMul2, hLamNe14, estimates_imply_dimension_bound.valuation_bound_of_large_b w hVal01Eq3 h23 h3] at hTi
    have hpp : ArithmeticCore.DiophantineExamples.pp D w b 0 1 =
        w (b 0 / b 1 * (b 1 / b 3) ^ 2 * logDeriv2 D (b 0 / b 1) ^ 7) := by
      unfold ArithmeticCore.DiophantineExamples.pp
      rw [← h3, ← map_pow w (b 3) 2, ← map_div₀]
      congr 1
      field_simp
    have hlt : ArithmeticCore.DiophantineExamples.pp D w b 0 1 < w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) :=
      lt_of_le_of_lt (le_max_left _ _) hTi
    rw [hpp] at hlt
    simp only [map_mul, map_pow, hRatio01One, one_mul] at hlt
    by_contra hXLeSup
    rw [not_lt] at hXLeSup
    have hle : w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) ≤
        w (b 1 / b 3) ^ 2 * w (logDeriv2 D (b 0 / b 1)) ^ 7 := by
      calc w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) ≤ w (b 1 / b 3) ^ 2 * (1 * L ^ 7) := by
            gcongr
        _ = w (b 1 / b 3) ^ 2 * L ^ 7 := by rw [one_mul]
        _ ≤ w (b 1 / b 3) ^ 2 * w (logDeriv2 D (b 0 / b 1)) ^ 7 := by gcongr
    exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
  have hSum23 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have hSmallB : w (b 2) = w (b 3) := valuation_sum_max_bound w (a := b 2) (b := b 3)
    (by rw [hSum23, Valuation.map_neg]; exact lt_of_lt_of_le hc h13)
  have hRatio23 : w (b 2 / b 3) = 1 := by
    rw [map_div₀, hSmallB, div_self ((Valuation.ne_zero_iff w).2 hSwap6)]
  have hRatio32 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, hSmallB, div_self ((Valuation.ne_zero_iff w).2 hSwap6)]
  have exists_short_basis : LocalConfiguration D w b := ⟨hMaxLt, hc, lt_of_lt_of_le hc h13⟩
  have hControlled3 : LocalConfiguration D w (swapPairs3 b) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [estimates_imply_dimension_bound.swap_pairs_coordinate_bound, hSizeEq4, hOrdPerm]; exact hnn
    · show w (b 2 + b 3) < w (b 3)
      rw [hSum23, Valuation.map_neg]; exact lt_of_lt_of_le hc h13
    · show w (b 2 + b 3) < w (b 1)
      rw [hSum23, Valuation.map_neg]; exact hc
  have hK : w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u = (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := by
    rw [hRadiusEq9]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have hBoundBase : w ((∏ i, b i) ^ 2 * (hAConditions D δ q b / b 0) ^ 7 / b 0) ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := hNuEq10 σ (hAConditions D δ q b / b 0)
    rw [← hbEq16, hK] at n
    have n' : w ((∏ i, b i) ^ 2 * (hAConditions D δ q b / b 0) ^ 7 / b 0) ^ 7 ≤
        (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := n (Or.inl ⟨exists_short_basis, rfl⟩)
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have hBoundSwap : w ((b 2 * b 3 * b 0 * b 1) ^ 2 * (hAConditions D δ q (swapPairs3 b) / b 2) ^ 7 / b 2) ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := hNuEq10 σ' (hAConditions D δ q (swapPairs3 b) / swapPairs3 b 0)
    rw [← hPermPrime, hK] at n
    have n' := n (Or.inl ⟨hControlled3, rfl⟩)
    have hp : (∏ i, swapPairs3 b i) = b 2 * b 3 * b 0 * b 1 := by rw [Fin.prod_univ_four]; rfl
    unfold nu2 at n'
    rw [hp] at n'
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have hPairSumBound2 : w (hAConditions D δ q b) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 * w (b 1 / b 3) ^ 4 := by
    have hScaleEq35 : hAConditions D δ q b ^ 7 * ((b 1 / b 0) ^ 6 * (b 2 / b 3) ^ 2) =
        (∏ i, b i) ^ 2 * (hAConditions D δ q b / b 0) ^ 7 / b 0 * (b 1 / b 3) ^ 4 := by
      rw [Fin.prod_univ_four]; field_simp
    have := congrArg w hScaleEq35
    simp only [map_mul, map_pow, hRatio10One2, hRatio23, one_pow, mul_one] at this
    rw [this]; exact mul_le_mul' hBoundBase le_rfl
  have N2 : w (b 1 / b 3) ^ 4 * w (hAConditions D δ q (swapPairs3 b)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have hScaleEq35 : (b 1 / b 3) ^ 4 * hAConditions D δ q (swapPairs3 b) ^ 7 * ((b 0 / b 1) ^ 2 * (b 3 / b 2) ^ 6) =
        (b 2 * b 3 * b 0 * b 1) ^ 2 * (hAConditions D δ q (swapPairs3 b) / b 2) ^ 7 / b 2 := by
      field_simp
    have := congrArg w hScaleEq35
    simp only [map_mul, map_pow, hRatio01One, hRatio32, one_pow, mul_one] at this
    rw [this]; exact hBoundSwap
  exact step_height_estimate D hPathApprox6 frob hTwoValEq2 hbNe30 hsum hs0 h13 hc hLamNe14 hLamValNe hT hDerivedBound5 hPairSumBound2 N2

theorem valuation_vector_step_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ((orderWithinPairs w v 0 = v 0 ∧ orderWithinPairs w v 1 = v 1) ∨ (orderWithinPairs w v 0 = v 1 ∧ orderWithinPairs w v 1 = v 0)) ∧
    ((orderWithinPairs w v 2 = v 2 ∧ orderWithinPairs w v 3 = v 3) ∨ (orderWithinPairs w v 2 = v 3 ∧ orderWithinPairs w v 3 = v 2)) ∧
    w (orderWithinPairs w v 0) ≤ w (orderWithinPairs w v 1) ∧ w (orderWithinPairs w v 2) ≤ w (orderWithinPairs w v 3) := by
  unfold orderWithinPairs
  by_cases h1 : w (v 1) < w (v 0) <;> by_cases h3 : w (v 3) < w (v 2) <;>
    simp [h1, h3, Function.comp, Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact le_of_lt h3 | exact not_lt.1 h1 | exact not_lt.1 h3 |
      exact ⟨le_of_lt h1, le_of_lt h3⟩ | exact ⟨not_lt.1 h1, le_of_lt h3⟩ |
      exact ⟨le_of_lt h1, not_lt.1 h3⟩ | exact ⟨not_lt.1 h1, not_lt.1 h3⟩

theorem step_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hVal01Eq3 : w (s 0) ≤ w (s 1)) (hNonzero : ∀ i, s i ≠ 0)
    (hL : w (lam D s) ≠ 0) (hT : w (logDeriv2 D (s 0 / s 1)) ≤ w (s 1 / s 3) * w (lam D s)) :
    w (s 0 / s 1 * normalizedLogDerivRatio D s ^ 7) ≤ w (s 1 / s 3) ^ 7 := by
  have h1 : w (s 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (hNonzero 1)
  have hLamValNe : 0 < w (lam D s) := zero_lt_iff.2 hL
  have hr : w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hVal01Eq3 zero_le'
  have ht : w (normalizedLogDerivRatio D s) ≤ w (s 1 / s 3) := by
    unfold normalizedLogDerivRatio; rw [map_div₀]; exact div_le_of_le_mul₀ zero_le' zero_le' hT
  rw [map_mul, map_pow]
  calc w (s 0 / s 1) * w (normalizedLogDerivRatio D s) ^ 7 ≤ 1 * w (s 1 / s 3) ^ 7 :=
        mul_le_mul' hr (pow_le_pow_left₀ zero_le' ht 7)
    _ = w (s 1 / s 3) ^ 7 := one_mul _


theorem step_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {v : Fin 4 → F} (hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (v ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ v]; exact hWitness.eq
  ne i := hWitness.ne (σ i)
  off i j hij := hWitness.off (σ i) (σ j) (fun h => hij (σ.injective h))
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hWitness.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valuation_vector_height_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordValuation w (v ∘ σ) = maxCoordValuation w v := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem step_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  unfold logDeriv2
  by_cases hg : g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem step_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  have h : v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  rw [h, step_product_estimate, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg,
    mul_comm (v j) (v i)]

theorem step_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ σ) i j = pp D w v (σ i) (σ j) := by
  unfold pp
  rw [valuation_vector_height_bound]
  rfl

theorem step_max_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w (v ∘ σ) = ArithmeticCore.DiophantineExamples.pairValuationSup D w v := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  simp only [step_power_estimate]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem valuation_vector_error_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ∃ π : Perm (Fin 4), orderWithinPairs w v = v ∘ π ∧ ((π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0)) ∧
      ((π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)) := by
  unfold orderWithinPairs
  split_ifs
  · exact ⟨swap 0 1 * swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨swap 0 1 * 1, rfl, by decide, by decide⟩
  · exact ⟨1 * swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨1 * 1, rfl, by decide, by decide⟩


theorem step_error_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x * y) = logDeriv2 D x + logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem step_dimension_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x : F} (hx : x ≠ 0) : x * logDeriv2 D x = D x := by
  unfold logDeriv2
  exact mul_div_cancel₀ _ hx

theorem step_order_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hAdmissible88 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s)
    (h23 : w (s 2) = w (s 3)) :
    w (logDeriv2 D (s 0 / s 3)) ≤ max (w (logDeriv2 D (s 0 / s 1))) (w (logDeriv2 D (s 1 / s 3))) ∧
    w (logDeriv2 D (s 2 / s 3)) ≤ max (w (s 0 / s 3) * w (logDeriv2 D (s 0 / s 3)))
      (w (s 1 / s 3) * w (logDeriv2 D (s 1 / s 3))) := by
  have h0 := hAdmissible88.ne 0
  have h1 := hAdmissible88.ne 1
  have h3 := hAdmissible88.ne 3
  have ha0 : s 0 / s 3 ≠ 0 := div_ne_zero h0 h3
  have hRatioNe16 : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  refine ⟨?_, ?_⟩
  · have hab : s 0 / s 3 = (s 0 / s 1) * (s 1 / s 3) := by
      field_simp
    rw [hab, step_error_estimate D (div_ne_zero h0 h1) (div_ne_zero h1 h3)]
    exact Valuation.map_add _ _ _
  · have hc : s 2 / s 3 = -1 - s 0 / s 3 - s 1 / s 3 := by
      have := hAdmissible88.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    have hValThreeNe : w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 h3
    have hwc : w (s 2 / s 3) = 1 := by
      rw [map_div₀, h23, div_self hValThreeNe]
    have hDSum : D (s 2 / s 3) = -(D (s 0 / s 3) + D (s 1 / s 3)) := by
      rw [hc, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
      ring
    have hom : logDeriv2 D (s 2 / s 3) = D (s 2 / s 3) / (s 2 / s 3) := rfl
    rw [hom, map_div₀, hwc, div_one, hDSum, Valuation.map_neg,
      ← step_dimension_estimate D ha0, ← step_dimension_estimate D hRatioNe16]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul]

theorem step_approximation_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem pow_seven_le_max_of_le_max {x y z : Γ} (h : x ≤ max y z) : x ^ 7 ≤ max (y ^ 7) (z ^ 7) := by
  rcases le_max_iff.1 h with h | h
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_left _ _)
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)

theorem pow_seven_le_self_of_le_one {a : Γ} (ha : a ≤ 1) : a ^ 7 ≤ a := by
  calc a ^ 7 = a * a ^ 6 := pow_succ' a 6
    _ ≤ a * 1 := mul_le_mul' le_rfl (pow_le_one' ha 6)
    _ = a := mul_one a

theorem small_step_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hAdmissible88 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1) (hVal01Eq3 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = maxCoordValuation w s) (h3s : w (s 3) = maxCoordValuation w s) :
    pairMaxRatio w s = w (s 1 / s 3) ∧ pp D w s 1 3 = w (s 1 / s 3) * w (lam D s) ^ 7 ∧
    pp D w s 0 1 = w (s 0 / s 3) * w (s 1 / s 3) * w (logDeriv2 D (s 0 / s 1)) ^ 7 ∧
    ArithmeticCore.DiophantineExamples.pairValuationSup D w s ≤ max (w (s 1 / s 3) * w (lam D s) ^ 7) (w (s 0 / s 3) * w (logDeriv2 D (s 0 / s 1)) ^ 7) :=
      by
  have hNonzero := hAdmissible88.ne
  have hle : ∀ i, w (s i) ≤ maxCoordValuation w s := fun i =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ i)
  have hN : 0 < maxCoordValuation w s := by rw [← h3s]; exact (Valuation.pos_iff w).2 (hNonzero 3)
  have hNuNe6 : maxCoordValuation w s ≠ 0 := ne_of_gt hN
  have hr : ∀ i, w (s i / s 3) = w (s i) / maxCoordValuation w s := fun i => by rw [map_div₀, h3s]
  have hom : ∀ i j, logDeriv2 D (s i / s j) = logDeriv2 D (s i) - logDeriv2 D (s j) := fun i j =>
    step_approximation_estimate D (hNonzero i) (hNonzero j)
  have hpp : ∀ i j, pp D w s i j =
      w (s i / s 3) * w (s j / s 3) * w (logDeriv2 D (s i) - logDeriv2 D (s j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hr, hr, ← hom, map_mul, map_mul, map_pow, div_mul_div_comm, div_mul_eq_mul_div, sq]
  have hRatio23One2 : w (s 2 / s 3) = 1 := by rw [hr, h2s, div_self hNuNe6]
  have hRatio33One : w (s 3 / s 3) = 1 := by rw [hr, h3s, div_self hNuNe6]
  have hμ : w (s 1 / s 3) ≤ 1 := by
    rw [hr, div_le_one₀ hN]
    exact hle 1
  have hab4 : w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [hr, hr, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hVal01Eq3 le_rfl
  have hα : w (s 0 / s 3) ≤ 1 := le_trans hab4 hμ
  have hDegreeEq22 : pairMaxRatio w s = w (s 1 / s 3) := by
    unfold pairMaxRatio
    rw [max_eq_right hVal01Eq3, h2s, h3s, max_self, min_eq_left (hle 1), hr]
  refine ⟨hDegreeEq22, ?_, ?_, ?_⟩
  · rw [hpp, hRatio33One, mul_one, ← hom]; rfl
  · rw [hpp, ← hom]
  · obtain ⟨hP, hC⟩ := step_order_estimate D w s hAdmissible88 (h2s.trans h3s.symm)
    simp only [hom] at hP hC
    set α := w (s 0 / s 3) with hAlphaEq2
    set μ := w (s 1 / s 3) with hMuDef
    set T := w (logDeriv2 D (s 0) - logDeriv2 D (s 1)) with hTDef
    set L := w (logDeriv2 D (s 1) - logDeriv2 D (s 3)) with hLDef
    set P := w (logDeriv2 D (s 0) - logDeriv2 D (s 3)) with hPEq
    set C := w (logDeriv2 D (s 2) - logDeriv2 D (s 3)) with hCEq
    have hLamNe14 : w (lam D s) = L := by unfold lam; rw [hom]
    have hStepVal : w (logDeriv2 D (s 0 / s 1)) = T := by rw [hom]
    rw [hLamNe14, hStepVal]
    set B := max (μ * L ^ 7) (α * T ^ 7) with hB
    have hαx : ∀ x, x ≤ max T L → α * x ^ 7 ≤ B := by
      intro x hx
      rcases le_max_iff.1 hx with h | h
      · exact le_trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) (le_max_right _ _)
      · exact le_trans (mul_le_mul' hab4 (pow_le_pow_left₀ zero_le h 7)) (le_max_left _ _)
    have hC' : C ≤ max (α * T) (μ * L) := by
      refine le_trans hC (max_le ?_ (le_max_right _ _))
      rcases le_max_iff.1 hP with h | h
      · exact le_trans (mul_le_mul' le_rfl h) (le_max_left _ _)
      · exact le_trans (mul_le_mul' hab4 h) (le_max_right _ _)
    have hKey18 : α * T ≤ T := mul_le_of_le_one_left' hα
    have hMuLLe : μ * L ≤ L := mul_le_of_le_one_left' hμ
    have hCLeMax : C ≤ max T L := le_trans hC' (max_le_max hKey18 hMuLLe)
    have hDiffLe : w (logDeriv2 D (s 0) - logDeriv2 D (s 2)) ≤ max T L := by
      have : logDeriv2 D (s 0) - logDeriv2 D (s 2) = (logDeriv2 D (s 0) - logDeriv2 D (s 3)) - (logDeriv2 D (s 2) - logDeriv2 D (s 3)) := by
        ring
      rw [this]; exact le_trans (w.map_sub _ _) (max_le hP hCLeMax)
    have h12 : w (logDeriv2 D (s 1) - logDeriv2 D (s 2)) ≤ max L (α * T) := by
      have : logDeriv2 D (s 1) - logDeriv2 D (s 2) = (logDeriv2 D (s 1) - logDeriv2 D (s 3)) - (logDeriv2 D (s 2) - logDeriv2 D (s 3)) := by
        ring
      rw [this]
      refine le_trans (w.map_sub _ _) (max_le (le_max_left _ _) (le_trans hC' ?_))
      exact max_le (le_max_right _ _) (le_trans hMuLLe (le_max_left _ _))
    have hMuTLe : α * μ * T ^ 7 ≤ B := by
      rw [mul_right_comm]
      exact le_trans (mul_le_of_le_one_right' hμ) (le_max_right _ _)
    have hPLe : α * 1 * P ^ 7 ≤ B := by rw [mul_one]; exact hαx P hP
    have hDiffPowLe : α * 1 * w (logDeriv2 D (s 0) - logDeriv2 D (s 2)) ^ 7 ≤ B := by rw [mul_one]; exact hαx _ hDiffLe
    have hRatioNe18 : μ * 1 * L ^ 7 ≤ B := by rw [mul_one]; exact le_max_left _ _
    have hCLe : 1 * 1 * C ^ 7 ≤ B := by
      rw [one_mul, one_mul]
      refine le_trans (pow_seven_le_max_of_le_max hC') (max_le ?_ ?_)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (pow_seven_le_self_of_le_one hα) le_rfl) (le_max_right _ _)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (pow_seven_le_self_of_le_one hμ) le_rfl) (le_max_left _ _)
    have hMuDiffLe : μ * 1 * w (logDeriv2 D (s 1) - logDeriv2 D (s 2)) ^ 7 ≤ B := by
      rw [mul_one]
      refine le_trans (mul_le_mul' le_rfl (pow_seven_le_max_of_le_max h12)) ?_
      rcases max_cases (L ^ 7) ((α * T) ^ 7) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact le_max_left _ _
      · rw [mul_pow]
        refine le_trans (mul_le_of_le_one_left' hμ) ?_
        exact le_trans (mul_le_mul' (pow_seven_le_self_of_le_one hα) le_rfl) (le_max_right _ _)
    have hsym : ∀ i j, pp D w s j i = pp D w s i j := by
      intro i j; rw [hpp, hpp, mul_comm (w (s j / s 3)), Valuation.map_sub_swap]
    have hdiag : ∀ i, pp D w s i i ≤ B := by
      intro i; rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le
    have hPair01Bound2 : pp D w s 0 1 ≤ B := by rw [hpp]; exact hMuTLe
    have hPair02Bound : pp D w s 0 2 ≤ B := by rw [hpp, hRatio23One2]; exact hDiffPowLe
    have hPair03Bound : pp D w s 0 3 ≤ B := by rw [hpp, hRatio33One]; exact hPLe
    have hPairOneTwo : pp D w s 1 2 ≤ B := by rw [hpp, hRatio23One2]; exact hMuDiffLe
    have hPair13Le : pp D w s 1 3 ≤ B := by rw [hpp, hRatio33One]; exact hRatioNe18
    have hPairTwoThree3 : pp D w s 2 3 ≤ B := by rw [hpp, hRatio23One2, hRatio33One]; exact hCLe
    unfold ArithmeticCore.DiophantineExamples.pairValuationSup
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨i, j⟩ := c
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | exact hPair01Bound2 | exact hPair02Bound | exact hPair03Bound | exact hPairOneTwo | exact hPair13Le | exact hPairTwoThree3
      | (rw [hsym]; first | exact hPair01Bound2 | exact hPair02Bound | exact hPair03Bound | exact hPairOneTwo | exact hPair13Le | exact hPairTwoThree3)

theorem small_step_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hAdmissible88 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1) (hVal01Eq3 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = maxCoordValuation w s) (h3s : w (s 3) = maxCoordValuation w s)
    (hnn : ArithmeticCore.DiophantineExamples.pairValuationMax D w s < pairMaxRatio w s ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D w s) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w s = w (s 1 / s 3) * w (lam D s) ^ 7 ∧ pairMaxRatio w s = w (s 1 / s 3) ∧ w (s 0 / s 3) * w
      (logDeriv2 D (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7 := by
  obtain ⟨hDegreeEq22, h13, hPairBound23, hep⟩ :=
    small_step_coordinate_bound D w s hAdmissible88 h2 hVal01Eq3 h2s h3s
  set μ := w (s 1 / s 3) with hμ
  have hμ1 : μ ≤ 1 := by
    rw [hμ, map_div₀, h3s]
    have hpos : 0 < maxCoordValuation w s := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hAdmissible88.ne 1))
      (Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1))
    rw [div_le_one₀ hpos]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have hLamBound7 : μ * w (lam D s) ^ 7 ≤ ArithmeticCore.DiophantineExamples.pairValuationSup D w s := by
    rw [← h13]; unfold ArithmeticCore.DiophantineExamples.pairValuationSup
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w s c.1 c.2)
      (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4)))
  have hPairLeOuter : w (s 0 / s 3) * μ * w (logDeriv2 D (s 0 / s 1)) ^ 7 ≤ ArithmeticCore.DiophantineExamples.pairValuationMax D w s := by
    rw [← hPairBound23]; unfold ArithmeticCore.DiophantineExamples.pairValuationMax; exact le_max_left _ _
  have hab : w (s 0 / s 3) * w (logDeriv2 D (s 0 / s 1)) ^ 7 ≤ μ * w (lam D s) ^ 7 := by
    by_contra hnlt
    have hlt := lt_of_not_ge hnlt
    have hHeightLe : ArithmeticCore.DiophantineExamples.pairValuationSup D w s ≤ w (s 0 / s 3) * w (logDeriv2 D (s 0 / s 1)) ^ 7 :=
      le_trans hep (max_le hlt.le le_rfl)
    have hc : pairMaxRatio w s ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D w s ≤ ArithmeticCore.DiophantineExamples.pairValuationMax D w s := by
      rw [hDegreeEq22]
      calc μ ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D w s = μ * (μ * ArithmeticCore.DiophantineExamples.pairValuationSup D w s) := by rw [pow_two, mul_assoc]
        _ ≤ 1 * (μ * ArithmeticCore.DiophantineExamples.pairValuationSup D w s) := mul_le_mul_left hμ1 _
        _ = μ * ArithmeticCore.DiophantineExamples.pairValuationSup D w s := one_mul _
        _ ≤ μ * (w (s 0 / s 3) * w (logDeriv2 D (s 0 / s 1)) ^ 7) := mul_le_mul_right               hHeightLe _
        _ = w (s 0 / s 3) * μ * w (logDeriv2 D (s 0 / s 1)) ^ 7 := by
          rw [← mul_assoc, mul_comm μ]
        _ ≤ ArithmeticCore.DiophantineExamples.pairValuationMax D w s := hPairLeOuter
    exact absurd hnn (not_lt.2 hc)
  refine ⟨le_antisymm (le_trans hep (max_le le_rfl hab)) hLamBound7, hDegreeEq22, hab⟩

theorem small_step_height_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (hAdmissible88 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1)
    (hVal01Eq3 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < maxCoordValuation w s)
    (h2s : w (s 2) = maxCoordValuation w s) (h3s : w (s 3) = maxCoordValuation w s)
    (hControlled10 : ¬ LocalConfiguration D w s) (hz : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s = ArithmeticCore.DiophantineExamples.localValuationBound D w δ s)
    (hRadiusEq9 : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s = (pairMaxRatio w s * ArithmeticCore.DiophantineExamples.pairValuationSup D w s) ^ 14) (hDegreeEq22 : pairMaxRatio w s = w (s 1 / s 3))
    (hep : ArithmeticCore.DiophantineExamples.pairValuationSup D w s = w (s 1 / s 3) * w (lam D s) ^ 7) (hL : w (lam D s) ≠ 0) :
    w (s 0 / s 3) * w (halfSymbol D δ (s 3 / s 1) (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7 := by
  have hNonzero := hAdmissible88.ne
  have hValNe31 : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hNonzero i)
  have hA : maxCoordValuation w s ≠ 0 := by rw [← h3s]; exact hValNe31 3
  have hMaxPos2 : 0 < maxCoordValuation w s := zero_lt_iff.2 hA
  have hμ : w (s 1 / s 3) ≠ 0 := by rw [map_div₀]; exact div_ne_zero (hValNe31 1) (hValNe31 3)
  have hKeyVal : pairMaxRatio w s * ArithmeticCore.DiophantineExamples.pairValuationSup D w s ≠ 0 := by
    rw [hDegreeEq22, hep]; exact mul_ne_zero hμ (mul_ne_zero hμ (pow_ne_zero _ hL))
  have hz' : (pairMaxRatio w s * ArithmeticCore.DiophantineExamples.pairValuationSup D w s) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ s ^ 8 ≤
      (pairMaxRatio w s * ArithmeticCore.DiophantineExamples.pairValuationSup D w s) ^ 6 * (pairMaxRatio w s * ArithmeticCore.DiophantineExamples.pairValuationSup D w s) ^ 8 := by
    rw [← pow_add, ← hRadiusEq9, hz]
    unfold ArithmeticCore.DiophantineExamples.localValuationBound
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hzLe := (mul_le_mul_iff_right₀ (zero_lt_iff.2 (pow_ne_zero 6 hKeyVal))).1 hz'
  have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ s ≤ pairMaxRatio w s * ArithmeticCore.DiophantineExamples.pairValuationSup D w s :=
    (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 hzLe
  have h0 : w (s 0) ≠ maxCoordValuation w s :=
    ne_of_lt (lt_of_le_of_lt hVal01Eq3 h1)
  have e0 : swapPairs3 s 0 = s 2 := rfl
  have e1 : swapPairs3 s 1 = s 3 := rfl
  have e2 : swapPairs3 s 2 = s 0 := rfl
  have hValFactor : swapPairs3 s 3 = s 1 := rfl
  have hle : ∀ j, w (s j) ≤ maxCoordValuation w s := fun j =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ j)
  have hnA : maxCoordValuation w (swapPairs3 s) = maxCoordValuation w s := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (congrArg w e0).le.trans (hle 2)
      · exact (congrArg w e1).le.trans (hle 3)
      · exact (congrArg w e2).le.trans (hle 0)
      · exact (congrArg w hValFactor).le.trans (hle 1)
    · rw [← h3s, ← e1]
      exact Finset.le_sup (f := fun i => w (swapPairs3 s i)) (Finset.mem_univ 1)
  unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize at hjs
  rw [if_neg hControlled10, if_neg h0] at hjs
  unfold normalizedRankWeight at hjs
  rw [hnA, hDegreeEq22, hep, Fin.prod_univ_four, e0, e1, e2, hValFactor] at hjs
  have h4 : maxCoordValuation w s ^ 4 = w (s 2 * s 3 ^ 3) := by
    rw [map_mul, map_pow, h2s, h3s, ← pow_succ']
  rw [h4, ← map_div₀] at hjs
  have hF : s 2 * s 3 * s 0 * s 1 * halfSymbol D δ (s 3 / s 1) (s 0 / s 1) ^ 7 / (s 2 * s 3 ^ 3) =
      s 0 / s 3 * halfSymbol D δ (s 3 / s 1) (s 0 / s 1) ^ 7 * (s 1 / s 3) := by
    have := hNonzero 2
    have := hNonzero 3
    field_simp
  rw [hF, map_mul, ← mul_assoc, mul_right_comm (w (s 1 / s 3)) (w (s 1 / s 3))] at hjs
  have hfin := (mul_le_mul_iff_left₀ (zero_lt_iff.2 hμ)).1 hjs
  rw [map_mul, map_pow] at hfin
  exact hfin

theorem valuation_delta_max_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) :
    (∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b)) ∧
    ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have := hap.add a b
    simpa only [Nat.cast_ofNat] using this
  · have := hap.mul a b
    simpa only [Nat.cast_ofNat] using this

theorem valuation_delta_ratio_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  obtain ⟨hAdd, hmul⟩ := valuation_delta_max_bound hap
  have h0 : δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simpa using this
  have hm : w (δ (-1)) ≤ w 2 := by
    have := hAdd 1 (-1)
    rw [add_neg_cancel, h0, w.map_neg 1, max_self, w.map_one, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact Valuation.map_sub_le _ (by rwa [Valuation.map_neg]) h1
  exact ⟨h0, h1, hm⟩

theorem valuation_delta_square_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) {g : F} (hg : g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (-g) / (-g) = δ g / g + e := by
  obtain ⟨-, -, hm⟩ := valuation_delta_ratio_bound hap
  have hY := (valuation_delta_max_bound hap).2 (-1) g
  rw [w.map_neg 1, w.map_one, one_mul, neg_one_mul] at hY
  refine ⟨-(δ (-g) + δ g) / g, ?_, by field_simp; ring⟩
  have key : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have e : δ (-g) + δ g = (δ (-g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by ring
    rw [e]
    refine Valuation.map_add_le _ hY ?_
    rw [map_mul, mul_comm (w 2)]
    exact mul_le_mul' le_rfl hm
  rw [map_div₀, Valuation.map_neg]
  exact div_le_of_le_mul₀ zero_le' zero_le' key

theorem valuation_delta_power_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) {g : F} (hg : g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (1 / g) / (1 / g) = -(δ g / g) + e := by
  obtain ⟨-, h1, -⟩ := valuation_delta_ratio_bound hap
  have hY := (valuation_delta_max_bound hap).2 g (1 / g)
  have hg1 : g * (1 / g) = 1 := mul_one_div_cancel hg
  have hw1 : w g * w (1 / g) = 1 := by rw [← map_mul, hg1, map_one]
  rw [hw1, mul_one, hg1] at hY
  refine ⟨δ (1 / g) / (1 / g) + δ g / g, ?_, by ring⟩
  have e : δ (1 / g) / (1 / g) + δ g / g = δ 1 - (δ 1 - g * δ (1 / g) - 1 / g * δ g) := by
    rw [div_div_eq_mul_div, div_one]; ring
  rw [e]
  exact Valuation.map_sub_le _ h1 hY

theorem valuation_delta_error_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (a * b) / (a * b) = δ a / a + δ b / b + e := by
  have hY := (valuation_delta_max_bound hap).2 a b
  refine ⟨(δ (a * b) - a * δ b - b * δ a) / (a * b), ?_, by field_simp; ring⟩
  rw [map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le' zero_le' hY

theorem delta_square_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logDeriv2 D (a * b) = logDeriv2 D a + logDeriv2 D b := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem delta_seventh_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) :
    logDeriv2 D (-g) = logDeriv2 D g ∧ logDeriv2 D (1 / g) = -logDeriv2 D g := by
  refine ⟨by unfold logDeriv2; rw [D.map_neg, neg_div_neg_eq], ?_⟩
  have h := delta_square_estimate D hg (one_div_ne_zero hg)
  rw [mul_one_div_cancel hg] at h
  have h1 : logDeriv2 D 1 = 0 := by unfold logDeriv2; rw [D.map_one_eq_zero, zero_div]
  rw [h1] at h
  linear_combination -h

theorem delta_error_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a b : F) :
    symbol D δ a b = δ a / a * logDeriv2 D b - δ b / b * logDeriv2 D a := by
  unfold symbol logDeriv2
  ring


theorem delta_step_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (halfSymbol D δ (-g) (-h) + halfSymbol D δ (1 / g) (h / g)) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D h)) ∧
    w (halfSymbol D δ (-g) h - halfSymbol D δ g h) ≤ w (logDeriv2 D h) := by
  have hDivTwo : ∀ (x : F) (M : Γ), w x ≤ w 2 * M → w (x / 2) ≤ M := by
    intro x M hx
    rw [map_div₀]
    exact div_le_of_le_mul₀ zero_le' zero_le' (by rwa [mul_comm] at hx)
  have hMulTwo : ∀ (e x : F) (M : Γ), w e ≤ w 2 → w x ≤ M → w (e * x) ≤ w 2 * M := by
    intro e x M he hx
    rw [map_mul]
    exact mul_le_mul' he hx
  obtain ⟨e1, he1, hLamEq11⟩ := valuation_delta_square_bound hap hg
  obtain ⟨e2, hE2Bound, hLamNe15⟩ := valuation_delta_square_bound hap hh
  obtain ⟨hValFactor, hErrG, hLogG⟩ := valuation_delta_power_bound hap hg
  obtain ⟨hScaledEq8, hEpsT, hLogBound⟩ := valuation_delta_error_bound hap hh (one_div_ne_zero hg)
  obtain ⟨hDeltaG, hDeltaGAux⟩ := delta_seventh_power_estimate D hg
  obtain ⟨hDeltaH, -⟩ := delta_seventh_power_estimate D hh
  have hDeltaSq2 := delta_square_estimate D hh (one_div_ne_zero hg)
  have hGLeMax : w (logDeriv2 D g) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D h)) := le_max_left _ _
  have hHLeMax : w (logDeriv2 D h) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D h)) := le_max_right _ _
  constructor
  · unfold halfSymbol
    rw [← add_div]
    apply hDivTwo
    have key : symbol D δ (-g) (-h) + symbol D δ (1 / g) (h / g) =
        e1 * logDeriv2 D h - e2 * logDeriv2 D g + hValFactor * logDeriv2 D h + hScaledEq8 * logDeriv2 D g := by
      rw [div_eq_mul_one_div h g, delta_error_estimate, delta_error_estimate,
        hLamEq11, hLamNe15, hLogBound, hLogG, hDeltaSq2, hDeltaGAux, hDeltaG, hDeltaH]
      ring
    rw [key]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · exact hMulTwo _ _ _ he1 hHLeMax
    · exact hMulTwo _ _ _ hE2Bound hGLeMax
    · exact hMulTwo _ _ _ hErrG hHLeMax
    · exact hMulTwo _ _ _ hEpsT hGLeMax
  · unfold halfSymbol
    rw [← sub_div]
    apply hDivTwo
    have key : symbol D δ (-g) h - symbol D δ g h = e1 * logDeriv2 D h := by
      rw [delta_error_estimate, delta_error_estimate, hLamEq11, hDeltaG]
      ring
    rw [key]
    exact hMulTwo _ _ _ he1 le_rfl

theorem lt_of_pow_seven_lt_pow_seven {a b : Γ} (h : a ^ 7 < b ^ 7) : a < b := by
  by_contra hc
  exact absurd h (not_lt.2 (pow_le_pow_left₀ zero_le (not_lt.1 hc) 7))

theorem bound_of_alpha_le_mu_lt_one {α μ L T J x : Γ} (hab4 : α ≤ μ) (hμ : μ < 1) (hL : L ≠ 0)
    (hT : μ * L < T) (hB : α * T ^ 7 ≤ μ * L ^ 7) (hIndexJ : α * J ^ 7 ≤ μ * L ^ 7)
    (hx : x ≤ J ∨ x ≤ T ∨ x ≤ L) : α * x ^ 2 < L * T := by
  have hLamValNe : 0 < L := zero_lt_iff.2 hL
  have hα1 : α < 1 := lt_of_le_of_lt hab4 hμ
  have hAlphaL : α * L < T := lt_of_le_of_lt (mul_le_mul_left hab4 L) hT
  have hStepVal : 0 < T := lt_of_le_of_lt zero_le hT
  have hAlphaLSq : α * L ^ 2 < L * T := by
    calc α * L ^ 2 = (α * L) * L := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T * L := mul_lt_mul_of_pos_right hAlphaL hLamValNe
      _ = L * T := mul_comm _ _
  have hAlphaTSq : α * T ^ 2 < L * T := by
    have hKey18 : α * T < L := by
      apply lt_of_pow_seven_lt_pow_seven
      have hAlphaMuLt : α ^ 6 * μ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le hα1.le)) hμ
      calc (α * T) ^ 7 = α ^ 6 * (α * T ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ α ^ 6 * (μ * L ^ 7) := mul_le_mul_right hB _
        _ = (α ^ 6 * μ) * L ^ 7 := (mul_assoc _ _ _).symm
        _ < L ^ 7 := mul_lt_of_lt_one_left (pow_pos hLamValNe 7) hAlphaMuLt
    calc α * T ^ 2 = (α * T) * T := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < L * T := mul_lt_mul_of_pos_right hKey18 hStepVal
  have hAlphaJSq : α * J ^ 2 < L * T := by
    apply lt_of_pow_seven_lt_pow_seven
    have hMuLLe : (μ * L) ^ 7 < T ^ 7 := pow_lt_pow_left₀ hT zero_le (by norm_num)
    have h5 : α ^ 5 * μ ^ 2 ≤ μ ^ 7 := by
      calc α ^ 5 * μ ^ 2 ≤ μ ^ 5 * μ ^ 2 :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le hab4 5) _
        _ = μ ^ 7 := (pow_add _ _ _).symm
    calc (α * J ^ 2) ^ 7 = α ^ 5 * (α * J ^ 7) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ α ^ 5 * (μ * L ^ 7) ^ 2 := mul_le_mul_right (pow_le_pow_left₀ zero_le hIndexJ 2) _
      _ = (α ^ 5 * μ ^ 2) * L ^ 14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ μ ^ 7 * L ^ 14 := mul_le_mul_left h5 _
      _ = (μ * L) ^ 7 * L ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T ^ 7 * L ^ 7 := mul_lt_mul_of_pos_right hMuLLe (pow_pos hLamValNe 7)
      _ = (L * T) ^ 7 := by rw [mul_pow, mul_comm]
  have mono : ∀ y, x ≤ y → α * y ^ 2 < L * T → α * x ^ 2 < L * T := fun y hy h =>
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left₀ zero_le hy 2) _) h
  rcases hx with h | h | h
  · exact mono _ h hAlphaJSq
  · exact mono _ h hAlphaTSq
  · exact mono _ h hAlphaLSq


theorem small_mu_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q)
    (s : Fin 4 → F) (hAdmissible88 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1) (hVal01Eq3 : w (s 0) ≤ w (s 1))
      (h1 : w (s 1) < maxCoordValuation w s)
    (h2s : w (s 2) = maxCoordValuation w s) (h3s : w (s 3) = maxCoordValuation w s)
    (hT : w (s 1 / s 3) * w (lam D s) < w (logDeriv2 D (s 0 / s 1)))
    (hB : w (s 0 / s 3) * w (logDeriv2 D (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7)
    (hIndexJ : w (s 0 / s 3) * w (halfSymbol D δ (s 3 / s 1) (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7)
      :
    w (s 0 / s 3 * auxiliaryExpression D δ q (s ∘ swap 0 2)) < w (lam D s) * w (logDeriv2 D (s 0 / s 1)) := by
  have hNonzero := hAdmissible88.ne
  set a := s 0 / s 3 with haDef
  set b := s 1 / s 3 with hbDef2
  have ha0 : a ≠ 0 := div_ne_zero (hNonzero 0) (hNonzero 3)
  have hRatioNe16 : b ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hLamNe14 : lam D s = logDeriv2 D b := rfl
  have hom : ∀ x : F, logDeriv2 D (-x) = logDeriv2 D x := fun x => by
    unfold logDeriv2; rw [map_neg, neg_div_neg_eq]
  have hSwapTriple : auxiliaryExpression D δ q (s ∘ swap 0 2) = quadraticSymbol D δ q (-b) (-a) := by
    unfold auxiliaryExpression
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div, haDef, hbDef2]
  have h3 : w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (hNonzero 3)
  have hab4 : w a ≤ w b := by
    rw [haDef, hbDef2, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left hVal01Eq3 _
  have hμ : w b < 1 := by
    rw [hbDef2, map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le h1)).2 h1
  have hα0 : w a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have hBlockPos : 0 < w (logDeriv2 D (s 0 / s 1)) := lt_of_le_of_lt zero_le hT
  have hL : w (lam D s) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at hB
    have := le_antisymm hB zero_le
    rcases mul_eq_zero.1 this with h | h
    · exact hα0 h
    · exact hBlockPos.ne' (pow_eq_zero_iff (by norm_num) |>.1 h)
  rw [hLamNe14] at hL hT hB hIndexJ ⊢
  have hsq := fun x => @bound_of_alpha_le_mu_lt_one (w a) (w b) (w (logDeriv2 D b)) (w (logDeriv2 D (s 0 / s 1)))
    (w (halfSymbol D δ (s 3 / s 1) (s 0 / s 1))) x hab4 hμ hL hT hB hIndexJ
  have hCases2 : w (logDeriv2 D a) ≤ w (logDeriv2 D (s 0 / s 1)) ∨ w (logDeriv2 D a) ≤ w (logDeriv2 D b) :=
    le_max_iff.1 (step_order_estimate D w s hAdmissible88 (h2s.trans h3s.symm)).1
  have hJ' : w (halfSymbol D δ (-b) (-a)) ≤ w (halfSymbol D δ (s 3 / s 1) (s 0 / s 1)) ∨
      w (halfSymbol D δ (-b) (-a)) ≤ w (logDeriv2 D (s 0 / s 1)) ∨ w (halfSymbol D δ (-b) (-a)) ≤ w (logDeriv2 D b) := by
    obtain ⟨hF, -⟩ := delta_step_estimate D w δ hap b a hRatioNe16 ha0
    have e1 : 1 / b = s 3 / s 1 := by rw [hbDef2, one_div_div]
    have e2 : a / b = s 0 / s 1 := by
      rw [haDef, hbDef2]; field_simp [hNonzero 1, hNonzero 3]
    rw [e1, e2] at hF
    have hs : halfSymbol D δ (-b) (-a) = (halfSymbol D δ (-b) (-a) + halfSymbol D δ (s 3 / s 1) (s 0 / s 1)) -
        halfSymbol D δ (s 3 / s 1) (s 0 / s 1) := by ring
    have hle : w (halfSymbol D δ (-b) (-a)) ≤ max (w (halfSymbol D δ (-b) (-a) + halfSymbol D δ (s 3 / s 1) (s 0 / s 1)))
        (w (halfSymbol D δ (s 3 / s 1) (s 0 / s 1))) :=
      calc w (halfSymbol D δ (-b) (-a)) = w ((halfSymbol D δ (-b) (-a) + halfSymbol D δ (s 3 / s 1) (s 0 / s 1)) -
            halfSymbol D δ (s 3 / s 1) (s 0 / s 1)) := congrArg w hs
        _ ≤ _ := w.map_sub _ _
    rcases le_max_iff.1 hle with h | h
    · rcases le_max_iff.1 (h.trans hF) with h' | h'
      · right; right; exact h'
      · rcases hCases2 with h'' | h''
        · right; left; exact h'.trans h''
        · right; right; exact h'.trans h''
    · left; exact h
  have hq : ∀ g : F, w (q g / g ^ 2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le
  rw [hSwapTriple]
  unfold quadraticSymbol
  rw [hom, hom, mul_add, mul_add, mul_add]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow]; exact hsq _ hJ'
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (hCases2.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (Or.inr (Or.inr le_rfl))
  · rw [map_mul, map_mul]
    rcases hCases2 with h | h
    · calc w a * (w (logDeriv2 D b) * w (logDeriv2 D a)) ≤ w a * (w (logDeriv2 D b) * w (logDeriv2 D (s 0 / s 1))) :=
            mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (logDeriv2 D b) * w (logDeriv2 D (s 0 / s 1)) :=
            mul_lt_of_lt_one_left (mul_pos (zero_lt_iff.2 hL) hBlockPos) (lt_of_le_of_lt hab4 hμ)
    · calc w a * (w (logDeriv2 D b) * w (logDeriv2 D a)) ≤ w a * w (logDeriv2 D b) ^ 2 := by
            rw [sq]; exact mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (logDeriv2 D b) * w (logDeriv2 D (s 0 / s 1)) := hsq _ (Or.inr (Or.inr le_rfl))

theorem small_mu_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (hAdmissible88 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s)
    (h2 : w 2 < 1) (hVal01Eq3 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < maxCoordValuation w s)
    (h2s : w (s 2) = maxCoordValuation w s) (h3s : w (s 3) = maxCoordValuation w s)
    (hT : w (s 1 / s 3) * w (lam D s) < w (logDeriv2 D (s 0 / s 1)))
    (hTwoValLt4 : w (s 0 / s 3 * auxiliaryExpression D δ q (s ∘ swap 0 2)) < w (lam D s) * w (logDeriv2 D (s 0 / s 1))) :
    w (s 0 * auxiliaryExpression D δ q (s ∘ swap 0 2) / s 2 ^ 2 + logDeriv2 D (s 1 / s 3) * sumLogDerivRatios D s / s 2) =
      w (lam D s * logDeriv2 D (s 0 / s 1) / s 2) := by
  have hNonzero := hAdmissible88.ne
  have hN : maxCoordValuation w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (hNonzero 3)
  have h32 : w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hμ : w (s 1 / s 3) < 1 := by
    rw [map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le' h1)).2 h1
  have hab4 : w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right hVal01Eq3 zero_le'
  have hα : w (s 0 / s 3) < 1 := lt_of_le_of_lt hab4 hμ
  have hTPos31 : 0 < w (logDeriv2 D (s 0 / s 1)) := lt_of_le_of_lt zero_le' hT
  obtain ⟨hB1, hSumRatioNe⟩ := step_order_estimate D w s hAdmissible88 (h2s.trans h3s.symm)
  have hKey18 : w (s 0 / s 3) * w (logDeriv2 D (s 0 / s 3)) < w (logDeriv2 D (s 0 / s 1)) := by
    rcases max_choice (w (logDeriv2 D (s 0 / s 1))) (w (logDeriv2 D (s 1 / s 3))) with hm | hm
    · rw [hm] at hB1
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hB1) (mul_lt_of_lt_one_left hTPos31 hα)
    · rw [hm] at hB1
      calc w (s 0 / s 3) * w (logDeriv2 D (s 0 / s 3)) ≤ w (s 1 / s 3) * w (logDeriv2 D (s 1 / s 3)) :=
            mul_le_mul' hab4 hB1
        _ < _ := hT
  have h23 : w (logDeriv2 D (s 2 / s 3)) < w (logDeriv2 D (s 0 / s 1)) :=
    lt_of_le_of_lt hSumRatioNe (max_lt hKey18 hT)
  have hTorusVal : w (sumLogDerivRatios D s) = w (logDeriv2 D (s 0 / s 1)) := by
    unfold sumLogDerivRatios; exact Valuation.map_add_eq_of_lt_left _ h23
  have hB : w (logDeriv2 D (s 1 / s 3) * sumLogDerivRatios D s / s 2) = w (lam D s * logDeriv2 D (s 0 / s 1) / s 2) := by
    simp only [map_mul, map_div₀, hTorusVal]; rfl
  have hA : w (s 0 * auxiliaryExpression D δ q (s ∘ swap 0 2) / s 2 ^ 2) <
      w (lam D s * logDeriv2 D (s 0 / s 1) / s 2) := by
    have he1 : s 0 * auxiliaryExpression D δ q (s ∘ swap 0 2) / s 2 ^ 2 =
        s 0 / s 3 * auxiliaryExpression D δ q (s ∘ swap 0 2) * (s 3 / s 2) / s 2 := by
      field_simp [hNonzero 2, hNonzero 3]
    have hW2Pos : 0 < w (s 2) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hNonzero 2))
    have hl : w (s 0 * auxiliaryExpression D δ q (s ∘ swap 0 2) / s 2 ^ 2) =
        w (s 0 / s 3 * auxiliaryExpression D δ q (s ∘ swap 0 2)) / w (s 2) := by
      rw [he1, map_div₀, map_mul, h32, mul_one]
    have hr : w (lam D s * logDeriv2 D (s 0 / s 1) / s 2) =
        w (lam D s) * w (logDeriv2 D (s 0 / s 1)) / w (s 2) := by
      rw [map_div₀, map_mul]
    rw [hl, hr, div_lt_div_iff_of_pos_right hW2Pos]
    exact hTwoValLt4
  rw [Valuation.map_add_eq_of_lt_right _ (hB ▸ hA), hB]

theorem small_mu_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (s : Fin 4 → F)
    (h0 : w (s 0) < w (s 2)) (hZeroLtThree : w (s 0) < w (s 3)) (hnc : ¬ w (s 0 + s 1) < w (s 1)) :
    ∀ i, ¬ LocalConfiguration D w (permutePairing i s) := by
  intro i hN
  obtain ⟨-, h, -⟩ := hN
  fin_cases i
  · exact hnc (by simpa [permutePairing] using h)
  · have h' : w (s 0 + s 2) < w (s 2) := by simpa [permutePairing, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ h0] at h'; exact lt_irrefl _ h'
  · have h' : w (s 0 + s 3) < w (s 3) := by simpa [permutePairing, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ hZeroLtThree] at h'; exact lt_irrefl _ h'

theorem small_mu_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (hAdmissible88 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1)
    (hVal01Eq3 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < maxCoordValuation w s)
    (h2s : w (s 2) = maxCoordValuation w s) (h3s : w (s 3) = maxCoordValuation w s)
    (hnc : ¬ w (s 0 + s 1) < w (s 1)) (hT : w (s 1 / s 3) * w (lam D s) < w (logDeriv2 D (s 0 / s 1)))
    (hTwoValLt4 : w (s 0 / s 3 * auxiliaryExpression D δ q (s ∘ swap 0 2)) < w (lam D s) * w (logDeriv2 D (s 0 / s 1)))
    (hq : ∀ E, IsAdmissibleAuxiliaryValue D w δ q s E → nu2 w s E ≤ w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s)
    (hRadiusEq9 : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s = (pairMaxRatio w s * ArithmeticCore.DiophantineExamples.pairValuationSup D w s) ^ 14) (hDegreeEq22 : pairMaxRatio w s = w (s 1 / s 3))
    (hep : ArithmeticCore.DiophantineExamples.pairValuationSup D w s = w (s 1 / s 3) * w (lam D s) ^ 7) :
    w (s 0 / s 1 * normalizedLogDerivRatio D s ^ 7) ≤ w 2 ^ 7 * w (s 1 / s 3) ^ 4 / w (s 1 / s 3) ^ 3 := by
  have hNonzero := hAdmissible88.ne
  by_cases hL : lam D s = 0
  · have : normalizedLogDerivRatio D s = 0 := by unfold normalizedLogDerivRatio; rw [hL, div_zero]
    rw [this]; simp
  have hN : maxCoordValuation w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (hNonzero 3)
  have hMaxPos : 0 < maxCoordValuation w s := zero_lt_iff.2 hN
  have hlt : w (s 0) < maxCoordValuation w s :=
    lt_of_le_of_lt hVal01Eq3 h1
  have hE : IsAdmissibleAuxiliaryValue D w δ q s (s 0 * auxiliaryExpression D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
      logDeriv2 D (s 1 / s 3) * sumLogDerivRatios D s / s 2) :=
    Or.inr ⟨small_mu_product_bound D w s (h2s ▸ hlt) (h3s ▸ hlt) hnc,
      Or.inr ⟨hlt, h2s, h3s, rfl⟩⟩
  have hAux2 := small_mu_pair_bound D w δ q s hAdmissible88 h2 hVal01Eq3 h1 h2s h3s hT hTwoValLt4
  have hNuEq10 := hq _ hE
  rw [hRadiusEq9, hDegreeEq22, hep] at hNuEq10
  unfold nu2 at hNuEq10
  have h32 : w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hP : w ((∏ i, s i) ^ 2 * (s 0 * auxiliaryExpression D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
      logDeriv2 D (s 1 / s 3) * sumLogDerivRatios D s / s 2) ^ 7 / s 0) =
      w (s 0 / s 1 * normalizedLogDerivRatio D s ^ 7) * w ((s 1 / s 3) ^ 3 * lam D s ^ 14) := by
    have e1 : w ((∏ i, s i) ^ 2 * (s 0 * auxiliaryExpression D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
        logDeriv2 D (s 1 / s 3) * sumLogDerivRatios D s / s 2) ^ 7 / s 0) =
        w ((∏ i, s i) ^ 2 * (lam D s * logDeriv2 D (s 0 / s 1) / s 2) ^ 7 / s 0) := by
      simp only [map_mul, map_div₀, map_pow, hAux2]
    have e2 : (∏ i, s i) ^ 2 * (lam D s * logDeriv2 D (s 0 / s 1) / s 2) ^ 7 / s 0 =
        s 0 / s 1 * normalizedLogDerivRatio D s ^ 7 * ((s 1 / s 3) ^ 3 * lam D s ^ 14) * (s 3 / s 2) ^ 5 := by
      unfold normalizedLogDerivRatio
      rw [Fin.prod_univ_four]
      field_simp [hNonzero 0, hNonzero 1, hNonzero 2, hNonzero 3, hL]
    rw [e1, e2, map_mul, map_pow, h32, one_pow, mul_one, map_mul]
  have hR : w 2 ^ 49 * (w (s 1 / s 3) * (w (s 1 / s 3) * w (lam D s) ^ 7)) ^ 14 =
      (w (2 ^ 7 * (s 1 / s 3) ^ 4 / (s 1 / s 3) ^ 3) * w ((s 1 / s 3) ^ 3 * lam D s ^ 14)) ^ 7 := by
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp [hNonzero 1, hNonzero 3]
  rw [hP, hR] at hNuEq10
  have hc : 0 < w ((s 1 / s 3) ^ 3 * lam D s ^ 14) := by
    refine zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ?_)
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (hNonzero 1) (hNonzero 3))) (pow_ne_zero _ hL)
  have h7 := le_of_pow_le_pow_left₀ (by norm_num) zero_le' hNuEq10
  have hMulLe33 := le_of_mul_le_mul_right h7 hc
  simpa only [map_mul, map_div₀, map_pow] using hMulLe33

theorem small_mu_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q)
    (s : Fin 4 → F) (hAdmissible88 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1) (hVal01Eq3 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = maxCoordValuation w s) (h3s : w (s 3) = maxCoordValuation w s) (hcan : w (s 0 + s 1) < w (s 1)) :
    w (s 1 / s 3) * w (lam D s) * w (logDeriv2 D (s 0 / s 1)) ≤ max (w (hAConditions D δ q s))
      (w ((s 0 + s 1) / s 3) ^ 2 *
      max (max (w (halfSymbol D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2) (w (logDeriv2 D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (logDeriv2 D ((s 0 + s 1) / s 3))))) := by
  have hs0 := hAdmissible88.ne 0
  have hs1 := hAdmissible88.ne 1
  have hLastNe4 := hAdmissible88.ne 3
  have hSum01NeZero : s 0 + s 1 ≠ 0 := hAdmissible88.off 0 1 (by decide)
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := hAdmissible88.eq; rw [Fin.sum_univ_four] at this; exact this
  have hc0 : s 1 / s 3 ≠ 0 := div_ne_zero hs1 hLastNe4
  have hRatioNe16 : (s 0 + s 1) / s 3 ≠ 0 := div_ne_zero hSum01NeZero hLastNe4
  have hx1 : s 0 / s 1 + 1 ≠ 0 := by
    rw [div_add_one hs1]; exact div_ne_zero hSum01NeZero hs1
  have hSumRatioFactor : (s 0 + s 1) / s 3 = s 1 / s 3 * (s 0 / s 1 + 1) := by
    field_simp
  have hU : -s 1 / s 3 = -(s 1 / s 3) := neg_div _ _
  have hBlockVectorEqLam : logDeriv2 D (-s 1 / s 3) = lam D s := by
    unfold lam logDeriv2; rw [hU, map_neg, neg_div_neg_eq]
  have hDerivSumQuot : D ((s 0 + s 1) / s 3) =
      s 1 / s 3 * D (s 0 / s 1) + (s 0 / s 1 + 1) * D (s 1 / s 3) := by
    rw [hSumRatioFactor, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
      add_zero]
  have hY : (s 0 + s 1) / s 3 * logDeriv2 D (-s 1 / s 3) *
      (logDeriv2 D ((s 0 + s 1) / s 3) - logDeriv2 D (-s 1 / s 3)) = lam D s * (s 1 / s 3) * D (s 0 / s 1) := by
    have key : ∀ c x e f : F, c ≠ 0 → x + 1 ≠ 0 →
        c * (x + 1) * (e / c) * ((c * f + (x + 1) * e) / (c * (x + 1)) - e / c) =
          e / c * c * f := by
      intro c x e f hc hx; field_simp; ring
    rw [hBlockVectorEqLam]; unfold lam logDeriv2; rw [hDerivSumQuot, hSumRatioFactor]
    exact key _ _ _ _ hc0 hx1
  have hOneAddRatioEq : 1 + (s 0 + s 1) / s 3 = -(s 2 / s 3) := by
    field_simp
    linear_combination hsum
  have hnA : maxCoordValuation w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 hLastNe4
  have hOneAddRatioValOne : w (1 + (s 0 + s 1) / s 3) = 1 := by
    rw [hOneAddRatioEq, Valuation.map_neg, map_div₀, h2s, h3s, div_self hnA]
  have h1b : 1 + (s 0 + s 1) / s 3 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hOneAddRatioValOne; exact zero_ne_one hOneAddRatioValOne
  have hH : hAConditions D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 =
      ((s 0 + s 1) / s 3) ^ 2 * quadraticSymbol D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) +
        lam D s * (s 1 / s 3) * D (s 0 / s 1) := by
    rw [← hY]; unfold hAConditions; dsimp only; exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)
  have hw01 : w (s 0) = w (s 1) := by
    by_contra hNonzero
    exact absurd (w.map_add_eq_of_lt_right (lt_of_le_of_ne hVal01Eq3 hNonzero)) (ne_of_lt hcan)
  have hwx : w (s 0 / s 1) = 1 := by
    rw [map_div₀, hw01, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have hDerivEq39 : D (s 0 / s 1) = s 0 / s 1 * logDeriv2 D (s 0 / s 1) := by
    unfold logDeriv2; rw [mul_div_cancel₀ _ (div_ne_zero hs0 hs1)]
  have hLamProductVal : w (lam D s * (s 1 / s 3) * D (s 0 / s 1)) =
      w (s 1 / s 3) * w (lam D s) * w (logDeriv2 D (s 0 / s 1)) := by
    rw [hDerivEq39, map_mul, map_mul, map_mul, hwx, one_mul, mul_comm (w (lam D s))]
  have hOrderNonpos5 : w (lam D s * (s 1 / s 3) * D (s 0 / s 1)) ≤ max (w (hAConditions D δ q s))
      (w (((s 0 + s 1) / s 3) ^ 2 * quadraticSymbol D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3))) := by
    have e : lam D s * (s 1 / s 3) * D (s 0 / s 1) = hAConditions D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 -
        ((s 0 + s 1) / s 3) ^ 2 * quadraticSymbol D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) := by
      rw [hH]; ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) le_rfl)
    rw [map_mul, map_pow, hOneAddRatioValOne, one_pow, mul_one]
  have hQuotLeOne : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg; rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le'
  have hj : w (halfSymbol D δ (-(s 1 / s 3)) ((s 0 + s 1) / s 3)) ≤
      max (w (halfSymbol D δ (s 1 / s 3) ((s 0 + s 1) / s 3))) (w (logDeriv2 D ((s 0 + s 1) / s 3))) := by
    have h := (delta_step_estimate D w δ hap (s 1 / s 3) ((s 0 + s 1) / s 3) hc0 hRatioNe16).2
    rw [← sub_add_cancel (halfSymbol D δ (-(s 1 / s 3)) ((s 0 + s 1) / s 3))
      (halfSymbol D δ (s 1 / s 3) ((s 0 + s 1) / s 3))]
    exact (Valuation.map_add w _ _).trans
      (max_le (h.trans (le_max_right _ _)) (le_max_left _ _))
  have hSwapTriple : w (quadraticSymbol D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3)) ≤
      max (max (w (halfSymbol D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2)
        (w (logDeriv2 D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (logDeriv2 D ((s 0 + s 1) / s 3)))) := by
    unfold quadraticSymbol
    rw [hBlockVectorEqLam, hU]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      refine le_max_of_le_left ?_
      rcases le_total (w (halfSymbol D δ (s 1 / s 3) ((s 0 + s 1) / s 3)))
        (w (logDeriv2 D ((s 0 + s 1) / s 3))) with h | h
      · rw [max_eq_right h] at hj
        exact le_max_of_le_right (pow_le_pow_left₀ zero_le' hj 2)
      · rw [max_eq_left h] at hj
        exact le_max_of_le_left (pow_le_pow_left₀ zero_le' hj 2)
    · rw [map_mul, map_pow]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      calc _ ≤ 1 * w (logDeriv2 D ((s 0 + s 1) / s 3)) ^ 2 :=
            mul_le_mul' (hQuotLeOne _ (neg_ne_zero.2 hc0)) le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_left ?_)
      calc _ ≤ 1 * w (lam D s) ^ 2 := mul_le_mul' (hQuotLeOne _ hRatioNe16) le_rfl
        _ = _ := one_mul _
    · rw [map_mul]
      exact le_max_of_le_right (le_max_right _ _)
  rw [← hLamProductVal]
  refine hOrderNonpos5.trans (max_le_max le_rfl ?_)
  rw [map_mul, map_pow]
  exact mul_le_mul' le_rfl hSwapTriple

theorem small_mu_height_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hAdmissible88 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1) (hVal01Eq3 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = maxCoordValuation w s) (h3s : w (s 3) = maxCoordValuation w s) (hcan : w (s 0 + s 1) < w (s 1)) :
    w (D ((s 0 + s 1) / s 3)) ≤ max (w (s 1 / s 3) * w (logDeriv2 D (s 0 / s 1)))
      (w ((s 0 + s 1) / s 3) * w (lam D s)) := by
  have hNonzero := hAdmissible88.ne
  have hx : s 1 / s 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hr : s 0 / s 1 ≠ 0 := div_ne_zero (hNonzero 0) (hNonzero 1)
  have hb : (s 0 + s 1) / s 3 = s 1 / s 3 * (s 0 / s 1 + 1) := by
    field_simp [hNonzero 1, hNonzero 3]
  have hDerivEq39 : D (s 1 / s 3) = s 1 / s 3 * lam D s := by
    unfold lam logDeriv2; rw [mul_div_assoc', eq_div_iff hx, mul_comm]
  have hDerivRatio2 : D (s 0 / s 1) = s 0 / s 1 * logDeriv2 D (s 0 / s 1) := by
    unfold logDeriv2; rw [mul_div_assoc', eq_div_iff hr, mul_comm]
  have hDerivSumQuot : D ((s 0 + s 1) / s 3) =
      (s 0 + s 1) / s 3 * lam D s + s 1 / s 3 * (s 0 / s 1 * logDeriv2 D (s 0 / s 1)) := by
    rw [hb, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, add_zero, smul_eq_mul,
      smul_eq_mul, hDerivEq39, ← hDerivRatio2]
    ring
  have hr1 : w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hVal01Eq3 zero_le
  rw [hDerivSumQuot]
  refine le_trans (w.map_add _ _) (max_le ?_ ?_)
  · exact le_max_of_le_right (by rw [map_mul])
  · apply le_max_of_le_left
    rw [map_mul, map_mul]
    calc w (s 1 / s 3) * (w (s 0 / s 1) * w (logDeriv2 D (s 0 / s 1)))
        ≤ w (s 1 / s 3) * (1 * w (logDeriv2 D (s 0 / s 1))) :=
          mul_le_mul' le_rfl (mul_le_mul' hr1 le_rfl)
      _ = w (s 1 / s 3) * w (logDeriv2 D (s 0 / s 1)) := by rw [one_mul]

theorem small_mu_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (hAdmissible88 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1)
    (hVal01Eq3 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = maxCoordValuation w s) (h3s : w (s 3) = maxCoordValuation w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hnn : ArithmeticCore.DiophantineExamples.pairValuationMax D w s < ArithmeticCore.DiophantineExamples.pairValuationSup D w s)
    (hRadiusEq9 : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s = (pairMaxRatio w s * ArithmeticCore.DiophantineExamples.pairValuationSup D w s) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ s ^ 8)
    (hlast : ((w (s 0 + s 1) / maxCoordValuation w s) ^ 7 * ArithmeticCore.DiophantineExamples.pairValuationSup D w s ^ 2 / pairMaxRatio w s ^ 5) ^ 7 < ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s)
    (hq : ∀ E, IsAdmissibleAuxiliaryValue D w δ q s E → nu2 w s E ≤ w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s)
    (hDegreeEq22 : pairMaxRatio w s = w (s 1 / s 3)) (hep : ArithmeticCore.DiophantineExamples.pairValuationSup D w s = w (s 1 / s 3) * w (lam D s) ^ 7)
      (hL : w (lam D s) ≠ 0) (Θ : Γ)
    (hΘ : w (s 1 * scaledPairSumHalfSymbol D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3)) :
    w (hAConditions D δ q s) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * w (s 1 / s 3) ^ 4 * w (lam D s) ^ 14 ∧
      w ((s 0 + s 1) / s 3) ^ 7 < Θ ^ 4 * w (s 1 / s 3) ^ 3 := by
  have hNonzero := hAdmissible88.ne
  have hA : maxCoordValuation w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (hNonzero 3)
  have hμ : w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (hNonzero 1) (hNonzero 3))
  have hw1 : w (s 1) = w (s 1 / s 3) * maxCoordValuation w s := by
    rw [map_div₀, h3s, div_mul_cancel₀ _ hA]
  have hw0 : w (s 0) = w (s 1) := by
    have e : s 0 = (s 0 + s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have h13 : w (s 1) ≤ w (s 3) :=
    by rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have hControlled10 : LocalConfiguration D w s := ⟨hnn, hcan, lt_of_lt_of_le hcan h13⟩
  have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ s = w (s 1 / s 3) ^ 2 * maxCoordValuation w s ^ 7 * w (scaledPairSumHalfSymbol D δ s) ^ 7 := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
    rw [if_pos hControlled10, Fin.prod_univ_four, map_mul, map_pow, map_mul, map_mul, map_mul, hw0, hw1,
      h2s, h3s]
    field_simp
  have key : w (s 1 / s 3) * maxCoordValuation w s ^ 2 * w (scaledPairSumHalfSymbol D δ s) ^ 2 = Θ * w (lam D s) ^ 2 := by
    rw [map_div₀, map_mul, hw1] at hΘ
    calc w (s 1 / s 3) * maxCoordValuation w s ^ 2 * w (scaledPairSumHalfSymbol D δ s) ^ 2
        = (w (s 1 / s 3) * maxCoordValuation w s * w (scaledPairSumHalfSymbol D δ s) / w (lam D s)) ^ 2 / w (s 1 / s 3) *
            w (lam D s) ^ 2 := by field_simp
      _ = Θ * w (s 1 / s 3) / w (s 1 / s 3) * w (lam D s) ^ 2 := by rw [hΘ]
      _ = Θ * w (lam D s) ^ 2 := by field_simp
  have hTotalRadiusEq3 : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s = Θ ^ 28 * w (lam D s) ^ 98 := by
    rw [hRadiusEq9, hDegreeEq22, hep, hjs]
    calc (w (s 1 / s 3) * (w (s 1 / s 3) * w (lam D s) ^ 7)) ^ 6 *
          (w (s 1 / s 3) ^ 2 * maxCoordValuation w s ^ 7 * w (scaledPairSumHalfSymbol D δ s) ^ 7) ^ 8
        = (w (s 1 / s 3) * maxCoordValuation w s ^ 2 * w (scaledPairSumHalfSymbol D δ s) ^ 2) ^ 28 * w (lam D s) ^ 42 := by
          field_simp
      _ = (Θ * w (lam D s) ^ 2) ^ 28 * w (lam D s) ^ 42 := by rw [key]
      _ = Θ ^ 28 * w (lam D s) ^ 98 := by field_simp
  have hμ0 : 0 < w (s 1 / s 3) := zero_lt_iff.2 hμ
  constructor
  · have hE := hq (hAConditions D δ q s / s 0) (Or.inl ⟨hControlled10, rfl⟩)
    have hNuEq10 : nu2 w s (hAConditions D δ q s / s 0) = (w (hAConditions D δ q s) ^ 7 / w (s 1 / s 3) ^ 4) ^ 7 := by
      unfold nu2
      rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
        map_mul, hw0, hw1, h2s, h3s]
      field_simp
    rw [hNuEq10, hTotalRadiusEq3] at hE
    have hPowBound47 : (w (hAConditions D δ q s) ^ 7 / w (s 1 / s 3) ^ 4) ^ 7 ≤
        (w 2 ^ 7 * Θ ^ 4 * w (lam D s) ^ 14) ^ 7 := by
      refine le_of_le_of_eq hE ?_
      field_simp
    have h7 := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 hPowBound47
    rw [div_le_iff₀ (pow_pos hμ0 4)] at h7
    refine le_of_le_of_eq h7 ?_
    field_simp
  · rw [hDegreeEq22, hep, hTotalRadiusEq3] at hlast
    have hβ : w ((s 0 + s 1) / s 3) = w (s 0 + s 1) / maxCoordValuation w s := by rw [map_div₀, h3s]
    have hl' : (w ((s 0 + s 1) / s 3) ^ 7 / w (s 1 / s 3) ^ 3 * w (lam D s) ^ 14) ^ 7 <
        (Θ ^ 4 * w (lam D s) ^ 14) ^ 7 := by
      rw [hβ]
      refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hlast ?_)
      · field_simp
      · field_simp
    have h7 := lt_of_pow_lt_pow_left₀ 7 zero_le' hl'
    have hMulLe33 := lt_of_mul_lt_mul_right' h7
    rwa [div_lt_iff₀ (pow_pos hμ0 3)] at hMulLe33

theorem combine_mu_theta_height_bounds (μ L T β J O H Θ c : Γ) (hμ0 : μ ≠ 0) (hμ1 : μ ≤ 1)
    (hLamValNe : L ≠ 0) (hTLtL : T < L)
    (hI : μ * L * T ≤ max H (β ^ 2 * max (max (J ^ 2) (O ^ 2)) (max (L ^ 2) (L * O))))
    (hIndexJ : β * O ≤ max (μ * T) (β * L)) (hK : H ^ 7 ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14)
    (hβ : β ^ 7 < Θ ^ 4 * μ ^ 3) (hΘ : β ^ 2 * J ^ 2 = Θ * μ * L ^ 2) (hLe17 : Θ ≤ μ) :
    T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
  have hμp : 0 < μ := zero_lt_iff.2 hμ0
  have hLp : 0 < L := zero_lt_iff.2 hLamValNe
  have hA : μ * T ≤ β ^ 2 * L → T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
    intro h
    have h1 : (μ * T) ^ 7 ≤ (β ^ 2 * L) ^ 7 := pow_le_pow_left₀ zero_le' h 7
    have h2 : (β ^ 7) ^ 2 ≤ (Θ ^ 4 * μ ^ 3) ^ 2 := pow_le_pow_left₀ zero_le' hβ.le 2
    have h3 : Θ ^ 8 * μ ^ 6 ≤ Θ ^ 7 * μ ^ 7 := by
      have := mul_le_mul_right hLe17 (Θ ^ 7 * μ ^ 6)
      rw [pow_succ Θ 7, pow_succ μ 6]
      calc Θ ^ 7 * Θ * μ ^ 6 = Θ ^ 7 * μ ^ 6 * Θ := mul_right_comm _ _ _
        _ ≤ Θ ^ 7 * μ ^ 6 * μ := this
        _ = Θ ^ 7 * (μ ^ 6 * μ) := mul_assoc _ _ _
    have h4 : μ ^ 7 * T ^ 7 ≤ μ ^ 7 * (Θ ^ 7 * L ^ 7) := by
      calc μ ^ 7 * T ^ 7 = (μ * T) ^ 7 := (mul_pow _ _ _).symm
        _ ≤ (β ^ 2 * L) ^ 7 := h1
        _ = (β ^ 7) ^ 2 * L ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ (Θ ^ 4 * μ ^ 3) ^ 2 * L ^ 7 := mul_le_mul_left h2 _
        _ = Θ ^ 8 * μ ^ 6 * L ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ Θ ^ 7 * μ ^ 7 * L ^ 7 := mul_le_mul_left h3 _
        _ = μ ^ 7 * (Θ ^ 7 * L ^ 7) := by rw [mul_comm (Θ ^ 7), mul_assoc]
    have h5 := (mul_le_mul_iff_right₀ (pow_pos hμp 7)).1 h4
    exact h5.trans (mul_le_mul_left (le_max_right _ _) _)
  have hL2 : μ * L * T ≤ β ^ 2 * L ^ 2 →
      T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
    intro h
    apply hA
    apply (mul_le_mul_iff_right₀ hLp).1
    calc L * (μ * T) = μ * L * T := by ac_rfl
      _ ≤ β ^ 2 * L ^ 2 := h
      _ = L * (β ^ 2 * L) := by rw [pow_two L]; ac_rfl
  have hBetaLtOne : β < 1 := by
    have h7 : β ^ 7 < 1 := by
      calc β ^ 7 < Θ ^ 4 * μ ^ 3 := hβ
        _ ≤ 1 * 1 := mul_le_mul' (pow_le_one₀ zero_le' (hLe17.trans hμ1))
            (pow_le_one₀ zero_le' hμ1)
        _ = 1 := one_mul 1
    by_contra hc
    exact absurd (one_le_pow₀ (not_lt.1 hc) : 1 ≤ β ^ 7) (not_le.2 h7)
  rcases eq_or_ne T 0 with hT | hT
  · rw [hT, zero_pow (by norm_num)]
    exact zero_le'
  have hTPos31 : 0 < T := zero_lt_iff.2 hT
  rcases le_max_iff.1 hI with hH | hM
  · refine le_trans ?_ (mul_le_mul_left (le_max_left _ _) _)
    have h1 : (μ * L * T) ^ 7 ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14 :=
      (pow_le_pow_left₀ zero_le' hH 7).trans hK
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hμp 3)]
    apply (mul_le_mul_iff_left₀ (mul_pos (pow_pos hμp 4) (pow_pos hLp 7))).1
    calc T ^ 7 * μ ^ 3 * (μ ^ 4 * L ^ 7) = (μ * L * T) ^ 7 := by
          rw [mul_pow, mul_pow, show μ ^ 7 = μ ^ 3 * μ ^ 4 by rw [← pow_add]]
          simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14 := h1
      _ = c ^ 7 * Θ ^ 4 * L ^ 7 * (μ ^ 4 * L ^ 7) := by
          rw [show L ^ 14 = L ^ 7 * L ^ 7 by rw [← pow_add]]
          ac_rfl
  rcases max_choice (max (J ^ 2) (O ^ 2)) (max (L ^ 2) (L * O)) with h | h <;> rw [h] at hM
  · rcases max_choice (J ^ 2) (O ^ 2) with h' | h' <;> rw [h'] at hM
    · rw [hΘ] at hM
      have h1 : μ * L * T ≤ μ * L * (Θ * L) := by
        calc μ * L * T ≤ Θ * μ * L ^ 2 := hM
          _ = μ * L * (Θ * L) := by rw [pow_two]; ac_rfl
      have hT' := (mul_le_mul_iff_right₀ (mul_pos hμp hLp)).1 h1
      calc T ^ 7 ≤ (Θ * L) ^ 7 := pow_le_pow_left₀ zero_le' hT' 7
        _ = Θ ^ 7 * L ^ 7 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
    · rcases le_max_iff.1 hIndexJ with hO | hO
      · exfalso
        have h1 : μ * T * L ≤ μ * T * (μ * T) := by
          calc μ * T * L = μ * L * T := mul_right_comm _ _ _
            _ ≤ β ^ 2 * O ^ 2 := hM
            _ = (β * O) ^ 2 := (mul_pow _ _ _).symm
            _ ≤ (μ * T) ^ 2 := pow_le_pow_left₀ zero_le' hO 2
            _ = μ * T * (μ * T) := pow_two _
        have h2 := (mul_le_mul_iff_right₀ (mul_pos hμp hTPos31)).1 h1
        have h3 : μ * T ≤ T := mul_le_of_le_one_left' hμ1
        exact lt_irrefl L ((h2.trans h3).trans_lt hTLtL)
      · apply hL2
        calc μ * L * T ≤ β ^ 2 * O ^ 2 := hM
          _ = (β * O) ^ 2 := (mul_pow _ _ _).symm
          _ ≤ (β * L) ^ 2 := pow_le_pow_left₀ zero_le' hO 2
          _ = β ^ 2 * L ^ 2 := mul_pow _ _ _
  · rcases max_choice (L ^ 2) (L * O) with h' | h' <;> rw [h'] at hM
    · exact hL2 hM
    · have hMuTLeBetaSqO : μ * T ≤ β * (β * O) := by
        apply (mul_le_mul_iff_right₀ hLp).1
        calc L * (μ * T) = μ * L * T := by ac_rfl
          _ ≤ β ^ 2 * (L * O) := hM
          _ = L * (β * (β * O)) := by rw [pow_two]; ac_rfl
      rcases le_max_iff.1 hIndexJ with hO | hO
      · exfalso
        have h1 : μ * T ≤ β * (μ * T) := hMuTLeBetaSqO.trans (mul_le_mul_right hO β)
        have h2 : β * (μ * T) < μ * T := mul_lt_of_lt_one_left (mul_pos hμp hTPos31) hBetaLtOne
        exact lt_irrefl _ (h1.trans_lt h2)
      · apply hA
        calc μ * T ≤ β * (β * O) := hMuTLeBetaSqO
          _ ≤ β * (β * L) := mul_le_mul_right hO β
          _ = β ^ 2 * L := by rw [pow_two, mul_assoc]

theorem mu_theta_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (hAdmissible88 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1)
    (hVal01Eq3 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = maxCoordValuation w s) (h3s : w (s 3) = maxCoordValuation w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hL : w (lam D s) ≠ 0)
    (hT : w (logDeriv2 D (s 0 / s 1)) < w (lam D s))
    (hI : w (s 1 / s 3) * w (lam D s) * w (logDeriv2 D (s 0 / s 1)) ≤ max (w (hAConditions D δ q s))
      (w ((s 0 + s 1) / s 3) ^ 2 *
      max (max (w (halfSymbol D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2) (w (logDeriv2 D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (logDeriv2 D ((s 0 + s 1) / s 3))))))
    (hIndexJ : w (D ((s 0 + s 1) / s 3)) ≤ max (w (s 1 / s 3) * w (logDeriv2 D (s 0 / s 1)))
      (w ((s 0 + s 1) / s 3) * w (lam D s))) (Θ : Γ)
    (hK : w (hAConditions D δ q s) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * w (s 1 / s 3) ^ 4 * w (lam D s) ^ 14)
    (hβ : w ((s 0 + s 1) / s 3) ^ 7 < Θ ^ 4 * w (s 1 / s 3) ^ 3)
    (hΘ : w (s 1 * scaledPairSumHalfSymbol D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3)) (hLe17 : Θ ≤ w (s 1 / s 3)) :
    w (s 0 / s 1 * normalizedLogDerivRatio D s ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (s 1 / s 3) ^ 3) (Θ ^ 7) := by
  have hNonzero := hAdmissible88.ne
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (hNonzero i)
  have hs1 : s 1 ≠ 0 := hNonzero 1
  have hLastNe4 : s 3 ≠ 0 := hNonzero 3
  have hLamNe14 : lam D s ≠ 0 := (Valuation.ne_zero_iff w).1 hL
  have hs0 : w (s 0) = w (s 1) := by
    apply le_antisymm hVal01Eq3
    have e : s 1 = (s 0 + s 1) - s 0 := by ring
    have hm : w (s 1) ≤ max (w (s 0 + s 1)) (w (s 0)) := by
      rw [e]
      conv_rhs => rw [← e]
      exact Valuation.map_sub _ _ _
    rcases le_max_iff.1 hm with h | h
    · exact absurd h (not_le.2 hcan)
    · exact h
  have hμ0 : w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs1 hLastNe4)
  have hμ1 : w (s 1 / s 3) ≤ 1 := by
    have hA : 0 < maxCoordValuation w s := by rw [← h3s]; exact zero_lt_iff.2 (hw 3)
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have hTLtL : w (logDeriv2 D (s 0 / s 1)) < w (lam D s) := hT
  have hJ' : w ((s 0 + s 1) / s 3) * w (logDeriv2 D ((s 0 + s 1) / s 3)) ≤
      max (w (s 1 / s 3) * w (logDeriv2 D (s 0 / s 1))) (w ((s 0 + s 1) / s 3) * w (lam D s)) := by
    have hb : (s 0 + s 1) / s 3 ≠ 0 := div_ne_zero (hAdmissible88.off 0 1 (by decide)) hLastNe4
    have e : (s 0 + s 1) / s 3 * logDeriv2 D ((s 0 + s 1) / s 3) = D ((s 0 + s 1) / s 3) := by
      unfold logDeriv2
      exact mul_div_cancel₀ _ hb
    rw [← map_mul, e]
    exact hIndexJ
  have hSqEq7 : w ((s 0 + s 1) / s 3) ^ 2 * w (halfSymbol D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2 =
      Θ * w (s 1 / s 3) * w (lam D s) ^ 2 := by
    have e : s 1 * scaledPairSumHalfSymbol D δ s / lam D s =
        (s 0 + s 1) / s 3 * halfSymbol D δ (s 1 / s 3) ((s 0 + s 1) / s 3) / lam D s := by
      unfold scaledPairSumHalfSymbol
      field_simp
    rw [e, map_div₀, map_mul, div_pow, div_eq_iff (pow_ne_zero 2 hL), mul_pow] at hΘ
    exact hΘ
  have hgoal : w (s 0 / s 1 * normalizedLogDerivRatio D s ^ 7) = w (logDeriv2 D (s 0 / s 1)) ^ 7 / w (lam D s) ^ 7 := by
    rw [map_mul, map_pow, map_div₀ w (s 0), hs0, div_self (hw 1), one_mul, normalizedLogDerivRatio, map_div₀,
      div_pow]
  rw [hgoal, div_le_iff₀ (pow_pos (zero_lt_iff.2 hL) 7)]
  exact combine_mu_theta_height_bounds _ _ _ _ _ _ _ Θ (w 2) hμ0 hμ1 hL hTLtL hI hJ' hK hβ hSqEq7 hLe17



theorem mu_theta_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hAdmissible88 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (h2 : w 2 < 1)
    (hVal01Eq3 : w (s 0) ≤ w (s 1)) (h2s : w (s 2) = maxCoordValuation w s) (h3s : w (s 3) = maxCoordValuation w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hnn : ArithmeticCore.DiophantineExamples.pairValuationMax D w s < pairMaxRatio w s ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D w s) :
    w (logDeriv2 D (s 0 / s 1)) < w (lam D s) := by
  have hNonzero := hAdmissible88.ne
  obtain ⟨hDegreeEq22, -, hPairBound23, -⟩ := small_step_coordinate_bound D w s hAdmissible88 h2 hVal01Eq3 h2s h3s
  obtain ⟨hep, -, -⟩ := small_step_power_bound D w s hAdmissible88 h2 hVal01Eq3 h2s h3s hnn
  have hw0 : w (s 0) = w (s 1) := by
    have e : s 0 = (s 0 + s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have hα : w (s 0 / s 3) = w (s 1 / s 3) := by rw [map_div₀, map_div₀, hw0]
  have hPairLeOuter : pp D w s 0 1 ≤ ArithmeticCore.DiophantineExamples.pairValuationMax D w s := le_max_left _ _
  have h := lt_of_le_of_lt hPairLeOuter hnn
  rw [hPairBound23, hDegreeEq22, hep, hα] at h
  have hA : 0 < maxCoordValuation w s := by rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hNonzero 3))
  have hμ0 : 0 < w (s 1 / s 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero (hNonzero 1) (hNonzero 3)))
  have hμ1 : w (s 1 / s 3) ≤ 1 := by
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h' : w (s 1 / s 3) ^ 2 * w (logDeriv2 D (s 0 / s 1)) ^ 7 <
      w (s 1 / s 3) ^ 2 * (w (s 1 / s 3) * w (lam D s) ^ 7) := by
    simpa only [pow_two] using h
  have h7 := (mul_lt_mul_iff_right₀ (pow_pos hμ0 2)).1 h'
  exact lt_of_pow_seven_lt_pow_seven (h7.trans_le (mul_le_of_le_one_left' hμ1))

theorem closed_char_zero_height_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (hS : RadiusProperties) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q)
    (σ : Perm (Fin 4)) (hAuxBound30 : AuxiliaryValuesBelowRadius D w δ q u)
    (hq : ∀ (τ : Perm (Fin 4)) E, IsAdmissibleAuxiliaryValue D w δ q (u ∘ τ) E → nu2 w (u ∘ τ) E ≤ w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) ∧ AuxiliaryValuesBelowRadius D w δ q (u ∘ σ) ∧
    (∀ E, IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E → nu2 w (u ∘ σ) E ≤ w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w δ (u ∘ σ)) ∧
    ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ σ) = ArithmeticCore.DiophantineExamples.pairValuationSup D w u ∧ maxCoordValuation w (u ∘ σ) = maxCoordValuation w u := by
  have hR : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ (u ∘ σ) = ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u := (hS K F D u hu w δ q h2 hap hfr).2.1 σ
  refine ⟨step_pair_estimate hu σ, fun τ E hE => ?_, fun E hE => ?_,
    step_max_estimate D w u σ, valuation_vector_height_bound w u σ⟩
  · rw [hR]; exact hAuxBound30 (σ * τ) E hE
  · rw [hR]; exact hq σ E hE

theorem mu_theta_approximation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (b : Fin 4 → F)
    (hb : b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)]) :
    ∃ σ : Perm (Fin 4), b = u ∘ σ ∧ ArithmeticCore.DiophantineExamples.pairValuationMax D w b = ArithmeticCore.DiophantineExamples.pairValuationMax D w u ∧ w (b 0) ≤ w (b 1) ∧
      w (b 2 + b 3) = w (u 0 + u 1) ∧ w (lam D b) = w (lam D (orderWithinPairs w u)) := by
  obtain ⟨π, hπ, hPermError, hPermErrorBound⟩ := valuation_vector_error_bound w u
  obtain ⟨hQuad, hPair23Lt3, hPairLeOuter, hOuterBound⟩ := valuation_vector_step_bound w u
  have hOLtF : ArithmeticCore.DiophantineExamples.pairValuationMax D w (orderWithinPairs w u) = ArithmeticCore.DiophantineExamples.pairValuationMax D w u := by
    unfold ArithmeticCore.DiophantineExamples.pairValuationMax
    rw [hπ, step_power_estimate, step_power_estimate]
    rcases hPermError with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hPermErrorBound with ⟨c, d⟩ | ⟨c, d⟩ <;>
      simp only [a, b, c, d, step_ratio_estimate D w u 1 0,
        step_ratio_estimate D w u 3 2]
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hReindexSum01 : orderWithinPairs w u 0 + orderWithinPairs w u 1 = u 0 + u 1 := by
    rcases hQuad with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  have hPair23Lt5 : orderWithinPairs w u 2 + orderWithinPairs w u 3 = u 2 + u 3 := by
    rcases hPair23Lt3 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨π, hπ, hOLtF, hPairLeOuter, ?_, rfl⟩
    rw [hPair23Lt5, hsum, Valuation.map_neg]
  · set ρ : Perm (Fin 4) := swap 0 2 * swap 1 3 with hρ
    have hReindexCompRho : swapPairs3 (orderWithinPairs w u) = orderWithinPairs w u ∘ ρ := by
      funext i
      fin_cases i <;> rfl
    have hNonzero := (step_pair_estimate hu π).ne
    rw [← hπ] at hNonzero
    refine ⟨π * ρ, by rw [hReindexCompRho, hπ]; rfl, ?_, hOuterBound, ?_, ?_⟩
    · have hRhoValues : ρ 0 = 2 ∧ ρ 1 = 3 ∧ ρ 2 = 0 ∧ ρ 3 = 1 := by rw [hρ]; decide
      obtain ⟨e0, e1, e2, hValFactor⟩ := hRhoValues
      rw [hReindexCompRho, ← hOLtF]
      unfold ArithmeticCore.DiophantineExamples.pairValuationMax
      rw [step_power_estimate, step_power_estimate, e0, e1, e2,                           hValFactor]
      exact max_comm _ _
    · show w (orderWithinPairs w u 0 + orderWithinPairs w u 1) = _
      rw [hReindexSum01]
    · rw [estimates_imply_dimension_bound.erased_product_estimate D _ (hNonzero 1) (hNonzero 3), Valuation.map_neg]

theorem closed_char_zero_approximation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F)
    (hAdmissible88 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D s) (hS : RadiusProperties) (hTi : StrictPairingGapEstimates) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ)
    (hfr : QuadraticCorrectionBounds w δ q) (hReduced13 : AuxiliaryValuesBelowRadius D w δ q s) (hOLtF : ArithmeticCore.DiophantineExamples.pairValuationMax D w s < ArithmeticCore.DiophantineExamples.pairValuationSup D w s)
    (hAuxValueBound : ∀ E, IsAdmissibleAuxiliaryValue D w δ q s E → nu2 w s E ≤ w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w δ s)
    (hVal01Eq3 : w (s 0) ≤ w (s 1)) (h2s : w (s 2) = maxCoordValuation w s) (h3s : w (s 3) = maxCoordValuation w s)
    (hL : w (lam D s) ≠ 0) (Θ : Γ)
    (hΘ : if w (s 0 + s 1) < w (s 1) then
      w (s 1 * scaledPairSumHalfSymbol D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3) else w (s 1 / s 3) = Θ)
    (hLe17 : Θ ≤ w (s 1 / s 3)) (hThetaLeT2 : Θ < 1) :
    w (s 0 / s 1 * normalizedLogDerivRatio D s ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (s 1 / s 3) ^ 3) (Θ ^ 7) := by
  have hNonzero := hAdmissible88.ne
  obtain ⟨hNotControlledEq, hControlledEq, hRestClaims⟩ := hTi K F D s hAdmissible88 w δ q h2 hap hfr hReduced13 hOLtF
  obtain ⟨hep, hDegreeEq22, hB⟩ := small_step_power_bound D w s hAdmissible88 h2 hVal01Eq3 h2s h3s hNotControlledEq
  split_ifs at hΘ with hcan
  · have h13 : w (s 1) ≤ w (s 3) := by
      rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
    have hControlled10 : LocalConfiguration D w s := ⟨hOLtF, hcan, lt_of_lt_of_le hcan h13⟩
    obtain ⟨hR, -, -, hlast⟩ := hRestClaims hControlled10
    obtain ⟨hK1, hK2⟩ := small_mu_error_bound D w δ q s hAdmissible88 h2 hVal01Eq3 h2s h3s
      hcan hOLtF hR hlast hAuxValueBound hDegreeEq22 hep hL Θ hΘ
    have hI := small_mu_power_bound D w δ q hap hfr s hAdmissible88 h2 hVal01Eq3 h2s h3s hcan
    have hIndexJ := small_mu_height_bound D w s hAdmissible88 h2 hVal01Eq3 h2s h3s hcan
    have hT := mu_theta_height_estimate D w s hAdmissible88 h2 hVal01Eq3 h2s h3s hcan hNotControlledEq
    exact mu_theta_coordinate_estimate D w δ q s hAdmissible88 h2 hVal01Eq3 h2s h3s hcan hL hT hI hIndexJ Θ hK1 hK2 hΘ hLe17
  · subst hΘ
    have h1 : w (s 1) < maxCoordValuation w s := by
      have hA : 0 < maxCoordValuation w s := by
        rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hNonzero 3))
      have := hThetaLeT2
      rwa [map_div₀, h3s, div_lt_one₀ hA] at this
    by_cases hT : w (logDeriv2 D (s 0 / s 1)) ≤ w (s 1 / s 3) * w (lam D s)
    · exact le_trans (step_coordinate_estimate D w s hVal01Eq3 hNonzero hL hT) (le_max_right _ _)
    · replace hT := not_le.1 hT
      have hControlled10 : ¬ LocalConfiguration D w s := fun h => hcan h.2.1
      obtain ⟨-, hR⟩ := hControlledEq hControlled10
      have hz := (hS K F D s hAdmissible88 w δ q h2 hap hfr).2.2 hOLtF
      have hIndexJ := small_step_height_bound D w δ s hAdmissible88 h2 hVal01Eq3 h1 h2s h3s hControlled10 hz hR hDegreeEq22 hep hL
      have hTwoValLt2 := small_mu_coordinate_bound D w δ q hap hfr s hAdmissible88 h2 hVal01Eq3 h1 h2s h3s hT hB hIndexJ
      exact le_trans (small_mu_ratio_bound D w δ q s hAdmissible88 h2 hVal01Eq3 h1 h2s h3s hcan hT hTwoValLt2 hAuxValueBound hR hDegreeEq22
        hep) (le_max_left _ _)


theorem approximable_family_of_mu_bound : LocalAndDirectionalHypotheses → ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), approximationTestSet D w δ q u L Θ → ∀ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], w (b 3) = maxCoordValuation w b →
      w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb hbCond
  obtain ⟨hsum, hApprox70⟩ := approximable_family_of_square_bound hG K F D u hu w δ q L Θ h
  obtain ⟨hLe17, hΘ⟩ := hApprox70 b hb hbCond
  obtain ⟨h2, hap, hfr, hAuxBound30, hq, hnn, hL, hLamValNe, -, -, -, -, hThetaLeT2⟩ := h
  have hS : RadiusProperties := hG.1.2.1
  have hTi : StrictPairingGapEstimates := hG.1.2.2.2.2.2
  obtain ⟨σ, hσ, hOrdPerm, hb01, hSwapRatio2, hLamVal⟩ := mu_theta_approximation_estimate D w u hu b hb
  subst hσ
  obtain ⟨hFirst2, hSecond12, hqb, hHeightAux, hBlockNorm⟩ :=
    closed_char_zero_height_estimate D w δ q u hu hS h2 hap hfr σ hAuxBound30 hq
  have h2b : w ((u ∘ σ) 2) = maxCoordValuation w (u ∘ σ) := by
    have hlt : w ((u ∘ σ) 2 + (u ∘ σ) 3) < w (-((u ∘ σ) 3)) := by
      rw [hSwapRatio2, Valuation.map_neg, hbCond, hBlockNorm]; exact hsum
    have e : (u ∘ σ) 2 = ((u ∘ σ) 2 + (u ∘ σ) 3) + -((u ∘ σ) 3) := by ring
    rw [e, w.map_add_eq_of_lt_right hlt, Valuation.map_neg, hbCond]
  have hOLtF : ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ σ) := by rw [hOrdPerm, hHeightAux]; exact hnn
  exact closed_char_zero_approximation D w δ q (u ∘ σ) hFirst2 hS hTi h2 hap hfr hSecond12 hOLtF hqb hb01 h2b hbCond
    (by rw [hLamVal, hL]; exact hLamValNe) Θ hΘ hLe17 hThetaLeT2

theorem valuation_delta_scale_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsApproximateDerivation2 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h1 := h.add 1 (-1)
  rw [add_neg_cancel, estimates_imply_dimension_bound.valuation_delta_bound h, Valuation.map_neg, map_one,
    max_self, mul_one, Nat.cast_ofNat] at h1
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact w.map_sub_le (by rw [Valuation.map_neg]; exact h1) (estimates_imply_dimension_bound.valuation_delta_product_bound h)

theorem scaled_delta_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hTwoValEq2 : w 2 ≠ 0)
    {g x : F} (hg : g ≠ 0) (hx : x ≠ 0) :
    w (halfSymbol D δ g (-x) - halfSymbol D δ g x) ≤ w (logDeriv2 D g) := by
  have h2 : (2 : F) ≠ 0 := fun e => hTwoValEq2 (by rw [e, map_zero])
  have hm : w (δ (-x) + δ x - x * δ (-1)) ≤ w 2 * w x := by
    have := h.mul (-1) x
    rw [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul, neg_one_mul, neg_one_mul,
      sub_neg_eq_add] at this
    exact this
  have e : halfSymbol D δ g (-x) - halfSymbol D δ g x =
      ((δ (-x) + δ x - x * δ (-1)) / x + δ (-1)) * logDeriv2 D g / 2 := by
    unfold halfSymbol symbol logDeriv2
    rw [Derivation.map_neg]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 hTwoValEq2), map_mul, mul_comm (w (logDeriv2 D g))]
  refine mul_le_mul' ?_ le_rfl
  refine (w.map_add _ _).trans (max_le ?_ (valuation_delta_scale_bound h))
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]
  exact hm

theorem scaled_delta_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hTwoValEq2 : w 2 ≠ 0)
    {r k : F} (hr : r ≠ 0) (hk : k ≠ 0) :
    w (halfSymbol D δ (r * k) k - halfSymbol D δ r k) ≤ w (logDeriv2 D k) := by
  have hm := estimates_imply_dimension_bound.delta_pair_estimate D h hr hk hk
  rw [estimates_imply_dimension_bound.delta_ratio_estimate, sub_zero] at hm
  have e : halfSymbol D δ (r * k) k - halfSymbol D δ r k = (symbol D δ (r * k) k - symbol D δ r k) / 2 := by
    unfold halfSymbol; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 hTwoValEq2), mul_comm (w (logDeriv2 D k))]
  exact hm

theorem scaled_delta_power_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (hq : QuadraticCorrectionBounds w δ q) {g k : F}
    (hg : g ≠ 0) (hk : k ≠ 0) :
    w (halfSymbol D δ g k) ^ 2 ≤ max (w (quadraticSymbol D δ q g k)) (max (w (logDeriv2 D g)) (w (logDeriv2 D k)) ^ 2) := by
  have hQuotLeOne : ∀ y : F, y ≠ 0 → w (q y / y ^ 2) ≤ 1 := fun y hy => by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hy) 2)]
    exact hq.bound y
  have e : halfSymbol D δ g k ^ 2 = quadraticSymbol D δ q g k - (q g / g ^ 2 * logDeriv2 D k ^ 2 +
      q k / k ^ 2 * logDeriv2 D g ^ 2 + logDeriv2 D g * logDeriv2 D k) := by
    unfold quadraticSymbol; ring
  have hM1 : w (logDeriv2 D g) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D k)) := le_max_left _ _
  have hM2 : w (logDeriv2 D k) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D k)) := le_max_right _ _
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (hQuotLeOne g hg) (pow_le_pow_left' hM2 2)).trans_eq (one_mul _)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (hQuotLeOne k hk) (pow_le_pow_left' hM1 2)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hM1 hM2

theorem scaled_delta_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (h : IsApproximateDerivation2 2 w δ)
    (hfr : QuadraticCorrectionBounds w δ q) (hTwoValEq2 : w 2 ≠ 0) {r x : F} (hr : r ≠ 0) (hx : x ≠ 0) :
    w (halfSymbol D δ r x) ^ 2 ≤ max (w (quadraticSymbol D δ q (r * -x) (-x)))
      (max (w (logDeriv2 D r)) (w (logDeriv2 D x)) ^ 2) := by
  set M := max (w (logDeriv2 D r)) (w (logDeriv2 D x)) with hMDef
  have hnx : -x ≠ 0 := neg_ne_zero.2 hx
  have hom : logDeriv2 D (-x) = logDeriv2 D x := by unfold logDeriv2; rw [map_neg, neg_div_neg_eq]
  have hf := scaled_delta_power_bound D hfr (mul_ne_zero hr hnx) hnx
  have hM : max (w (logDeriv2 D (r * -x))) (w (logDeriv2 D (-x))) ≤ M := by
    rw [estimates_imply_dimension_bound.delta_coordinate_estimate D hr hnx, hom]
    exact max_le ((w.map_add _ _).trans le_rfl) (le_max_right _ _)
  have hFormEq8 := scaled_delta_product_bound D h hTwoValEq2 hr hnx
  rw [hom] at hFormEq8
  have hJetCoeffAux := scaled_delta_coordinate_bound D h hTwoValEq2 hr hx
  have e : halfSymbol D δ r x = halfSymbol D δ (r * -x) (-x) - (halfSymbol D δ (r * -x) (-x) - halfSymbol D δ r (-x)) -
      (halfSymbol D δ r (-x) - halfSymbol D δ r x) := by ring
  have h1 : w (halfSymbol D δ r x) ≤ max (w (halfSymbol D δ (r * -x) (-x))) M := by
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le (le_max_left _ _) ?_)) ?_)
    · exact le_max_of_le_right (hFormEq8.trans (le_max_right _ _))
    · exact le_max_of_le_right (hJetCoeffAux.trans (le_max_left _ _))
  rcases le_max_iff.1 h1 with h2 | h2
  · exact (pow_le_pow_left' h2 2).trans (hf.trans (max_le_max le_rfl (pow_le_pow_left' hM 2)))
  · exact le_max_of_le_right (pow_le_pow_left' h2 2)

theorem scaled_delta_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsApproximateDerivation2 2 w δ) (hTwoValEq2 : w 2 ≠ 0)
    {Θ : Γ} {r x : F} (hr : r ≠ 0) (hx : x ≠ 0) (hg : 1 + r ≠ 0) (hl : logDeriv2 D x ≠ 0)
    (hr1 : w r = 1) (hg1 : w (1 + r) ≤ 1) (hΘ : Θ ≤ w x)
    (h5 : w ((1 + r) * x * halfSymbol D δ x ((1 + r) * x) / logDeriv2 D x) ^ 2 = Θ * w x) :
    w (halfSymbol D δ r x) ≤ w (logDeriv2 D x) := by
  have h2 : (2 : F) ≠ 0 := fun e => hTwoValEq2 (by rw [e, map_zero])
  have hLamVal2 : w (logDeriv2 D x) ≠ 0 := (Valuation.ne_zero_iff w).2 hl
  have hxw : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  set l := w (logDeriv2 D x) with hlDef
  set J := w (halfSymbol D δ x ((1 + r) * x)) with hJDef2
  set g := w (1 + r) with hgDef
  have hScaleEq35 : (g * J) ^ 2 * w x ^ 2 = Θ * w x * l ^ 2 := by
    rw [← h5, map_div₀, map_mul, map_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hLamVal2)]
    simp only [mul_pow]
    rw [mul_right_comm]
  have hY : (g * J) ^ 2 * w x ^ 2 ≤ l ^ 2 * w x ^ 2 := by
    rw [hScaleEq35, sq (w x), mul_comm (l ^ 2)]
    exact mul_le_mul' (mul_le_mul' hΘ le_rfl) le_rfl
  have hA : g * J ≤ l := by
    have := (mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 hxw) 2)).1 hY
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 this
  have e1 : r * symbol D δ r x =
      (1 + r) * symbol D δ (1 + r) x + (δ r - δ (1 + r)) * logDeriv2 D x := by
    have hD : D (1 + r) = D r := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
    unfold symbol logDeriv2
    rw [hD]
    field_simp
    ring
  have hd : w (δ r - δ (1 + r)) ≤ w 2 := by
    have ha := h.add 1 r
    rw [Nat.cast_ofNat, map_one, hr1, max_self, mul_one] at ha
    have e : δ r - δ (1 + r) = -(δ (1 + r) - δ 1 - δ r) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact ha) (estimates_imply_dimension_bound.valuation_delta_product_bound h)
  have e2 := estimates_imply_dimension_bound.delta_pair_estimate D h hg hx hx
  rw [estimates_imply_dimension_bound.delta_ratio_estimate, sub_zero] at e2
  have hValFactor : symbol D δ ((1 + r) * x) x = -(2 * halfSymbol D δ x ((1 + r) * x)) := by
    rw [estimates_imply_dimension_bound.delta_difference_estimate D δ ((1 + r) * x) x]
    unfold halfSymbol
    rw [mul_div_cancel₀ _ h2]
  have hRatio32One : r * symbol D δ r x = -((1 + r) * (symbol D δ ((1 + r) * x) x - symbol D δ (1 + r) x))
      + (1 + r) * -(2 * halfSymbol D δ x ((1 + r) * x)) + (δ r - δ (1 + r)) * logDeriv2 D x := by
    rw [e1, ← hValFactor]; ring
  have hS : w (symbol D δ r x) ≤ w 2 * l := by
    have hScaledEq8 : w (r * symbol D δ r x) = w (symbol D δ r x) := by rw [map_mul, hr1, one_mul]
    rw [← hScaledEq8, hRatio32One]
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [Valuation.map_neg, map_mul]
      exact (mul_le_mul' hg1 e2).trans_eq (one_mul _)
    · rw [map_mul, Valuation.map_neg, map_mul]
      calc g * (w 2 * J) = w 2 * (g * J) := by rw [mul_left_comm]
        _ ≤ w 2 * l := mul_le_mul' le_rfl hA
    · rw [map_mul]
      exact mul_le_mul' hd le_rfl
  unfold halfSymbol
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hTwoValEq2), mul_comm]
  exact hS

theorem bound_of_scaled_j_estimate {a J l t H two : Γ} (hl : l ≠ 0)
    (hIndexJ : (J * l) ^ 2 ≤ max H ((l * max 1 t) ^ 2))
    (hH : a ^ 2 * H ^ 7 ≤ two ^ 7 * l ^ 14) (hT : a ^ 2 * t ^ 14 ≤ two ^ 7) :
    a ^ 2 * J ^ 14 ≤ max (two ^ 7) (a ^ 2) := by
  have hLamNe13 : 0 < l ^ 14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rcases le_max_iff.1 hIndexJ with h | h
  · refine le_max_of_le_left ?_
    rw [← mul_le_mul_iff_left₀ hLamNe13]
    calc a ^ 2 * J ^ 14 * l ^ 14 = a ^ 2 * ((J * l) ^ 2) ^ 7 := by
          rw [← pow_mul, mul_pow, mul_assoc]
      _ ≤ a ^ 2 * H ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ ≤ two ^ 7 * l ^ 14 := hH
  · have hJLeMax : J ≤ max 1 t := by
      have h' := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h
      rw [mul_comm l] at h'
      exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 hl)).1 h'
    rcases le_max_iff.1 hJLeMax with h1 | h1
    · exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h1 14)).trans_eq (mul_one _))
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' h1 14)).trans hT)

theorem valuation_scalar_power_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) (numer8 : F) (h23 : w (b 2) = w (b 3)) :
    w ((b 2 * b 0 * b 1 * b 3) ^ 2 * (numer8 / b 2) ^ 7 / b 2) =
      w (b 0 / b 1) ^ 2 * w (b 1 / b 3) ^ 4 * w numer8 ^ 7 := by
  have e : (b 2 * b 0 * b 1 * b 3) ^ 2 * (numer8 / b 2) ^ 7 / b 2 =
      (b 0 / b 1) ^ 2 * (b 1 / b 3) ^ 4 * (b 3 / b 2) ^ 6 * numer8 ^ 7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
  have e1 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, e1, one_pow, mul_one]

theorem valuation_tuple_scaled_product {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], ∃ τ : Perm (Fin 4), b = u ∘ τ := by
  intro b hb
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), orderWithinPairs w u = u ∘ τ :=
    ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1) * (if w (u 3) < w (u 2) then swap 2 3 else 1),
      by unfold orderWithinPairs; rw [Perm.coe_mul]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨τ, hτ⟩
  · refine ⟨τ * (swap 0 2 * swap 1 3), ?_⟩
    rw [estimates_imply_dimension_bound.swap_pairs_eq_comp_vector, hτ, Perm.coe_mul, Perm.coe_mul]
    funext i
    fin_cases i <;> rfl

theorem valuation_tuple_scaled_power {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], w (b 0) ≤ w (b 1) := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · unfold orderWithinPairs
    split_ifs with h1 h2
    · exact h1.le
    · exact h1.le
    · exact not_lt.1 h1
    · exact not_lt.1 h1
  · show w (orderWithinPairs w u 2) ≤ w (orderWithinPairs w u 3)
    unfold orderWithinPairs
    split_ifs <;> first | exact le_of_lt (by assumption) | exact not_lt.1 (by assumption)

theorem scaled_product_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (L : Γ)
    (hL : w (lam D (orderWithinPairs w u)) = L) : ∀ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], w (lam D b) = L := by
  intro b hb
  obtain ⟨τ, hτ⟩ := valuation_tuple_scaled_product w u (orderWithinPairs w u) (by simp)
  have hs : ∀ i, orderWithinPairs w u i ≠ 0 := fun i => by rw [hτ]; exact hu _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hL
  · rw [← hL]
    show w (logDeriv2 D (orderWithinPairs w u 3 / orderWithinPairs w u 1)) = w (logDeriv2 D (orderWithinPairs w u 1 / orderWithinPairs w u 3))
    rw [← inv_div, estimates_imply_dimension_bound.delta_dimension_estimate D (div_ne_zero (hs 1) (hs 3)),
      Valuation.map_neg]

theorem scaled_power_height_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : quadraticSymbol D δ q g h = quadraticSymbol D δ q h g := by
  unfold quadraticSymbol halfSymbol symbol
  ring

theorem valuation_scalar_scale_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) (E : F) (h23 : w (b 2) = w (b 3)) :
    w ((b 0 * b 1 * b 2 * b 3) ^ 2 * (E / b 2) ^ 7 / b 0) =
      w (b 0 / b 1) * w (b 1 / b 3) ^ 3 * w E ^ 7 := by
  have e : (b 0 * b 1 * b 2 * b 3) ^ 2 * (E / b 2) ^ 7 / b 0 =
      b 0 / b 1 * (b 1 / b 3) ^ 3 * (b 3 / b 2) ^ 5 * E ^ 7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
    try ring
  have e1 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, e1, one_pow, mul_one]

theorem combine_small_theta_error_bounds {a t L H E Θ two : Γ} (ha : a ≤ 1) (hΘ : Θ ≤ 1) (hThetaNe23 : Θ ≠ 0)
    (hl : L ≠ 0) (hH : a ^ 2 * H ^ 7 ≤ two ^ 7 * L ^ 14)
    (hn : (a * Θ ^ 3 * E ^ 7) ^ 7 ≤ two ^ 49 * (Θ ^ 28 * L ^ 98))
    (hs : t * L ^ 2 ≤ max E (a * Θ * H)) : a * t ^ 7 ≤ two ^ 7 := by
  have hn1 : a * Θ ^ 3 * E ^ 7 ≤ two ^ 7 * Θ ^ 4 * L ^ 14 := by
    rw [show two ^ 49 * (Θ ^ 28 * L ^ 98) = (two ^ 7 * Θ ^ 4 * L ^ 14) ^ 7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hE : a * E ^ 7 ≤ two ^ 7 * L ^ 14 := by
    have h3 : (0 : Γ) < Θ ^ 3 := zero_lt_iff.2 (pow_ne_zero 3 hThetaNe23)
    rw [← mul_le_mul_iff_left₀ h3]
    calc a * E ^ 7 * Θ ^ 3 = a * Θ ^ 3 * E ^ 7 := mul_right_comm _ _ _
      _ ≤ two ^ 7 * Θ ^ 4 * L ^ 14 := hn1
      _ = two ^ 7 * L ^ 14 * Θ ^ 3 * Θ := by rw [pow_succ Θ 3]; ac_rfl
      _ ≤ two ^ 7 * L ^ 14 * Θ ^ 3 := mul_le_of_le_one_right' hΘ
  have hLamNe13 : 0 < L ^ 14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rw [← mul_le_mul_iff_left₀ hLamNe13]
  have e : a * t ^ 7 * L ^ 14 = a * (t * L ^ 2) ^ 7 := by
    rw [mul_pow, ← pow_mul, mul_assoc]
  rw [e]
  rcases le_max_iff.1 hs with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hE
  · calc a * (t * L ^ 2) ^ 7 ≤ a * (a * Θ * H) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ = a * a ^ 7 * Θ ^ 7 * H ^ 7 := by rw [mul_pow, mul_pow]; ac_rfl
      _ = a ^ 6 * a ^ 2 * Θ ^ 7 * H ^ 7 := by rw [← pow_succ', ← pow_add]
      _ = (a ^ 6 * Θ ^ 7) * (a ^ 2 * H ^ 7) := by ac_rfl
      _ ≤ 1 * (two ^ 7 * L ^ 14) :=
        mul_le_mul' (mul_le_one' (pow_le_one' ha 6) (pow_le_one' hΘ 7)) hH
      _ = two ^ 7 * L ^ 14 := one_mul _

theorem contracting_product_bound {A B C : Γ} (hB : B ≤ 1) (hC : C < 1) (hA : A ≠ 0) :
    C * (A * B) < A := by
  calc C * (A * B) ≤ C * A := mul_le_mul' le_rfl (mul_le_of_le_one_right' hB)
    _ < 1 * A := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 hA)).2 hC
    _ = A := one_mul A

theorem height_bound_of_global_estimate (hG : LocalAndDirectionalHypotheses) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) {w : Valuation F Γ}
    {δ q : F → F} {L Θ : Γ} (h : approximationTestSet D w δ q u L Θ) {b : Fin 4 → F}
    (hb : b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)]) (h3 : w (b 3) = maxCoordValuation w b)
    (hc : ¬ w (b 0 + b 1) < w (b 1)) :
    w ((b 0 / b 1) ^ 2 * normalizedHalfSymbol D δ b ^ 14) ≤ max (w 2 ^ 7) (w (b 0 / b 1) ^ 2) := by
  have hApprox70 := (approximable_family_of_square_bound hG K F D u hu w δ q L Θ h).2 b hb h3
  obtain ⟨h21, hap, hfr, -, hNuEq10, -, hL, hLamValNe, -, hRadiusEq9, hThetaNe23, -, hThetaLeOne4⟩ := id h
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hTwoValEq2 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hTwoNe2
  obtain ⟨τ, hτ⟩ := valuation_tuple_scaled_product w u b hb
  have hbNe30 : ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have hScaledPower := valuation_tuple_scaled_power w u b hb
  have hLamNe14 := scaled_product_coordinate_bound D w u hu.ne L hL b hb
  have hLamVal2 : w (logDeriv2 D (b 1 / b 3)) = L := hLamNe14
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hbNe30 1) (hbNe30 3)
  have hr : b 0 / b 1 ≠ 0 := div_ne_zero (hbNe30 0) (hbNe30 1)
  rw [if_neg hc] at hApprox70
  have hμ := hApprox70.2
  have hb3Ne : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hbNe30 3)
  have hb13 : w (b 1) < w (b 3) := by
    have : w (b 1 / b 3) < 1 := hμ ▸ hThetaLeOne4
    rwa [map_div₀, div_lt_one₀ (zero_lt_iff.2 hb3Ne)] at this
  have hVal01Eq3 : w (b 0 + b 1) = w (b 1) :=
    le_antisymm ((w.map_add _ _).trans (max_le hScaledPower le_rfl)) (not_lt.1 hc)
  have h23 : w (b 2) = w (b 3) := by
    apply estimates_imply_dimension_bound.valuation_pair_max_bound w (a := b 3) (b := b 2)
    rw [show b 3 + b 2 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg, hVal01Eq3]
    exact hb13
  have hValB0LtB2 : w (b 0) < w (b 2) := h23 ▸ lt_of_le_of_lt hScaledPower hb13
  have hValB1LtB2 : w (b 1) < w (b 2) := h23 ▸ hb13
  set c : Perm (Fin 4) := swap 0 1 * swap 0 2 with hcDef17
  set v := b ∘ ⇑c with hvDef
  have hV0EqB2 : v 0 = b 2 := rfl
  have hv1 : v 1 = b 0 := rfl
  have hThirdEq3 : v 2 = b 1 := rfl
  have hValPos18 : v 3 = b 3 := rfl
  have hσ : u ∘ ⇑(τ * c) = v := by rw [Perm.coe_mul, hvDef, hτ]; rfl
  have hControlled10 : ∀ i, ¬ LocalConfiguration D w (permutePairing i v) := by
    intro i hN
    obtain ⟨-, h1, h2⟩ := hN
    fin_cases i
    · change w (b 2 + b 0) < w (b 0) at h1
      rw [w.map_add_eq_of_lt_left hValB0LtB2] at h1
      exact absurd (h1.trans hValB0LtB2) (lt_irrefl _)
    · change w (b 2 + b 1) < w (b 1) at h1
      rw [w.map_add_eq_of_lt_left hValB1LtB2] at h1
      exact absurd (h1.trans hValB1LtB2) (lt_irrefl _)
    · change w (b 2 + b 3) < w (b 0) at h2
      rw [show b 2 + b 3 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg, hVal01Eq3]
        at h2
      exact absurd (lt_of_le_of_lt hScaledPower h2) (lt_irrefl _)
  have hFirstMax3 : w (v 0) = maxCoordValuation w v := by
    rw [hV0EqB2, hvDef, estimates_imply_dimension_bound.valuation_vector_permutation_bound w b c c.surjective, ← h3, h23]
  have hIs : IsAdmissibleAuxiliaryValue D w δ q v (auxiliaryExpression D δ q v / v 0) := Or.inr ⟨hControlled10, Or.inl ⟨hFirstMax3, rfl⟩⟩
  have hn := hNuEq10 (τ * c) (auxiliaryExpression D δ q v / v 0) (by rw [hσ]; exact hIs)
  rw [hσ, hRadiusEq9] at hn
  unfold nu2 auxiliaryExpression at hn
  rw [Fin.prod_univ_four, hV0EqB2, hv1, hThirdEq3, hValPos18, valuation_scalar_power_bound w b hbNe30 _ h23, hμ] at hn
  set H := w (quadraticSymbol D δ q (-b 0 / b 3) (-b 1 / b 3)) with hHDef
  have hn' : w (b 0 / b 1) ^ 2 * Θ ^ 4 * H ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 14 := by
    rw [show w 2 ^ 49 * (Θ ^ 28 * L ^ 98) = (w 2 ^ 7 * Θ ^ 4 * L ^ 14) ^ 7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hH : w (b 0 / b 1) ^ 2 * H ^ 7 ≤ w 2 ^ 7 * L ^ 14 := by
    rw [mul_right_comm _ (Θ ^ 4), mul_right_comm (w 2 ^ 7)] at hn'
    exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 (pow_ne_zero 4 hThetaNe23))).1 hn'
  have hj := scaled_delta_height_bound D hap hfr hTwoValEq2 hr hx
  have hFormEq8 : b 0 / b 1 * -(b 1 / b 3) = -b 0 / b 3 := by field_simp [hbNe30 1]
  rw [hFormEq8, ← neg_div] at hj
  have hα : w (logDeriv2 D (b 0 / b 1)) = w (normalizedLogDerivRatio D b) * L := by
    unfold normalizedLogDerivRatio; rw [map_div₀, hLamNe14, div_mul_cancel₀ _ hLamValNe]
  have hM : max (w (logDeriv2 D (b 0 / b 1))) (w (logDeriv2 D (b 1 / b 3))) ≤ L * max 1 (w (normalizedLogDerivRatio D b)) := by
    have hl' : w (logDeriv2 D (b 1 / b 3)) = L := hLamNe14
    rw [hα, hl', mul_comm (w (normalizedLogDerivRatio D b))]
    exact max_le ((mul_le_mul' le_rfl (le_max_right _ _)))
      ((mul_le_mul' le_rfl (le_max_left _ _)).trans_eq' (mul_one _))
  have hIndexJ : (w (normalizedHalfSymbol D δ b) * L) ^ 2 ≤ max H ((L * max 1 (w (normalizedLogDerivRatio D b))) ^ 2) := by
    have e : w (normalizedHalfSymbol D δ b) * L = w (halfSymbol D δ (b 0 / b 1) (b 1 / b 3)) := by
      unfold normalizedHalfSymbol; rw [map_div₀, hLamNe14, div_mul_cancel₀ _ hLamValNe]
    rw [e]
    exact hj.trans (max_le_max le_rfl (pow_le_pow_left' hM 2))
  have hRatioLeOne7 : w (b 0 / b 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (hbNe30 1))]; exact hScaledPower
  rw [map_mul, map_pow, map_pow]
  by_cases hTermGtOne : 1 < w (normalizedLogDerivRatio D b)
  swap
  ·
    have e : max 1 (w (normalizedLogDerivRatio D b)) = max (1 : Γ) 0 := by
      rw [max_eq_left (not_lt.1 hTermGtOne), max_eq_left zero_le']
    rw [e] at hIndexJ
    have hStepVal : w (b 0 / b 1) ^ 2 * (0 : Γ) ^ 14 ≤ w 2 ^ 7 := by
      rw [zero_pow (by norm_num), mul_zero]; exact zero_le'
    exact bound_of_scaled_j_estimate hLamValNe hIndexJ hH hStepVal
  have hLLtBlockVal : L < w (logDeriv2 D (b 0 / b 1)) := by
    rw [hα]
    calc L = 1 * L := (one_mul L).symm
      _ < w (normalizedLogDerivRatio D b) * L := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 hLamValNe)).2 hTermGtOne
  have hBlockValNeZero : w (logDeriv2 D (b 0 / b 1)) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hLLtBlockVal)
  have hs : b 2 / b 3 = -1 - b 1 / b 3 - b 0 / b 1 * (b 1 / b 3) := by
    field_simp [hbNe30 1, hbNe30 3]
    first
      | linear_combination hsum
      | linear_combination -hsum
      | linear_combination b 3 * hsum
      | linear_combination -(b 3 * hsum)
  have hDerivEq39 : D (b 1 / b 3) = logDeriv2 D (b 1 / b 3) * (b 1 / b 3) := by
    unfold logDeriv2; rw [div_mul_cancel₀ _ hx]
  have hDerivRatio2 : D (b 0 / b 1) = logDeriv2 D (b 0 / b 1) * (b 0 / b 1) := by
    unfold logDeriv2; rw [div_mul_cancel₀ _ hr]
  have hDerivRatio23 : D (b 2 / b 3) = -(logDeriv2 D (b 1 / b 3) * (b 1 / b 3)) -
      (b 0 / b 1 * (logDeriv2 D (b 1 / b 3) * (b 1 / b 3)) +
        b 1 / b 3 * (logDeriv2 D (b 0 / b 1) * (b 0 / b 1))) := by
    rw [hs, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, hDerivEq39, hDerivRatio2]
    simp only [smul_eq_mul]
    ring
  have hRatio23One : w (b 2 / b 3) = 1 := by rw [map_div₀, h23, div_self hb3Ne]
  have hRatio13ValEqTheta : w (b 1 / b 3) = Θ := hμ
  have hThetaLeOne : Θ ≤ 1 := hThetaLeOne4.le
  have hβ : w (logDeriv2 D (b 2 / b 3)) < w (logDeriv2 D (b 0 / b 1)) := by
    have hxl : w (logDeriv2 D (b 1 / b 3) * (b 1 / b 3)) < w (logDeriv2 D (b 0 / b 1)) := by
      rw [map_mul, hLamVal2, hRatio13ValEqTheta]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hThetaLeOne) hLLtBlockVal
    have eβ : w (logDeriv2 D (b 2 / b 3)) = w (D (b 2 / b 3)) := by
      unfold logDeriv2; rw [map_div₀, hRatio23One, div_one]
    rw [eβ, hDerivRatio23]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact hxl
    · refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hRatioLeOne7) hxl
      · rw [map_mul, map_mul, hRatio13ValEqTheta]
        exact contracting_product_bound hRatioLeOne7 hThetaLeOne4 hBlockValNeZero
  have hTorusVal : w (sumLogDerivRatios D b) = w (logDeriv2 D (b 0 / b 1)) := by
    unfold sumLogDerivRatios; exact w.map_add_eq_of_lt_left hβ
  have hNoControlledApprox : ∀ i, ¬ LocalConfiguration D w (permutePairing i b) := by
    intro i hN
    obtain ⟨-, h1, -⟩ := hN
    fin_cases i
    · change w (b 0 + b 1) < w (b 1) at h1
      exact hc h1
    · change w (b 0 + b 2) < w (b 2) at h1
      rw [w.map_add_eq_of_lt_right hValB0LtB2] at h1
      exact lt_irrefl _ h1
    · change w (b 0 + b 3) < w (b 3) at h1
      rw [w.map_add_eq_of_lt_right (h23 ▸ hValB0LtB2)] at h1
      exact lt_irrefl _ h1
  set X := auxiliaryExpression D δ q (b ∘ swap 0 2) with hLiftEq
  have hXVal : w X = H := by
    rw [hLiftEq, hHDef]
    unfold auxiliaryExpression
    rw [scaled_power_height_bound]
    rfl
  set E' := b 0 * X / b 2 + logDeriv2 D (b 1 / b 3) * sumLogDerivRatios D b with hEDef8
  have hCombinedExpr : IsAdmissibleAuxiliaryValue D w δ q b (b 0 * X / b 2 ^ 2 + logDeriv2 D (b 1 / b 3) * sumLogDerivRatios D b / b 2) :=
    Or.inr ⟨hNoControlledApprox, Or.inr ⟨h3 ▸ lt_of_le_of_lt hScaledPower hb13, h23.trans h3, h3, rfl⟩⟩
  have hn2 := hNuEq10 τ _ (by rw [← hτ]; exact hCombinedExpr)
  rw [← hτ, hRadiusEq9] at hn2
  have hJetSumEq : b 0 * X / b 2 ^ 2 + logDeriv2 D (b 1 / b 3) * sumLogDerivRatios D b / b 2 = E' / b 2 := by
    rw [hEDef8]; field_simp [hbNe30 2]; try ring
  unfold nu2 at hn2
  rw [hJetSumEq, Fin.prod_univ_four, valuation_scalar_scale_bound w b hbNe30 _ h23, hRatio13ValEqTheta] at hn2
  have hsplit : w (normalizedLogDerivRatio D b) * L ^ 2 ≤ max (w E') (w (b 0 / b 1) * Θ * H) := by
    have e1 : logDeriv2 D (b 1 / b 3) * sumLogDerivRatios D b = E' - b 0 * X / b 2 := by rw [hEDef8]; ring
    have e2 : w (logDeriv2 D (b 1 / b 3) * sumLogDerivRatios D b) = w (normalizedLogDerivRatio D b) * L ^ 2 := by
      rw [map_mul, hTorusVal, hα, hLamVal2, sq]; ac_rfl
    have hValFactor : w (b 0 * X / b 2) = w (b 0 / b 1) * Θ * H := by
      have e : b 0 * X / b 2 = b 0 / b 1 * (b 1 / b 3) * (b 3 / b 2) * X := by
        field_simp [hbNe30 1, hbNe30 2, hbNe30 3]
        try ring
      have hRatio32One : w (b 3 / b 2) = 1 := by
        rw [map_div₀, h23, div_self hb3Ne]
      rw [e, map_mul, map_mul, map_mul, hRatio32One, mul_one, hRatio13ValEqTheta, hXVal]
    rw [← e2, e1, ← hValFactor]
    exact w.map_sub _ _
  have hSplitEstimate := combine_small_theta_error_bounds hRatioLeOne7 hThetaLeOne hThetaNe23 hLamValNe hH hn2 hsplit
  have hT : w (b 0 / b 1) ^ 2 * w (normalizedLogDerivRatio D b) ^ 14 ≤ w 2 ^ 7 := by
    have hTwoPowLe11 : w 2 ^ 7 ≤ 1 := pow_le_one' h21.le 7
    calc w (b 0 / b 1) ^ 2 * w (normalizedLogDerivRatio D b) ^ 14 = (w (b 0 / b 1) * w (normalizedLogDerivRatio D b) ^ 7) ^ 2 := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (w 2 ^ 7) ^ 2 := pow_le_pow_left' hSplitEstimate 2
      _ = w 2 ^ 7 * w 2 ^ 7 := sq _
      _ ≤ w 2 ^ 7 * 1 := mul_le_mul' le_rfl hTwoPowLe11
      _ = w 2 ^ 7 := mul_one _
  exact bound_of_scaled_j_estimate hLamValNe hIndexJ hH hT

theorem approximable_family_of_height_bound : LocalAndDirectionalHypotheses → ForallNondegenerateSolutions fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), approximationTestSet D w δ q u L Θ → ∀ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], w (b 3) = maxCoordValuation w b →
      w ((b 0 / b 1) ^ 2 * normalizedHalfSymbol D δ b ^ 14) ≤ max (w 2 ^ 7) (w (b 0 / b 1) ^ 2) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have hApprox70 := (approximable_family_of_square_bound hG K F D u hu w δ q L Θ h).2 b hb h3
  have hP := approximable_family_of_mu_bound hG K F D u hu w δ q L Θ h b hb h3
  obtain ⟨h21, hap, hfr, -, hNuEq10, -, hL, hLamValNe, -, hRadiusEq9, hThetaNe23, -, hThetaLeT2⟩ := id h
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hTwoValEq2 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hTwoNe2
  obtain ⟨τ, hτ⟩ := valuation_tuple_scaled_product w u b hb
  have hbNe30 : ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have hoff : b 0 + b 1 ≠ 0 := by
    rw [hτ]; exact hu.off _ _ (fun e => absurd (τ.injective e) (by decide))
  have hScaledPower := valuation_tuple_scaled_power w u b hb
  have hb1 := hbNe30 1
  have hThreeMax := hbNe30 3
  have hLamNe14 := scaled_product_coordinate_bound D w u hu.ne L hL b hb
  have hl : logDeriv2 D (b 1 / b 3) ≠ 0 := fun e => hLamValNe (by rw [← hLamNe14]; unfold lam; rw [e, map_zero])
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hbNe30 1) (hbNe30 3)
  have hr : b 0 / b 1 ≠ 0 := div_ne_zero (hbNe30 0) (hbNe30 1)
  by_cases hc : w (b 0 + b 1) < w (b 1)
  ·
    rw [if_pos hc] at hApprox70
    refine estimates_imply_dimension_bound.valuation_algebra_estimate b ?_
    have hg : 1 + b 0 / b 1 ≠ 0 := by
      rw [show 1 + b 0 / b 1 = (b 0 + b 1) / b 1 by rw [add_div, div_self (hbNe30 1), add_comm]]
      exact div_ne_zero hoff (hbNe30 1)
    have hScaledEq8 : b 1 * scaledPairSumHalfSymbol D δ b / lam D b = (1 + b 0 / b 1) * (b 1 / b 3) *
        halfSymbol D δ (b 1 / b 3) ((1 + b 0 / b 1) * (b 1 / b 3)) / logDeriv2 D (b 1 / b 3) := by
      rw [show (1 + b 0 / b 1) * (b 1 / b 3) = (b 0 + b 1) / b 3 by field_simp; try ring]
      unfold scaledPairSumHalfSymbol lam
      field_simp
      try ring
    have hr1 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, estimates_imply_dimension_bound.valuation_pair_max_bound w (a := b 1) (b := b 0)
        (by rw [add_comm]; exact hc), div_self ((Valuation.ne_zero_iff w).2 (hbNe30 1))]
    have hg1 : w (1 + b 0 / b 1) ≤ 1 := by
      rw [show 1 + b 0 / b 1 = (b 0 + b 1) / b 1 by
          rw [add_div, div_self (hbNe30 1), add_comm], map_div₀,
        div_le_one₀ ((Valuation.pos_iff w).2 (hbNe30 1))]
      exact hc.le
    have hj := scaled_delta_error_bound D hap hTwoValEq2 hr hx hg hl hr1 hg1 hApprox70.1 (hScaledEq8 ▸ hApprox70.2)
    unfold normalizedHalfSymbol lam
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 hl)]
    exact hj
  ·
    exact height_bound_of_global_estimate hG hu h hb h3 hc

theorem approximation_of_global_estimate (hG : LocalAndDirectionalHypotheses) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) {w : Valuation F Γ}
    {δ q : F → F} {L Θ : Γ} (h : approximationTestSet D w δ q u L Θ) : One D w δ u L Θ := by
  obtain ⟨hs, hApprox70⟩ := approximable_family_of_square_bound hG K F D u hu w δ q L Θ h
  have h2 := approximable_family_of_step_bound hG K F D u hu w δ q L Θ h
  have h3 := approximable_family_of_mu_bound hG K F D u hu w δ q L Θ h
  have h4 := approximable_family_of_height_bound hG K F D u hu w δ q L Θ h
  have hFiltrationList : ∀ b ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)], LocalRadiusBounds D w δ b Θ := fun b hb hbCond =>
    ⟨(hApprox70 b hb hbCond).1, h2 b hb hbCond, h3 b hb hbCond, h4 b hb hbCond, (hApprox70 b hb hbCond).2⟩
  exact ⟨h.2.2.2.2.2.2.1, hs, hFiltrationList _ (by simp), hFiltrationList _ (by simp)⟩

theorem parameter_bound_of_estimates (hG : LocalAndDirectionalHypotheses) (hQ : EmptyIndexAndAuxiliaryBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hNormalized12 : AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B : Set F} (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u)
    (hz : ∀ y, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y).w d) u) :
    ∃ L, L ≠ 0 ∧ secondaryOrder L = 0 ∧ ∀ y, (C.S y).projectedUnitValuation (lam D (orderWithinPairs (C.S y).projectedUnitValuation u)) = L ∧
      ∀ d, (C.S y).w d (lam D (orderWithinPairs ((C.S y).w d) u)) = L := by
  have hI := estimates_imply_agreement_bound hG hQ K F D u hu hNormalized12 B hB C hz
  have hIndexJ := estimates_imply_order_bound hG hQ K F D u hu hNormalized12 B hB C hz
  have hNonzero : ∀ y, lam D (orderWithinPairs (C.S y).projectedUnitValuation u) ≠ 0 := by
    intro y h0
    obtain ⟨q0, hFrobBound2⟩ := (estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u hu hNormalized12 B hB C y).1
    have hValBound32 := ((estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u hu hNormalized12 B hB C y).2 q0 hFrobBound2).1
    have hTwoValLt2 : (C.S y).projectedUnitValuation 2 < 1 := by simpa using (C.S y).small
    have hH := approximable_family_of_power_bound hG K F D u hu (C.S y).projectedUnitValuation (C.S y).δ0 q0 hTwoValLt2 (C.S y).generatorPencil2 hFrobBound2 hValBound32 (hz y).1
    exact hH.1 (by rw [h0, map_zero])
  have hK := product_order_sum_bound C (fun y => lam D (orderWithinPairs (C.S y).projectedUnitValuation u)) hNonzero
    (fun y d hd => hIndexJ y d hd) (fun y d y' d' he => hI.2 y d y' d' he)
  refine ⟨(C.S C.root).projectedUnitValuation (lam D (orderWithinPairs (C.S C.root).projectedUnitValuation u)),
    (Valuation.ne_zero_iff _).mpr (hNonzero C.root), (C.S C.root).real2 _, fun y => ?_⟩
  have hc : (C.S y).projectedUnitValuation (lam D (orderWithinPairs (C.S y).projectedUnitValuation u)) =
      (C.S C.root).projectedUnitValuation (lam D (orderWithinPairs (C.S C.root).projectedUnitValuation u)) :=
    value_comparison_of_dim_le _ _ ((Valuation.ne_zero_iff _).mpr (hNonzero y))
      ((Valuation.ne_zero_iff _).mpr (hNonzero C.root)) (hK y).1
      (((C.S y).real2 _).trans ((C.S C.root).real2 _).symm)
  refine ⟨hc, fun d => ?_⟩
  rw [← hI.1 y d, ← hc]
  exact value_comparison_of_dim_le _ _ ((Valuation.ne_zero_iff _).mpr (hNonzero y))
    ((Valuation.ne_zero_iff _).mpr (hNonzero y)) ((C.S y).size d _)
    (((hK y).2 d).trans ((C.S y).real2 _).symm)

theorem estimates_imply_scaled_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u → ∀ y,
      ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C x hx y
  have hEdgeStep : ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S a).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S a).projectedUnitValuation u ∧
        ∀ e, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S a).w e) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S a).w e) u) →
      (ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S b).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S b).projectedUnitValuation u ∧
        ∀ e, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S b).w e) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact fine_coordinates_of_estimates hG hQ huAdm hNormalized12 hB C b e' (fine_coordinates_uniform_bound huAdm.ne C hE (ha.2 e))
  have hReachTransfer : ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S a).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S a).projectedUnitValuation u ∧
        ∀ e, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S a).w e) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S a).w e) u) →
      (ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S b).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S b).projectedUnitValuation u ∧
        ∀ e, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S b).w e) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact hEdgeStep _ _ hbc ih
  have hReachRoot : ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx : ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u ∧
      ∀ e, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S x).w e) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S x).w e) u := by
    refine ⟨hx, fun e => ?_⟩
    have := fine_coordinates_height_bound (C.S x) e huAdm.ne 1 (by simpa using hx)
    simpa using this
  have hReachRoot2 := hReachTransfer x C.root (hReachRoot x (C.conn x)) hPx
  exact hReachTransfer C.root y (C.conn y) hReachRoot2

theorem estimates_imply_height_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → secondaryOrder L = 0 → (∀ y, (C.S y).projectedUnitValuation (lam D (orderWithinPairs (C.S y).projectedUnitValuation u)) = L ∧
      ∀ d, (C.S y).w d (lam D (orderWithinPairs ((C.S y).w d) u)) = L) →
    ∃ X, X ≠ 0 ∧ secondaryOrder X = 0 ∧ X < L ^ 98 ∧ ∀ y, ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u = X := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C hz L hL hLOrder hTailProps
  have hQ' := hQ K F D u huAdm hNormalized12 B hB C
  obtain ⟨X, hXSpec⟩ := hQ'.1.1
  obtain ⟨t, hBt, -⟩ := C.localSpec C.root
  obtain ⟨d⟩ := estimates_imply_dimension_bound.exists_coordinate_over_closed_field (C.S C.root) hBt.1
  have hBA := estimates_imply_dimension_bound.estimates_imply_coordinate_bound hG hQ K F D u huAdm hNormalized12 B hB C C.root d
  have hX : X ≠ 0 := by rw [← hXSpec C.root]; exact hBA.2
  have hKeyVal : secondaryOrder X = 0 := by
    have hodd : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S C.root).w d) ((C.S C.root).δ d) u) = 0 :=
      hQ'.1.2 C.root |>.1 d
    rw [← hXSpec C.root, ← hBA.1]; exact hodd
  refine ⟨X, hX, hKeyVal, ?_, hXSpec⟩
  have htwo := estimates_imply_dimension_bound.coordinate_max_order_zero (C.S C.root) d
  have hTwoValLt2 : (C.S C.root).w d 2 < 1 := by rw [htwo]; simpa using (C.S C.root).small
  have hBC := (estimates_imply_dimension_bound.estimates_imply_product_bound hG hQ K F D u huAdm hNormalized12 B hB C C.root d).1
  have hnn := (hz C.root).2 d
  have hH := approximable_family_of_power_bound hG K F D u huAdm ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    hTwoValLt2 ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hT := hG.1.2.2.2.2.2 K F D u huAdm ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    hTwoValLt2 ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hep := hH.2.2.1
  rw [(hTailProps C.root).2 d] at hep
  have hDegreeLeOne3 := (valuation_tuple_approximation_bound ((C.S C.root).w d) u (huAdm.ne 0)).1
  rw [← hXSpec C.root, ← hBA.1]
  have hLPowSevenNeZero : L ^ 7 ≠ 0 := pow_ne_zero 7 hL
  have hPow98 : (L ^ 7) ^ 14 = L ^ 98 := by rw [← pow_mul]
  by_cases hN : LocalConfiguration D ((C.S C.root).w d) u
  · obtain ⟨hR, hjs, -⟩ := hT.2.2 hN
    rw [hR, ← hPow98]
    set s := pairMaxRatio ((C.S C.root).w d) u
    set e := ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S C.root).w d) u
    have hSEneZero : s * e ≠ 0 := fun h0 => by rw [h0] at hjs; exact not_lt.2 zero_le hjs
    have h1 : (s * e) ^ 6 * ArithmeticCore.DiophantineExamples.symbolOrMinorSize D ((C.S C.root).w d) ((C.S C.root).δ d) u ^ 8 <
        (s * e) ^ 14 := by
      rw [show (s * e) ^ 14 = (s * e) ^ 6 * (s * e) ^ (7 + 1) by rw [← pow_add]]
      exact mul_lt_mul_left_of_ne_zero3 (pow_ne_zero 6 hSEneZero) (pow_succ_lt_pow_succ hjs 7)
    refine lt_of_lt_of_le h1 (pow_le_pow_left' ?_ 14)
    rw [hep]
    calc s * (s * L ^ 7) ≤ 1 * (1 * L ^ 7) := by gcongr
      _ = L ^ 7 := by rw [one_mul, one_mul]
  · obtain ⟨hs1, hR⟩ := hT.2.1 hN
    rw [hR, ← hPow98, hep]
    set s := pairMaxRatio ((C.S C.root).w d) u
    have h1 : s * (s * L ^ 7) < L ^ 7 :=
      calc s * (s * L ^ 7) ≤ 1 * (s * L ^ 7) := by gcongr
        _ = s * L ^ 7 := one_mul _
        _ < L ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.2 hLPowSevenNeZero) hs1
    have := pow_succ_lt_pow_succ h1 13
    exact this

theorem estimates_imply_parameter_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → secondaryOrder L = 0 → (∀ y, (C.S y).projectedUnitValuation (lam D (orderWithinPairs (C.S y).projectedUnitValuation u)) = L ∧
      ∀ d, (C.S y).w d (lam D (orderWithinPairs ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ secondaryOrder Θ = 0 ∧ Θ < 1 ∧ ∀ y, ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u = Θ ^ 28 * L ^ 98 := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C hz L hL hLOrder hTailProps
  obtain ⟨X, hX, hKeyVal, hXAux, hXSpec⟩ := estimates_imply_height_bound hG hQ K F D u huAdm hNormalized12 B hB C hz L hL hLOrder hTailProps
  obtain ⟨Θ, hΘ, hThetaOrder, hCubeBound2, -⟩ := compare_powers_of_zero_order hX hL hKeyVal hLOrder
  refine ⟨Θ, hΘ, hThetaOrder, ?_, fun y => by rw [hXSpec y, hCubeBound2]⟩
  by_contra hc
  have h1 : (1 : Γ) ≤ Θ ^ 28 := by
    have := pow_le_pow_left' (not_lt.1 hc) 28
    rwa [one_pow] at this
  have h2 : L ^ 98 ≤ X := by
    rw [hCubeBound2]
    calc L ^ 98 = 1 * L ^ 98 := (one_mul _).symm
      _ ≤ Θ ^ 28 * L ^ 98 := mul_le_mul' h1 le_rfl
  exact absurd hXAux (not_lt.2 h2)

theorem bound_of_pow_seven_le_theta_four {x Θ L : Γ} (hΘ : Θ ≤ 1) (h : x ^ 7 ≤ Θ ^ 4 * L ^ 7) :
    x ^ 14 ≤ Θ ^ 4 * L ^ 14 := by
  calc x ^ 14 = (x ^ 7) ^ 2 := by rw [← pow_mul]
    _ ≤ (Θ ^ 4 * L ^ 7) ^ 2 := pow_le_pow_left₀ zero_le h 2
    _ = (Θ ^ 4) ^ 2 * L ^ 14 := by rw [mul_pow, ← pow_mul L]
    _ ≤ Θ ^ 4 * L ^ 14 :=
      mul_le_mul' (by rw [sq]; exact mul_le_of_le_one_left' (pow_le_one₀ zero_le hΘ)) le_rfl

theorem bound_of_sq_eq_theta_mul_sq {x Θ L : Γ} (hΘ : Θ ≤ 1) (h : x ^ 2 = Θ * L ^ 2) :
    x ^ 14 ≤ Θ ^ 4 * L ^ 14 := by
  calc x ^ 14 = (x ^ 2) ^ 7 := by rw [← pow_mul]
    _ = Θ ^ 7 * L ^ 14 := by rw [h, mul_pow, ← pow_mul]
    _ ≤ Θ ^ 4 * L ^ 14 := mul_le_mul' (pow_le_pow_right_of_le_one' hΘ (by norm_num)) le_rfl

theorem scaled_bound_of_pow_fourteen_le {t y Θ L : Γ} (h : y ^ 14 ≤ Θ ^ 4 * L ^ 14) :
    (t * y ^ 2) ^ 7 ≤ t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
  calc (t * y ^ 2) ^ 7 = t ^ 7 * y ^ 14 := by rw [mul_pow, ← pow_mul]
    _ ≤ t ^ 7 * (Θ ^ 4 * L ^ 14) := mul_le_mul' le_rfl h
    _ = t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by rw [← pow_mul L, mul_assoc]

theorem combine_theta_power_bounds {t b x Θ L : Γ} (hb : b ^ 7 ≤ Θ ^ 4) (hx : x ^ 7 ≤ Θ ^ 4 * L ^ 7)
    (hΘ : Θ ≤ 1) : (t * (b * L * x)) ^ 7 ≤ t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
  have h4 : Θ ^ 4 ≤ 1 := pow_le_one₀ zero_le hΘ
  calc (t * (b * L * x)) ^ 7 = t ^ 7 * b ^ 7 * L ^ 7 * x ^ 7 := by simp only [mul_pow]; ac_rfl
    _ ≤ t ^ 7 * Θ ^ 4 * L ^ 7 * (Θ ^ 4 * L ^ 7) := by gcongr
    _ ≤ t ^ 7 * Θ ^ 4 * L ^ 7 * (1 * L ^ 7) := by gcongr
    _ = t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
      rw [one_mul, mul_assoc (t ^ 7 * Θ ^ 4), ← pow_add, ← pow_mul]

theorem theta_four_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : quadraticSymbol D δ q g h = quadraticSymbol D δ q h g := by
  unfold quadraticSymbol
  rw [square_max_product_estimate D δ g h]
  ring

theorem theta_four_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (frob : QuadraticCorrectionBounds w δ q) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (quadraticSymbol D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hQGDivSqLeOne : w (q g / g ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact frob.bound g
  have hQHDivSqLeOne : w (q h / h ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact frob.bound h
  have hJetValLeSize : w (halfSymbol D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hBlockGValLeSize : w (logDeriv2 D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have hBlockHValLeSize : w (logDeriv2 D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold quadraticSymbol
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le hJetValLeSize 2
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q g / g ^ 2) * w (logDeriv2 D h) ^ 2 ≤ 1 * (size D w δ g h * size D w δ g h) :=
          mul_le_mul' hQGDivSqLeOne (by rw [sq]; exact mul_le_mul' hBlockHValLeSize hBlockHValLeSize)
      _ = _ := one_mul _
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q h / h ^ 2) * w (logDeriv2 D g) ^ 2 ≤ 1 * (size D w δ g h * size D w δ g h) :=
          mul_le_mul' hQHDivSqLeOne (by rw [sq]; exact mul_le_mul' hBlockGValLeSize hBlockGValLeSize)
      _ = _ := one_mul _
  · rw [map_mul, sq]; exact mul_le_mul' hBlockGValLeSize hBlockHValLeSize

theorem theta_four_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hPathApprox6 : IsApproximateDerivation2 2 w δ) (hTwoValEq2 : w 2 ≠ 0)
    {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) :
    w (halfSymbol D δ (1 / x) k) ≤ max (w (halfSymbol D δ x k)) (w (logDeriv2 D k)) := by
  have a := error_ratio_estimate D hPathApprox6 hTwoValEq2 hx hk
  have e : halfSymbol D δ (1 / x) k = (halfSymbol D δ x k + halfSymbol D δ (1 / x) k) - halfSymbol D δ x k := by ring
  rw [e]
  exact (w.map_sub _ _).trans (max_le (le_max_of_le_right a) (le_max_left _ _))

theorem valuation_pair_product_bound {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ^ 7 ≤ M) (hb : w b ^ 7 ≤ M) : w (a + b) ^ 7 ≤ M := by
  refine (pow_le_pow_left₀ zero_le (w.map_add a b) 7).trans ?_
  rcases le_total (w a) (w b) with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem valuation_pair_difference_bound2 {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ^ 7 ≤ M) (hb : w b ^ 7 ≤ M) : w (a - b) ^ 7 ≤ M := by
  rw [sub_eq_add_neg]
  exact valuation_pair_product_bound ha (by rw [Valuation.map_neg]; exact hb)

theorem mul_max_pow_le_of_bounds {c x y K : Γ} {n : ℕ} (hx : (c * x) ^ n ≤ K) (hy : (c * y) ^ n ≤ K) :
    (c * max x y) ^ n ≤ K := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem scaled_max_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0)
    (hs0 : b 0 + b 1 ≠ 0) :
    sumLogDerivRatios D b * (((b 0 + b 1) / b 3 + -b 1 / b 3) * (1 + (b 0 + b 1) / b 3)) =
      (b 0 + b 1) / b 3 * ((1 + 2 * ((b 0 + b 1) / b 3) + -b 1 / b 3) *
        logDeriv2 D ((b 0 + b 1) / b 3) - (1 + (b 0 + b 1) / b 3) * logDeriv2 D (-b 1 / b 3)) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have e2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination hsum
  have hSum013NeZero : b 0 + b 1 + b 3 ≠ 0 := by
    intro h; apply h2; rw [e2, h, neg_zero]
  unfold sumLogDerivRatios
  rw [estimates_imply_dimension_bound.local_difference_estimate D h0 h1, estimates_imply_dimension_bound.local_difference_estimate D h2 h3,
    estimates_imply_dimension_bound.local_difference_estimate D hs0 h3, neg_div, square_max_pair_estimate,
    estimates_imply_dimension_bound.local_difference_estimate D h1 h3]
  rw [e2]
  unfold logDeriv2
  simp only [map_neg, map_add]
  field_simp
  ring

theorem combine_field_product_bounds {F : Type} [Field F] {β U a l g xBase2 yBase xExpr yExpr : F} (hU : U ≠ 0)
    (hg : g * ((β + U) * (1 + β)) = β * ((1 + 2 * β + U) * a - (1 + β) * l))
    (hX : xExpr = β ^ 2 * xBase2 + β * l * (a - l))
    (hY : yExpr = (β / U) ^ 2 * yBase + β / U * -l * ((a - l) - -l)) :
    l * g * ((β + U) * (1 + β)) = xExpr - U ^ 2 * yExpr - 2 * (β ^ 2 * xBase2) +
      β ^ 2 * (yBase + xBase2 - l ^ 2) + 2 * (β * l * (β * a)) := by
  rw [show l * g * ((β + U) * (1 + β)) = l * (g * ((β + U) * (1 + β))) by ring, hg, hX, hY]
  field_simp
  ring

theorem parameter_approximation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (s : Fin 4 → F) (h1b : 1 + (s 0 + s 1) / s 3 ≠ 0) :
    hAConditions D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 =
      ((s 0 + s 1) / s 3) ^ 2 * quadraticSymbol D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) +
      (s 0 + s 1) / s 3 * logDeriv2 D (-s 1 / s 3) * (logDeriv2 D ((s 0 + s 1) / s 3) - logDeriv2 D (-s 1 / s 3)) := by
  unfold hAConditions; dsimp only
  exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)

theorem parameter_estimate_of_global_bound (hG : LocalAndDirectionalHypotheses) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    {w : Valuation F Γ} {δ q : F → F} (h2 : w 2 < 1) (hPathApprox6 : IsApproximateDerivation2 2 w δ) (frob : QuadraticCorrectionBounds w δ q)
    {U β : F} (hU : U ≠ 0) (hβ : β ≠ 0) :
    w (quadraticSymbol D δ q (1 / U) (β / U) + quadraticSymbol D δ q U β - logDeriv2 D U ^ 2) ≤
      w 2 * max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) ^ 2 := by
  have hTwoNe16 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have hTwoValEq2 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hTwoNe16
  have hCocycle3 := hG.1.1.2.1 K F D u hu w δ q h2 hPathApprox6 frob
  have hiU : 1 / U ≠ 0 := one_div_ne_zero hU
  have hBlockInv2 : logDeriv2 D (1 / U) = -logDeriv2 D U := by
    rw [one_div]; exact estimates_imply_dimension_bound.delta_dimension_estimate D hU
  have wi : w (logDeriv2 D (1 / U)) = w (logDeriv2 D U) := by rw [hBlockInv2, Valuation.map_neg]
  have hJetValLeMax : w (halfSymbol D δ U β) ≤ max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) :=
    le_max_left _ _
  have mU : w (logDeriv2 D U) ≤ max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) :=
    le_max_of_le_right (le_max_left _ _)
  have hBlockBetaValLeMax : w (logDeriv2 D β) ≤ max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) :=
    le_max_of_le_right (le_max_right _ _)
  have hRankInv : w (halfSymbol D δ (1 / U) β) ≤ max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) :=
    (theta_four_height_estimate D hPathApprox6 hTwoValEq2 hU hβ).trans (max_le hJetValLeMax hBlockBetaValLeMax)
  have hSizeUB : size D w δ U β ≤ max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) :=
    max_le hJetValLeMax (max_le mU hBlockBetaValLeMax)
  have hSizeInvU : size D w δ (1 / U) β ≤ max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) :=
    max_le hRankInv (max_le (wi ▸ mU) hBlockBetaValLeMax)
  have hSizeBInv : size D w δ β (1 / U) ≤ max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) := by
    refine max_le ?_ (max_le hBlockBetaValLeMax (wi ▸ mU))
    rw [square_max_product_estimate D δ β (1 / U), Valuation.map_neg]; exact hRankInv
  have hSizeInvInv : size D w δ (1 / U) (1 / U) ≤
      max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) := by
    refine max_le ?_ (max_le (wi ▸ mU) (wi ▸ mU))
    have : halfSymbol D δ (1 / U) (1 / U) = 0 := by
      unfold halfSymbol; rw [estimates_imply_dimension_bound.delta_ratio_estimate]; simp
    rw [this, map_zero]; exact zero_le
  have hSizeOne2 : size D w δ 1 β ≤ max (w (halfSymbol D δ U β)) (max (w (logDeriv2 D U)) (w (logDeriv2 D β))) := by
    refine max_le ((error_coordinate_estimate D hPathApprox6 hTwoValEq2 β).trans hBlockBetaValLeMax) (max_le ?_ hBlockBetaValLeMax)
    have : logDeriv2 D 1 = 0 := by unfold logDeriv2; rw [Derivation.map_one_eq_zero, zero_div]
    rw [this, map_zero]; exact zero_le
  have e1 := (hCocycle3 β (1 / U) (1 / U) hβ hiU hiU).1
  have e2 := (hCocycle3 (1 / U) (1 / U) (1 / U) hiU hiU hiU).2.2.1
  have hValFactor := (hCocycle3 U β (1 / U) hU hβ hiU).1
  have hRatio32One := (hCocycle3 1 β 1 one_ne_zero hβ one_ne_zero).1
  rw [mul_one_div_cancel hU] at hValFactor
  rw [mul_one] at hRatio32One
  rw [wi, hBlockInv2, neg_sq] at e2
  have hTripleFormRatio : quadraticSymbol D δ q (1 / U) (β / U) = quadraticSymbol D δ q (β * (1 / U)) (1 / U) := by
    rw [theta_four_coordinate_estimate, mul_one_div]
  have hTripleFormSwap : quadraticSymbol D δ q β (1 / U) = quadraticSymbol D δ q (1 / U) β := theta_four_coordinate_estimate D δ q _ _
  have e : quadraticSymbol D δ q (1 / U) (β / U) + quadraticSymbol D δ q U β - logDeriv2 D U ^ 2 =
      (quadraticSymbol D δ q (β * (1 / U)) (1 / U) - quadraticSymbol D δ q β (1 / U) - quadraticSymbol D δ q (1 / U) (1 / U)) +
      (quadraticSymbol D δ q (1 / U) (1 / U) - logDeriv2 D U ^ 2) -
      (quadraticSymbol D δ q 1 β - quadraticSymbol D δ q U β - quadraticSymbol D δ q (1 / U) β) -
      (quadraticSymbol D δ q 1 β - quadraticSymbol D δ q 1 β - quadraticSymbol D δ q 1 β) := by
    rw [hTripleFormRatio, hTripleFormSwap]; ring
  rw [e]
  refine w.map_sub_le (w.map_sub_le (w.map_add_le ?_ ?_) ?_) ?_
  · exact e1.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le hSizeBInv hSizeInvInv) 2))
  · exact e2.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le mU 2))
  · exact hValFactor.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le hSizeUB hSizeInvU) 2))
  · exact hRatio32One.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le hSizeOne2 hSizeOne2) 2))

example {Θ : Γ} (h : Θ ≤ 1) : Θ ^ 7 ≤ Θ ^ 4 := pow_le_pow_right_of_le_one' h (by norm_num)
example {t : Γ} (h : t ≤ 1) : t ^ 7 ≤ 1 := pow_le_one₀ zero_le h

theorem uniform_bound_of_global_estimate (hG : LocalAndDirectionalHypotheses) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    {w : Valuation F Γ} {δ q : F → F} {L Θ : Γ} (h : approximationTestSet D w δ q u L Θ)
    (hO : One D w δ u L Θ) (hDegreeEq22 : pairMaxRatio w u = 1) :
    w (sumLogDerivRatios D u) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 7 := by
  obtain ⟨h2, hPathApprox6, frob, -, hNuEq10, hnn, -, hLamValNe, -, hRadiusEq9, -, -, hThetaLeOne4⟩ := h
  obtain ⟨hLamNe14, hs, hFiltration13, -⟩ := hO
  have h0 := hu.ne 0; have h1 := hu.ne 1; have h2' := hu.ne 2; have h3 := hu.ne 3
  have hTwoNe16 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have hTwoValEq2 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hTwoNe16
  have hUnitVal10 : w 2 ≤ 1 := h2.le
  have hThetaLeOne2 : Θ ≤ 1 := hThetaLeOne4.le
  have hle := estimates_imply_dimension_bound.valuation_swap_pairs_max w u
  have hValNe31 : maxCoordValuation w u ≠ 0 := ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).2 h0) (hle 0))
  have hMinMaxEq : min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) = maxCoordValuation w u := by
    unfold pairMaxRatio at hDegreeEq22; rwa [div_eq_one_iff_eq hValNe31] at hDegreeEq22
  have hMax01EqNorm : max (w (u 0)) (w (u 1)) = maxCoordValuation w u := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have := min_le_left (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [hMinMaxEq] at this
  have hMax23EqNorm : max (w (u 2)) (w (u 3)) = maxCoordValuation w u := by
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    have := min_le_right (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [hMinMaxEq] at this
  have hSum23 : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have hPair23Lt3 : w (u 2 + u 3) < maxCoordValuation w u := by rw [hSum23, Valuation.map_neg]; exact hs
  have hVal01Eq4 : w (u 0) = w (u 1) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [hMax01EqNorm] at this; rw [this] at hs; exact lt_irrefl _ hs
  have hSmallB : w (u 2) = w (u 3) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [hMax23EqNorm] at this; rw [this] at hPair23Lt3; exact lt_irrefl _ hPair23Lt3
  have projectedUnitValuation : w (u 0) = maxCoordValuation w u := by rw [← hMax01EqNorm, hVal01Eq4, max_self]
  have hValU1EqNorm : w (u 1) = maxCoordValuation w u := by rw [← hVal01Eq4]; exact projectedUnitValuation
  have hu2Max : w (u 2) = maxCoordValuation w u := by rw [← hMax23EqNorm, hSmallB, max_self]
  have hValU3EqNorm : w (u 3) = maxCoordValuation w u := by rw [← hSmallB]; exact hu2Max
  have wall : ∀ i, w (u i) = maxCoordValuation w u := by
    intro i; fin_cases i
    exacts [projectedUnitValuation, hValU1EqNorm, hu2Max, hValU3EqNorm]
  have rat : ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, wall i, wall j, div_self hValNe31]
  have hc : w (u 0 + u 1) < w (u 1) := by rw [hValU1EqNorm]; exact hs
  have hReindexEq3 : orderWithinPairs w u = u := by unfold orderWithinPairs; simp [hVal01Eq4, hSmallB]
  rw [hReindexEq3] at hLamNe14 hFiltration13
  obtain ⟨-, c2, hFineThree, -, hDerivedBound5⟩ := hFiltration13 hValU3EqNorm
  rw [if_pos hc, rat 1 3, mul_one] at hDerivedBound5
  rw [rat 1 3, one_pow, div_one, map_mul, rat 0 1, one_mul, map_pow] at hFineThree
  have hMaxLeThetaPowFour : max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ≤ Θ ^ 4 :=
    max_le (mul_le_of_le_one_left' (pow_le_one₀ zero_le hUnitVal10))
      (pow_le_pow_right_of_le_one' hThetaLeOne2 (by norm_num))
  have hTheta4_2 : Θ ^ 4 ≤ 1 := pow_le_one₀ zero_le hThetaLeOne2
  have hRatioPow3 : w ((u 0 + u 1) / u 3) ^ 7 ≤ Θ ^ 4 := c2.trans hMaxLeThetaPowFour
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hSumRatioNeZero : ((u 0 + u 1) / u 3) ≠ 0 := div_ne_zero hs0 h3
  have hRatioNe17 : (-u 1 / u 3) ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hl : logDeriv2 D (-u 1 / u 3) = lam D u := by
    rw [neg_div, square_max_pair_estimate]; rfl
  have wl : w (logDeriv2 D (-u 1 / u 3)) = L := by rw [hl, hLamNe14]
  have hLamNe17 : lam D u ≠ 0 := fun e => hLamValNe (by rw [← hLamNe14, e, map_zero])
  have hBlockRatioPowSevenLe : w (logDeriv2 D (u 0 / u 1)) ^ 7 ≤ Θ ^ 4 * L ^ 7 := by
    have e : logDeriv2 D (u 0 / u 1) = normalizedLogDerivRatio D u * lam D u := by
      unfold normalizedLogDerivRatio; exact (div_mul_cancel₀ _ hLamNe17).symm
    rw [e, map_mul, hLamNe14, mul_pow]
    exact mul_le_mul' (hFineThree.trans hMaxLeThetaPowFour) le_rfl
  have hProdPow : w (((u 0 + u 1) / u 3) * logDeriv2 D ((u 0 + u 1) / u 3)) ^ 7 ≤ Θ ^ 4 * L ^ 7 := by
    have e := error_power_estimate D hu.ne hs0
    have e' : ((u 0 + u 1) / u 3) * logDeriv2 D ((u 0 + u 1) / u 3) = ((u 0 + u 1) / u 3) * logDeriv2 D (-u 1 / u
        3) + u 1 / u 3 * (u 0 / u 1 * logDeriv2 D (u 0 / u 1)) := by
      rw [← e]; ring
    rw [e']
    refine valuation_pair_product_bound ?_ ?_
    · rw [map_mul, wl, mul_pow]; exact mul_le_mul' hRatioPow3 le_rfl
    · rw [map_mul, map_mul, rat 1 3, rat 0 1, one_mul, one_mul]; exact hBlockRatioPowSevenLe
  have hRankPow : (w ((u 0 + u 1) / u 3) * w (halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) ^ 14 ≤ Θ ^ 4 * L
      ^ 14 := by
    have hScaledEq4 : u 1 * scaledPairSumHalfSymbol D δ u = ((u 0 + u 1) / u 3) * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
      unfold scaledPairSumHalfSymbol; field_simp
    rw [hScaledEq4, map_div₀, hLamNe14, div_pow] at hDerivedBound5
    have hSqEq4 : w (((u 0 + u 1) / u 3) * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 = Θ * L ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 hLamValNe)).1 hDerivedBound5
    have hRatio13Aux := error_product_estimate D hPathApprox6 hTwoValEq2 (div_ne_zero h1 h3) hSumRatioNeZero
    rw [← neg_div] at hRatio13Aux
    have hRatioJetProductLe : w ((u 0 + u 1) / u 3) * w (halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
        max (w (((u 0 + u 1) / u 3) * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (((u 0 + u 1) / u
            3) * logDeriv2 D ((u 0 + u 1) / u 3))) := by
      rw [← map_mul]
      have e : ((u 0 + u 1) / u 3) * halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) = ((u 0 + u 1) / u 3)
          * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3) +
          ((u 0 + u 1) / u 3) * (halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) - halfSymbol D δ (u 1 / u 3) ((u 0
              + u 1) / u 3)) := by ring
      rw [e]
      refine (w.map_add _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul, map_mul]; exact mul_le_mul' le_rfl hRatio13Aux
    refine (pow_le_pow_left₀ zero_le hRatioJetProductLe 14).trans ?_
    rcases le_total (w (((u 0 + u 1) / u 3) * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (((u 0 +
        u 1) / u 3) * logDeriv2 D ((u 0 + u 1) / u 3))) with hh | hh
    · rw [max_eq_right hh]; exact bound_of_pow_seven_le_theta_four hThetaLeOne2 hProdPow
    · rw [max_eq_left hh]; exact bound_of_sq_eq_theta_mul_sq hThetaLeOne2 hSqEq4
  have hNegPow2 : (w ((u 0 + u 1) / u 3) * w (logDeriv2 D (-u 1 / u 3))) ^ 14 ≤ Θ ^ 4 * L ^ 14 :=
    bound_of_pow_seven_le_theta_four hThetaLeOne2 (by rw [wl, mul_pow]; exact mul_le_mul' hRatioPow3 le_rfl)
  have hBlockPow : (w ((u 0 + u 1) / u 3) * w (logDeriv2 D ((u 0 + u 1) / u 3))) ^ 14 ≤ Θ ^ 4 * L ^ 14 :=
    bound_of_pow_seven_le_theta_four hThetaLeOne2 (by rw [← map_mul]; exact hProdPow)
  have hM : (w ((u 0 + u 1) / u 3) * max (w (halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w (logDeriv2
      D (-u 1 / u 3))) (w (logDeriv2 D ((u 0 + u 1) / u 3))))) ^ 14 ≤
      Θ ^ 4 * L ^ 14 := mul_max_pow_le_of_bounds hRankPow (mul_max_pow_le_of_bounds hNegPow2 hBlockPow)

  have hK : w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u = (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := by
    rw [hRadiusEq9]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have hControlledApprox : LocalConfiguration D w u := ⟨hnn, hc, by rw [hValU3EqNorm, ← hValU1EqNorm]; exact hc⟩
  have hac := estimates_imply_dimension_bound.swap_pairs_eq_comp_perm2 u
  have hControlled3 : LocalConfiguration D w (swapPairs3 u) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [estimates_imply_dimension_bound.swap_pairs_coordinate_bound, hac, estimates_imply_dimension_bound.coordinate_scale_bound]
      exact hnn
    · show w (u 2 + u 3) < w (u 3)
      rw [hValU3EqNorm]; exact hPair23Lt3
    · show w (u 2 + u 3) < w (u 1)
      rw [hValU1EqNorm]; exact hPair23Lt3
  have hPairSumBound2 : w (hAConditions D δ q u) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := hNuEq10 1 (hAConditions D δ q u / u 0)
    simp only [Equiv.Perm.coe_one, Function.comp_id] at n
    have n' := n (Or.inl ⟨hControlledApprox, rfl⟩)
    rw [hK] at n'
    unfold nu2 at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have hScaleEq35 : (∏ i, u i) ^ 2 * (hAConditions D δ q u / u 0) ^ 7 / u 0 =
        hAConditions D δ q u ^ 7 * ((u 1 / u 0) ^ 2 * (u 2 / u 0) ^ 2 * (u 3 / u 0) ^ 2) := by
      rw [Fin.prod_univ_four]; field_simp
    rw [hScaleEq35] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have N2 : w (hAConditions D δ q (swapPairs3 u)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := hNuEq10 (swap 0 2 * swap 1 3) (hAConditions D δ q (swapPairs3 u) / swapPairs3 u 0)
    rw [← hac] at n
    have n' := n (Or.inl ⟨hControlled3, rfl⟩)
    rw [hK] at n'
    unfold nu2 at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have hScaleEq35 : (∏ i, swapPairs3 u i) ^ 2 * (hAConditions D δ q (swapPairs3 u) / swapPairs3 u 0) ^ 7 / swapPairs3 u 0 =
        hAConditions D δ q (swapPairs3 u) ^ 7 * ((u 3 / u 2) ^ 2 * (u 0 / u 2) ^ 2 * (u 1 / u 2) ^ 2) := by
      rw [Fin.prod_univ_four]
      show (u 2 * u 3 * u 0 * u 1) ^ 2 * (hAConditions D δ q (swapPairs3 u) / u 2) ^ 7 / u 2 = _
      field_simp
    rw [hScaleEq35] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have hOnePlus : 1 + ((u 0 + u 1) / u 3) = -u 2 / u 3 := by
    field_simp; linear_combination hSum23
  have h1b : 1 + ((u 0 + u 1) / u 3) ≠ 0 := by rw [hOnePlus]; exact div_ne_zero (neg_ne_zero.2 h2') h3
  have hOneAddSumRatioValOne : w (1 + ((u 0 + u 1) / u 3)) = 1 := by rw [hOnePlus, neg_div, Valuation.map_neg, rat]
  have hSumRatio2 : ((u 0 + u 1) / u 3) + (-u 1 / u 3) = u 0 / u 3 := by ring
  have hSumOne3 : w (((u 0 + u 1) / u 3) + (-u 1 / u 3)) = 1 := by rw [hSumRatio2, rat]
  have hNegRatio13ValOne : w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, rat]
  have hX := parameter_approximation_estimate D δ q u h1b
  have hY := parameter_approximation_estimate D δ q (swapPairs3 u)
    (show 1 + (u 2 + u 3) / u 1 ≠ 0 by
      rw [show 1 + (u 2 + u 3) / u 1 = -u 0 / u 1 by
        field_simp; linear_combination hu.eq.symm.trans (Fin.sum_univ_four u) |>.symm]
      exact div_ne_zero (neg_ne_zero.2 h0) h1)

  simp only [show swapPairs3 u 0 = u 2 from rfl, show swapPairs3 u 1 = u 3 from rfl,
    show swapPairs3 u 3 = u 1 from rfl] at hY
  have hInvRatio2 : -u 3 / u 1 = 1 / (-u 1 / u 3) := by field_simp
  have hQuot5 : (u 2 + u 3) / u 1 = ((u 0 + u 1) / u 3) / (-u 1 / u 3) := by
    rw [hSum23]; field_simp
  have hBlockInv2 : logDeriv2 D (1 / (-u 1 / u 3)) = -logDeriv2 D (-u 1 / u 3) := by
    rw [one_div]; exact estimates_imply_dimension_bound.delta_dimension_estimate D hRatioNe17
  have hBlockQuot : logDeriv2 D (((u 0 + u 1) / u 3) / (-u 1 / u 3)) = logDeriv2 D ((u 0 + u 1) / u 3) - logDeriv2 D (-u 1 / u
      3) :=
    estimates_imply_dimension_bound.local_difference_estimate D hSumRatioNeZero hRatioNe17
  rw [hInvRatio2, hQuot5, hBlockInv2, hBlockQuot] at hY
  have hSumEqZero : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hg := scaled_max_power_estimate D hu.ne hSumEqZero hs0
  have hXYEstimate := combine_field_product_bounds hRatioNe17 hg hX hY
  have valuation_second_log_deriv_diff_eq_one : w (hAConditions D δ q u * (1 + ((u 0 + u 1) / u 3)) ^ 2) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 :=
      by
    rw [map_mul, map_pow, hOneAddSumRatioValOne, one_pow, mul_one]; exact hPairSumBound2
  have hSwapFix : w ((-u 1 / u 3) ^ 2 * (hAConditions D δ q (swapPairs3 u) * (1 + ((u 0 + u 1) / u 3) / (-u 1 / u 3))
      ^ 2)) ^ 7 ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have e : 1 + ((u 0 + u 1) / u 3) / (-u 1 / u 3) = -u 0 / u 1 := by
      field_simp; ring
    rw [map_mul, map_pow, hNegRatio13ValOne, one_pow, one_mul, map_mul, map_pow, e, neg_div, Valuation.map_neg,
      rat, one_pow, mul_one]
    exact N2
  have f1 := theta_four_product_estimate D frob hRatioNe17 hSumRatioNeZero
  have hSwap6 : w (2 * (((u 0 + u 1) / u 3) ^ 2 * quadraticSymbol D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3))) ^ 7 ≤ w
      2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (scaled_bound_of_pow_fourteen_le hM)
    rw [map_mul, map_mul, map_pow, mul_pow]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl f1)
  have hE := parameter_estimate_of_global_bound hG hu h2 hPathApprox6 frob hRatioNe17 hSumRatioNeZero
  have hScaledTripleFormVal : w (((u 0 + u 1) / u 3) ^ 2 * (quadraticSymbol D δ q (1 / (-u 1 / u 3)) (((u 0 + u 1) / u 3) / (-u
      1 / u 3)) + quadraticSymbol D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) -
      logDeriv2 D (-u 1 / u 3) ^ 2)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (scaled_bound_of_pow_fourteen_le hM)
    rw [map_mul, map_pow, mul_pow]
    calc w ((u 0 + u 1) / u 3) ^ 2 * w (quadraticSymbol D δ q (1 / (-u 1 / u 3)) (((u 0 + u 1) / u 3) / (-u 1
        / u 3)) + quadraticSymbol D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - logDeriv2 D (-u 1 / u 3) ^ 2)
        ≤ w ((u 0 + u 1) / u 3) ^ 2 * (w 2 * max (w (halfSymbol D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) (max
            (w (logDeriv2 D (-u 1 / u 3))) (w (logDeriv2 D ((u 0 + u 1) / u 3)))) ^ 2) :=
          mul_le_mul' le_rfl hE
      _ = _ := by ac_rfl
  have hTwiceBlockProductVal : w (2 * (((u 0 + u 1) / u 3) * logDeriv2 D (-u 1 / u 3) * (((u 0 + u 1) / u 3) * logDeriv2 D ((u 0 + u
      1) / u 3)))) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    rw [map_mul, map_mul, map_mul, wl]
    exact combine_theta_power_bounds hRatioPow3 hProdPow hThetaLeOne2
  have hCombinedProductBound := valuation_pair_product_bound (valuation_pair_product_bound (valuation_pair_difference_bound2 (valuation_pair_difference_bound2 valuation_second_log_deriv_diff_eq_one hSwapFix)
    hSwap6) hScaledTripleFormVal) hTwiceBlockProductVal
  rw [← hXYEstimate] at hCombinedProductBound
  simp only [map_mul, wl, hSumOne3, hOneAddSumRatioValOne, mul_one, mul_pow] at hCombinedProductBound
  have e : w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 = w 2 ^ 7 * Θ ^ 4 * L ^ 7 * L ^ 7 := by
    rw [← pow_mul, mul_assoc (w 2 ^ 7 * Θ ^ 4), ← pow_add]
  rw [e, mul_comm (L ^ 7)] at hCombinedProductBound
  exact le_of_mul_le_mul_right hCombinedProductBound (pow_pos (zero_lt_iff.2 hLamValNe) 7)

theorem estimates_imply_uniform_bound : LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S y).projectedUnitValuation u < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S y).projectedUnitValuation u ∧
      ∀ d, ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S y).w d) u < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y).w d) u) →
    ∀ L Θ, (∀ y, (C.S y).projectedUnitValuation (lam D (orderWithinPairs (C.S y).projectedUnitValuation u)) = L ∧
      ∀ d, (C.S y).w d (lam D (orderWithinPairs ((C.S y).w d) u)) = L) →
    (∀ y, ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u = Θ ^ 28 * L ^ 98) →
    (∀ y, ArithmeticCore.QuadrilateralBound.UniformValuationHypotheses u (C.S y) L Θ) →
    ∀ y, ArithmeticCore.QuadrilateralBound.SeventhPowerBound u (C.S y) L Θ := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C hz L Θ hTailProps hRadiusEq9 hN y hDegreeEq22
  obtain ⟨q0, hFrobBound2⟩ := (estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u huAdm hNormalized12 B hB C y).1
  have hValBound33 := (estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u huAdm hNormalized12 B hB C y).2 q0 hFrobBound2
  have hTwoValLt2 : (C.S y).projectedUnitValuation 2 < 1 := by simpa using (C.S y).small
  obtain ⟨hL, hLOrder, hΘ, hThetaOrder, hThetaLeOne4, hO, -⟩ := hN y
  exact uniform_bound_of_global_estimate hG huAdm ⟨hTwoValLt2, (C.S y).generatorPencil2, hFrobBound2, hValBound33.1, hValBound33.2, (hz y).1, (hTailProps y).1, hL, hLOrder,
    hRadiusEq9 y, hΘ, hThetaOrder, hThetaLeOne4⟩ hO hDegreeEq22

end UniformParameterProof

theorem estimates_imply_uniform_parameters : EstimatesImplyUniformParameters := by
  intro hG hQ K F _ _ _ _ _ D u huAdm hNormalized12 B hB C x hx
  have hz := UniformParameterProof.estimates_imply_scaled_bound hG hQ K F D u huAdm hNormalized12 B hB C x hx
  obtain ⟨L, hL, hLOrder, hTailProps⟩ := UniformParameterProof.parameter_bound_of_estimates hG hQ huAdm hNormalized12 hB C hz
  obtain ⟨Θ, hΘ, hThetaOrder, hThetaLeOne4, hRadiusEq9⟩ :=
    UniformParameterProof.estimates_imply_parameter_bound hG hQ K F D u huAdm hNormalized12 B hB C hz L hL hLOrder hTailProps
  have hN : ∀ y, ArithmeticCore.QuadrilateralBound.UniformValuationHypotheses u (C.S y) L Θ := by
    intro y
    obtain ⟨q0, hFrobBound2⟩ := (UniformParameterProof.estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u huAdm hNormalized12 B hB C y).1
    have hValBound33 := (UniformParameterProof.estimates_imply_dimension_bound.estimates_imply_valuation_bound hG hQ K F D u huAdm hNormalized12 B hB C y).2 q0 hFrobBound2
    have hTwoValLt2 : (C.S y).projectedUnitValuation 2 < 1 := by simpa using (C.S y).small
    refine ⟨hL, hLOrder, hΘ, hThetaOrder, hThetaLeOne4, ?_, fun e => ?_⟩
    · exact UniformParameterProof.approximation_of_global_estimate hG huAdm
        ⟨hTwoValLt2, (C.S y).generatorPencil2, hFrobBound2, hValBound33.1, hValBound33.2, (hz y).1, (hTailProps y).1, hL, hLOrder, hRadiusEq9 y, hΘ, hThetaOrder, hThetaLeOne4⟩
    · have htwo := UniformParameterProof.estimates_imply_dimension_bound.coordinate_max_order_zero (C.S y) e
      have hBC := UniformParameterProof.estimates_imply_dimension_bound.estimates_imply_product_bound hG hQ K F D u huAdm hNormalized12 B hB C y e
      have hBA := (UniformParameterProof.estimates_imply_dimension_bound.estimates_imply_coordinate_bound hG hQ K F D u huAdm hNormalized12 B hB C y e).1
      have hValTwoLtOne2 : (C.S y).w e 2 < 1 := by rw [htwo]; exact hTwoValLt2
      exact UniformParameterProof.approximation_of_global_estimate hG huAdm
        ⟨hValTwoLtOne2, (C.S y).ap e, C.frob y e, hBC.1, hBC.2, (hz y).2 e, (hTailProps y).2 e, hL, hLOrder,
          hBA.trans (hRadiusEq9 y), hΘ, hThetaOrder, hThetaLeOne4⟩
  exact ⟨L, Θ, fun y => ⟨hN y,
    UniformParameterProof.estimates_imply_uniform_bound hG hQ K F D u huAdm hNormalized12 B hB C hz L Θ hTailProps hRadiusEq9 hN y⟩⟩

end ArithmeticCore.QuadrilateralBound
