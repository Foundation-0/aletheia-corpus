/- Reading edition
Builds valuation blocks and sums with range and membership lemmas, packages square and
shift gadget parameters, and combines parameter inequalities with gadget existence to
obtain the core recursive construction under stated hypotheses.
-/

module
public import P.Auxiliary.D.DyadicBlockTaggedContractions
public import P.Auxiliary.B.BalancedWalkApproxClosurePart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open DecodeBudget

@[reducible] def Val.block2 (lo k : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Fin k, fun j => lo + j, fun _ => φ⟩
@[reducible] def Val.sum2 (V V' : Val) : Val := ⟨V.a + V'.a, V.Index7 ⊕ V'.Index7, Sum.elim V.var V'.var,
  Sum.elim (fun t v => V.φ t fun k => v (k.castAdd _)) fun t v => V'.φ t fun k => v (k.natAdd _)⟩
section
variable {V V' V'' : Val} {D D' lo lo' hi hi' k j a : ℕ} {φ : (Fin a → F) → SignType × ℤ}
lemma Val.block_has (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.block2 lo k φ).Has2 j φ := by
  exact ⟨⟨j - lo, by omega⟩, Function.Embedding.refl _, show lo + (j - lo) = j by omega, fun v => rfl⟩
lemma Val.block_withinBounds (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.block2 lo k φ).withinBounds D lo' hi := by
  intro (t : Fin k)
  exact ⟨show lo' ≤ lo + (t : ℕ) by omega, show lo + (t : ℕ) < hi by omega, h⟩
lemma Val.le_sum_left : V.Le (V.sum2 V') := by
  intro t
  exact ⟨.inl t, Fin.castAddEmb _, rfl, fun v => rfl⟩
lemma Val.le_sum_right : V'.Le (V.sum2 V') := by
  intro t
  exact ⟨.inr t, Fin.natAddEmb _, rfl, fun v => rfl⟩
lemma Val.Has2.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.Has2 j ψ) (h' : V.Le V') : V'.Has2 j ψ := by
  obtain ⟨t, e, h1, h2⟩ := h
  obtain ⟨t', e', hTransportEq, h2'⟩ := h' t
  exact ⟨t', e.trans e', hTransportEq ▸ h1, fun v => by rw [h2', h2]; rfl⟩
lemma Val.withinBounds.sum2 (h : V.withinBounds D lo hi) (h' : V'.withinBounds D lo hi) : (V.sum2 V').withinBounds D lo hi := by
  rintro (t | t)
  · obtain ⟨a, b, c⟩ := h t
    exact ⟨a, b, fun v => c _⟩
  · obtain ⟨a, b, c⟩ := h' t
    exact ⟨a, b, fun v => c _⟩
lemma Val.withinBounds.mono (h : V.withinBounds D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.withinBounds D' lo' hi' := by
  intro t
  obtain ⟨a, b, c⟩ := h t
  exact ⟨by omega, by omega, fun v => (c v).trans (by exact_mod_cast h0)⟩
lemma card_relations : card (@LocalRelation V) = 6561 + card V.Index7 * (4 * 4 ^ V.a) := by
  simp [Fintype.card_sum, Fintype.card_prod]
  rfl
end

def gadgetParams (K C C' l : ℕ) : GadgetParams := ⟨C * 2 ^ l / K, K * C * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * size2 (2 ^ l)⟩

def recursiveStep (a e K n₀ : ℕ) : Prop := ∀ (val2 : Val) (D₁ i₀ l I C C' n M γ codeLength : ℕ), val2.withinBounds D₁ 0 i₀ → 1 ≤ I →
  val2.a + 3 ≤ 2 ^ I → 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
  K * (C + C') * n ≤ D₁ → 1 ≤ γ → γ ≤ 2 ^ I → a * I + 1 ≤ M → card (@LocalRelation val2) + a * I < 2 ^ codeLength →
  ∃ (V : Val) (E : (TaggedExpansionIndex (a * I + 1) M γ codeLength l (val2.a + a + 1) ⊕ DyadicOutputIndex (a * I + 1) M × BinaryVector l → F) → LaurentPoly),
    V.withinBounds D₁ 0 (i₀ + e * I) ∧ V.a = val2.a + K * n ∧ card V.Index7 ≤ card val2.Index7 + 2 * (e * I) ∧ E 0 = 1 ∧
    (∀ x, norm2 D₁ (E x) ≤ 2 ^ ((a * I + 2) * 2 ^ M * γ * ((val2.a + a + 1) * 2 ^ l + 2 * (K * 2 ^ l * size2 (2 ^ l)))) ∧
      VarsInRange 0 (i₀ + e * I) (E x)) ∧
    (∀ q, 2 ^ (a * I + 1) * γ ≤ 2 ^ l → card (@LocalRelation val2) + a * I + codeLength ≤ q → val2.a + a + 1000 ≤ q → l ≤ q →
      @hasSizeBound V _ ((a * I + 2) * 2 ^ M * γ * (K * 2 ^ l * size2 (2 ^ l) * q ^ 50)) E) ∧
    ∀ (T' T y n₁ σ₁ : ℕ) (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (Pl : Type) [Fintype Pl] (P : ProductExpansionParams) (sideBound : Bool → ℕ),
      1 ≤ y → card Pl ≤ y → n₁ = (val2.a + 3) ^ 2 * y * 2 ^ T' → (val2.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
      2 ^ (a * I) * σ₁ ≤ n₁ → D₁ ≤ P.Frame2.D → P.i₀ = i₀ → P.Frame2.Flat i₀ (i₀ + e * I) P.h →
      P.c + P.Q * (2 ^ (a * I) * n₁) * (4 * (K * 2 ^ l * size2 (2 ^ l)) + 3) + P.Frame2.s ≤ P.h →
      (gadgetParams K C C' l).AdmissibleScale P.h (P.Q * (2 ^ (a * I) * n₁)) P.σ →
      2 * (a * (I + 2) * n₁ + γ * (card Pl * 2 ^ T')) ≤ sideBound false * (2 ^ M * γ) →
      16 * a * 2 ^ (a * I) * n₁ ≤ sideBound true * 2 ^ M →
      ∀ f : (BinaryVector T → Pl → F) → LaurentPoly, @hasTranslationInvariantSize val2 _ _ y f →
        HasTaggedProductExpansion P (e * I) σ₁ (2 ^ (a * I) * n₁) (a * n₁) (2 ^ I)
          (10 ^ 5 + 4 * 2 ^ (a * I + 1) * γ + codeLength + (val2.a + a + 1) * (l + (a * I + 1))) (2 ^ M) sideBound E
          fun x : Pl × BinaryVector T' → LatticeExpression l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma one_le_logCube (w : ℕ) : 1 ≤ size2 w := by
  unfold size2; exact Nat.one_le_pow _ _ (Nat.succ_pos _)

private def HasUniformPermutationGadgets {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.Has2 j φ₁ → V.Has2 j φ₂ →
        @hasSquareGadget V D j (gadgetParams K C C' l) l (K * 2 ^ l * size2 (2 ^ l)) ∧
          @hasShiftGadget V D j (gadgetParams K C C' l) l (K * 2 ^ l * size2 (2 ^ l)) _ _ _ _ _ fl β ld

private lemma param_sum_le {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  have : C + C' + b ≤ K * (C + C') := by nlinarith
  exact (Nat.mul_le_mul_right n this).trans hD

private lemma mul_le_K_mul {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C := by
  have h1 : C + b ≤ (1 + b) * C := by nlinarith
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ h1
    _ = c * (1 + b) * C := by ring
    _ ≤ K * C := Nat.mul_le_mul_right _ hK

private lemma tableBox_of_gadget {baseConst6 β K C C' n l D j : ℕ} {φ} (h : UniformFourVertexRepresentation 4 baseConst6 C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (baseConst6 + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.Has2 j φ) :
    @hasSquareGadget V D j (gadgetParams K C C' l) l (K * 2 ^ l * size2 (2 ^ l)) := by
  have hFortyEightLeK : 48 ≤ K := by omega
  have hq := h.2 V D j (2 ^ l) 4 hV (param_sum_le hC (by omega) hD) hl (by nlinarith) le_rfl
  have hlg := one_le_logCube (2 ^ l)
  refine hasSquareGadget.mono (hasSquareGadget_of_rows hq) ?_ ?_ ?_ ?_ ?_
  · have : 1000 * (baseConst6 * 2 ^ l * size2 (2 ^ l) + 2 ^ l) ≤ 1000 * (baseConst6 + 1) * 2 ^ l * size2 (2 ^ l) := by
      have : 2 ^ l ≤ 2 ^ l * size2 (2 ^ l) := Nat.le_mul_of_pos_right _ hlg
      nlinarith
    exact this.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))
  · exact Nat.div_le_div_left (by omega) (by norm_num)
  · show (C + β) * 4 * 2 ^ l ≤ K * C * 2 ^ l
    exact Nat.mul_le_mul_right _ (by have := mul_le_K_mul (c := 4) (K := K) (b := β) hC (by omega); linarith)
  · exact Nat.div_le_div_left (by omega) (by norm_num)
  · show baseConst6 * 2 ^ l * size2 (2 ^ l) ≤ K * 2 ^ l * size2 (2 ^ l)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma shiftBox_of_gadget {k d β ld blockSize3 b K C C' n l D j : ℕ} {g : Fin d → BinaryVector k} {φ}
    (h : shiftEncoding g β ld blockSize3 C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < blockSize3) (h1 : blockSize3 ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.Has2 j φ) :
    @hasShiftGadget V D j (gadgetParams K C C' l) l (K * 2 ^ l * size2 (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have hr := h.2 V D j l hV (param_sum_le hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)
  refine hasShiftGadget.mono hr ?_ ?_ ?_ ?_ ?_
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  · exact Nat.div_le_div_left h1 h0
  · show (C + b) * 2 ^ l ≤ K * C * 2 ^ l
    exact Nat.mul_le_mul_right _ (by simpa using mul_le_K_mul (c := 1) hC (by simpa using h2))
  · exact Nat.div_le_div_left h1 h0
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)

private lemma exists_translation_gadget_constants (h₁ : DiagonalApproximationHypothesis) {k d β ld hProd5 b blockSize3 : ℕ} {g : Fin d → BinaryVector k} (h0 : 0 < blockSize3)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → blockSize3 * (C + b) ≤ C' → hProd5 * (C + C') ^ 3 ≤ n → ∃ φ, shiftEncoding g β ld blockSize3 C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ HasUniformPermutationGadgets (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨thresholdWitness, baseConst, baseConst6, hWitnessSpec, hq⟩ := exists_witness_above_cubic_threshold h₁ 4
  obtain ⟨K, hK1, hK2, hWidthMulOneAddBLeK, hSixteenAddWidthLeK⟩ : ∃ K, 160 * (1 + baseConst) ≤ K ∧ 1000 * (baseConst6 + 1) ≤ K ∧ blockSize3 * (1 + b) ≤ K ∧ 16 + blockSize3 ≤ K :=
    ⟨160 * (1 + baseConst) + 1000 * (baseConst6 + 1) + blockSize3 * (1 + b) + (16 + blockSize3), by omega, by omega, by omega, by omega⟩
  have hb : 1 + b ≤ K := le_trans (Nat.le_mul_of_pos_left _ h0) hWidthMulOneAddBLeK
  refine ⟨K, thresholdWitness + hProd5, by omega, ?_⟩
  intro D l C C' n hC hCLe18 hn hl hLarge9 hD
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  obtain ⟨φ₁, hφ₁⟩ := hq C C' n hC
    (by have := mul_le_K_mul (c := 160) (K := K) (b := baseConst) hC hK1; omega)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  obtain ⟨φ₂, hφ₂⟩ := hr C C' n hC (mul_le_K_mul hC hWidthMulOneAddBLeK |>.trans hCLe18)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  refine ⟨8 * n + 8, blockSize3 * n, φ₁, φ₂, ?_, fun v => (hφ₁.1 v).trans (Nat.cast_le.mpr (param_sum_le hC (by omega) hD)),
    fun v => (hφ₂.1 v).trans (Nat.cast_le.mpr (param_sum_le hC hb hD)), fun V j h1 h2 =>
      ⟨tableBox_of_gadget hφ₁ hC hK1 hK2 hl hLarge9 hD V h1, shiftBox_of_gadget hφ₂ hC h0 (by omega) hb hl hLarge9 hD V h2⟩⟩
  have := Nat.mul_le_mul_right n hSixteenAddWidthLeK
  nlinarith

private lemma exists_val_extension {val2 : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : val2.withinBounds D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.withinBounds D 0 (i₀ + m) ∧ V.a = val2.a + A ∧ card V.Index7 ≤ card val2.Index7 + 2 * m ∧ val2.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.Has2 j φ₁ ∧ V.Has2 j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let T := (Val.block2 i₀ m φ₁).sum2 (Val.block2 i₀ m φ₂)
  refine ⟨val2.sum2 (T.sum2 pad), ?_, ?_, ?_, Val.le_sum_left, fun j h1 h2 => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (by omega)).sum2
      (((Val.block_withinBounds h₁ (Nat.zero_le _) le_rfl).sum2 (Val.block_withinBounds h₂ (Nat.zero_le _) le_rfl)).sum2 fun t => t.elim)
  · show val2.a + (a₁ + a₂ + (A - (a₁ + a₂))) = val2.a + A
    omega
  · show card (val2.Index7 ⊕ ((Fin m ⊕ Fin m) ⊕ Empty)) ≤ _
    simp
    omega
  · exact (((Val.block_has (k := m) h1 h2).mono (V' := T) Val.le_sum_left).mono (V' := T.sum2 pad)
      Val.le_sum_left).mono Val.le_sum_right
  · exact (((Val.block_has (k := m) h1 h2).mono (V' := T) Val.le_sum_right).mono (V' := T.sum2 pad)
      Val.le_sum_left).mono Val.le_sum_right

private lemma exists_injective_nonzero_code {A : Type} [Fintype A] {codeLength : ℕ} (h : card A < 2 ^ codeLength) :
    ∃ cd : A → Fin codeLength → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨e, he⟩ := exists_option_embedding_none_zero (K := Fin codeLength) (by simpa using h)
  refine ⟨fun a => e (some a), fun a b hab => Option.some_injective _ (e.injective hab), fun k hk => ?_⟩
  exact Option.some_ne_none k (e.injective (hk.trans he.symm))

private lemma reduction_of_gadgets {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : HasUniformPermutationGadgets fl β ld K n₀) (hc : Core a e fl β ld) : recursiveStep a e K n₀ := by
  intro val2 D₁ i₀ l I C C' n M γ codeLength hIntegrand hI hα hC hCLe18 hn hl hLarge9 hD hγ hGammaAux hM hKindsBound
  obtain ⟨a₁, a₂, φ₁, φ₂, ha, hb₁, hb₂, hXR⟩ := hT D₁ l C C' n hC hCLe18 hn hl hLarge9 hD
  obtain ⟨V, hBaseBound3, hExtendedCoordHeightBounds, hExtensionAux, hMain, hHasPt⟩ := exists_val_extension (e * I) hIntegrand ha hb₁ hb₂
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  have hlg := one_le_logCube (2 ^ l)
  have hs : 2 ^ l ≤ K * 2 ^ l * size2 (2 ^ l) := by
    calc 2 ^ l = 1 * 2 ^ l * 1 := by ring
      _ ≤ K * 2 ^ l * size2 (2 ^ l) := by gcongr
  have hD0 : 0 < D₁ := lt_of_lt_of_le (by positivity) hD
  obtain ⟨𝓜, hKindsLe, hModelSpec, hbase, hModelAux⟩ := hc val2 V D₁ i₀ l (K * 2 ^ l * size2 (2 ^ l)) I (gadgetParams K C C' l) hD0 hMain hIntegrand hs hI hα
    fun j h1 h2 => hXR V j (hHasPt j h1 h2).1 (hHasPt j h1 h2).2
  obtain ⟨cd, hCdSpec, hc0⟩ := exists_injective_nonzero_code (A := 𝓜.squareCoords) (lt_of_le_of_lt hKindsLe hKindsBound)
  let emb : ∀ k, 𝓜.RelationInput k ↪ Fin (val2.a + a + 1) := fun k =>
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by have := hModelSpec k; omega))
  have hM' : a * I + 1 ≤ M := by omega
  refine ⟨V, dyadicBlockProduct emb cd (a * I + 1) M γ, hBaseBound3, hExtendedCoordHeightBounds, hExtensionAux, dyadic_product_zero_eq_one emb cd hc0, fun x => ?_, fun q h1 h2 h3 h4 => ?_,
    fun T' T y n₁ σ₁ ε Pl _ P sideBound hy hPl hn₁ hT' hσ hEps hi₀ hIndexAux hc' hParamAux hParamBound8 hParamSpec2 f hf => ?_⟩
  · exact dyadic_product_norm_and_support emb cd hCdSpec (fun k x => ⟨(hbase k).norm_from_zero_le hBaseBound3 (fun r => x r.1 r.2),
      (hbase k).varsInRange hBaseBound3 (fun r => x r.1 r.2)⟩) hM' x
  · have h5 : a * I + 1 ≤ l := by
      have : 2 ^ (a * I + 1) ≤ 2 ^ l := le_trans (Nat.le_mul_of_pos_right _ hγ) h1
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
    exact dyadic_product_cost_bound emb cd hbase hM' hγ h1 (by omega) (by omega) h4 h5 hs
  · have hP := hModelAux T' T y n₁ σ₁ ε Pl P hy hPl hn₁ hT' hσ hEps hi₀ hIndexAux (le_trans (by
      show _ + _ * (2 ^ l + 2 * (K * 2 ^ l * size2 (2 ^ l)) + K * 2 ^ l * size2 (2 ^ l) + 3) + _ ≤ _
      gcongr
      omega) hc') hParamAux f hf
    exact exists_bounded_tagged_contractions emb hCdSpec hc0 hP rfl hγ hGammaAux hM' sideBound (by simpa [Fintype.card_prod] using hParamBound8) hParamSpec2

theorem exists_recursiveStep (h₁ : DiagonalApproximationHypothesis) (h₂ : PermutationApproximationHypothesis) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ recursiveStep a e K n₀ := by
  obtain ⟨K₀, hK₀⟩ := exists_shift_encoding h₂
  obtain ⟨ν, k₀, hNuSpec⟩ := exists_core_of_permutationContraction (iterate2 routing_exists) K₀
  obtain ⟨k, hk, d, g, β, ld, hd, hG, hβ, hLogD, hProd5, b, blockSize3, hKr, hr⟩ := hK₀ ν k₀
  obtain ⟨a, e, ha, he, hC⟩ := hNuSpec k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa) (by simpa) hβ
    (by simpa using hLogD)
  obtain ⟨K, n₀, hK, hT⟩ := exists_translation_gadget_constants h₁ hKr hr
  exact ⟨a, e, K, n₀, ha, he, hK, reduction_of_gadgets hK hT hC⟩

end
end AuxiliaryTheory.SignedSumProduct
