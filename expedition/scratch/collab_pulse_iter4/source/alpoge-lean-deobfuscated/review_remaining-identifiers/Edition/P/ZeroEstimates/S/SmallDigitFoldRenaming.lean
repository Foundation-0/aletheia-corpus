/- Reading edition
Constructs a renaming approximating folded small-digit recurrences in number-field
integral bases by proving injectivity of the fold state map and bounding failure
probabilities using union bounds.
-/

module

public import P.Zeta.R.RectangleRefinementChains
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace ChainGluingData
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

private def smallDigitFold (t : 𝓞 L) (y : ∀ k : ℕ, ResidueVector D (G.stepModulus k)) : ℕ → 𝓞 L
  | 0 => t
  | j + 1 => lift2 b (coordReduce b (G.stepModulus (G.n - (j + 1)))
      (lift2 b (y (G.n - (j + 1))) + G.π (G.n - (j + 1)) * smallDigitFold t y j))

private theorem smallStep_eq_smallDigitFold (top : SampleDomain → 𝓞 L) (ω : SampleDomain) (j : ℕ) :
    G.descendFromTop top j ω = G.smallDigitFold (top ω) (fun k => G.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [descendFromTop, smallDigitFold, ih]

private theorem smallDigitFold_congr_tail (t : 𝓞 L) {y y' : ∀ k : ℕ, ResidueVector D (G.stepModulus k)} {j : ℕ} (hj : j ≤ G.n)
    (h : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m) : G.smallDigitFold t y j = G.smallDigitFold t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [smallDigitFold, ih (by omega) h', h (G.n - (j + 1)) le_rfl (by omega)]

private theorem smallDigitFold_sub_eq (t : 𝓞 L) (y : ∀ k : ℕ, ResidueVector D (G.stepModulus k)) {k : ℕ} (hk : k < G.n) :
    G.smallDigitFold t y (G.n - k) =
      lift2 b (coordReduce b (G.stepModulus k) (lift2 b (y k) + G.π k * G.smallDigitFold t y (G.n - (k + 1)))) := by
  obtain ⟨j, hj⟩ : ∃ j, G.n - k = j + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : k = G.n - (j + 1) := by omega
  have hj' : G.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

private theorem coordReduce_smallDigitFold_sub (t : 𝓞 L) (y : ∀ k : ℕ, ResidueVector D (G.stepModulus k)) {k : ℕ} (hk : k < G.n) :
    coordReduce b (G.stepModulus k) (G.smallDigitFold t y (G.n - k)) =
      y k + coordReduce b (G.stepModulus k) (G.π k * G.smallDigitFold t y (G.n - (k + 1))) := by
  rw [G.smallDigitFold_sub_eq t y hk, coordReduce_integerLift, coordReduce_add, coordReduce_integerLift]

private abbrev SmallDigitState : Type :=
  ((k : Fin G.n) → ResidueVector D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) × ResidueVector D G.B₀ ×
    ResidueVector D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
      (Fin G.N → ResidueVector D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × ResidueVector D G.B₀)

private def smallDigitStateMap (ω : SampleDomain) : G.SmallDigitState :=
  ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω, fun j : Fin G.N => (G.modulus5 j ω, G.baseCondition3 j ω))

private def extendDigits2 (x : (k : Fin G.n) → ResidueVector D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) :
    ∀ k : ℕ, ResidueVector D (G.stepModulus k) :=
  fun k => if h : k < G.n then x ⟨k, h⟩ else 0

private def foldStateTransform (t : G.SmallDigitState) : G.SmallDigitState :=
  ((fun k : Fin G.n => coordReduce b (G.stepModulus k) (G.smallDigitFold 0 (G.extendDigits2 t.1) (G.n - k))), t.2.1, t.2.2.1, t.2.2.2)

private theorem foldStateTransform_injective : Function.Injective G.foldStateTransform := by
  rintro ⟨x, z, r, w⟩ ⟨x', z', r', w'⟩ h
  simp only [foldStateTransform, Prod.mk.injEq] at h
  obtain ⟨hx, rfl, rfl, rfl⟩ := h
  have key : ∀ k : Fin G.n,
      G.smallDigitFold 0 (G.extendDigits2 x) (G.n - k) = G.smallDigitFold 0 (G.extendDigits2 x') (G.n - k) := by
    intro k
    have e := congrFun hx k
    simp only [G.smallDigitFold_sub_eq 0 _ k.2, coordReduce_integerLift] at e ⊢
    rw [e]
  have hReverseCoordEq : ∀ k : Fin G.n,
      G.smallDigitFold 0 (G.extendDigits2 x) (G.n - (k + 1)) = G.smallDigitFold 0 (G.extendDigits2 x') (G.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < G.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : G.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  refine Prod.ext ?_ rfl
  funext k
  have e := congrFun hx k
  rw [G.coordReduce_smallDigitFold_sub 0 (G.extendDigits2 x) k.2, G.coordReduce_smallDigitFold_sub 0 (G.extendDigits2 x') k.2, hReverseCoordEq k] at e
  have e' := add_right_cancel e
  simpa [extendDigits2, k.2] using e'

private theorem small_recurrence (T : SampleDomain → 𝓞 L) {i : ℕ} (hi : i < G.n) (ω : SampleDomain) :
    G.small T i ω = lift2 b (coordReduce b (G.stepModulus i) (lift2 b (G.X i ω) + G.π i * G.small T (i + 1) ω)) := by
  simp only [small, G.smallStep_eq_smallDigitFold]
  exact G.smallDigitFold_sub_eq (T ω) (fun k => G.X k ω) hi

private theorem small_at_n2 (T : SampleDomain → 𝓞 L) (ω : SampleDomain) : G.small T G.n ω = T ω := by
  show G.descendFromTop T (G.n - G.n) ω = T ω
  rw [Nat.sub_self]
  rfl

private theorem small_add_stage_mul_top (T : SampleDomain → 𝓞 L) (ω : SampleDomain) : ∀ d k, G.n - k = d → k ≤ G.n →
    (∀ i, k ≤ i → i < G.n →
      G.small (fun _ => 0) i ω = lift2 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∧
      G.small T i ω =
        lift2 b (G.X i ω) + G.π i * G.small T (i + 1) ω) →
    G.small (fun _ => 0) k ω + G.piSuffixProd k * T ω = G.small T k ω := by
  intro d
  induction d with
  | zero =>
    intro k hd hk _
    have hUpper13 : k = G.n := by omega
    subst hUpper13
    rw [G.small_at_n2, G.small_at_n2]
    simp [piSuffixProd]
  | succ d ih =>
    intro k hd hk hno
    have hUpper13 : k < G.n := by omega
    have h1 := ih (k + 1) (by omega) (by omega) (fun i hi1 hIndexCond => hno i (by omega) hIndexCond)
    obtain ⟨hw0, hSmall23⟩ := hno k le_rfl hUpper13
    have hPi : G.piSuffixProd k = G.π k * G.piSuffixProd (k + 1) := Finset.prod_eq_prod_Ico_succ_bot hUpper13 _
    rw [hw0, hSmall23, ← h1, hPi]
    ring

private theorem prob_mono14 {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := by
  unfold prob
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

private theorem prob_exists_finset_le_sum2 (s : Finset ℕ) (A : ℕ → SampleDomain → Prop) :
    prob (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, prob (A i) := by
  unfold prob
  have e : {ω | ∃ i ∈ s, A i ω} = ⋃ i ∈ s, {ω | A i ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

private theorem prob_or_le_add5 (A B : SampleDomain → Prop) : prob (fun ω => A ω ∨ B ω) ≤ prob A + prob B := by
  unfold prob
  have e : {ω | A ω ∨ B ω} = {ω | A ω} ∪ {ω | B ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_union_le _ _

private theorem small_recurrence_prob_le_of_bounded (T : SampleDomain → 𝓞 L)
    (hT : ∀ ω ω', G.R ω = G.R ω' → (∀ j < G.N, G.modulus5 j ω = G.modulus5 j ω') → T ω = T ω')
    (hTSizeLt : ∀ ω, maxCoordAbs b (T ω) < G.topModulus) {i : ℕ} (hi : i < G.n) :
    prob (fun ω => G.small T i ω ≠ lift2 b (G.X i ω) + G.π i * G.small T (i + 1) ω) ≤ 1 / (G.u : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨i, hi⟩ : Fin G.n)
      (fun k : Fin G.n => ResidueVector D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀))).prodCongr
      (Equiv.refl (ResidueVector D G.B₀ × ResidueVector D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
        (Fin G.N → ResidueVector D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × ResidueVector D G.B₀)))).trans
      (Equiv.prodAssoc _ _ _)
  have hEquivNondeg : Uniform2 fun ω => e (G.smallDigitStateMap ω) := Locality.nondegenerate_comp_equiv G.exists_uniform_multiplier_of_lifts e
  obtain ⟨hFirstCoordNondeg, -, hind⟩ :=
    (nondegenerate_pair_iff (E := fun ω => (e (G.smallDigitStateMap ω)).1) (E' := fun ω => (e (G.smallDigitStateMap ω)).2)).mp hEquivNondeg
  have hF : determinedBy (fun ω => G.π i * G.small T (i + 1) ω) (fun ω => (e (G.smallDigitStateMap ω)).2) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.2.1) h
    have hR : G.R ω = G.R ω' := h2
    have h3 := congrArg (fun p => p.2.2.2) h
    have hC : ∀ j < G.N, G.modulus5 j ω = G.modulus5 j ω' := fun j hj => congrArg Prod.fst (congrFun h3 ⟨j, hj⟩)
    show G.π i * G.small T (i + 1) ω = G.π i * G.small T (i + 1) ω'
    congr 1
    simp only [small, G.smallStep_eq_smallDigitFold]
    rw [hT ω ω' hR hC]
    apply G.smallDigitFold_congr_tail _ (by omega)
    intro m hm1 hOneLeMSq
    exact congrFun h1 ⟨⟨m, hOneLeMSq⟩, by
      intro hc
      have := congrArg Fin.val hc
      simp at this
      omega⟩
  have hXiNondeg : Uniform2 (G.X i) := hFirstCoordNondeg
  have hXiIndepScaledSmall : Indep (G.X i) (fun ω => G.π i * G.small T (i + 1) ω) := hind.mono (fun _ _ h => h) hF
  have hSmallFailureEq : (fun ω => G.small T i ω ≠ lift2 b (G.X i ω) + G.π i * G.small T (i + 1) ω) =
      fun ω => lift2 b (shiftByElement b (G.X i ω) (G.π i * G.small T (i + 1) ω)) ≠
        lift2 b (G.X i ω) + G.π i * G.small T (i + 1) ω := by
    funext ω
    rw [G.small_recurrence T hi ω, coordReduce_add, coordReduce_integerLift]
    try rfl
  rw [hSmallFailureEq]
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  have hN : (0 : ℝ) < (G.stepModulus i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hc1 : 1 ≤ c := G.law.one_le
  have hCardDLeC : (Fintype.card D : ℝ) ≤ c := G.law.card_le
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
  have hParamNonneg : 0 ≤ G.lowerScale := by linarith [G.hOneLeLowerScale]
  obtain ⟨K, hK0, hK, hKu⟩ : ∃ K : ℝ, 0 ≤ K ∧ (∀ ω, (maxCoordAbs b (G.small T (i + 1) ω) : ℝ) ≤ K) ∧
      c ^ 4 * G.lowerScale * K * (G.u : ℝ) ≤ (G.stepModulus i : ℝ) := by
    rcases Nat.lt_or_ge (i + 1) G.n with hlt | hSumLe23
    · refine ⟨(G.stepModulus (i + 1) : ℝ), by positivity, fun ω => ?_, ?_⟩
      · rw [G.small_recurrence T hlt ω]
        exact_mod_cast (maxCoordAbs_integerLift_lt b _).le
      · have hIteratedBoundEq : (G.u : ℝ) * (G.u : ℝ) * (G.stepModulus (i + 1) : ℝ) = (G.stepModulus i : ℝ) := by
          obtain ⟨t, ht⟩ : ∃ t, G.n - i - 1 = t + 1 := ⟨G.n - i - 2, by omega⟩
          have ht' : G.n - (i + 1) - 1 = t := by omega
          simp only [stepModulus, u]
          rw [ht, ht']
          push_cast
          ring
        have hle : c ^ 4 * G.lowerScale ≤ (G.u : ℝ) := G.le_u
        calc c ^ 4 * G.lowerScale * (G.stepModulus (i + 1) : ℝ) * (G.u : ℝ)
            = (c ^ 4 * G.lowerScale) * ((G.u : ℝ) * (G.stepModulus (i + 1) : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * ((G.u : ℝ) * (G.stepModulus (i + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
          _ = (G.stepModulus i : ℝ) := by rw [← hIteratedBoundEq]; ring
    · have hSuccEqN : i + 1 = G.n := by omega
      refine ⟨(G.topModulus : ℝ), by positivity, fun ω => ?_, ?_⟩
      · rw [hSuccEqN, G.small_at_n2]
        exact_mod_cast (hTSizeLt ω).le
      · have hIteratedBoundEq : (G.stepModulus i : ℝ) = (G.u : ℝ) * (G.B₀ : ℝ) := by
          have h0 : G.n - i - 1 = 0     := by omega
          simp only [stepModulus, u]
          rw [h0]
          push_cast
          ring
        have hle : c ^ 4 * G.lowerScale * (G.topModulus : ℝ) ≤ (G.B₀ : ℝ) := G.hScaleProductLeBZero
        rw [hIteratedBoundEq]
        calc c ^ 4 * G.lowerScale * (G.topModulus : ℝ) * (G.u : ℝ) = (G.u : ℝ) * (c ^ 4 * G.lowerScale * (G.topModulus : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * (G.B₀ : ℝ)    := mul_le_mul_of_nonneg_left hle hu.le
  have hB : ∀ ω, maxCoordAbs b (G.π i * G.small T (i + 1) ω) ≤ ⌊c ^ 3 * G.lowerScale * K⌋₊ := by
    intro ω
    apply Nat.le_floor
    calc (maxCoordAbs b (G.π i * G.small T (i + 1) ω) : ℝ)
        ≤ c ^ 3 * NumberField.house ((G.π i : 𝓞 L) : L) * maxCoordAbs b (G.small T (i + 1) ω) :=
          G.law.maxCoordAbs_mul_le _ _
      _ ≤ c ^ 3 * G.lowerScale * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left (G.houseBound3 i) hc3) (hK ω) (Nat.cast_nonneg _)
            (mul_nonneg hc3 hParamNonneg)
  refine (prob_integerLift_shift_ne_le b hXiNondeg hXiIndepScaledSmall hB).trans ?_
  apply (div_le_div_iff₀ hN hu).mpr
  have hfl : (⌊c ^ 3 * G.lowerScale * K⌋₊ : ℝ) ≤ c ^ 3 * G.lowerScale * K := Nat.floor_le (mul_nonneg (mul_nonneg hc3 hParamNonneg) hK0)
  calc (Fintype.card D : ℝ) * (⌊c ^ 3 * G.lowerScale * K⌋₊ : ℝ) * (G.u : ℝ)
      ≤ c * (c ^ 3 * G.lowerScale * K) * (G.u : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hCardDLeC hfl (Nat.cast_nonneg _) (by linarith)) hu.le
    _ = c ^ 4 * G.lowerScale * K * (G.u : ℝ) := by ring
    _ ≤ (G.stepModulus i : ℝ) := hKu
    _ = 1 * (G.stepModulus i : ℝ) := by ring
private theorem exists_small_fold_renaming (residueVector : SampleDomain → ResidueVector D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R'))
    (hScale35 : residueVector = G.R ∨ ∃ j < G.N, residueVector = G.modulus5 j) : ∃ γ : RenamingGroup,
    (∀ k < G.n, rename2 γ (G.X k) = fun ω => coordReduce b (G.stepModulus k) (G.small (fun _ => 0) k ω)) ∧
      ∀ k < G.n, prob (fun ω => lift2 b (rename2 γ (fun ω => shiftByElement b (G.X k ω) (G.piSuffixProd k * lift2 b (residueVector ω))) ω) ≠
        G.small (fun ω => lift2 b (residueVector ω)) k ω) ≤ 2 * G.n / (G.u : ℝ) := by
  classical
  let e : G.SmallDigitState ≃ G.SmallDigitState := Equiv.ofBijective G.foldStateTransform G.foldStateTransform_injective.bijective_of_finite
  have hU : Uniform2 fun ω => e (G.smallDigitStateMap ω) := Locality.nondegenerate_comp_equiv G.exists_uniform_multiplier_of_lifts e
  obtain ⟨γ, hγ⟩ := conj' G.exists_uniform_multiplier_of_lifts.1 hU.1 (Locality.same_law_of_nondegenerate G.exists_uniform_multiplier_of_lifts hU)
  have hc : ∀ ω, G.smallDigitStateMap (γ.1.symm ω) = G.foldStateTransform (G.smallDigitStateMap ω) := fun ω => congrFun hγ ω
  have hX : ∀ k < G.n, rename2 γ (G.X k) = fun ω => coordReduce b (G.stepModulus k) (G.small (fun _ => 0) k ω) := by
    intro k hk
    funext ω
    have h1 := congrArg (fun t : G.SmallDigitState => t.1 ⟨k, hk⟩) (hc ω)
    change G.X k (γ.1.symm ω) = coordReduce b (G.stepModulus k) (G.small (fun _ => 0) k ω)
    refine h1.trans ?_
    change coordReduce b (G.stepModulus k) (G.smallDigitFold 0 (G.extendDigits2 (fun k : Fin G.n => G.X k ω)) (G.n - k)) = _
    congr 1
    simp only [small, G.smallStep_eq_smallDigitFold]
    exact G.smallDigitFold_congr_tail 0 (by omega) (fun m _ hOneLeMSq => by simp [extendDigits2, hOneLeMSq])
  have hR : rename2 γ G.R = G.R := funext fun ω => congrArg (fun t : G.SmallDigitState => t.2.2.1) (hc ω)
  have hcop : ∀ j < G.N, rename2 γ (G.modulus5 j) = G.modulus5 j ∧ rename2 γ (G.baseCondition3 j) = G.baseCondition3 j := fun j hj =>
    ⟨funext fun ω => congrArg (fun t : G.SmallDigitState => (t.2.2.2 ⟨j, hj⟩).1) (hc ω),
      funext fun ω => congrArg (fun t : G.SmallDigitState => (t.2.2.2 ⟨j, hj⟩).2) (hc ω)⟩
  have hActFix : rename2 γ residueVector = residueVector := by
    rcases hScale35 with rfl | ⟨j, hj, rfl⟩
    · exact hR
    · exact (hcop j hj).1
  refine ⟨γ, hX, ?_⟩
  intro k hk
  have hSmallRecurrence : ∀ ω, (∀ i, k ≤ i → i < G.n →
      G.small (fun _ => 0) i ω = lift2 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∧
      G.small (fun ω => lift2 b (residueVector ω)) i ω =
        lift2 b (G.X i ω) + G.π i * G.small (fun ω => lift2 b (residueVector ω)) (i + 1) ω) →
      lift2 b (rename2 γ (fun ω => shiftByElement b (G.X k ω) (G.piSuffixProd k * lift2 b (residueVector ω))) ω) =
        G.small (fun ω => lift2 b (residueVector ω)) k ω := by
    intro ω hno
    have h1 := G.small_add_stage_mul_top (fun ω => lift2 b (residueVector ω)) ω (G.n - k) k rfl hk.le hno
    have hXPreimageEq : G.X k (γ.1.symm ω) = coordReduce b (G.stepModulus k) (G.small (fun _ => 0) k ω) := congrFun (hX k hk) ω
    have hSymmInv : residueVector (γ.1.symm ω) = residueVector ω := congrFun hActFix ω
    change lift2 b (shiftByElement b (G.X k (γ.1.symm ω)) (G.piSuffixProd k * lift2 b (residueVector (γ.1.symm ω)))) = _
    rw [hXPreimageEq, hSymmInv, shiftByElement, ← coordReduce_add, h1, G.small_recurrence _ hk ω, coordReduce_integerLift]
  have hw0 : ∀ i < G.n, prob (fun ω => G.small (fun _ => 0) i ω ≠
      lift2 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω) ≤ 1 / (G.u : ℝ) := fun i hi =>
    G.small_recurrence_prob_le_of_bounded (fun _ => 0) (fun _ _ _ _ => rfl)
      (fun ω => by
        show maxCoordAbs b 0 < G.topModulus
        rw [show maxCoordAbs b (0 : 𝓞 L) = 0 by simp [maxCoordAbs]]
        exact Nat.pos_of_ne_zero (NeZero.ne _)) hi
  have hDeterminedByData : ∀ ω ω', G.R ω = G.R ω' → (∀ j < G.N, G.modulus5 j ω = G.modulus5 j ω') →
      lift2 b (residueVector ω) = lift2 b (residueVector ω') := by
    intro ω ω' h hC
    rcases hScale35 with rfl | ⟨j, hj, rfl⟩
    · rw [h]
    · rw [hC j hj]
  have hSmall23 : ∀ i < G.n, prob (fun ω => G.small (fun ω => lift2 b (residueVector ω)) i ω ≠
      lift2 b (G.X i ω) + G.π i * G.small (fun ω => lift2 b (residueVector ω)) (i + 1) ω) ≤ 1 / (G.u : ℝ) :=
    fun i hi => G.small_recurrence_prob_le_of_bounded (fun ω => lift2 b (residueVector ω))
      hDeterminedByData
      (fun ω => maxCoordAbs_integerLift_lt b (residueVector ω)) hi
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  calc prob (fun ω => lift2 b (rename2 γ (fun ω => shiftByElement b (G.X k ω) (G.piSuffixProd k * lift2 b (residueVector ω))) ω) ≠
        G.small (fun ω => lift2 b (residueVector ω)) k ω)
      ≤ prob (fun ω => ∃ i ∈ Finset.Ico k G.n,
          (G.small (fun _ => 0) i ω ≠ lift2 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∨
          G.small (fun ω => lift2 b (residueVector ω)) i ω ≠
            lift2 b (G.X i ω) + G.π i * G.small (fun ω => lift2 b (residueVector ω)) (i + 1) ω)) := by
        apply prob_mono14
        intro ω hω
        by_contra hno
        push Not at hno
        exact hω (hSmallRecurrence ω fun i h1 h2 => hno i (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    _ ≤ ∑ i ∈ Finset.Ico k G.n, prob (fun ω =>
          G.small (fun _ => 0) i ω ≠ lift2 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∨
          G.small (fun ω => lift2 b (residueVector ω)) i ω ≠
            lift2 b (G.X i ω) + G.π i * G.small (fun ω => lift2 b (residueVector ω)) (i + 1) ω) :=
        prob_exists_finset_le_sum2 _ _
    _ ≤ ∑ i ∈ Finset.Ico k G.n, 2 / (G.u : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := (Finset.mem_Ico.mp hi).2
        have h2 : 2 / (G.u : ℝ) = 1 / (G.u : ℝ) + 1 / (G.u : ℝ) := by ring
        rw [h2]
        exact (prob_or_le_add5 _ _).trans (add_le_add (hw0 i hi') (hSmall23 i hi'))
    _ ≤ 2 * G.n / (G.u : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_div_assoc']
        apply div_le_div_of_nonneg_right _ hu.le
        have : ((G.n - k : ℕ) : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast Nat.sub_le _ _
        linarith

end ChainGluingData
end ZeroEstimates.Field

open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold.RenamingApprox
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_plainLimit_small_renaming (w : Setup2 L) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (residueVector : SampleDomain → ResidueVector w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)))
    (hScale35 : residueVector = G.R ∨ ∃ j < G.N, residueVector = G.modulus5 j) : ∃ γ₀ : RenamingGroup,
    (∀ k < G.n, rename2 γ₀ (G.X k) = fun o => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus k) (G.small (fun _ => 0) k o)) ∧
    ∀ k < G.n, prob (fun o => w.galoisIntegerLift 1 (rename2 γ₀ (w.shiftByIntegralVector 1 (G.X k) fun o => G.piSuffixProd k * w.galoisIntegerLift 1 residueVector o)) o ≠
      G.small (w.galoisIntegerLift 1 residueVector) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ) := by
  obtain ⟨γ, hX, hpr⟩ := G.exists_small_fold_renaming residueVector hScale35
  haveI : Nonempty w.D := (w.galoisConjugateBasis 1).index_nonempty
  have hD : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  refine ⟨γ, hX, fun k hk => (hpr k hk).trans ?_⟩
  apply div_le_div_of_nonneg_right _ hu.le
  have h2n : (0 : ℝ) ≤ 2 * (G.n : ℝ) := by positivity
  exact le_mul_of_one_le_right h2n hD

end ZetaTheory.SmallDigitFold.RenamingApprox
