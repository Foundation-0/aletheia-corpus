/- Reading edition
Shows determination transfers stabilizer fixedness, masks one coordinate of a uniform
vector to obtain independence from it, compares the resulting pairs, and proves a lower
bound for a cone norm.
-/

module

public import P.AuxiliaryBounds.C.CoordinateMaskingFiltrationBounds
public import P.AuxiliaryBounds.F.FiniteMatchingAndPairRecoding
public import P.AuxiliaryBounds.S.ShiftedModularDetermination
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.CoordinateMasking
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D)
  {n : ℕ} {T scale12 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

omit [W.IsDense] in
theorem fixedByStabilizer_of_determinedBy {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : determinedBy Z Z') {y : W.M.F} (hy : Invariant2 Z y) :
    Invariant2 Z' y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem determined_by_trans {Γ Δ Θ : Type} {A : SampleDomain → Γ} {B : SampleDomain → Δ} {C : SampleDomain → Θ} (h : determinedBy A B)
    (h' : determinedBy B C) : determinedBy A C :=
  fun ω ω' hω => h ω ω' (h' ω ω' hω)

def maskedCoordinate {G Θ : Type} [Zero G] (e : SampleDomain → σ₁ → G) (Z₁ : SampleDomain → Θ) (c : σ₁) : SampleDomain → (σ₁ → G) × Θ :=
  fun ω => ((fun b' => if b' = c then 0 else e ω b'), Z₁ ω)

theorem indep_coord_maskedCoordinate {G Θ : Type} [Fintype G] [Zero G] [Fintype Θ] {e : SampleDomain → σ₁ → G} {Z₁ : SampleDomain → Θ}
    (h : Uniform2 (pair2 e Z₁)) (c : σ₁) : Indep (fun ω => e ω c) (maskedCoordinate e Z₁ c) := by
  classical
  let f : (σ₁ → G) × Θ → G × (({b' // b' ≠ c} → G) × Θ) := fun x => (x.1 c, (fun b => x.1 b, x.2))
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨g, θ⟩ ⟨g', θ'⟩ hgg
      simp only [f, Prod.mk.injEq] at hgg
      obtain ⟨h1, h2, h3⟩ := hgg
      refine Prod.ext (funext fun b => ?_) h3
      by_cases hb : b = c
      · subst hb; exact h1
      · exact congrFun h2 ⟨b, hb⟩
    · rintro ⟨a, g, θ⟩
      refine ⟨(fun b => if hb : b = c then a else g ⟨b, hb⟩, θ), ?_⟩
      refine Prod.ext (by simp [f]) (Prod.ext (funext fun b => by simp [f, b.2]) rfl)
  have hu : Uniform2 (pair2 (fun ω => e ω c) (fun ω => ((fun b : {b' // b' ≠ c} => e ω b), Z₁ ω))) :=
    Locality.nondegenerate_comp_equiv h (Equiv.ofBijective f hf)
  have hi := (nondegenerate_pair_iff.1 hu).2.2
  refine Indep.mono hi (Locality.factors_through_self _) ?_
  intro ω ω' hω
  simp only [Prod.mk.injEq] at hω
  obtain ⟨h1, h2⟩ := hω
  simp only [maskedCoordinate, Prod.mk.injEq]
  refine ⟨funext fun b' => ?_, h2⟩
  by_cases hb : b' = c
  · simp [hb]
  · simp only [hb, ite_false]; exact congrFun h1 ⟨b', hb⟩

omit [Fintype σ₁] in
theorem determinedBy_masked_pair_iff {G Θ : Type} [Zero G] (e : SampleDomain → σ₁ → G) (Z₁ : SampleDomain → Θ) (c : σ₁) :
    determinedBy (pair2 (fun ω => e ω c) (maskedCoordinate e Z₁ c)) (pair2 e Z₁) ∧
      determinedBy (pair2 e Z₁) (pair2 (fun ω => e ω c) (maskedCoordinate e Z₁ c)) := by
  classical
  constructor
  · intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    show (e ω c, maskedCoordinate e Z₁ c ω) = (e ω' c, maskedCoordinate e Z₁ c ω')
    simp only [maskedCoordinate, hω.1, hω.2]
  · intro ω ω' hω
    simp only [maskedCoordinate, Prod.mk.injEq] at hω
    obtain ⟨h1, h2, h3⟩ := hω
    simp only [Prod.mk.injEq, h3, and_true]
    funext b'
    by_cases hb : b' = c
    · subst hb; exact h1
    · have := congrFun h2 b'; simpa [hb] using this

open Classical in
theorem cone_norm_sq_lower_bound (hW : StandardWindowConventions) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, IsDecreasingProfile n (b α)) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hInftyNotMem : OnePoint.infty ∉ N) (hk : 3 ≤ N.card) (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12)
    {τ : ℝ} (hτ : 0 ≤ τ) (hCardTauSmall : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {Nodes Grid : Type} [Fintype Nodes] [Fintype Grid] (X : SampleDomain → ZMod M) (T₀ : SampleDomain → Nodes) (T₁ : SampleDomain → Grid)
    (hNondegData : Uniform2 fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (hCardLe35 : (Fintype.card Nodes : ℝ) ≤ Real.exp T) (hCardSecondLe : (Fintype.card Grid : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ) (hV : V none = lift2 X)
    (hVLeft : ∀ a, Loc (V (some (.inl a))) ∧ determinedBy (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ determinedBy (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod (p ^ n)) (hE : Bounds5 τ E V) :
    ∃ (E' : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod (p ^ n)) (Δ : Type) (Z : SampleDomain → Δ), (Uniform2 fun ω α => E' α ω) ∧
      Indep (E' (some (.inr j))) Z ∧
      (∀ b' : σ₁, b' ≠ j → ∃ (Δ' : Type) (Z' : SampleDomain → Δ'), Indep (E' (some (.inr b'))) Z' ∧
        determinedBy (pair2 (E' (some (.inr b'))) Z') (pair2 (E' (some (.inr j))) Z) ∧
        determinedBy (pair2 (E' (some (.inr j))) Z) (pair2 (E' (some (.inr b'))) Z')) ∧
      norm2 (Cone.hEval6 N (extendByZeroAtInfinity2 (shearedFieldElement S n b E none (some (.inr j))))) ^ 2 ≤
        norm2 (Cone.hEval6 N (extendByZeroAtInfinity2 (shearedFieldElement S n b E' none (some (.inr j))))) ^ 2 +
          10 ^ 3 * scale12 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * entropyScale (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) ∧
      norm2 (Cone.hEval6 (insert OnePoint.infty N) (Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E' none (some (.inr j))))
              OnePoint.infty (hi.toNNReal • partitionValue W (pair2 (E' (some (.inr j))) Z)))) ^ 2 -
              10 ^ 3 * scale12 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * entropyScale (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) ≤
        norm2 (Cone.hEval6 (insert OnePoint.infty N) (Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E none (some (.inr j))))
          OnePoint.infty (hi.toNNReal • partitionValue W T₁))) ^ 2 := by
  classical
  have hErrorNonneg : 0 ≤ scale12 := by linarith
  set φ := entropyScale (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) with hPhiEq4
  have hφ : 0 ≤ φ := Real.sqrt_nonneg _
  clear_value φ
  have hZeroShiftMismatch : prob (fun ω => lift2 (shift2 X (fun ω => (0 : ℤ) * V (some (.inr j)) ω)) ω ≠
      lift2 X ω + (0 : ℤ) * V (some (.inr j)) ω) ≤ τ := by
    rw [Locality.prob_eq_zero]
    · exact hτ
    · intro ω
      simp only [ne_eq, zero_mul, add_zero, not_not]
      unfold shift2 lift2
      simp
  obtain ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, hEachNondegenerate, hRelR, hEPrimeAux, hUAux, hFormula, hf1, hOneLeF, -, -⟩ :=
    exists_shifted_import_determination j X T₀ T₁ hNondegData V hV hVLeft hV₁ E hE 0 hZeroShiftMismatch
  set e : SampleDomain → σ₁ → ZMod (p ^ n) := fun ω b' => E'' (some (.inr b')) ω with he
  have hC : Uniform2 (pair2 e Z₁) := Locality.nondegenerate_snd_of_pair (Locality.nondegenerate_snd_of_pair hUAux)
  set zFamily : SampleDomain → (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) × ZMod M × Nodes × Grid :=
    fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω) with hTupleDef2
  have hROneNondegenerate : Uniform2 R₁ := Locality.nondegenerate_snd_of_pair (Locality.nondegenerate_snd_of_pair hEachNondegenerate)
  have hROneFromTriple : determinedBy R₁ (fun ω => (R₂ ω, R₀ ω, R₁ ω)) := by
    intro ω ω' h; simp only [Prod.mk.injEq] at h; exact h.2.2
  have hTOneFromZ : determinedBy T₁ zFamily := by
    intro ω ω' h; simp only [hTupleDef2, Prod.mk.injEq] at h; exact h.2.2.2
  have hZIndepROne : Indep zFamily R₁ := Indep.mono hRelR (Locality.factors_through_self _) hROneFromTriple
  have hTR : Indep T₁ R₁ := Indep.mono hRelR hTOneFromZ hROneFromTriple
  have hTOneLocal : Loc T₁ := Loc.of_determined hZIndepROne.1 hTOneFromZ
  have hfix : ∀ v ∈ N, Invariant2 zFamily (extendByZeroAtInfinity2 (shearedFieldElement S n b E none (some (.inr j))) v) := by
    intro v hV2
    induction v using OnePoint.rec with
    | infty => exact absurd hV2 hInftyNotMem
    | coe v0 =>
      show Invariant2 zFamily (shearedFieldElement S n b E none (some (.inr j)) (v0.val : ℤ))
      have hu := nondegenerate_shear5 (i := (none : Option (σ₀ ⊕ σ₁))) (j := some (.inr j)) (by simp) hE.1
        (((v0.val : ℤ) : ZMod (p ^ n)))
      refine fixedByStabilizer_of_determinedBy ?_ (Cone.cone_sum_fixed_by_stabilizer S hb hu)
      intro ω ω' h
      simp only [hTupleDef2, Prod.mk.injEq] at h
      funext α
      simp only [rowShear2, Function.update_apply]
      split_ifs with hα
      · show E none ω + _ * E (some (.inr j)) ω = E none ω' + _ * E (some (.inr j)) ω'
        rw [congrFun h.1 none, congrFun h.1 (some (.inr j))]
      · exact congrFun h.1 α
  have hPairPartitionEq : partitionValue W (pair2 (E'' (some (.inr j))) (maskedCoordinate e Z₁ j)) = partitionValue W (pair2 T₁ R₁) :=
    partitionElement_eq_of_refines (determined_by_trans (determinedBy_masked_pair_iff e Z₁ j).1 hf1) (determined_by_trans hOneLeF (determinedBy_masked_pair_iff e Z₁ j).2)
  have hLogNonneg : 0 ≤ (n : ℝ) * Real.log p := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have hCardSigmaOneLeT : (Fintype.card σ₁ : ℝ) ≤ T := by
    refine le_trans ?_ hcard
    exact_mod_cast Fintype.card_le_of_injective (fun b' => some (Sum.inr b'))
      (fun x y h => by simpa using h)
  have hLogCardLeTSq : Real.log (Fintype.card (σ₁ → ZMod (p ^ n))) ≤ T ^ 2 := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    have : (Fintype.card σ₁ : ℝ) * (n * Real.log p) ≤ T * T :=
      mul_le_mul hCardSigmaOneLeT hn hLogNonneg (by linarith)
    nlinarith
  have hHROneLeTSq : H R₁ ≤ T ^ 2 := (entropy_le_log_card hROneNondegenerate.1).trans hLogCardLeTSq
  have hHPairLeTwoTSq : H (pair2 T₁ R₁) ≤ 2 * T ^ 2 := by
    have h1 := entropy_le_log_card (Loc.pair2 hTOneLocal hROneNondegenerate.1)
    have : Nonempty Grid := ⟨T₁ (Classical.arbitrary SampleDomain)⟩
    have hpos : (0 : ℝ) < Fintype.card Grid := by exact_mod_cast Fintype.card_pos
    have hFunctionCardPos : (0 : ℝ) < Fintype.card (σ₁ → ZMod (p ^ n)) := by exact_mod_cast Fintype.card_pos
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hpos.ne' hFunctionCardPos.ne'] at h1
    have h2 : Real.log (Fintype.card Grid) ≤ T := by
      calc Real.log (Fintype.card Grid) ≤ Real.log (Real.exp T) := Real.log_le_log hpos hCardSecondLe
        _ = T := Real.log_exp T
    nlinarith
  have hu : norm2 (hi.toNNReal • partitionValue W (pair2 T₁ R₁)) ≤ 2 * scale12 * T := by
    rw [normOf_smul]
    have hF : norm2 (partitionValue W (pair2 T₁ R₁)) ≤ 2 * T := by
      have h1 := normFromZero_partitionElement_sq (W := W) (Loc.pair2 hTOneLocal hROneNondegenerate.1)
      have h0 : 0 ≤ norm2 (partitionValue W (pair2 T₁ R₁)) := dist_nonneg
      nlinarith
    have hhi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
    rw [hhi]
    have h0 : 0 ≤ norm2 (partitionValue W (pair2 T₁ R₁)) := dist_nonneg
    nlinarith
  have hThreeLeCard : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hTSqLeTPowFour : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have hShiftMismatch : ∀ (s : ZMod (p ^ n)) α, prob (fun ω => rowShear2 E'' none (some (.inr j)) s α ω ≠
      rowShear2 E none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ := by
    intro s α; simpa [ne_comm] using hFormula s α
  refine ⟨E'', _, maskedCoordinate e Z₁ j, hEPrimeAux, indep_coord_maskedCoordinate hC j,
    fun b' _ => ⟨_, maskedCoordinate e Z₁ b', indep_coord_maskedCoordinate hC b',
      determined_by_trans (determinedBy_masked_pair_iff e Z₁ b').1 (determinedBy_masked_pair_iff e Z₁ j).2,
      determined_by_trans (determinedBy_masked_pair_iff e Z₁ j).1 (determinedBy_masked_pair_iff e Z₁ b').2⟩, ?_, ?_⟩
  ·
    have h1 := sheared_filtration_masking_bound S j b hT hn hcard hb hLowerBound17 hErrorNonneg hτ hCardTauSmall E E'' hE.1 hEPrimeAux hFormula N 0
      (by rw [show norm2 (0 : W.M.F) = 0 from dist_self _]; positivity)
    have e1 : ∀ E₀ : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod (p ^ n),
        Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E₀ none (some (.inr j)))) OnePoint.infty 0 =
          extendByZeroAtInfinity2 (shearedFieldElement S n b E₀ none (some (.inr j))) := fun _ => Function.update_eq_self_iff.2 rfl
    rw [e1, e1, ← hPhiEq4] at h1
    have hB : 0 ≤ scale12 ^ 2 := sq_nonneg _
    have s1 : scale12 ^ 2 * T ^ 2 * φ ≤ scale12 ^ 2 * T ^ 4 * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTSqLeTPowFour hB) hφ
    have hScaledLe15 : (N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 4 * φ) :=
      mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
    have hX : 0 ≤ (N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 4 * φ) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg (by linarith) 4)) hφ)
    have hY : 0 ≤ scale12 ^ 2 * T ^ 4 := by positivity
    have e2 : 16 * (N.card : ℝ) ^ 2 * scale12 ^ 2 * T ^ 2 * φ = 16 * ((N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 2 * φ)) := by
      ring
    have hExpEqPow2 : 10 ^ 3 * scale12 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
        10 ^ 3 * (scale12 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 4 * φ)) := by ring
    rw [e2] at h1
    rw [hExpEqPow2]
    linarith
  ·
    rw [hPairPartitionEq]
    have h2 := sheared_filtration_masking_bound S j b hT hn hcard hb hLowerBound17 hErrorNonneg hτ hCardTauSmall E'' E hEPrimeAux hE.1 hShiftMismatch (insert OnePoint.infty N)
      _ hu
    rw [← hPhiEq4, Finset.card_insert_of_notMem hInftyNotMem] at h2
    have h3 := normSq_filtration_insert_pair hInftyNotMem (extendByZeroAtInfinity2 (shearedFieldElement S n b E none (some (.inr j)))) hTOneLocal hROneNondegenerate hZIndepROne hTR
      hfix hTOneFromZ hi.toNNReal
    have hhi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
    rw [hhi] at h3
    have h4 : hi ^ 2 * H R₁ ≤ scale12 ^ 2 * T ^ 2 := by
      have : hi ^ 2 ≤ scale12 ^ 2 := by nlinarith
      calc hi ^ 2 * H R₁ ≤ hi ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left hHROneLeTSq (sq_nonneg _)
        _ ≤ scale12 ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have h5 : 16 * ((N.card : ℝ) + 1) ^ 2 * scale12 ^ 2 * T ^ 2 * φ + scale12 ^ 2 * T ^ 2 ≤
        10 ^ 3 * scale12 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) := by
      have hB : 0 ≤ scale12 ^ 2 := sq_nonneg _
      have hSuccSqLe : ((N.card : ℝ) + 1) ^ 2 ≤ 2 * N.card ^ 2 := by
        have h0 := mul_nonneg (sub_nonneg.2 hThreeLeCard) (by linarith : (0 : ℝ) ≤ N.card + 1)
        have hDiffEq : 2 * (N.card : ℝ) ^ 2 - ((N.card : ℝ) + 1) ^ 2 = ((N.card : ℝ) - 3) * ((N.card : ℝ) + 1) + 2 := by
          ring
        linarith
      have hA : 0 ≤ scale12 ^ 2 * T ^ 2 * φ := mul_nonneg (mul_nonneg hB (sq_nonneg _)) hφ
      have s0 : scale12 ^ 2 * T ^ 2 ≤ scale12 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left hTSqLeTPowFour hB
      have s1 : scale12 ^ 2 * T ^ 2 * φ ≤ scale12 ^ 2 * T ^ 4 * φ := mul_le_mul_of_nonneg_right s0 hφ
      have s2 : ((N.card : ℝ) + 1) ^ 2 * (scale12 ^ 2 * T ^ 2 * φ) ≤ 2 * N.card ^ 2 * (scale12 ^ 2 * T ^ 2 * φ) :=
        mul_le_mul_of_nonneg_right hSuccSqLe hA
      have hScaledLe15 : (N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 4 * φ) :=
        mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
      have hX : 0 ≤ (N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 4 * φ) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg (by linarith) 4)) hφ)
      have e2 : 16 * ((N.card : ℝ) + 1) ^ 2 * scale12 ^ 2 * T ^ 2 * φ + scale12 ^ 2 * T ^ 2 =
          16 * (((N.card : ℝ) + 1) ^ 2 * (scale12 ^ 2 * T ^ 2 * φ)) + scale12 ^ 2 * T ^ 2 := by ring
      have hExpEqPow2 : 10 ^ 3 * scale12 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
          10 ^ 3 * (scale12 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 4 * φ)) := by ring
      have hMulAssoc : 2 * (N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 2 * φ) = 2 * ((N.card : ℝ) ^ 2 * (scale12 ^ 2 * T ^ 2 * φ)) := by
        ring
      have hY : 0 ≤ scale12 ^ 2 * T ^ 4 := mul_nonneg hB (pow_nonneg (by linarith) 4)
      rw [e2, hExpEqPow2]
      rw [hMulAssoc] at s2
      linarith
    push_cast at h2
    linarith

end ZeroEstimates.CoordinateMasking
