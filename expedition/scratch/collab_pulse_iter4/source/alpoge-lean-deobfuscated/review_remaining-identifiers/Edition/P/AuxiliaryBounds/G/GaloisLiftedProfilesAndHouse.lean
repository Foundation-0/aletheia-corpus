/- Reading edition
Studies profiles lifted to one Galois automorphism and shows they keep the decreasing,
band-constant and unit-bounded properties. It also proves house lemmas for zero, negation
and Galois action, then a stage distance bound.
-/

module
public import P.AuxiliaryBounds.G.GaloisShiftInvarianceStatement
public import P.AuxiliaryBounds.G.GaloisTransvectionSlotReindexing
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.S.ScaledTowerProfileStageDistance

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace GaloisLift

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem liftAt_self {ν : Type} (β : L ≃ₐ[ℚ] L) (a : ν → ℕ → ℝ → ℝ≥0) (i : ν) : singleConjugateProfile β a (i, β) = a i := by
  simp [singleConjugateProfile]

theorem liftAt_of_ne {ν : Type} {β τ' : L ≃ₐ[ℚ] L} (h : τ' ≠ β) (a : ν → ℕ → ℝ → ℝ≥0) (i : ν) :
    singleConjugateProfile β a (i, τ') = 0 := by
  simp [singleConjugateProfile, h]

theorem admissible_weights_zero3 (n : ℕ) : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_zero, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem isBandConstant_zero (g : ExtendedGridPoint) : g.IsBandConstant (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem liftAt_profile_props {ν : Type} (n : ℕ) (g : ExtendedGridPoint) (β : L ≃ₐ[ℚ] L) {a : ν → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i, IsDecreasingProfile n (a i) ∧ g.IsBandConstant (a i) ∧ ∀ m μ, a i m μ ≤ 1) (t : ν × (L ≃ₐ[ℚ] L)) :
    IsDecreasingProfile n (singleConjugateProfile β a t) ∧ g.IsBandConstant (singleConjugateProfile β a t) ∧ ∀ m μ, singleConjugateProfile β a t m μ ≤ 1 := by
  obtain ⟨i, τ'⟩ := t
  by_cases h : τ' = β
  · subst h
    rw [liftAt_self]
    exact ha i
  · rw [liftAt_of_ne h]
    exact ⟨admissible_weights_zero3 n, isBandConstant_zero g, fun _ _ => by simp⟩

theorem house_zero7 : NumberField.house (0 : L) = 0 := by
  simp [NumberField.house]

theorem house_neg (x : L) : NumberField.house (-x) = NumberField.house x := by
  simp [NumberField.house]

theorem house_galois_smul_le (σ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    NumberField.house ((σ • x : 𝓞 L) : L) ≤ NumberField.house (x : L) := by
  have hc : ((σ • x : 𝓞 L) : L) = σ (x : L) := by first | rfl | simp [AlgEquiv.smul_def]
  rw [hc]
  unfold NumberField.house
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun φ => ?_
  exact NumberField.norm_embedding_le_house (x : L) (φ.comp (σ : L →+* L))

end GaloisLift

theorem exists_stage_dist_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : ProfilePerturbationBound L) :
    ∃ c : ℕ, ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasBalancedWitness c sc g →
    ∀ (component2 : L ≃ₐ[ℚ] L) (p : Place2 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T →
      NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ sc.T →
    ∀ (S : σ → RectangleRepresentation g) (hi : σ → ℝ), (∀ α, (S α).ImportedBelow (hi α)) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (hU2 secondModulus : σ → ℕ) [∀ α, NeZero (hU2 α)] [∀ α, NeZero (secondModulus α)],
      (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ secondModulus α) → (∀ α, (secondModulus α : ℝ) * sc.T ^ c ≤ hU2 α) →
      (∀ α, 4 * (Fintype.card w.D : ℝ) * w.supportedSet ^ 3 * NumberField.house (π : L) * (secondModulus α : ℝ) ≤ sc.τ * hU2 α) →
      ∑ α, ((Fintype.card w.D : ℝ) * Real.log (hU2 α) + (Fintype.card w.D : ℝ) * Real.log (secondModulus α)) ≤ sc.T →
    ∀ (U : ∀ α, SampleDomain → ResidueVector w.D (hU2 α)) (values4 : ∀ α, SampleDomain → ResidueVector w.D (secondModulus α)), Uniform2 (fun ω α => (U α ω, values4 α ω)) →
    ∀ (V : Finset σ → σ ⊕ σ → SampleDomain → 𝓞 L),
      (∀ A α, V A (.inl α) = if α ∈ A then w.galoisIntegerLift 1 (w.shiftByIntegralVector component2 (U α) fun o => -(π * w.galoisIntegerLift component2 (values4 α) o))
        else w.galoisIntegerLift 1 (U α)) → (∀ A α, V A (.inr α) = w.galoisIntegerLift 1 (values4 α)) →
      (∀ A, ∀ P' ∈ sc.ω.S, ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P' : ℕ) ^ sc.n),
        w.conjugatesNearResidues P' sc.n (sc.τ / 4) E (V A)) →
    ∀ x : Finset σ → w.W.M.F,
      (∀ A, w.IsGoodCombinedPoint sc (singleConjugateProfile component2 fun k : σ ⊕ σ => k.elim
        (fun α => scaledTowerProfile g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 0)
        (fun α => scaledTowerProfile g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 1)) (V A) (x A)) →
      dist ((w.stageFactor p).nu2 ((g.β * sc.T).toNNReal • x ∅))
        ((w.stageFactor p).nu2 ((g.β * sc.T).toNNReal • x Finset.univ)) ≤ Fintype.card σ * (g.β / sc.T) := by
  refine ⟨Exists.choose hS, ?_⟩
  set c := Exists.choose hS
  intro w sc g hR component2 p hP π hπ _ _ _ σ _ _ hσ S hi hSValid hf s hs hU2 secondModulus _ _ hYLoLeQ hSizeEstimate hLogBound hLogLt U values4 hUY
    V hVl hVr hE x hx
  have hβ := g.beta_pos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hBetaTPos : 0 < g.β * sc.T := by positivity
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.1.2.2.1
  have hn : (sc.n : ℝ) ≤ sc.T := sc.n_le_T2
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hs0 : ∀ β, 0 ≤ s β := by
    intro β
    rcases hs β with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have hSLeBetaT : ∀ β, s β ≤ g.β * sc.T := by
    intro β
    rcases hs β with h | h
    · rw [h]; positivity
    · exact h.2
  set st : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := fun k => k.elim
    (fun α => scaledTowerProfile g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 0)
    (fun α => scaledTowerProfile g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 1)
  have hb : ∀ k : σ ⊕ σ, IsDecreasingProfile sc.n (st k) ∧ g.IsBandConstant (st k) ∧ ∀ m μ, st k m μ ≤ 1 := by
    rintro (β | β)
    · exact ZeroEstimates.scaledTowerProfile_props sc.n g p.1.P (S β) (hi β) (hf β) (hs0 β) (hSLeBetaT β) 0
    · exact ZeroEstimates.scaledTowerProfile_props sc.n g p.1.P (S β) (hi β) (hf β) (hs0 β) (hSLeBetaT β) 1
  have hNeZeroAll : ∀ k : σ ⊕ σ, NeZero (ZeroEstimates.TowerProfiles.sumModuli hU2 secondModulus k) := by
    rintro (β | β) <;> simp only [ZeroEstimates.TowerProfiles.sumModuli, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have hLogCardLe : ∀ β, (Fintype.card w.D : ℝ) * Real.log (hU2 β) ≤ sc.T ∧
      (Fintype.card w.D : ℝ) * Real.log (secondModulus β) ≤ sc.T := by
    intro β
    have hnn : ∀ β, 0 ≤ (Fintype.card w.D : ℝ) * Real.log (hU2 β) + (Fintype.card w.D : ℝ) * Real.log (secondModulus β) :=
      fun β => add_nonneg (mul_nonneg hCardDNonneg (Real.log_natCast_nonneg _)) (mul_nonneg hCardDNonneg (Real.log_natCast_nonneg _))
    have h1 := Finset.single_le_sum (f := fun β =>
      (Fintype.card w.D : ℝ) * Real.log (hU2 β) + (Fintype.card w.D : ℝ) * Real.log (secondModulus β))
      (fun β _ => hnn β) (Finset.mem_univ β)
    have h2 := mul_nonneg hCardDNonneg (Real.log_natCast_nonneg (hU2 β))
    have h3 := mul_nonneg hCardDNonneg (Real.log_natCast_nonneg (secondModulus β))
    constructor <;> linarith
  have hQb : ∀ k : σ ⊕ σ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (ZeroEstimates.TowerProfiles.sumModuli hU2 secondModulus k : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (ZeroEstimates.TowerProfiles.sumModuli hU2 secondModulus k) ≤ sc.T := by
    rintro (β | β)
    · refine ⟨?_, ?_⟩
      · have h1 := hYLoLeQ β
        have h2 := hSizeEstimate β
        have h3 : (secondModulus β : ℝ) ≤ secondModulus β * sc.T ^ c :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeT)
        simp only [ZeroEstimates.TowerProfiles.sumModuli, Sum.elim_inl]
        linarith
      · simpa only [ZeroEstimates.TowerProfiles.sumModuli, Sum.elim_inl] using (hLogCardLe β).1
    · simpa only [ZeroEstimates.TowerProfiles.sumModuli, Sum.elim_inr] using And.intro (hYLoLeQ β) (hLogCardLe β).2
  have hCardCopySum : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (ResidueVector w.D q) : ℝ) = Real.exp ((Fintype.card w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [ResidueVector, Fintype.card_pi, ZMod.card]
  have hVc : ∀ (A : Finset σ) (k : σ ⊕ σ),
      V A k = w.galoisIntegerLift 1 (ZeroEstimates.Field.Quantitative2.TowerProfiles.combinedFamily2 w component2 π A U values4 k) := by
    intro A k
    rcases k with β | β
    · rw [hVl]
      by_cases hMemA8 : β ∈ A <;> simp only [ZeroEstimates.Field.Quantitative2.TowerProfiles.combinedFamily2, hMemA8, ↓reduceIte] <;> rfl
    · rw [hVr]; rfl
  have hVInsertEq : ∀ (A : Finset σ) (α : σ) (k : σ ⊕ σ), k ≠ .inl α → V (insert α A) k = V A k := by
    intro A α k hk
    rcases k with β | β
    · have hNonzero : β ≠ α := fun h => hk (by rw [h])
      rw [hVl, hVl]
      simp [Finset.mem_insert, hNonzero]
    · rw [hVr, hVr]
  have step : ∀ (A : Finset σ) (α : σ), α ∉ A →
      dist ((w.stageFactor p).nu2 ((g.β * sc.T).toNNReal • x A))
        ((w.stageFactor p).nu2 ((g.β * sc.T).toNNReal • x (insert α A))) ≤ g.β / sc.T := by
    intro A α hNotMem
    have hUYNondeg : Uniform2 (pair2 (U α) (values4 α)) := (nondegenerate_family_iff.1 hUY).1 α
    have hUNondeg : Uniform2 (U α) := Locality.nondegenerate_fst_of_pair hUYNondeg
    obtain ⟨lo, hi', hlo, hLoLe, hhi, hDivBound, hdiff⟩ :=
      ZeroEstimates.exists_window_scaled_tower_profile sc g hK hn p.1.P (S α) (hi α) (hSValid α) (hf α) (s α) (hs α)
    have hcard : (Fintype.card w.D : ℝ) *
        Fintype.card (Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit)) ≤ sc.T := by
      rw [Fintype.card_congr (ZeroEstimates.TowerProfiles.optionSumEquiv3 α), Fintype.card_sum]
      have : ((Fintype.card σ + Fintype.card σ : ℕ) : ℝ) ≤ 2 * Fintype.card σ + 1 := by push_cast; linarith
      exact (mul_le_mul_of_nonneg_left this hCardDNonneg).trans hσ
    have hFiberInj : ∀ ω ω', (fun j : {β // β ≠ α} => (U j ω, values4 j ω)) = (fun j : {β // β ≠ α} => (U j ω', values4 j ω')) →
        ∀ j : {β // β ≠ α}, U j ω = U j ω' ∧ values4 j ω = values4 j ω' := by
      intro ω ω' h j
      have := congrFun h j
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have hCardLeExp : (Fintype.card (ResidueVector w.D (secondModulus α)) : ℝ) ≤ Real.exp sc.T := by
      rw [hCardCopySum]; exact Real.exp_le_exp.2 (hLogCardLe α).2
    have hCardProdLeExp : (Fintype.card (∀ j : {β // β ≠ α}, ResidueVector w.D (hU2 j) × ResidueVector w.D (secondModulus j)) : ℝ) ≤ Real.exp sc.T := by
      have heq : ∏ j : {β // β ≠ α}, ((Fintype.card (ResidueVector w.D (hU2 j) × ResidueVector w.D (secondModulus j)) : ℕ) : ℝ) =
          Real.exp (∑ j : {β // β ≠ α},
            ((Fintype.card w.D : ℝ) * Real.log (hU2 j) + (Fintype.card w.D : ℝ) * Real.log (secondModulus j))) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fintype.card_prod, Nat.cast_mul, hCardCopySum, hCardCopySum, Real.exp_add]
      rw [Fintype.card_pi, Nat.cast_prod, heq]
      refine Real.exp_le_exp.2 (le_trans ?_ hLogLt)
      refine ((Finset.sum_subtype (Finset.univ.erase α) (p := fun β => β ≠ α) (fun β => by simp)
        (fun β => (Fintype.card w.D : ℝ) * Real.log (hU2 β) +
          (Fintype.card w.D : ℝ) * Real.log (secondModulus β))).symm.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun β _ _ =>
        add_nonneg (mul_nonneg hCardDNonneg (Real.log_natCast_nonneg _)) (mul_nonneg hCardDNonneg (Real.log_natCast_nonneg _))
    have hTripleNondeg : Uniform2 (fun ω => (U α ω, (fun j : {β // β ≠ α} => (U j ω, values4 j ω)), values4 α ω)) :=
      Locality.nondegenerate_comp_equiv hUY ((Equiv.piSplitAt α fun β => ResidueVector w.D (hU2 β) × ResidueVector w.D (secondModulus β)).trans
        { toFun := fun z => (z.1.1, z.2, z.1.2), invFun := fun z => ((z.1, z.2.2), z.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hUc : ∀ k : σ ⊕ σ, Uniform2 (ZeroEstimates.Field.Quantitative2.TowerProfiles.combinedFamily2 w component2 π A U values4 k) := by
      rintro (β | β)
      · have hp : Uniform2 (pair2 (U β) (values4 β)) := (nondegenerate_family_iff.1 hUY).1 β
        by_cases hMemA8 : β ∈ A
        · simp only [ZeroEstimates.Field.Quantitative2.TowerProfiles.combinedFamily2, hMemA8, ↓reduceIte]
          obtain ⟨hX, -, hXY⟩ := nondegenerate_pair_iff.1 hp
          exact (Indep.shearMatrix hX hXY fun y =>
            Equiv.addRight (coordReduce (w.galoisConjugateBasis component2) (hU2 β) (-(π * lift2 (w.galoisConjugateBasis component2) y)))).1
        · simp only [ZeroEstimates.Field.Quantitative2.TowerProfiles.combinedFamily2, hMemA8, ↓reduceIte]
          exact Locality.nondegenerate_fst_of_pair hp
      · exact Locality.nondegenerate_snd_of_pair ((nondegenerate_family_iff.1 hUY).1 β)
    have hF₀ : ∀ b : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α},
        determinedBy (ZeroEstimates.Field.Quantitative2.TowerProfiles.combinedFamily2 w component2 π A U values4 (ZeroEstimates.TowerProfiles.optionSumEquiv3 α (some (.inl b))))
          (fun ω j => (U j ω, values4 j ω) : SampleDomain → ∀ j : {β // β ≠ α}, ResidueVector w.D (hU2 j) × ResidueVector w.D (secondModulus j)) := by
      rintro ⟨k, h1, h2⟩ ω ω' h
      rcases k with β | β
      · have hNonzero : β ≠ α := fun e => h1 (by rw [e])
        obtain ⟨e1, e2⟩ := hFiberInj ω ω' h ⟨β, hNonzero⟩
        have hUEq : U β ω = U β ω' := e1
        have hWEq : values4 β ω = values4 β ω' := e2
        show ZeroEstimates.Field.Quantitative2.TowerProfiles.combinedFamily2 w component2 π A U values4 (.inl β) ω =
          ZeroEstimates.Field.Quantitative2.TowerProfiles.combinedFamily2 w component2 π A U values4 (.inl β) ω'
        by_cases hMemA8 : β ∈ A
        · simp only [ZeroEstimates.Field.Quantitative2.TowerProfiles.combinedFamily2, hMemA8, ↓reduceIte, Setup2.shiftByIntegralVector, Setup2.galoisIntegerLift, hUEq, hWEq]
        · simp only [ZeroEstimates.Field.Quantitative2.TowerProfiles.combinedFamily2, hMemA8, ↓reduceIte]
          exact hUEq
      · have hNonzero : β ≠ α := fun e => h2 (by rw [e])
        exact (hFiberInj ω ω' h ⟨β, hNonzero⟩).2
    have hExistsE : ∀ P' ∈ sc.ω.S, ∃ E : ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) × (L ≃ₐ[ℚ] L) → SampleDomain →
        ZMod ((P' : ℕ) ^ sc.n), w.conjugatesNearResidues P' sc.n (sc.τ / 4) E (fun γ => w.galoisIntegerLift 1
          (ZeroEstimates.Field.Quantitative2.TowerProfiles.combinedFamily2 w component2 π A U values4 (ZeroEstimates.TowerProfiles.optionSumEquiv3 α (some γ)))) := by
      intro P' hP'
      obtain ⟨E, hESpec⟩ := hE A P' hP'
      obtain ⟨hENondeg, hPair⟩ := hESpec
      refine ⟨fun t => E (ZeroEstimates.TowerProfiles.optionSumEquiv3 α (some t.1), t.2), ?_⟩
      unfold Setup2.conjugatesNearResidues
      letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq (σ ⊕ σ) := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) := fun a b => Classical.propDecidable (a = b)
      have hinj : Function.Injective (fun t : ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) × (L ≃ₐ[ℚ] L) =>
          (ZeroEstimates.TowerProfiles.optionSumEquiv3 α (some t.1), t.2)) := by
        rintro ⟨γ, τ₁⟩ ⟨γ', τ₂⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have := Option.some_injective _ ((ZeroEstimates.TowerProfiles.optionSumEquiv3 α).injective h1)
        rw [this, h2]
      have hU' := Uniform2.reindex3 hENondeg hinj
      refine ⟨by convert hU' using 1, fun γ τ' => ?_⟩
      have h := hPair (ZeroEstimates.TowerProfiles.optionSumEquiv3 α (some γ)) τ'
      rw [hVc A] at h
      exact h
    have hx0 := ZeroEstimates.Field.Quantitative2.TowerProfiles.isGoodCombinedPoint_reindex w sc (ZeroEstimates.TowerProfiles.optionSumEquiv3 α)
      (fun t => (GaloisLift.liftAt_profile_props sc.n g component2 hb t).1) (hx A)
    have hx1 := ZeroEstimates.Field.Quantitative2.TowerProfiles.isGoodCombinedPoint_reindex w sc (ZeroEstimates.TowerProfiles.optionSumEquiv3 α)
      (fun t => (GaloisLift.liftAt_profile_props sc.n g component2 hb t).1) (hx (insert α A))
    have hV0 : V A (.inl α) = w.galoisIntegerLift 1 (U α) := by rw [hVl]; simp only [hNotMem, ↓reduceIte]
    have hV1 : V (insert α A) (.inl α) = w.galoisIntegerLift 1 (w.shiftByIntegralVector component2 (U α) fun o => -(π * w.galoisIntegerLift component2 (values4 α) o)) := by
      rw [hVl]; simp only [Finset.mem_insert_self, ↓reduceIte]
    have hLocBefore : Loc (V A (.inl α)) := by
      rw [hV0]; exact Loc.comp hUNondeg.1 (fun z : ResidueVector w.D (hU2 α) => lift2 (w.galoisConjugateBasis 1) z)
    have hLocAfter : Loc (V (insert α A) (.inl α)) := by
      rw [hV1]
      exact Loc.comp hUYNondeg.1 (fun z : ResidueVector w.D (hU2 α) × ResidueVector w.D (secondModulus α) =>
        lift2 (w.galoisConjugateBasis 1) (shiftByElement (w.galoisConjugateBasis component2) z.1 (-(π * lift2 (w.galoisConjugateBasis component2) z.2))))
    have hp0 : prob (fun o => V A (.inl α) o ≠ w.galoisIntegerLift 1 (U α) o + (0 : 𝓞 L) * w.galoisIntegerLift 1 (values4 α) o) ≤ sc.τ / 4 := by
      have : prob (fun o => V A (.inl α) o ≠ w.galoisIntegerLift 1 (U α) o + (0 : 𝓞 L) * w.galoisIntegerLift 1 (values4 α) o) = 0 := by
        simp [hV0, prob]
      rw [this]; linarith [sc.eps_pos]
    have hp1 : prob (fun o => V (insert α A) (.inl α) o ≠
        w.galoisIntegerLift 1 (U α) o + (component2⁻¹ • (-π)) * w.galoisIntegerLift 1 (values4 α) o) ≤ sc.τ / 4 := by
      rw [hV1]; exact ZeroEstimates.Field.Quantitative2.TowerProfiles.lift_sub_mul_error_le w component2 hUYNondeg π (hLogBound α)
    have hu0 : p.1.ι (component2 • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
    have hu1 : p.1.ι (component2 • (component2⁻¹ • (-π))) = 0 := by rw [_root_.smul_inv_smul, map_neg, hπ, neg_zero]
    have hLogHouseZero : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T := by
      have h0 : (0 : ℝ) ≤ sc.T := by linarith
      simpa [GaloisLift.house_zero7] using h0
    have hLogHouseShift : Real.log (1 + NumberField.house ((component2⁻¹ • (-π) : 𝓞 L) : L)) ≤ sc.T := by
      have h1 := GaloisLift.house_galois_smul_le component2⁻¹ (-π)
      rw [show ((-π : 𝓞 L) : L) = -(π : L) from rfl, GaloisLift.house_neg] at h1
      have h2 := NumberField.house_nonneg ((component2⁻¹ • (-π) : 𝓞 L) : L)
      have h3 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + NumberField.house ((component2⁻¹ • (-π) : 𝓞 L) : L) by linarith)
      linarith
    have hFunEq : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) =>
        V A (ZeroEstimates.TowerProfiles.optionSumEquiv3 α o)) = fun o => o.elim (V A (.inl α)) fun β => w.galoisIntegerLift 1
          (ZeroEstimates.Field.Quantitative2.TowerProfiles.combinedFamily2 w component2 π A U values4 (ZeroEstimates.TowerProfiles.optionSumEquiv3 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · exact hVc A _
    have hFunEq2 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) =>
        V (insert α A) (ZeroEstimates.TowerProfiles.optionSumEquiv3 α o)) = fun o => o.elim (V (insert α A) (.inl α)) fun β =>
          w.galoisIntegerLift 1 (ZeroEstimates.Field.Quantitative2.TowerProfiles.combinedFamily2 w component2 π A U values4 (ZeroEstimates.TowerProfiles.optionSumEquiv3 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · rw [Option.elim_some, hVInsertEq A α _ ?_, hVc]
        rcases β with ⟨k, h1, h2⟩ | u
        · exact h1
        · simp [ZeroEstimates.TowerProfiles.optionSumEquiv3]
    rw [hFunEq] at hx0
    rw [hFunEq2] at hx1
    haveI : ∀ β : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit,
        NeZero (ZeroEstimates.TowerProfiles.sumModuli hU2 secondModulus (ZeroEstimates.TowerProfiles.optionSumEquiv3 α (some β))) := fun β => hNeZeroAll _
    let auxData : ProfilePerturbationData w sc g c {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} Unit
        (∀ j : {β // β ≠ α}, ResidueVector w.D (hU2 j) × ResidueVector w.D (secondModulus j)) (ResidueVector w.D (secondModulus α)) (hU2 α)
        (fun β => ZeroEstimates.TowerProfiles.sumModuli hU2 secondModulus (ZeroEstimates.TowerProfiles.optionSumEquiv3 α (some β))) :=
      { j := ()
        τ := component2
        card := hcard
        a := fun t => singleConjugateProfile component2 st (ZeroEstimates.TowerProfiles.optionSumEquiv3 α t.1, t.2)
        toBoundedStep := fun t => (GaloisLift.liftAt_profile_props sc.n g component2 hb _).1
        nonneg9 := fun t => (GaloisLift.liftAt_profile_props sc.n g component2 hb _).2.1
        le_one := fun t => (GaloisLift.liftAt_profile_props sc.n g component2 hb _).2.2
        betaScale2 := g.β * sc.T
        base_le := le_mul_of_one_le_right hβ.le hOneLeT
        betaUpper := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
        int := fun m μ => by
          simp only [GaloisLift.liftAt_self]
          exact ZeroEstimates.TowerProfiles.scaledTowerProfile_interlace g (S α) (hi α) (s α) p.1.P (hs0 α) hBetaTPos m μ
        scaledGapBounds := fun m μ hd => by
          simp only [GaloisLift.liftAt_self] at hd ⊢
          exact (hdiff m μ hd).2
        eq := fun τ' hτ' => by simp only [GaloisLift.liftAt_of_ne hτ']
        X := U α
        T₀ := fun ω j => (U j ω, values4 j ω)
        T₁ := values4 α
        firstBound := hCardProdLeExp
        auxBound8 := hCardLeExp
        exists_uniform_multiplier_of_lifts := hTripleNondeg
        U := fun β => ZeroEstimates.Field.Quantitative2.TowerProfiles.combinedFamily2 w component2 π A U values4 (ZeroEstimates.TowerProfiles.optionSumEquiv3 α (some β))
        cont2 := fun β => hUc _
        baseCondition2 := hF₀
        mono36 := fun _ => Locality.factors_through_self _
        pow_bounds2 := fun β => hQb _
        exists_encoding := hExistsE
        scale_bounds2 := ⟨hSizeEstimate α, (hLogCardLe α).1⟩ }
    have hInRange : auxData.IntervalBounds2 lo hi' := by
      intro m μ hd
      simp only [auxData, GaloisLift.liftAt_self] at hd
      exact (hdiff m μ hd).1
    exact (Exists.choose_spec hS) w sc g hR _ Unit _ _ (hU2 α) _ auxData p hP lo hi' hlo hLoLe hhi hDivBound hInRange 0 (component2⁻¹ • (-π)) hu0 hu1
      hLogHouseZero hLogHouseShift (V A (.inl α)) (V (insert α A) (.inl α)) hLocBefore hLocAfter hp0 hp1 (x A) (x (insert α A)) hx0 hx1
  have chain : ∀ B : Finset σ, dist ((w.stageFactor p).nu2 ((g.β * sc.T).toNNReal • x ∅))
      ((w.stageFactor p).nu2 ((g.β * sc.T).toNNReal • x B)) ≤ B.card * (g.β / sc.T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert α A hα ih =>
      calc _ ≤ dist ((w.stageFactor p).nu2 ((g.β * sc.T).toNNReal • x ∅)) ((w.stageFactor p).nu2 ((g.β * sc.T).toNNReal • x A)) +
            dist ((w.stageFactor p).nu2 ((g.β * sc.T).toNNReal • x A))
              ((w.stageFactor p).nu2 ((g.β * sc.T).toNNReal • x (insert α A))) := dist_triangle _ _ _
        _ ≤ A.card * (g.β / sc.T) + g.β / sc.T := add_le_add ih (step A α hα)
        _ = (insert α A).card * (g.β / sc.T) := by
          rw [Finset.card_insert_of_notMem hα]; push_cast; ring
  simpa using chain Finset.univ

end ZeroEstimates.Field.Quantitative2
