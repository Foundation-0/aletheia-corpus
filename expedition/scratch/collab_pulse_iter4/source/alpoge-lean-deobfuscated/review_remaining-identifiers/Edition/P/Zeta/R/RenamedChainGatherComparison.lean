/- Reading edition
Establishes box sum congruence and flat subcone reindexing, then bounds the distance
between a twice renamed chain sum and a reduced residue sum by 20βe.
-/

module

public import P.Zeta.C.ChainGatheringInterpolation
public import P.Zeta.R.RecursiveChainDigitRemapping
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence
public import P.ZeroEstimates.G.GoodCombinedPointAssemblyAndStability
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.D.DigitTowerNondegeneracyAndRecurrences
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold.ChainDigitNondegeneracy
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.SmallDigitFold ZetaTheory.SmallDigitFold.RenamingApprox

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finset_box_sum_congr {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} {s : Finset σ} {u v : σ → X}
    (h : ∀ i ∈ s, u i = v i) : coneSum s u = coneSum s v := by
  unfold coneSum
  rw [List.map_congr_left fun j hj => h j (Finset.mem_toList.mp hj)]

theorem first_moment_finset_box_sum_eq_zero2 {w : Setup2 L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, (u i).mean2 = 0) : (coneSum s u).mean2 = 0 := by
  unfold coneSum
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).mean2 = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).mean2 = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : w.W.M.F).mean2 = 0
      rw [← MetricCone.zero_smul2 (0 : w.W.M.F), Filtration2.degree_smul]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [Filtration2.degree_box, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem box_sum_fin_eq_range_of_flat {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {K : Set X} (hK : FlatSubcone K)
    (n : ℕ) (u : ℕ → X) (hu : ∀ j < n, u j ∈ K) :
    (coneSum Finset.univ fun i : Fin n => u i) = coneSum (Finset.range n) u := by
  classical
  let v : ℕ → X := fun j => if j < n then u j else 0
  have hvMemK : ∀ j, v j ∈ K := fun j => by
    by_cases h : j < n
    · simp only [v, if_pos h]; exact hu j h
    · simp only [v, if_neg h]; exact hK.zero
  have h1 : (coneSum Finset.univ fun i : Fin n => u i) = coneSum Finset.univ fun i : Fin n => v (Fin.val i) :=
    finset_box_sum_congr fun i _ => by simp only [v, if_pos i.2]
  have h2 := ZeroEstimates.boxSum_comp_injective hK v hvMemK (Fin.val : Fin n → ℕ) (Finset.univ : Finset (Fin n))
    fun i _ j _ h => Fin.ext h
  have h3 : (Finset.univ : Finset (Fin n)).image Fin.val = Finset.range n := by
    ext j
    constructor
    · intro h
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 i.2
    · intro h
      exact Finset.mem_image.2 ⟨⟨j, Finset.mem_range.1 h⟩, Finset.mem_univ _, rfl⟩
  rw [h1, h2, h3]
  exact finset_box_sum_congr fun j hj => by simp only [v, if_pos (Finset.mem_range.1 hj)]

end ZetaTheory.SmallDigitFold.ChainDigitNondegeneracy

namespace ZetaTheory.SmallDigitFold.RenamingApprox
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.SmallDigitFold ZetaTheory.SmallDigitFold.ChainDigitNondegeneracy

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem renamed_chain_residue_dist_le (c : ℕ) (w : Setup2 L) (cp : PermutingSymmetry w.toExt) (p₀ : Place2 L)
    (S : ImportedHeightTransferSite w.toLocalExpansionData cp p₀) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (component2 : ℕ → (L ≃ₐ[ℚ] L)) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (m : ℕ)
    (C : RectangleRefinementChain g m G.n component2 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (depth6 : ℕ) (B : ℝ) (ℛ : RealizationSystem w sc depth6 B) :
    1 ≤ m → m ≤ sc.n → GluingChainConditions w G c (InfiniteDepthScaling.depth sc m) g p₀ component2 → (∀ r ≤ G.n, ShiftChainCondition w sc depth6 B m (C.weight3 r)) →
    (∀ k < G.n, IsAdmissibleExtension w sc m (G.stepModulus k) ∧ IsAdmissibleExtension w sc m (G.M k)) → 0 < G.n →
    ∀ residueVector : SampleDomain → ResidueVector w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (residueVector = G.R ∨ ∃ j < G.N, residueVector = G.modulus5 j) →
    ∀ γ γ₀ : RenamingGroup, (∀ k < G.n, rename2 γ (G.X k) = w.shiftByIntegralVector 1 (G.X k) fun o => G.piSuffixProd k * w.galoisIntegerLift 1 residueVector o) →
    (∀ k < G.n, prob (fun o => w.galoisIntegerLift 1 (rename2 γ₀ (w.shiftByIntegralVector 1 (G.X k) fun o => G.piSuffixProd k * w.galoisIntegerLift 1 residueVector o)) o ≠
      G.small (w.galoisIntegerLift 1 residueVector) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ)) →
      dist (S.nu2 (g.β.toNNReal • coneSum (Finset.range G.n) fun j =>
          ℛ.evalOrZero (C.weight3 (G.n - j)) (G.stepModulus j) (rename2 γ₀ (rename2 γ (G.X j)))))
        (S.nu2 (g.β.toNNReal • mixedGatherSum ℛ G C.weight3 G.stepModulus (G.small (intMulGaloisIntegerLift w 1 residueVector)) 0)) ≤ g.β * (20 * sc.e) := by
  classical
  intro hm1 hmn hF hT hA hnpos residueVector hScaleFactor γ γ₀ hγ hGammaZero
  have hShiftChain : ∀ k : Fin G.n, ShiftChainCondition w sc depth6 B m (C.weight3 (G.n - k)) := fun k => hT _ (Nat.sub_le _ _)
  have hIterBound : ∀ k : Fin G.n, IsAdmissibleExtension w sc m (G.stepModulus k) := fun k => (hA k k.2).1
  have hOneLeCardD : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.one_le_card_index
  have hcard : (Fintype.card (Fin G.n) : ℝ) ≤ sc.T := by
    rw [Fintype.card_fin]
    have h := hF.card_le
    have hT' : (InfiniteDepthScaling.depth sc m).T = sc.T := rfl
    rw [hT'] at h
    have hnNonneg : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith
  have hGXNondeg : Uniform2 fun o (k : Fin G.n) => G.X k o := by
    have h0 := G.exists_uniform_multiplier_of_lifts.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.fst _ _) Prod.fst_surjective)
    exact h0
  have hRenamedNondeg : Uniform2 fun o (k : Fin G.n) => rename2 γ₀ (rename2 γ (G.X k)) o := (hGXNondeg.rename2 γ).rename2 γ₀
  have hSmallNondeg : Uniform2 fun o (k : Fin G.n) => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus k) (G.small (intMulGaloisIntegerLift w 1 residueVector) k o) :=
    nondegenerate_small_high_residues w G residueVector hScaleFactor 1
  obtain ⟨hu1, hI1⟩ := (nondegenerate_family_iff (E := fun k : Fin G.n => rename2 γ₀ (rename2 γ (G.X k)))).1 hRenamedNondeg
  obtain ⟨hu2, hI2⟩ := (nondegenerate_family_iff
    (E := fun (k : Fin G.n) o => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus k) (G.small (intMulGaloisIntegerLift w 1 residueVector) k o))).1 hSmallNondeg
  have hRApply2 := ℛ.hApproximation8 m (fun k : Fin G.n => C.weight3 (G.n - k)) (fun k => G.stepModulus k)
    (fun k => rename2 γ₀ (rename2 γ (G.X k))) (fun _ => 1) hcard hShiftChain hIterBound hu1 (fun _ => le_rfl)
  have hRApply := ℛ.hApproximation8 m (fun k : Fin G.n => C.weight3 (G.n - k)) (fun k => G.stepModulus k)
    (fun (k : Fin G.n) o => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus k) (G.small (intMulGaloisIntegerLift w 1 residueVector) k o)) (fun _ => 1) hcard hShiftChain hIterBound hu2
    (fun _ => le_rfl)
  have hω : w.Support2 sc.ω := hF.width_params_exist.2.2.1.2.1
  have hOneLeW : (1 : ℝ) ≤ w.supportedSet := hOneLeCardD.trans w.card_index_le_scale
  have hc : w.supportedSet ≤ sc.T := by
    have hCTenthLeT : w.supportedSet ^ 10 ≤ sc.T := hF.width_params_exist.2.2.2
    have : w.supportedSet ≤ w.supportedSet ^ 10 := le_self_pow₀ hOneLeW (by norm_num)
    linarith
  have htop : intMulGaloisIntegerLift w 1 residueVector = w.galoisIntegerLift 1 residueVector := by
    funext o
    show ((1 : ℤ) : 𝓞 L) * _ = _
    rw [Int.cast_one, one_mul]
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos G.e
  have hNeCoord : ∀ α : Fin G.n, prob (fun o => w.galoisIntegerLift 1 (rename2 γ₀ (rename2 γ (G.X α))) o ≠
      w.galoisIntegerLift 1 (fun o => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus α) (G.small (intMulGaloisIntegerLift w 1 residueVector) α o)) o) ≤ (InfiniteDepthScaling.depth sc m).τ / 2 := by
    intro α
    have hiv : w.galoisIntegerLift 1 (fun o => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus α) (G.small (intMulGaloisIntegerLift w 1 residueVector) α o)) =
        G.small (w.galoisIntegerLift 1 residueVector) α := by
      funext o
      show lift2 (w.galoisConjugateBasis 1) (coordReduce (w.galoisConjugateBasis 1) (G.stepModulus α) (G.small (intMulGaloisIntegerLift w 1 residueVector) α o)) = _
      rw [htop, ChainGluingData.RecurrenceIndependence.small_eq_integerLift_coordReduce_step G _ α.2 o, coordReduce_integerLift (w.galoisConjugateBasis 1)]
    show prob (fun o => w.galoisIntegerLift 1 (rename2 γ₀ (rename2 γ (G.X α))) o ≠
      w.galoisIntegerLift 1 (fun o => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus α) (G.small (intMulGaloisIntegerLift w 1 residueVector) α o)) o) ≤ sc.τ / 2
    rw [hγ α α.2, hiv]
    refine (hGammaZero α α.2).trans ?_
    have hCardBound : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ sc.τ * G.u := (div_le_iff₀ hu).1 hF.hShareLe
    rw [div_le_iff₀ hu]
    have hnNonneg : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith [mul_nonneg hnNonneg (le_trans zero_le_one hOneLeCardD)]
  have exists_nondegenerate_residue_approx : ∀ P ∈ (InfiniteDepthScaling.depth sc m).ω.S, ∃ E : Fin G.n × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n),
      w.conjugatesNearResidues P (InfiniteDepthScaling.depth sc m).n ((InfiniteDepthScaling.depth sc m).τ / 4) E fun α => w.galoisIntegerLift 1 (rename2 γ₀ (rename2 γ (G.X α))) := by
    intro P hP
    have hPMem : P ∈ w.SubFamily := hω hP
    have hQR : (0 : ℝ) < (G.topModulus : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.topModulus)
    have hQLeBZero : (G.topModulus : ℝ) ≤ (G.B₀ : ℝ) := by
      have hB := G.hScaleProductLeBZero
      have h4 : (1 : ℝ) ≤ w.supportedSet ^ 4 * G.lowerScale := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeW) G.hOneLeLowerScale
      have hS : (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ) : ℝ) = (G.topModulus : ℝ) := rfl
      rw [hS] at hB
      nlinarith
    have hh := hF.exists_nondegenerate_residue_approx P hP
    have hPPowNonneg : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ (InfiniteDepthScaling.depth sc m).n := by positivity
    have hX : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (InfiniteDepthScaling.depth sc m).n / (G.topModulus : ℝ) ≤ sc.τ / 32 := by
      have e1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (InfiniteDepthScaling.depth sc m).n / (G.topModulus : ℝ) =
          4 * ((G.n : ℝ) + 1) * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (InfiniteDepthScaling.depth sc m).n / (G.topModulus : ℝ)) := by
        ring
      rw [e1] at hh
      have hx0 : 0 ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (InfiniteDepthScaling.depth sc m).n / (G.topModulus : ℝ) := by positivity
      have hnNonneg : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
      have hτ' : (InfiniteDepthScaling.depth sc m).τ = sc.τ := rfl
      rw [hτ'] at hh
      nlinarith
    have hPPowLeBZero : (P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n ≤ G.B₀ := by
      have : ((P : ℕ) : ℝ) ^ (InfiniteDepthScaling.depth sc m).n ≤ (G.topModulus : ℝ) := by
        have h' : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (InfiniteDepthScaling.depth sc m).n ≤ sc.τ / 32 * G.topModulus :=
          (div_le_iff₀ hQR).1 hX
        have hτ1 : sc.τ ≤ 1 := by
          have hT : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
          have hEDivTLeOne : sc.e / sc.T ≤ 1 := by
            rw [div_le_one hT]
            have : sc.e ≤ 1 / sc.T := sc.power_bound
            have : 1 / sc.T ≤ 1 := by rw [div_le_one hT]; linarith [sc.hundred_le_T]
            linarith [sc.hundred_le_T]
          exact sc.tauBound2.trans (pow_le_one₀ (div_nonneg sc.tPowInvPos.le hT.le) hEDivTLeOne)
        nlinarith
      exact_mod_cast this.trans hQLeBZero
    have hBN : ∀ α : Fin G.n, G.B₀ ≤ G.stepModulus α := fun α => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
    obtain ⟨E, hE⟩ := w.exists_conjugates_near_residues hPMem (InfiniteDepthScaling.depth sc m).n (q := fun α : Fin G.n => G.stepModulus α) G.B₀ hPPowLeBZero hBN
      (fun α => rename2 γ₀ (rename2 γ (G.X α))) hRenamedNondeg
    have hCardMulDivLe : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n : ℕ) : ℝ) / (G.B₀ : ℝ) ≤
        (InfiniteDepthScaling.depth sc m).τ / 4 := by
      push_cast
      have hB0 : (0 : ℝ) < G.B₀ := hQR.trans_le hQLeBZero
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (InfiniteDepthScaling.depth sc m).n / (G.B₀ : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (InfiniteDepthScaling.depth sc m).n / (G.topModulus : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hQR hQLeBZero
        _ ≤ sc.τ / 32 := hX
        _ ≤ sc.τ / 4 := by linarith [sc.tauPos]
    exact ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans hCardMulDivLe⟩
  have hdist := ZeroEstimates.Field.Quantitative2.Setup2.IsGoodCombinedPoint.dist_le2 w hRApply2 hRApply hω hc hNeCoord exists_nondegenerate_residue_approx
  ·
    haveI : w.W.IsDense := w.toLocalExpansionData.toExt.isDense
    obtain ⟨K1, hK1, hKOneProp, -⟩ := exists_flatSubcone_of_indep (W := w.W) hI1
      (x := fun k : Fin G.n => ℛ.evalOrZero (C.weight3 (G.n - k)) (G.stepModulus k) (rename2 γ₀ (rename2 γ (G.X k))))
      fun k => ⟨ℛ.outputNode _ (hShiftChain k) (hIterBound k) (hu1 k), ℛ.fix _ (hShiftChain k) (hIterBound k) (hu1 k)⟩
    obtain ⟨K2, hK2, hKTwoProp, -⟩ := exists_flatSubcone_of_indep (W := w.W) hI2
      (x := fun k : Fin G.n => ℛ.evalOrZero (C.weight3 (G.n - k)) (G.stepModulus k)
        fun o => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus k) (G.small (intMulGaloisIntegerLift w 1 residueVector) k o))
      fun k => ⟨ℛ.outputNode _ (hShiftChain k) (hIterBound k) (hu2 k), ℛ.fix _ (hShiftChain k) (hIterBound k) (hu2 k)⟩
    have hb1 : (coneSum Finset.univ fun k : Fin G.n =>
        ((fun _ => (1 : ℝ≥0)) k) • ℛ.evalOrZero (C.weight3 (G.n - k)) (G.stepModulus k) (rename2 γ₀ (rename2 γ (G.X k)))) =
        coneSum (Finset.range G.n) fun j => ℛ.evalOrZero (C.weight3 (G.n - j)) (G.stepModulus j) (rename2 γ₀ (rename2 γ (G.X j))) := by
      rw [finset_box_sum_congr fun k _ => one_smul ℝ≥0 _]
      exact box_sum_fin_eq_range_of_flat hK1 G.n
        (fun j => ℛ.evalOrZero (C.weight3 (G.n - j)) (G.stepModulus j) (rename2 γ₀ (rename2 γ (G.X j)))) fun j hj => hKOneProp ⟨j, hj⟩
    have hb2 : (coneSum Finset.univ fun k : Fin G.n =>
        ((fun _ => (1 : ℝ≥0)) k) • ℛ.evalOrZero (C.weight3 (G.n - k)) (G.stepModulus k)
          fun o => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus k) (G.small (intMulGaloisIntegerLift w 1 residueVector) k o)) =
        mixedGatherSum ℛ G C.weight3 G.stepModulus (G.small (intMulGaloisIntegerLift w 1 residueVector)) 0 := by
      rw [finset_box_sum_congr fun k _ => one_smul ℝ≥0 _, mixed_gather_zero_eq_reduced_sum]
      exact box_sum_fin_eq_range_of_flat hK2 G.n
        (fun j => ℛ.evalOrZero (C.weight3 (G.n - j)) (G.stepModulus j) fun o => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus j) (G.small (intMulGaloisIntegerLift w 1 residueVector) j o))
        fun j hj => hKTwoProp ⟨j, hj⟩
    have hx := hdist
    rw [hb1, hb2] at hx
    have hBoxSum3 : (coneSum (Finset.range G.n) fun j =>
        ℛ.evalOrZero (C.weight3 (G.n - j)) (G.stepModulus j) (rename2 γ₀ (rename2 γ (G.X j)))).mean2 = 0 :=
      first_moment_finset_box_sum_eq_zero2 _ _ fun j hj => (ℛ.outputNode _ (hShiftChain ⟨j, Finset.mem_range.1 hj⟩) (hIterBound ⟨j, Finset.mem_range.1 hj⟩)
        (hu1 ⟨j, Finset.mem_range.1 hj⟩)).mean2
    have hFirstMomentZero6 : (mixedGatherSum ℛ G C.weight3 G.stepModulus (G.small (intMulGaloisIntegerLift w 1 residueVector)) 0).mean2 = 0 := by
      rw [mixed_gather_zero_eq_reduced_sum]
      exact first_moment_finset_box_sum_eq_zero2 _ _ fun j hj => (ℛ.outputNode _ (hShiftChain ⟨j, Finset.mem_range.1 hj⟩)
        (hIterBound ⟨j, Finset.mem_range.1 hj⟩) (hu2 ⟨j, Finset.mem_range.1 hj⟩)).mean2
    have hProjFix : ∀ y : w.W.M.F, y.mean2 = 0 → y.center2 = y := fun y hy => by
      unfold Filtration2.center2
      rw [hy, neg_zero, Filtration2.translate_zero]
    have hFirstMomentSmulZero : ∀ y : w.W.M.F, y.mean2 = 0 → (g.β.toNNReal • y).mean2 = 0 := fun y hy => by
      rw [Filtration2.degree_smul, hy, mul_zero]
    have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.betaPos.le
    have h1 := (S.stageFactor.center_properties (g.β.toNNReal • coneSum (Finset.range G.n) fun j =>
        ℛ.evalOrZero (C.weight3 (G.n - j)) (G.stepModulus j) (rename2 γ₀ (rename2 γ (G.X j))))
      (g.β.toNNReal • mixedGatherSum ℛ G C.weight3 G.stepModulus (G.small (intMulGaloisIntegerLift w 1 residueVector)) 0)).1
    rw [hProjFix _ (hFirstMomentSmulZero _ hBoxSum3), hProjFix _ (hFirstMomentSmulZero _ hFirstMomentZero6), MetricCone.dist_smul_smul, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hx g.betaPos.le)

end ZetaTheory.SmallDigitFold.RenamingApprox
