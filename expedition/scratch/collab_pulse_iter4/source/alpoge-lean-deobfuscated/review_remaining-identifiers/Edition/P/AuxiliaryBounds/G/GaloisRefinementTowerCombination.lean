/- Reading edition
Galois version of refinement tower combination. Approximants indexed by levels and
automorphisms combine into a centered good combined point, and renamed box sums stay
within 20e.
-/

module
public import P.AuxiliaryBounds.C.ChainGluingIntoGoodPoints
public import P.AuxiliaryBounds.G.GoodCombinedPointsOverNumberRings
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.ZeroEstimates.D.DigitTowerNondegeneracyAndRecurrences

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.ChainGluingData
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : ExtendedGridPoint} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

theorem firstMoment_finsetBoxSum_eq_zero {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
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

theorem card_galois_eq_card_basis (w : ZeroEstimates.Field.Quantitative2.Setup2 L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.card_index_eq_finrank2]
  rw [← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem adapted_sum_fibre_bounds (w : ZeroEstimates.Field.Quantitative2.Setup2 L) {sc : InfiniteDepthScaling} (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet)
    (C : ImportedChain g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : Place2 L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnpos : 0 < G.n)
    (shiftedFamily4 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω τ' (G.stepModulus k) sc.n (C.S r τ').toBoundedStep G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ k, SampleDomain → ResidueVector w.D (G.stepModulus k)) (hDataZ : ∀ k < G.n, Uniform2 (Z k)) (V : Fin G.n → SampleDomain → 𝓞 L)
    (hV : ∀ k : Fin G.n, V k = w.galoisIntegerLift 1 (Z k)) :
    w.IsGoodCombinedPoint sc (fun i : Fin G.n × (L ≃ₐ[ℚ] L) => (C.S (G.n - i.1) i.2).toBoundedStep) V
      (coneSum (Finset.range G.n ×ˢ Finset.univ) fun indexAut2 => (shiftedFamily4 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y (Z indexAut2.1)) := by
  classical
  have hε₀ : 0 ≤ ε₀ := le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P)
    ((shiftedFamily4 (G.n - 0) 0 1).names (Z 0) (hDataZ 0 hnpos))
  have hCardDNonneg : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := Nat.cast_nonneg _
  have hTAddOneLeExpT : sc.T + 1 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
  let a : Fin G.n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i => (C.S (G.n - i.1) i.2).toBoundedStep
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun indexAut2 => (if h : indexAut2.1 < G.n then ⟨indexAut2.1, h⟩ else ⟨0, hnpos⟩, indexAut2.2)
  have he : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L), e (k, τ') = (⟨k, hk⟩, τ') := by
    intro k hk τ'
    simp only [e, dif_pos hk]
  have hmem : ∀ i ∈ s, i.1 < G.n := fun i hi => Finset.mem_range.1 (Finset.mem_product.1 hi).1
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω (e i).2 (G.stepModulus i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i => shiftedFamily4 (G.n - ((e i).1 : ℕ)) i.1 i.2
  have hFamilyEq : (coneSum s fun i => (J i).Y (Z i.1)) =
      coneSum s fun indexAut2 => (shiftedFamily4 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y (Z indexAut2.1) := by
    refine finsetBoxSum_congr fun i hi => ?_
    obtain ⟨k, τ'⟩ := i
    show (shiftedFamily4 (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (Z k) = _
    rw [he k (hmem _ hi) τ']
  have hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := by
    rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
    rw [he k (hmem _ hi), he l (hmem _ hj)] at hij
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
    rw [hij.1, hij.2]
  have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0 := by
    rintro ⟨k, τ'⟩ hα
    refine absurd ?_ (hα ((k : ℕ), τ') (Finset.mem_product.2 ⟨Finset.mem_range.2 k.2, Finset.mem_univ _⟩))
    rw [he k k.2]
  have ha : ∀ α, IsDecreasingProfile sc.n (a α) := fun α => C.chain_weight_isDecreasing _ _
  have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, card_galois_eq_card_basis w]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) w.card_slotIndex.ne')
  have hZ' : ∀ i ∈ s, Uniform2 (Z i.1) := fun i hi => hDataZ i.1 (hmem i hi)
  have hV' : ∀ i ∈ s, V (e i).1 = w.galoisIntegerLift 1 (Z i.1) := by
    rintro ⟨k, τ'⟩ hi
    rw [he k (hmem _ hi)]
    exact hV ⟨k, hmem _ hi⟩
  have hCardBound2 := hF.card_le
  have h1 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by
    push_cast; linarith [hF.share]
  have h2 : 60 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
    push_cast; linarith [hF.hScaledErrorLe2]
  have h3 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ≤ Real.exp sc.T := by
    push_cast; linarith [hCardBound2, hTAddOneLeExpT, hCardDNonneg]
  have h4 : 50 * w.supportedSet * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    push_cast; linarith [hF.hGrowthLeG]
  have key := w.good_combined_point_of_boxSum (sc := sc) (q := fun i => G.stepModulus i.1) s hcard hN1 e hinj a ha0 ha J
    hF.compat13.2.2.1.2.1 hε₀ (fun i => Z i.1) hZ' V hV' hF.hEZeroPos h1 h2 hF.hOneLeGZero hF.hLogRatioLeT2 h3 h4
  rw [hFamilyEq] at key
  exact key

theorem sum_defect_coordReduce_le (w : ZeroEstimates.Field.Quantitative2.Setup2 L) {sc : InfiniteDepthScaling} (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet)
    (C : ImportedChain g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : Place2 L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnpos : 0 < G.n)
    (shiftedFamily4 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω τ' (G.stepModulus k) sc.n (C.S r τ').toBoundedStep G₀ G₀ e₀ sc.τ ε₀)
    (γ γ₀ : RenamingGroup)
    (hγ : ∀ k < G.n, rename2 γ (G.X k) = w.shiftByIntegralVector 1 (G.X k) fun o => G.piSuffixProd k * w.galoisIntegerLift 1 G.R o)
    (hNonzero22 : ∀ k < G.n, prob (fun o => w.galoisIntegerLift 1 (rename2 γ₀ (w.shiftByIntegralVector 1 (G.X k) fun o => G.piSuffixProd k * w.galoisIntegerLift 1 G.R o)) o ≠
      G.small (w.galoisIntegerLift 1 G.R) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ)) :
    dist (coneSum (Finset.range G.n ×ˢ Finset.univ) fun indexAut2 => (shiftedFamily4 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y (rename2 γ₀ (rename2 γ (G.X indexAut2.1))))
      (coneSum (Finset.range G.n ×ˢ Finset.univ) fun indexAut2 =>
        (shiftedFamily4 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus indexAut2.1) (G.small (G.scaledTop 1) indexAut2.1 o)) ≤
      20 * sc.e := by
  classical
  have hω : w.Support2 sc.ω := hF.compat13.2.2.1.2.1
  have hOneLeCardD : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.one_le_card_index
  have hOneLeW : (1 : ℝ) ≤ w.supportedSet := hOneLeCardD.trans w.card_index_le_scale
  have hc : w.supportedSet ≤ sc.T := by
    have hCTenthLeT : w.supportedSet ^ 10 ≤ sc.T := hF.compat13.2.2.2
    have : w.supportedSet ≤ w.supportedSet ^ 10 := le_self_pow₀ hOneLeW (by norm_num)
    linarith
  have hGOneEq : G.scaledTop 1 = w.galoisIntegerLift 1 G.R := by
    funext o
    show ((1 : ℤ) : 𝓞 L) * _ = _
    rw [Int.cast_one, one_mul]
  have hTransformedX := adapted_sum_fibre_bounds w G C hF hnpos shiftedFamily4 (fun k => rename2 γ₀ (rename2 γ (G.X k)))
    (fun k hk => ((G.coordinate_nondegenerate hk).rename2 γ).rename2 γ₀) (fun α => w.galoisIntegerLift 1 (rename2 γ₀ (rename2 γ (G.X α)))) (fun α => rfl)
  have hSmallFamily := adapted_sum_fibre_bounds w G C hF hnpos shiftedFamily4 (fun k o => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus k) (G.small (G.scaledTop 1) k o))
    (fun k hk => G.nondegenerate_coordReduce_small (Or.inr rfl) hk) (fun α => G.small (G.scaledTop 1) α)
    (fun α => (G.integerLift_coordReduce_small (Or.inr rfl) α.2).symm)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos G.e
  have hCardBound : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ sc.τ * G.u := (div_le_iff₀ hu).1 hF.ratio_le_tau
  have hτ1 : sc.τ ≤ 1 := by
    have hT : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
    have hEDivTLeOne : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT]
      have : sc.e ≤ 1 / sc.T := sc.power_bound
      have : 1 / sc.T ≤ 1 := by rw [div_le_one hT]; linarith [sc.hundred_le_T]
      linarith [sc.hundred_le_T]
    exact sc.tLe.trans (pow_le_one₀ (div_nonneg sc.tPowInvPos.le hT.le) hEDivTLeOne)
  refine ZeroEstimates.Field.Quantitative2.Setup2.IsGoodCombinedPoint.dist_le2 w hTransformedX hSmallFamily hω hc (fun α => ?_) (fun P hP => ?_)
  · have h := hNonzero22 α α.2
    rw [← hγ α α.2, ← hGOneEq] at h
    refine h.trans ?_
    rw [div_le_iff₀ hu]
    nlinarith
  · have hPMem : P ∈ w.SubFamily := hω hP
    have hQR : (0 : ℝ) < (G.topModulus : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.topModulus)
    have hQLeBZero : (G.topModulus : ℝ) ≤ (G.B₀ : ℝ) := by
      have hB := G.hScaleProductLeBZero
      have h4 : (1 : ℝ) ≤ w.supportedSet ^ 4 * G.lowerScale := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeW) G.hOneLeLowerScale
      have hS : (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ) : ℝ) = (G.topModulus : ℝ) := rfl
      rw [hS] at hB
      nlinarith
    have hh := hF.local_witness P hP
    have hPPowNonneg : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have hX : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.topModulus : ℝ) ≤ sc.τ / 32 := by
      have e1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.topModulus : ℝ) =
          4 * ((G.n : ℝ) + 1) * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.topModulus : ℝ)) := by ring
      rw [e1] at hh
      have hx0 : 0 ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.topModulus : ℝ) := by positivity
      have hNNonneg : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
      nlinarith
    have hPPowLeBZero : (P : ℕ) ^ sc.n ≤ G.B₀ := by
      have : ((P : ℕ) : ℝ) ^ sc.n ≤ (G.topModulus : ℝ) := by
        have h' : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ / 32 * G.topModulus := (div_le_iff₀ hQR).1 hX
        nlinarith
      exact_mod_cast this.trans hQLeBZero
    have hBN : ∀ α : Fin G.n, G.B₀ ≤ G.stepModulus α := fun α => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
    have hXNondegenerate : Uniform2 fun o (α : Fin G.n) => G.X α o := by
      have h0 := G.exists_uniform_multiplier_of_lifts.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.fst _ _) Prod.fst_surjective)
      exact h0
    obtain ⟨E, hE⟩ := w.exists_conjugates_near_residues hPMem sc.n (q := fun α : Fin G.n => G.stepModulus α) G.B₀ hPPowLeBZero hBN
      (fun α => rename2 γ₀ (rename2 γ (G.X α))) ((hXNondegenerate.rename2 γ).rename2 γ₀)
    have hCardPPowDivLe : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (G.B₀ : ℝ) ≤ sc.τ / 4 := by
      push_cast
      have hB0 : (0 : ℝ) < G.B₀ := hQR.trans_le hQLeBZero
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.B₀ : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.topModulus : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hQR hQLeBZero
        _ ≤ sc.τ / 32 := hX
        _ ≤ sc.τ / 4 := by linarith [sc.eps_pos]
    exact ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans hCardPPowDivLe⟩

end ZeroEstimates.Field.ChainGluingData
