/- Reading edition
Constructs a recursively generated filtration from gap set data and coordinates, shows it
is preserved by ring maps and agrees with any standard target, and proves iterated
exponential coefficient growth bounds for every generator.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent
import P.GeometricBounds.S.StandardFiltrationGeneratorExpansions
import P.GeometricBounds.R.RecursiveLaurentFiltration
import P.GeometricBounds.W.WeightedRelationsUnderTranslation
import P.GeometricBounds.R.RecursiveFiltrationGrowthEstimates

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
open HahnSeries (single)
open LaurentRootFiltration WeightedRelationTranslation

variable {R : Type} [CommRing R]

private def constructedFamily (hF : MonicPairRelationBounds) (hP : LaurentRootExistenceAndBounds) (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R) : SaturatedFiltration R g :=
  ⟨S, extendFiltration2 g (base_proof hF hP g S t x)⟩

private theorem map_isRecursivelyGenerated {R' : Type} [CommRing R'] {g : ℕ} {C : SaturatedFiltration R g} (hC : C.IsRecursivelyGenerated) (ρ : R →+* R') :
    (C.map ρ).IsRecursivelyGenerated := by
  obtain ⟨⟨h0, hInitMid, h2g⟩, hchain, affine_height_le_projection_add_const, hCTail⟩ := hC
  refine ⟨⟨?_, fun j hj => ?_, ?_⟩, fun j hj => ?_, fun h hh => ?_, fun j hj => ?_⟩
  · show (C.f 0).map ρ = 1
    rw [h0, ← BaseChange.laurent_base_change_apply, map_one]
  · show (C.f j).map ρ = 0
    rw [hInitMid j hj, ← BaseChange.laurent_base_change_apply, map_zero]
  · show (C.f (2 * g)).map ρ = _
    rw [h2g, BaseChange.map_single2, map_one]
  · obtain ⟨hm, F, hF⟩ := hchain j hj
    exact ⟨monic_pole_map2 ρ hm, _, monic_pair_relation_map ρ hF⟩
  · obtain ⟨hm, F, hF⟩ := affine_height_le_projection_add_const h hh
    have e : (C.map ρ).f (2 * g + 1) + (C.map ρ).f h = (C.f (2 * g + 1) + C.f h).map ρ := by
      rw [← BaseChange.laurent_base_change_apply, map_add]; rfl
    rw [e]
    exact ⟨monic_pole_map2 ρ hm, _, monic_pair_relation_map ρ hF⟩
  · show (C.f j).map ρ = (C.f (2 * g)).map ρ * (C.f (j - 2 * g)).map ρ - ∑ l ∈ Finset.range j,
      ((C.f (2 * g)).map ρ * (C.f (j - 2 * g)).map ρ).coeff (-(l : ℤ)) • (C.f l).map ρ
    rw [hCTail j hj]
    simp only [← BaseChange.laurent_base_change_apply, map_sub, map_sum, map_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [BaseChange.laurent_base_change_apply, BaseChange.map_smul7, ← map_mul, BaseChange.laurent_base_change_apply,
      HahnSeries.map_coeff]
    rfl


private theorem recursive_filtration_generated (hF : MonicPairRelationBounds) (hP : LaurentRootExistenceAndBounds) {g : ℕ} {S : Finset ℕ} {t : R} (x : ℕ × ℤ → R)
    (hg : 0 < g) (hS : IsGapSet g S) (ht : small g * t = 1) : (constructedFamily hF hP g S t x).IsRecursivelyGenerated := by
  have hf : ∀ j ≤ 4 * g + 1, (constructedFamily hF hP g S t x).f j = base_proof hF hP g S t x j :=
    fun j hj => extend_filtration_eq_base _ hj
  have hNegOne2 : ∀ j, 2 * g ≤ j → j ≤ 4 * g + 1 → (constructedFamily hF hP g S t x).f j = laurentRootChain hF hP g t x (j - 2 * g) := by
    intro j h1 h2
    have hJNotMem4 : j ∉ S := fun h => by have := (hS.2 j h).2; omega
    rw [hf j h2]
    simp [base_proof, hJNotMem4, show j ≠ 0 by omega, show ¬ j < 2 * g by omega]
  have hm0 : IsMonicPole (2 * g) (laurentRootChain hF hP g t x 0) := by simpa using chain_monic_pole hF hP x hg ht (k := 0) (by omega)
  have hm1 : IsMonicPole (2 * g + 1) (laurentRootChain hF hP g t x 1) := chain_monic_pole hF hP x hg ht (k := 1) (by omega)
  have hr0 := chain_successor_pair_relation hF hP x hg ht (k := 0) (by omega)
  simp only [add_zero, zero_add] at hr0
  have h2g : (constructedFamily hF hP g S t x).f (2 * g) = laurentRootChain hF hP g t x 0 := by
    rw [hNegOne2 _ le_rfl (by omega), Nat.sub_self]
  have hTopEq : (constructedFamily hF hP g S t x).f (2 * g + 1) = laurentRootChain hF hP g t x 1 := by
    rw [hNegOne2 _ (by omega) (by omega)]; congr 1; omega
  refine ⟨⟨?_, fun j hj => ?_, ?_⟩, fun j hj => ?_, fun h hh => ?_, fun j hj => ?_⟩
  · rw [hf 0 (by omega)]; simp [base_proof]
  · have hj' : j ∈ S := hj
    have := (hS.2 j hj').1
    rw [hf j (by have := (hS.2 j hj').2; omega)]
    simp [base_proof, hj', show j ≠ 0 by omega]
  · rw [h2g]; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj.1
    have hk : k ≤ 2 * g := by have := hj.2; omega
    rw [hNegOne2 (2 * g + k) (by omega) (by omega), hNegOne2 (2 * g + k + 1) (by omega) (by omega),
      show 2 * g + k - 2 * g = k by omega, show 2 * g + k + 1 - 2 * g = k + 1 by omega]
    exact ⟨chain_monic_pole hF hP x hg ht (k := k + 1) (by omega), _, chain_successor_pair_relation hF hP x hg ht hk⟩
  · rw [h2g, hTopEq]
    by_cases h0 : h = 0
    · subst h0
      rw [hf 0 (by omega)]
      simp only [base_proof, ite_true]
      refine ⟨monic_pole_add_one (by omega) hm1, bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] _, ?_, weighted_leading_terms_translate (by omega) (by omega) hr0.2⟩
      rw [aeval_bind₁]
      have e : (fun i => aeval ![laurentRootChain hF hP g t x 0, laurentRootChain hF hP g t x 1 + 1]
          (![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] i)) = ![laurentRootChain hF hP g t x 0, laurentRootChain hF hP g t x 1] := by
        funext i; fin_cases i <;> simp
      rw [e]; exact hr0.1
    by_cases hHMem9 : h ∈ S
    · rw [hf h (by omega)]
      simp only [base_proof, h0, hHMem9, ite_true, ite_false, add_zero]
      exact ⟨hm1, _, hr0⟩
    · rw [hf h (by omega)]
      simp only [base_proof, h0, hHMem9, hh, ite_true, ite_false, add_sub_cancel]
      exact ⟨(chosen_laurent_root_spec hF hP (by omega) (by omega) (coprime_self_succ _) (mul_inverse_from_small ht (by omega) (by omega))
        hm0 (truncated_series_monic_pole _ _ _)).1, _, (chosen_laurent_root_spec hF hP (by omega) (by omega) (coprime_self_succ _)
        (mul_inverse_from_small ht (by omega) (by omega)) hm0 (truncated_series_monic_pole _ _ _)).2⟩
  · show extendFiltration2 g (base_proof hF hP g S t x) j = extendFiltration2 g (base_proof hF hP g S t x) (2 * g) *
      extendFiltration2 g (base_proof hF hP g S t x) (j - 2 * g) - ∑ l ∈ Finset.range j, (extendFiltration2 g (base_proof hF hP g S t x)
        (2 * g) * extendFiltration2 g (base_proof hF hP g S t x) (j - 2 * g)).coeff (-(l : ℤ)) •
          extendFiltration2 g (base_proof hF hP g S t x) l
    rw [extend_filtration_eq_base (j := 2 * g) _ (by omega), extend_filtration_recursion _ hg hj]

private theorem map_pairRoot_eq (hF : MonicPairRelationBounds) (hP : LaurentRootExistenceAndBounds) {R' : Type} [CommRing R'] (ρ : R →+* R')
    {a b : ℕ} {ta : R} {y u : R⸨X⸩} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1)
    (hy : IsMonicPole a y) (hu : IsMonicPole b u) {z' : R'⸨X⸩} {F' : MvPolynomial (Fin 2) R'} (hz' : IsMonicPole b z')
    (hF' : IsMonicPairRelation a b (y.map ρ) z' F')
    (hc : ∀ w : ℕ, 1 ≤ w → w ≤ a * b → z'.coeff ((w : ℤ) - b) = ρ (u.coeff ((w : ℤ) - b))) :
    (chosenLaurentRoot hF hP a b ta y u).map ρ = z' := by
  obtain ⟨zRoot, hzr⟩ := chosen_laurent_root_spec hF hP ha hb hab ht hy hu
  have hPolySpec2 := chosen_semigroup_polynomial_spec hF ha hb hab hy hu
  have hMonicPole : IsMonicPole a (y.map ρ) := monic_pole_map2 ρ hy
  have h1 : IsSemigroupRelation a b (y.map ρ) z' (MvPolynomial.map ρ (chosenSemigroupPolynomial hF a b y u)) := by
    refine ((hF R a b y u ha hb hab hy hu).2 _ hPolySpec2).1 R' ρ (y.map ρ) z' hMonicPole hz' fun w hw => ⟨by simp, ?_⟩
    rcases Nat.eq_zero_or_pos w with rfl | hw1
    · simp [hz'.1, hu.1]
    · exact hc w hw1 hw
  have h2 : F' = MvPolynomial.map ρ (chosenSemigroupPolynomial hF a b y u) :=
    (hF R' a b (y.map ρ) z' ha hb hab hMonicPole hz').1.unique (is_semigroup_relation_of_monic_pair hF') h1
  have ht' : (a : R') * ρ ta = 1 := by rw [← map_natCast ρ, ← map_mul, ht, map_one]
  exact (hP R' a b (ρ ta) (y.map ρ) _ ha hb ht' hMonicPole h1.1).1.unique ⟨monic_pole_map2 ρ zRoot, monic_pair_relation_map ρ hzr⟩
    ⟨hz', h2 ▸ hF'⟩

private theorem standard_recursion_formula {R' : Type} [CommRing R'] {g : ℕ} (C' : SaturatedFiltration R' g) (hWitness : C'.IsStandard) {j : ℕ}
    (hj : 4 * g ≤ j) : C'.f j = C'.f (2 * g) * C'.f (j - 2 * g) - ∑ l ∈ Finset.range j,
      (C'.f (2 * g) * C'.f (j - 2 * g)).coeff (-(l : ℤ)) • C'.f l := by
  set P := C'.f (2 * g) * C'.f (j - 2 * g) with hP
  have hmem : P ∈ C'.ring := mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have hMonicPole2 : IsMonicPole j P := by
    have := LaurentFiltrations.Expansion2.BasisReduction.ScaledBasis.is_monic_pole_mul2
      (LaurentFiltrations.Expansion2.BasisReduction.ScaledBasis.is_monic_pole_f_of_two_mul_genus_le C' hWitness (le_refl (2 * g)))
      (LaurentFiltrations.Expansion2.BasisReduction.ScaledBasis.is_monic_pole_f_of_two_mul_genus_le C' hWitness (show 2 * g ≤ j - 2 * g by omega))
    rwa [show 2 * g + (j - 2 * g) = j by omega] at this
  have hMemProp := (LaurentFiltrations.Expansion2.BasisReduction.ScaledBasis.mem_ring_iff_eq_finsum_coeff_smul C' hWitness P).1 hmem
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1)), Finset.sum_range_succ, hMonicPole2.1, one_smul]
    at hMemProp
  · linear_combination -hMemProp + hP
  · intro l hl
    simp only [Function.mem_support, ne_eq] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlj
    exact hl (by rw [hMonicPole2.2 _ (by omega), zero_smul])

private theorem map_recursive_eq_of_standard (hs : LaurentFiltrations.FiltrationProperties) (hF : MonicPairRelationBounds) (hP : LaurentRootExistenceAndBounds) {g : ℕ} {S : Finset ℕ} {t : R}
    {x : ℕ × ℤ → R} (hg : 0 < g) (ht : small g * t = 1) {R' : Type} [CommRing R'] (ρ : R →+* R')
    (C' : SaturatedFiltration R' g) (hd : IsDomain R') (hWitness : C'.IsStandard) (hn : C'.MatchedGenerated) (hGridEq : C'.order_nonpos_and_gap_encard_eq = S)
    (hc : ∀ p ∈ coordinateBox g, C'.c p.1 p.2 = ρ (x p)) : (constructedFamily hF hP g S t x).map ρ = C' := by
  have hMonicPole2 : ∀ j, 2 * g ≤ j → IsMonicPole j (C'.f j) := fun j hj =>
    LaurentFiltrations.Expansion2.BasisReduction.ScaledBasis.is_monic_pole_f_of_two_mul_genus_le C' hWitness hj
  have hfMemRing : ∀ j, C'.f j ∈ C'.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hrel : ∀ a b (y z : R'⸨X⸩), 0 < a → 0 < b → a.Coprime b → IsMonicPole a y → IsMonicPole b z → y ∈ C'.ring →
      z ∈ C'.ring → ∃ F, IsMonicPairRelation a b y z F := fun a b y z ha hb hab hy hz hy' hz' =>
    (hs.relation R' a b y z ha hb hab hy hz).2.2.2 g C' hd hWitness hy' hz'
  have hCoeffBound2 : ∀ (j : ℕ) (w : ℤ), j < 4 * g + 2 → -(2 * g : ℤ) ≤ w → w ≤ ((4 * g + 2) ^ 2 : ℕ) →
      C'.c j w = ρ (x (j, w)) := by
    intro j w hj hw1 hWBound24
    refine hc (j, w) ?_
    simp only [coordinateBox, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    push_cast at hWBound24 ⊢
    exact ⟨hj, hw1, hWBound24⟩
  have hchain : ∀ k ≤ 2 * g + 1, (laurentRootChain hF hP g t x k).map ρ = C'.f (2 * g + k) := by
    intro k hk
    induction k with
    | zero => rw [Nat.add_zero, hn.1]; exact BaseChange.map_single2 ρ _ 1 |>.trans (by rw [map_one])
    | succ k ih =>
      have ih := ih (by omega)
      have hPos : 0 < 2 * g + k := by omega
      have hcop : (2 * g + k).Coprime (2 * g + k + 1) :=
        Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
      have hm1 : IsMonicPole (2 * g + k) (C'.f (2 * g + k)) := hMonicPole2 _ (by omega)
      have hMonicPoleNext : IsMonicPole (2 * g + k + 1) (C'.f (2 * g + k + 1)) := hMonicPole2 _ (by omega)
      obtain ⟨F', hF'⟩ := hrel _ _ _ _ hPos (by omega) hcop hm1 hMonicPoleNext (hfMemRing _) (hfMemRing _)
      rw [← ih] at hF'
      rw [show 2 * g + (k + 1) = 2 * g + k + 1 by omega]
      show (chosenLaurentRoot hF hP (2 * g + k) (2 * g + k + 1) (inverseFromSmall g t (2 * g + k)) (laurentRootChain hF hP g t x k)
        (truncatedMonicSeries (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))).map ρ = _
      refine map_pairRoot_eq hF hP ρ hPos (by omega) hcop (mul_inverse_from_small ht hPos (by omega))
        (chain_monic_pole hF hP x hg ht (by omega)) (truncated_series_monic_pole _ _ _) hMonicPoleNext hF' ?_
      · intro w hw1 hWBound24
        have hwb : w ≤ (4 * g + 2) ^ 2 := hWBound24.trans (by nlinarith)
        rw [truncated_series_coeff _ _ _ hw1 hwb]
        exact hCoeffBound2 (2 * g + k + 1) w (by omega) (by omega) (by exact_mod_cast hwb)
  have affine_height_le_projection_add_const : ∀ h, 0 < h → h < 2 * g → h ∉ S →
      (perturbedLaurentRoot hF hP g t x h).map ρ = C'.f (2 * g + 1) + C'.f h := by
    intro h h0 h2 hS'
    have hh : h ∉ C'.order_nonpos_and_gap_encard_eq := hGridEq ▸ hS'
    have hnot : ∀ i, 2 * g ≤ i → i ∉ C'.order_nonpos_and_gap_encard_eq := fun i hi hi' => by
      have := (hWitness.range i hi').2; omega
    have hz : IsMonicPole (2 * g + 1) (C'.f (2 * g + 1) + C'.f h) := by
      have hm := hMonicPole2 (2 * g + 1) (by omega)
      refine ⟨?_, fun n hn => ?_⟩
      · rw [HahnSeries.coeff_add, hm.1, hWitness.coeffSingle h hh (2 * g + 1) (hnot _ (by omega))]
        simp only [show 2 * g + 1 ≠ h by omega, ↓reduceIte, add_zero]
      · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
        rw [HahnSeries.coeff_add, hm.2 _ hn, hWitness.coeffSingle h hh i (hnot _ (by omega))]
        simp only [show i ≠ h by omega, ↓reduceIte, add_zero]
    have hTwoGPos : 0 < 2 * g := by omega
    have hcop : (2 * g).Coprime (2 * g + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
    obtain ⟨F', hF'⟩ := hrel _ _ _ _ hTwoGPos (by omega) hcop (hMonicPole2 _ le_rfl) hz (hfMemRing _) (add_mem (hfMemRing _) (hfMemRing _))
    have hChainZero := hchain 0 (by omega)
    rw [Nat.add_zero] at hChainZero
    rw [← hChainZero] at hF'
    refine map_pairRoot_eq hF hP ρ hTwoGPos (by omega) hcop (mul_inverse_from_small ht hTwoGPos (by omega))
      (chain_monic_pole hF hP x hg ht (k := 0) (by omega)) (truncated_series_monic_pole _ _ _) hz hF' ?_
    · intro w hw1 hWBound24
      have hwb : w ≤ (4 * g + 2) ^ 2 := hWBound24.trans (by nlinarith)
      rw [truncated_series_coeff _ _ _ hw1 hwb, map_add, HahnSeries.coeff_add]
      have e1 := hCoeffBound2 (2 * g + 1) w (by omega) (by omega) (by exact_mod_cast hwb)
      have e2 := hCoeffBound2 h ((w : ℤ) + h - (2 * g + 1)) (by omega) (by omega)
        (by have : (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ) := by exact_mod_cast hwb
            omega)
      simp only [SaturatedFiltration.c] at e1 e2
      rw [show (w : ℤ) + h - (2 * g + 1) - (h : ℕ) = (w : ℤ) - ((2 * g + 1 : ℕ) : ℤ) by push_cast; ring] at e2
      rw [e1, e2]
  have hMapEq : ∀ j, (extendFiltration2 g (base_proof hF hP g S t x) j).map ρ = C'.f j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    by_cases hj : j ≤ 4 * g + 1
    · rw [extend_filtration_eq_base _ hj]
      unfold base_proof
      by_cases h0 : j = 0
      · subst h0; simp only [↓reduceIte]; rw [hWitness.one]; ext n; simp [HahnSeries.coeff_one]
      simp only [h0, ↓reduceIte]
      by_cases hJNotMem4 : j ∈ S
      · simp only [hJNotMem4, ↓reduceIte]; rw [hWitness.zero j (hGridEq ▸ hJNotMem4)]; ext n; simp
      simp only [hJNotMem4, ↓reduceIte]
      by_cases hj2 : j < 2 * g
      · simp only [hj2, ↓reduceIte]
        rw [← BaseChange.laurent_base_change_apply, map_sub, BaseChange.laurent_base_change_apply,
          BaseChange.laurent_base_change_apply, affine_height_le_projection_add_const j (by omega) hj2 hJNotMem4, hchain 1 (by omega)]
        ring
      · simp only [hj2, ↓reduceIte]
        rw [hchain _ (by omega)]
        congr 1; omega
    · replace hj : 4 * g + 1 < j := by omega
      rw [extend_filtration_recursion _ hg hj, standard_recursion_formula      C' hWitness (show 4 * g ≤ j by omega), ← BaseChange.laurent_base_change_apply,
        map_sub, map_mul, map_sum]
      have e2 : BaseChange.mapRingHom3 ρ    (base_proof hF hP g S t x (2 * g)) = C'.f (2 * g) := by
        rw [BaseChange.laurent_base_change_apply,         ← extend_filtration_eq_base (base_proof hF hP g S t x) (show 2 * g ≤ 4 * g + 1 by omega)]
        exact ih _ (by omega)
      have hBaseChange22 : BaseChange.mapRingHom3 ρ (extendFiltration2 g (base_proof hF hP g S t x) (j - 2 * g)) = C'.f (j - 2 * g) :=
        ih _ (by omega)
      rw [e2, hBaseChange22]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [BaseChange.laurent_base_change_apply, BaseChange.map_smul7, ih l (Finset.mem_range.1 hl), ← HahnSeries.map_coeff,
        ← BaseChange.laurent_base_change_apply, map_mul,  hBaseChange22, BaseChange.laurent_base_change_apply,
        ← extend_filtration_eq_base (base_proof hF hP        g S t x) (show 2 * g ≤ 4 * g + 1 by omega), ih _ (by omega)]
  obtain ⟨baseRing, f'⟩ := C'
  simp only at hGridEq hMapEq
  subst hGridEq
  simp only [constructedFamily, SaturatedFiltration.map]
  congr 1
  funext j
  exact hMapEq j

section Bounds
open RecursiveFiltrationConstruction.FiltrationGrowth

private theorem seminorm_natCast_le (ν : RingSeminorm R) (h1 : ν 1 ≤ 1) (n : ℕ) : ν (n : R) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc ν ((n : R) + 1) ≤ ν (n : R) + ν 1 := map_add_le_add ν _ _
      _ ≤ n + 1 := add_le_add ih h1

private theorem seminorm_scalar_le (ν : RingSeminorm R) (h1 : ν 1 ≤ 1) {g : ℕ} {t : R} (hNormTLe : ν t ≤ 2)
    (a : ℕ) : ν (inverseFromSmall g t a) ≤ 2 ^ ex^[5] g := by
  unfold inverseFromSmall
  have hn : small g / a ≤ small g := Nat.div_le_self _ _
  have hs := small_le_fourth_iterate g
  have h5 : 2 * ex^[4] g + 1 ≤ ex^[5] g := by
    rw [Function.iterate_succ_apply']
    exact two_mul_add_one_le_ex _
  have hlt : ex^[5] g < 2 ^ ex^[5] g := Nat.lt_two_pow_self
  have key : ((small g / a : ℕ) : ℝ) * 2 ≤ 2 ^ ex^[5] g := by
    have : (small g / a) * 2 ≤ 2 ^ ex^[5] g := by omega
    exact_mod_cast this
  calc ν (((small g / a : ℕ) : R) * t) ≤ ν ((small g / a : ℕ) : R) * ν t := map_mul_le_mul ν _ _
    _ ≤ ((small g / a : ℕ) : ℝ) * 2 :=
      mul_le_mul (seminorm_natCast_le ν h1 _) hNormTLe (apply_nonneg ν _) (Nat.cast_nonneg _)
    _ ≤ 2 ^ ex^[5] g := key

private theorem hasBoundedCoeffs_mono (hb : SeminormBoundRules) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s s' : ℕ} {y : R⸨X⸩} (h : HasBoundedCoeffs ν s y)
    (hs : s ≤ s') : HasBoundedCoeffs ν s' y :=
  ((hb R ν h1).2.1 s y h).1 s' hs

private theorem hasBoundedCoeffs_sub (hb : SeminormBoundRules) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s : ℕ} {y z : R⸨X⸩} (hs : 1 ≤ s)
    (hy : HasBoundedCoeffs ν s y) (hz : HasBoundedCoeffs ν s z) : HasBoundedCoeffs ν (2 * s) (y - z) := by
  have hz' : HasBoundedCoeffs ν s (-z) := ((hb R ν h1).2.1 s z hz).2.1
  have hcard : (Finset.univ : Finset (Fin 2)).card ≤ 2 ^ s := by
    simp only [Finset.card_univ, Fintype.card_fin]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have := (hb R ν h1).2.2.1 (Fin 2) Finset.univ ![y, -z] s hcard (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using this

private theorem truncatedSeries_linear (hb : SeminormBoundRules) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {b M s : ℕ} (c : ℕ → R)
    (hbs : b ≤ s) (hM : M + 1 ≤ 2 ^ s) (hc : ∀ w, ν (c w) ≤ 2 ^ s) : HasBoundedCoeffs ν (2 * s) (truncatedMonicSeries b M c) := by
  unfold truncatedMonicSeries
  refine (hb R ν h1).2.2.1 ℕ (Finset.range (M + 1)) _ s (by simpa using hM) fun w _ => ?_
  refine (hb R ν h1).1 s _ _ (by omega) ?_
  split_ifs
  · exact h1.trans (one_le_pow₀ (by norm_num))
  · exact hc w

private theorem pairRoot_linear_bound (hb : SeminormBoundRules) (hF : MonicPairRelationBounds) (hP : LaurentRootExistenceAndBounds) {a b : ℕ} {ta : R} {y u : R⸨X⸩}
    (ha : 0 < a) (hb' : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1) (hy : IsMonicPole a y) (hu : IsMonicPole b u)
    {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s : ℕ} (habs : a * b ≤ s) (htSpec : ν ta ≤ 2 ^ s) (hBoundE2 : HasBoundedCoeffs ν s y)
    (hus : HasBoundedCoeffs ν s u) : HasBoundedCoeffs ν (ex^[6] s) (chosenLaurentRoot hF hP a b ta y u) := by
  have hPolySpec := chosen_semigroup_polynomial_spec hF ha hb' hab hy hu
  have hcoeff := ((hF R a b y u ha hb' hab hy hu).2 _ hPolySpec).2.2 ν s h1 hBoundE2 hus habs
  have hspec := chosen_laurent_root_spec hF hP ha hb' hab ht hy hu
  have hle : s ≤ ex^[3] s := le_trans (Nat.le_add_left s 3) (count_add_le_iterate_ex 3 s)
  have := (hP R a b ta y (chosenSemigroupPolynomial hF a b y u) ha hb' ht hy hPolySpec.1).2 _ ν (ex^[3] s) hspec.1 hspec.2 h1
    (htSpec.trans (pow_le_pow_right₀ (by norm_num) hle)) (hasBoundedCoeffs_mono hb h1 hBoundE2 hle) (habs.trans hle) hcoeff
  rwa [show 6 = 3 + 3 from rfl, Function.iterate_add_apply]

private theorem truncated_series_bound_ex3 (hb : SeminormBoundRules) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {g b : ℕ} (c : ℕ → R)
    (hbg : b ≤ 4 * g + 2) (hc : ∀ w, ν (c w) ≤ 4) : HasBoundedCoeffs ν (ex^[3] g) (truncatedMonicSeries b ((4 * g + 2) ^ 2) c) := by
  have hsq := genus_sq_le_second_iterate g
  have hLeSq : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hNegOne2 : 2 ≤ ex^[2] g := le_trans (by omega) (count_add_le_iterate_ex 2 g)
  have hLtTwoPow : ex^[2] g < 2 ^ ex^[2] g := Nat.lt_two_pow_self
  refine hasBoundedCoeffs_mono hb h1 (truncatedSeries_linear hb h1 (s := ex^[2] g) c (by omega) (by omega) fun w => ?_) ?_
  · calc ν (c w) ≤ 4 := hc w
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ex^[2] g := pow_le_pow_right₀ (by norm_num) hNegOne2
  · rw [Function.iterate_succ_apply' ex 2 g]
    have := two_mul_add_one_le_ex (ex^[2] g)
    omega

private theorem chain_element_bound (hb : SeminormBoundRules) (hF : MonicPairRelationBounds) (hP : LaurentRootExistenceAndBounds) {g : ℕ} {t : R} {x : ℕ × ℤ → R} (hg : 0 < g)
    (ht : small g * t = 1) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) (hNormTLe : ν t ≤ 2) (hx : ∀ p, ν (x p) ≤ 2) {k : ℕ}
    (hk : k ≤ 2 * g + 1) : HasBoundedCoeffs ν (ex^[6 * k + 7] g) (laurentRootChain hF hP g t x k) := by
  induction k with
  | zero =>
    have : 2 * g + 1 ≤ ex^[7] g := (two_mul_add_one_le_ex g).trans (iterate_ex_mono_in_count (by norm_num : 1 ≤ 7) g)
    refine (hb R ν h1).1 _ _ _ ?_ (h1.trans (one_le_pow₀ (by norm_num)))
    simp only [Nat.mul_zero, Nat.zero_add]
    push_cast
    omega
  | succ k ih =>
    have hsq := genus_sq_le_second_iterate g
    have hA : ex^[3] g ≤ ex^[6 * k + 7] g := iterate_ex_mono_in_count (by omega) g
    have h2 : ex^[2] g ≤ ex^[6 * k + 7] g := iterate_ex_mono_in_count (by omega) g
    have h5 : ex^[5] g ≤ ex^[6 * k + 7] g := iterate_ex_mono_in_count (by omega) g
    have hTruncBound := truncated_series_bound_ex3 hb h1 (g := g) (b := 2 * g + k + 1) (fun w => x (2 * g + k + 1, w))
      (by omega) fun w => (hx _).trans (by norm_num)
    have hab : (2 * g + k) * (2 * g + k + 1) ≤ ex^[6 * k + 7] g :=
      calc (2 * g + k) * (2 * g + k + 1) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
        _ = (4 * g + 2) ^ 2 := (pow_two _).symm
        _ ≤ ex^[6 * k + 7] g := hsq.trans h2
    have hPairBound19 := pairRoot_linear_bound hb hF hP (a := 2 * g + k) (b := 2 * g + k + 1) (by omega) (by omega)
      (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)) (mul_inverse_from_small ht (by omega) (by omega))
      (chain_monic_pole hF hP x hg ht (by omega)) (truncated_series_monic_pole _ _ _) h1 hab
      ((seminorm_scalar_le ν h1 hNormTLe _).trans (pow_le_pow_right₀ (by norm_num) h5)) (ih (by omega))
      (hasBoundedCoeffs_mono hb h1 hTruncBound hA)
    rw [show 6 * (k + 1) + 7 = 6 + (6 * k + 7) by ring, Function.iterate_add_apply]
    exact hPairBound19

private theorem chain_difference_bound (hb : SeminormBoundRules) (hF : MonicPairRelationBounds) (hP : LaurentRootExistenceAndBounds) {g : ℕ} {t : R} {x : ℕ × ℤ → R}
    (hg : 0 < g) (ht : small g * t = 1) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) (hNormTLe : ν t ≤ 2)
    (hx : ∀ p, ν (x p) ≤ 2) (h : ℕ) :
    HasBoundedCoeffs ν (ex^[14] g) (perturbedLaurentRoot hF hP g t x h - laurentRootChain hF hP g t x 1) := by
  have hsq := genus_sq_le_second_iterate g
  have h0 := chain_element_bound hb hF hP hg ht h1 hNormTLe hx (k := 0) (by omega)
  have hStep := chain_element_bound hb hF hP hg ht h1 hNormTLe hx (k := 1) (by omega)
  have hTruncBound := truncated_series_bound_ex3 hb h1 (g := g) (b := 2 * g + 1)
    (fun w => x (2 * g + 1, w) + x (h, (w : ℤ) + h - (2 * g + 1))) (by omega) fun w =>
      (map_add_le_add ν _ _).trans (by linarith [hx (2 * g + 1, w), hx (h, (w : ℤ) + h - (2 * g + 1))])
  have hab : 2 * g * (2 * g + 1) ≤ ex^[7] g :=
    calc 2 * g * (2 * g + 1) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (4 * g + 2) ^ 2 := (pow_two _).symm
      _ ≤ ex^[7] g := hsq.trans (iterate_ex_mono_in_count (by norm_num) g)
  have hPairBound19 := pairRoot_linear_bound hb hF hP (a := 2 * g) (b := 2 * g + 1) (by omega) (by omega)
    (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)) (mul_inverse_from_small ht (by omega) (by omega))
    (chain_monic_pole hF hP x hg ht (k := 0) (by omega)) (truncated_series_monic_pole _ _ _) h1 hab
    ((seminorm_scalar_le ν h1 hNormTLe _).trans (pow_le_pow_right₀ (by norm_num) (iterate_ex_mono_in_count (by omega) g)))
    h0 (hasBoundedCoeffs_mono hb h1 hTruncBound (iterate_ex_mono_in_count (by omega) g))
  have hLinApprox : HasBoundedCoeffs ν (ex^[13] g) (perturbedLaurentRoot hF hP g t x h) := by
    rw [show 13 = 6 + 7 from rfl, Function.iterate_add_apply]
    exact hPairBound19
  have hs : 1 ≤ ex^[13] g := le_trans (by omega) (count_add_le_iterate_ex 13 g)
  refine hasBoundedCoeffs_mono hb h1 (hasBoundedCoeffs_sub hb h1 hs hLinApprox hStep) ?_
  rw [Function.iterate_succ_apply' ex 13 g]
  have := two_mul_add_one_le_ex (ex^[13] g)
  omega

private theorem filtration_element_bound (hb : SeminormBoundRules) (hF : MonicPairRelationBounds) (hP : LaurentRootExistenceAndBounds) {g : ℕ} {S : Finset ℕ} {t : R}
    {x : ℕ × ℤ → R} (hg : 0 < g) (ht : small g * t = 1) (ν : RingSeminorm R) (h1 : ν 1 ≤ 1)
    (hNormTLe : ν t ≤ 2) (hx : ∀ p, ν (x p) ≤ 2) (j : ℕ) :
    HasBoundedCoeffs ν (ex^[20 * (g + j + 1)] g) ((constructedFamily hF hP g S t x).f j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  show HasBoundedCoeffs ν _ (extendFiltration2 g (base_proof hF hP g S t x) j)
  by_cases hj : j ≤ 4 * g + 1
  · rw [extend_filtration_eq_base _ hj]
    unfold base_proof
    split_ifs with h0 hJNotMem4 affine_height_le_projection_add_const
    · rw [← HahnSeries.single_zero_one]
      exact (hb R ν h1).1 _ _ _ (by simp) (h1.trans (one_le_pow₀ (by norm_num)))
    · refine ⟨fun n _ => by simp, fun w => ?_⟩
      simp only [HahnSeries.coeff_zero, map_zero]
      positivity
    · exact hasBoundedCoeffs_mono hb h1 (chain_difference_bound hb hF hP hg ht h1 hNormTLe hx j) (iterate_ex_mono_in_count (by omega) g)
    · exact hasBoundedCoeffs_mono hb h1 (chain_element_bound hb hF hP hg ht h1 hNormTLe hx (k := j - 2 * g) (by omega))
        (iterate_ex_mono_in_count (by omega) g)
  · rw [extend_filtration_recursion _ hg (by omega)]
    set B := base_proof hF hP g S t x
    set S' := ex^[20 * (g + j)] g with hS'
    have hT : ∀ l < j, HasBoundedCoeffs ν S' (extendFiltration2 g B l) := fun l hl =>
      hasBoundedCoeffs_mono hb h1 (ih l hl) (iterate_ex_mono_in_count (by omega) g)
    have hLinApproxB : HasBoundedCoeffs ν S' (B (2 * g)) := by
      rw [← extend_filtration_eq_base B (by omega : 2 * g ≤ 4 * g + 1)]
      exact hT _ (by omega)
    have hP' : HasBoundedCoeffs ν (2 * S' + 1) (B (2 * g) * extendFiltration2 g B (j - 2 * g)) :=
      ((hb R ν h1).2.1 S' _ hLinApproxB).2.2.2.2.1 _ (hT _ (by omega))
    set expBound := ex (2 * S' + 1) with hS2
    have hCoeffLe : ∀ l : ℕ, ν ((B (2 * g) * extendFiltration2 g B (j - 2 * g)).coeff (-(l : ℤ))) ≤ 2 ^ expBound := fun l =>
      ((hb R ν h1).2.1 _ _ hP').2.2.2.2.2 _ (by omega)
    have hlt := lt_ex (2 * S' + 1)
    have hSLe6 : S' ≤ expBound := by omega
    have hLinApproxRange : ∀ l ∈ Finset.range j, HasBoundedCoeffs ν (2 * expBound)
        ((B (2 * g) * extendFiltration2 g B (j - 2 * g)).coeff (-(l : ℤ)) • extendFiltration2 g B l) := fun l hl =>
      ((hb R ν h1).2.1 expBound _ (hasBoundedCoeffs_mono hb h1 (hT l (Finset.mem_range.1 hl)) hSLe6)).2.2.2.1 _ (hCoeffLe l)
    have hJLe9 : j ≤ S' := le_trans (by omega) (count_add_le_iterate_ex (20 * (g + j)) g)
    have hLtTwoPow : 2 * expBound < 2 ^ (2 * expBound) := Nat.lt_two_pow_self
    have hsum := (hb R ν h1).2.2.1 ℕ (Finset.range j) _ (2 * expBound) (by simp; omega) hLinApproxRange
    have hdiff := hasBoundedCoeffs_sub hb h1 (s := 2 * (2 * expBound)) (by omega) (hasBoundedCoeffs_mono hb h1 hP' (by omega)) hsum
    refine hasBoundedCoeffs_mono hb h1 hdiff ?_
    have e1 : 8 * expBound ≤ ex expBound := eight_mul_le_ex expBound
    have e2 : ex expBound ≤ ex^[3] S' :=
      ex_monotone5 (ex_monotone5 (two_mul_add_one_le_ex S'))
    have hBaseChange22 : ex^[3] S' ≤ ex^[20 * (g + j + 1)] g := by
      rw [show 20 * (g + j + 1) = 20 + 20 * (g + j) by ring, Function.iterate_add_apply]
      exact iterate_ex_mono_in_count (by norm_num) S'
    omega

end Bounds

theorem recursive_filtration_construction : RecursiveFiltrationStep := by
  intro hs hb hF hP R _ g S t x hg hS ht
  exact ⟨constructedFamily hF hP g S t x, rfl, fun R' _ ρ => ⟨map_isRecursivelyGenerated (recursive_filtration_generated hF hP x hg hS ht) ρ,
    fun C' hd hWitness hn hGridEq hc => map_recursive_eq_of_standard hs hF hP hg ht ρ C' hd hWitness hn hGridEq hc⟩,
    fun ν h1 hNormTLe hx j => filtration_element_bound hb hF hP hg ht ν h1 hNormTLe hx j⟩

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
