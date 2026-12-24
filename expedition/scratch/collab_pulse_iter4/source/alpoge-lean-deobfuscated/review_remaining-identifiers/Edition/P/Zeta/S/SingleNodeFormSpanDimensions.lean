/- Reading edition
Restricts graded data to one node and compares sections. Studies spans cut out by form
products, showing monotonicity, linear growth of dimension in N, and a lower bound for the
dimension gained from repeated nodes.
-/

module
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.Auxiliary.S.SectionFiltrationFromData
public import P.Auxiliary.S.SaturatedFiltrationInvariants
public import P.ZeroEstimates.P.PadicValuationWeightsFromLocalDefect
import P.Auxiliary.G.GeneratedFamilyFromData
import P.Auxiliary.S.SaturatedFamilyJetsAndTransformations
import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
import P.Auxiliary.D.DimensionBoundsViaLinearProducts
import P.Auxiliary.S.SubmoduleSystemMembershipBasics
import P.Auxiliary.P.PolynomialMultiplicationMatrixIdentities

@[expose] public section

open Polynomial Filter Topology
open scoped BigOperators
noncomputable section

namespace ZetaTheory.Probabilistic.FormSpanRelative

open AuxiliaryTheory AuxiliaryTheory.LocalModels AuxiliaryTheory.LocalModels.Truncation

section ImportedGeneralCase

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}

def singleNodeData (D : LocalModels.Data2 M k) (v : Fin k) : LocalModels.Data2 M 1 where
  g := fun _ => D.g v
  det := fun _ => D.det v
  pairwise_first_rows_independent := fun a b hab => absurd (Subsingleton.elim a b) hab
  z := fun _ => D.z v
  R := fun _ => D.R v
  int := fun _ => D.int v

theorem singleNode_sections_eq (D : LocalModels.Data2 M k) (v : Fin k) (N : ℕ) :
    (singleNodeData D v).sectionSubmodule N = (jetStepSpace (D.z v) (D.R v)).comap2 (truncInvSymPow (D.g v) (2 * D.R v) N) := by
  rw [Data2.sections_eq_iInf_jet_comap]
  show (⨅ _ : Fin 1, (jetStepSpace (D.z v) (D.R v)).comap2 (truncInvSymPow (D.g v) (2 * D.R v) N)) = _
  exact iInf_const

theorem sections_le_singleNode (D : LocalModels.Data2 M k) (v : Fin k) (N : ℕ) : D.sectionSubmodule N ≤ (singleNodeData D v).sectionSubmodule N :=
  le_iInf fun _ => iInf_le _ v

theorem singleNode_isAdapted (D : LocalModels.Data2 M k) {v w : Fin k} (h : w ≠ v) :
    (singleNodeData D v).IsAdapted (D.g w 0 1, -D.g w 0 0) := by
  have hNonzero : D.g v 0 0 * D.g w 0 1 + D.g v 0 1 * -D.g w 0 0 ≠ 0 := by
    intro h0
    exact D.pairwise_first_rows_independent (Ne.symm h) (by linear_combination h0)
  refine ⟨fun h0 => hNonzero ?_, fun _ => hNonzero⟩
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  rw [h1, h2]
  ring

theorem singleNode_comap_formProduct (D : LocalModels.Data2 M k) (v : Fin k) (r : Multiset (Fin k)) (hr : ∀ w ∈ r, w ≠ v)
    (n : ℕ) :
    ((singleNodeData D v).sectionSubmodule (n + Multiset.card r)).comap2 (multMatrix (ZeroEstimates.formProduct2 D r) n (n + Multiset.card r)) =
      (singleNodeData D v).sectionSubmodule n := by
  induction r using Multiset.induction_on generalizing n with
  | empty =>
    simp only [ZeroEstimates.formProduct2, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.add_zero, mulMatrix_one]
    exact SubmoduleModel.Sub.comap_one _
  | cons w r ih =>
    have hw : w ≠ v := hr w (Multiset.mem_cons_self w r)
    have ih' := ih (fun u hu => hr u (Multiset.mem_cons_of_mem hu)) n
    have hConsProductEq : ZeroEstimates.formProduct2 D (w ::ₘ r) = linearForm (D.g w) 0 * ZeroEstimates.formProduct2 D r := by
      simp only [ZeroEstimates.formProduct2, Multiset.map_cons, Multiset.prod_cons]
    have hmul : multMatrix (ZeroEstimates.formProduct2 D (w ::ₘ r)) n (n + Multiset.card r + 1) =
        shiftMatrix (D.g w 0 0) (D.g w 0 1) (n + Multiset.card r) *
          multMatrix (ZeroEstimates.formProduct2 D r) n (n + Multiset.card r) := by
      rw [shiftMatrix_eq_multMatrix, mulMatrix_mul_mulMatrix _ (by have := ZeroEstimates.natDegree_formProduct_le D r; omega), hConsProductEq]
      rfl
    rw [Multiset.card_cons, ← add_assoc, hmul, ← SubmoduleModel.Sub.comap_comap2,
      (singleNodeData D v).sections_comap_linear (singleNode_isAdapted D hw), ih']

theorem formSpan_le_add (D : LocalModels.Data2 M k) {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m)
    (r : Multiset (Fin k)) : ZeroEstimates.formSpan2 D e m N ≤ ZeroEstimates.formSpan2 D e (m + r) N := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons w r ih =>
    rw [Multiset.add_cons]
    exact ih.trans (ZeroEstimates.formSpan_le_cons D (by rw [Multiset.card_add]; omega) w)

theorem formSpan_add_eq_comap (D : LocalModels.Data2 M k) (e : ℕ) (a b : Multiset (Fin k)) (n : ℕ) :
    ZeroEstimates.formSpan2 D e (a + b) n =
      (ZeroEstimates.formSpan2 D e a (n + Multiset.card b)).comap2 (multMatrix (ZeroEstimates.formProduct2 D b) n (n + Multiset.card b)) := by
  have hP : ZeroEstimates.formProduct2 D (a + b) = ZeroEstimates.formProduct2 D a * ZeroEstimates.formProduct2 D b := by
    simp only [ZeroEstimates.formProduct2, Multiset.map_add, Multiset.prod_add]
  rw [ZeroEstimates.formSpan2, ZeroEstimates.formSpan2, SubmoduleModel.Sub.comap_comap2,
    mulMatrix_mul_mulMatrix _ (by have := ZeroEstimates.natDegree_formProduct_le D b; omega), ← hP,
    show n + Multiset.card b + Multiset.card a = n + Multiset.card (a + b) by rw [Multiset.card_add]; ring]

theorem formSpan_full_eq (D : LocalModels.Data2 M k) {e : ℕ} (he : e ≤ 2 * D.degree2 + 1) (N : ℕ) :
    ZeroEstimates.formSpan2 D e (ZeroEstimates.radiusMultiset D) N = D.shiftPreimageFamily e N := by
  have hcard : Multiset.card (ZeroEstimates.radiusMultiset D) = 2 * D.degree2 := by
    rw [ZeroEstimates.radiusMultiset, Multiset.card_bind, LocalModels.Data2.degree2, Finset.mul_sum]
    show (Finset.univ.val.map fun v => Multiset.card (Multiset.replicate (2 * D.R v) v)).sum = ∑ v, 2 * D.R v
    simp only [Multiset.card_replicate]
    rfl
  have hFullProductEq : ZeroEstimates.formProduct2 D (ZeroEstimates.radiusMultiset D) = D.productPolynomial_mul := by
    simp [ZeroEstimates.formProduct2, ZeroEstimates.radiusMultiset, Multiset.map_bind, Multiset.prod_bind, LocalModels.Data2.productPolynomial_mul,
      Finset.prod_eq_multiset_prod]
  simp only [ZeroEstimates.formSpan2, hFullProductEq, LocalModels.Data2.shiftPreimageFamily, min_eq_left he]
  rw [hcard]

theorem formProduct_ne_zero (D : LocalModels.Data2 M k) (r : Multiset (Fin k)) : ZeroEstimates.formProduct2 D r ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨w, -, hw⟩ := Multiset.mem_map.1 h0
  apply DataLemmas.support_bounds_of_signed_profile_ne_zero D w
  have h1 := congrArg (fun f => f.coeff 1) hw
  have h2 := congrArg (fun f => f.coeff 0) hw
  simp [linearForm] at h1 h2
  simp [h1, h2]

theorem dim_map_formProduct (D : LocalModels.Data2 M k) (r : Multiset (Fin k)) {n : ℕ} (A : M.Sub (Fin n)) :
    FiniteRankModel.size2 (A.map (multMatrix (ZeroEstimates.formProduct2 D r) n (n + Multiset.card r))) = FiniteRankModel.size2 A := by
  rw [FiniteRankModel.dim_eq_map_add_ker (multMatrix (ZeroEstimates.formProduct2 D r) n (n + Multiset.card r)) A,
    comap_multMatrix_bot (formProduct_ne_zero D r) n _ (ZeroEstimates.natDegree_formProduct_le D r), inf_bot_eq, FiniteRankModel.dim_bot,
    add_zero]

variable [Infinite K]

theorem map_form_span_eval_row_eq_map_sections (D : LocalModels.Data2 M k) {e : ℕ} (he : e ≤ 2 * D.degree2) {m : Multiset (Fin k)}
    (hm : m ≤ ZeroEstimates.radiusMultiset D) {p : K × K} (hp : D.IsAdapted p) {N : ℕ} (hN : e ≤ N) :
    (ZeroEstimates.formSpan2 D e m N).map (evalRow p N) = (D.sectionSubmodule e).map (evalRow p e) := by
  refine le_antisymm ?_ ?_
  · have h1 : ZeroEstimates.formSpan2 D e m N ≤ D.shiftPreimageFamily e N := by
      have := formSpan_le_add D (e := e) (N := N) (m := m) (by omega) (ZeroEstimates.radiusMultiset D - m)
      rwa [add_tsub_cancel_of_le hm, formSpan_full_eq D (by omega)] at this
    refine (SubmoduleModel.Sub.map_mono2 _ h1).trans ?_
    rw [← D.eval_generatedFamily_off_support e hp]
    exact le_iSup (fun e' => ((D.generatedFamily e).b e').map (evalRow p e')) N
  · obtain ⟨α, β, hαβ⟩ : ∃ α β : K, α * p.1 + β * p.2 ≠ 0 := by
      by_cases h1 : p.1 = 0
      · refine ⟨0, 1, ?_⟩
        have h2 : p.2 ≠ 0 := fun h2 => hp.1 (Prod.ext h1 h2)
        simpa using h2
      · exact ⟨1, 0, by simpa using h1⟩
    induction N, hN using Nat.le_induction with
    | base =>
      have h0 := formSpan_le_add D (e := e) (N := e) (m := 0) (by simp) m
      rw [zero_add, ZeroEstimates.formSpan_zero] at h0
      exact SubmoduleModel.Sub.map_mono2 _ h0
    | succ j hj ih =>
      refine ih.trans ?_
      rw [← SubmoduleModel.Sub.map_smul_of_isUnit (isUnit_iff_ne_zero.2 hαβ), ← LinearProducts.eval_row_mul_shift_matrix, ← SubmoduleModel.Sub.map_map2]
      exact SubmoduleModel.Sub.map_mono2 _ (ZeroEstimates.map_shiftMatrix_formSpan_le D (by omega) α β)

theorem dim_formSpan_succ (D : LocalModels.Data2 M k) {e : ℕ} (he : e ≤ 2 * D.degree2) {m : Multiset (Fin k)}
    (hm : m ≤ ZeroEstimates.radiusMultiset D) {N : ℕ} (hN : e ≤ N) :
    FiniteRankModel.size2 (ZeroEstimates.formSpan2 D e m (N + 1)) = FiniteRankModel.size2 (ZeroEstimates.formSpan2 D e m N) + D.rho2 e := by
  obtain ⟨p, hp⟩ := DataLemmas.exists_eval_ne_zero D
  have hq : D.IsAdapted (-p.1, -p.2) := by
    refine ⟨fun h => hp.1 ?_, fun w h => hp.2 w ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
      exact Prod.ext h1 h2
    · simp only [LocalModels.Data2.ratio_scalar_descends] at h ⊢
      linear_combination -h
  have hC : (ZeroEstimates.formSpan2 D e m (N + 1)).comap2 (shiftMatrix p.2 (-p.1) N) = ZeroEstimates.formSpan2 D e m N :=
    ZeroEstimates.comap_shiftMatrix_formSpan D (α := p.2) (β := -p.1) hq (by omega)
  have hNonzero : (p.2, -p.1) ≠ (0 : K × K) := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
    exact hp.1 (Prod.ext h2 h1)
  have hSuccInfEq : ZeroEstimates.formSpan2 D e m (N + 1) ⊓ SubmoduleModel.Sub.comap2 (evalRow p (N + 1)) ⊥ =
      (ZeroEstimates.formSpan2 D e m N).map (shiftMatrix p.2 (-p.1) N) := by
    rw [comap_evalRow_bot_eq_map_shiftMatrix hp.1 N, inf_comm, ← SubmoduleModel.Sub.map_comap_eq2, hC]
  have hinj : FiniteRankModel.size2 ((ZeroEstimates.formSpan2 D e m N).map (shiftMatrix p.2 (-p.1) N)) = FiniteRankModel.size2 (ZeroEstimates.formSpan2 D e m N) := by
    rw [FiniteRankModel.dim_eq_map_add_ker (shiftMatrix p.2 (-p.1) N) (ZeroEstimates.formSpan2 D e m N), LinearProducts.comap_shiftMatrix_bot hNonzero N,
      inf_bot_eq, FiniteRankModel.dim_bot, add_zero]
  rw [FiniteRankModel.dim_eq_map_add_ker (evalRow p (N + 1)) (ZeroEstimates.formSpan2 D e m (N + 1)), hSuccInfEq, hinj,
    map_form_span_eval_row_eq_map_sections D he hm hp (by omega), D.dim_eval_eq_dimensionIncrement hp e]
  ring

theorem dim_formSpan_eq_linear (D : LocalModels.Data2 M k) {e : ℕ} (he : e ≤ 2 * D.degree2) {m : Multiset (Fin k)}
    (hm : m ≤ ZeroEstimates.radiusMultiset D) {N : ℕ} (hN : e ≤ N) :
    FiniteRankModel.size2 (ZeroEstimates.formSpan2 D e m N) = FiniteRankModel.size2 (ZeroEstimates.formSpan2 D e m e) + (N - e : ℕ) * D.rho2 e := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [dim_formSpan_succ D he hm hj, ih, show j + 1 - e = (j - e) + 1 by omega]
    push_cast
    ring

end ImportedGeneralCase

open AuxiliaryTheory.ArithmeticModel

theorem dim_formSpan_replicate_ge {A : ArithmeticModel} {k : ℕ} (E : IntegralSupportData A k) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.degree2) (v : Fin k)
    (m : Multiset (Fin k)) (hm : m + Multiset.replicate (2 * E.R v) v ≤ ZeroEstimates.radiusMultiset E.toData2) :
    (E.R v : ℝ) * (E.generatedFamily e).growthRate - (E.generatedFamily e).truncatedLocalPairing (E.g v) (E.z v) (E.R v) ≤
      FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 e (m + Multiset.replicate (2 * E.R v) v) e) -
        FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 e m e) := by
  classical
  set m' := m + Multiset.replicate (2 * E.R v) v with hm'
  set remainder := ZeroEstimates.radiusMultiset E.toData2 - m' with hRest
  have hsum : m' + remainder = ZeroEstimates.radiusMultiset E.toData2 := add_tsub_cancel_of_le hm
  have hmn : m ≤ ZeroEstimates.radiusMultiset E.toData2 := le_trans (Multiset.le_add_right m _) hm
  have hFullCountEqTwiceR : Multiset.count v (ZeroEstimates.radiusMultiset E.toData2) = 2 * E.R v := by
    rw [ZeroEstimates.radiusMultiset, Multiset.count_bind]
    show ∑ w, Multiset.count v (Multiset.replicate (2 * E.R w) w) = _
    simp [Multiset.count_replicate]
  have hMPrimeCountEq : Multiset.count v m' = Multiset.count v m + 2 * E.R v := by
    rw [hm', Multiset.count_add, Multiset.count_replicate_self]
  have hcle := Multiset.count_le_of_le v hm
  have hvm : ∀ w ∈ m, w ≠ v := by
    rintro w hw rfl
    have := Multiset.count_pos.2 hw
    omega
  have hRemainderNeV : ∀ w ∈ remainder, w ≠ v := by
    rintro w hw rfl
    have h1 := Multiset.count_pos.2 hw
    rw [hRest, Multiset.count_sub] at h1
    omega
  have hconst : ∀ N, e ≤ N → FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 e m' N) - FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 e m N) =
      FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 e m' e) - FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 e m e) := by
    intro N hN
    rw [dim_formSpan_eq_linear E.toData2 he hm hN, dim_formSpan_eq_linear E.toData2 he hmn hN]
    ring
  have hB : ∀ n, e ≤ n + Multiset.card remainder →
      FiniteRankModel.size2 ((E.generatedFamily e).b n) - FiniteRankModel.size2 ((E.generatedFamily e).b n ⊓
          (jetStepSpace (E.z v) (E.R v)).comap2 (truncInvSymPow (E.g v) (2 * E.R v) n)) ≤
        FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 e m' e) - FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 e m e) := by
    intro n hn
    change FiniteRankModel.size2 (E.shiftPreimageFamily e n) - FiniteRankModel.size2 (E.shiftPreimageFamily e n ⊓
      (jetStepSpace (E.z v) (E.R v)).comap2 (truncInvSymPow (E.g v) (2 * E.R v) n)) ≤ _
    have hF : ZeroEstimates.formSpan2 E.toData2 e m (n + Multiset.card remainder) ≤
        (jetStepSpace (E.z v) (E.R v)).comap2 (truncInvSymPow (E.g v) (2 * E.R v) (n + Multiset.card remainder)) := by
      calc ZeroEstimates.formSpan2 E.toData2 e m (n + Multiset.card remainder)
          ≤ ((singleNodeData E.toData2 v).sectionSubmodule (n + Multiset.card remainder + Multiset.card m)).comap2
              (multMatrix (ZeroEstimates.formProduct2 E.toData2 m) (n + Multiset.card remainder)
                (n + Multiset.card remainder + Multiset.card m)) :=
            SubmoduleModel.Sub.comap_mono2 _ ((E.shiftSpan_le_sections (by omega)).trans (sections_le_singleNode E.toData2 v _))
        _ = _ := by rw [singleNode_comap_formProduct E.toData2 v m hvm, singleNode_sections_eq]
    have hCardShiftLe : ZeroEstimates.formSpan2 E.toData2 e m (n + Multiset.card remainder) ≤
        ZeroEstimates.formSpan2 E.toData2 e m' (n + Multiset.card remainder) := formSpan_le_add E.toData2 (by omega) _
    have hH : E.shiftPreimageFamily e n = (ZeroEstimates.formSpan2 E.toData2 e m' (n + Multiset.card remainder)).comap2
        (multMatrix (ZeroEstimates.formProduct2 E.toData2 remainder) n (n + Multiset.card remainder)) := by
      rw [← formSpan_full_eq E.toData2 (by omega) n, ← hsum, formSpan_add_eq_comap]
    have hY : (E.shiftPreimageFamily e n).map (multMatrix (ZeroEstimates.formProduct2 E.toData2 remainder) n (n + Multiset.card remainder)) ≤
        ZeroEstimates.formSpan2 E.toData2 e m' (n + Multiset.card remainder) := by
      rw [hH]
      exact SubmoduleModel.Sub.map_comap_le2 _ _
    have hMappedInf : (E.shiftPreimageFamily e n).map (multMatrix (ZeroEstimates.formProduct2 E.toData2 remainder) n (n + Multiset.card remainder)) ⊓
          (jetStepSpace (E.z v) (E.R v)).comap2 (truncInvSymPow (E.g v) (2 * E.R v) (n + Multiset.card remainder)) =
        (E.shiftPreimageFamily e n ⊓ (jetStepSpace (E.z v) (E.R v)).comap2 (truncInvSymPow (E.g v) (2 * E.R v) n)).map
          (multMatrix (ZeroEstimates.formProduct2 E.toData2 remainder) n (n + Multiset.card remainder)) := by
      rw [← SubmoduleModel.Sub.map_inf_comap, ← singleNode_sections_eq, ← singleNode_sections_eq, singleNode_comap_formProduct E.toData2 v remainder hRemainderNeV n]
    have hMPrimeDimension := FiniteRankModel.dim_sup_add_dim_inf (ZeroEstimates.formSpan2 E.toData2 e m' (n + Multiset.card remainder))
      ((jetStepSpace (E.z v) (E.R v)).comap2 (truncInvSymPow (E.g v) (2 * E.R v) (n + Multiset.card remainder)))
    have hMappedDimIdentity := FiniteRankModel.dim_sup_add_dim_inf
      ((E.shiftPreimageFamily e n).map (multMatrix (ZeroEstimates.formProduct2 E.toData2 remainder) n (n + Multiset.card remainder)))
      ((jetStepSpace (E.z v) (E.R v)).comap2 (truncInvSymPow (E.g v) (2 * E.R v) (n + Multiset.card remainder)))
    have hsup := FiniteRankModel.dim_strictMono.monotone (sup_le_sup_right hY
      ((jetStepSpace (E.z v) (E.R v)).comap2 (truncInvSymPow (E.g v) (2 * E.R v) (n + Multiset.card remainder))))
    have hinf := FiniteRankModel.dim_strictMono.monotone (le_inf hCardShiftLe hF)
    rw [hMappedInf, dim_map_formProduct, dim_map_formProduct] at hMappedDimIdentity
    have hc := hconst (n + Multiset.card remainder) (by omega)
    linarith
  have hg : (E.g v).det ≠ 0 := E.det v
  have hap : Pairwise fun a b : Fin 1 => E.g v 0 0 * E.g v 0 1 ≠ E.g v 0 1 * E.g v 0 0 :=
    fun a b hab => absurd (Subsingleton.elim a b) hab
  have T1 := (E.generatedFamily e).tendsto_dim_distinct_jet_constraints (fun _ : Fin 1 => E.g v) (fun _ => hg) hap (fun _ => 2 * E.R v)
    (fun _ => jetStepSpace (E.z v) (E.R v))
  have hGeneratedSingleton := (E.generatedFamily e).tendsto_dim_distinct_jet_constraints (fun _ : Fin 1 => E.g v) (fun _ => hg) hap (fun _ => 2 * E.R v)
    (fun _ => (⊤ : A.M.Sub (Fin (2 * E.R v))))
  rw [Fin.sum_univ_one] at T1 hGeneratedSingleton
  simp only [Fin.sum_univ_one, iInf_const, SubmoduleModel.Sub.comap_top2, inf_top_eq] at T1 hGeneratedSingleton
  have hlim := le_of_tendsto (hGeneratedSingleton.sub T1) (eventually_atTop.2 ⟨e, fun n hn => by
    have := hB (n + 2 * E.R v) (by omega)
    show FiniteRankModel.size2 ((E.generatedFamily e).b (n + 2 * E.R v)) - FiniteRankModel.size2 ((E.generatedFamily e).b n) -
      (FiniteRankModel.size2 ((E.generatedFamily e).b (n + 2 * E.R v) ⊓
        (jetStepSpace (E.z v) (E.R v)).comap2 (truncInvSymPow (E.g v) (2 * E.R v) (n + 2 * E.R v))) -
          FiniteRankModel.size2 ((E.generatedFamily e).b n)) ≤
        FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 e m' e) - FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 e m e)
    linarith⟩)
  have hGeneratedPower := (E.generatedFamily e).val_jet hg (2 * E.R v)
  unfold SaturatedFamily.truncatedLocalPairing
  push_cast at hGeneratedPower
  linarith

end ZetaTheory.Probabilistic.FormSpanRelative
