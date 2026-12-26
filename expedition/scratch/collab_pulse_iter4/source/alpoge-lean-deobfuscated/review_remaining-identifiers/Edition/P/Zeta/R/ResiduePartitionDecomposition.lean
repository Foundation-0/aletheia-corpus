/- Reading edition
Counts fibres of coordinatewise residue reduction and uses an entropy error bound to
approximate a paired partition by a residue partition and a local remainder.
-/

module
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.Zeta.B.BalancedInjectionLifts
import P.PrimeCoordinates.D.DigitExpansionsOfPolarFamilies
import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ResiduePartitionDecomposition

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone

theorem residue_add_mul_lt_of_lt_div {m g j b : ℕ} (hg : g < m) (hj : j < b / m) : g + m * j < b := by
  have h1 : m * (j + 1) ≤ m * (b / m) := Nat.mul_le_mul_left m hj
  have h2 : m * (b / m) ≤ b := Nat.mul_div_le b m
  nlinarith

theorem card_residue_fibre_lower {Pl Γ : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Γ] {q : Pl → ℕ} [∀ π, NeZero (q π)]
    (m : ℕ) [NeZero m] (γ : Pl → ZMod m) :
    Fintype.card Γ * ∏ π, (q π / m) ≤
      Fintype.card {a : (∀ π, ZMod (q π)) × Γ // (fun π => (((a.1 π).val : ℕ) : ZMod m)) = γ} := by
  classical
  let g : Γ × (∀ π, Fin (q π / m)) →
      {a : (∀ π, ZMod (q π)) × Γ // (fun π => (((a.1 π).val : ℕ) : ZMod m)) = γ} :=
    fun x => ⟨(fun π => (((γ π).val + m * (x.2 π : ℕ) : ℕ) : ZMod (q π)), x.1), by
      funext π
      have hlt : (γ π).val + m * (x.2 π : ℕ) < q π := residue_add_mul_lt_of_lt_div (ZMod.val_lt _) (x.2 π).2
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      push_cast
      simp [ZMod.natCast_self, ZMod.natCast_zmod_val]⟩
  have hg : Function.Injective g := by
    rintro ⟨y, j⟩ ⟨y', j'⟩ h
    simp only [g, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext h2 (funext fun π => ?_)
    have e := congrArg ZMod.val (congrFun h1 π)
    have hlt := residue_add_mul_lt_of_lt_div (ZMod.val_lt (γ π)) (j π).2
    have hlt' := residue_add_mul_lt_of_lt_div (ZMod.val_lt (γ π)) (j' π).2
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at e
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e))
  have := Fintype.card_le_of_injective g hg
  simpa [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin] using this

theorem one_sub_prod_le_sum {ι : Type} (s : Finset ι) (a b : ι → ℝ) (hNonneg6 : ∀ i ∈ s, 0 ≤ b i)
    (hb1 : ∀ i ∈ s, b i ≤ 1) (hab : ∀ i ∈ s, 1 - a i ≤ b i) : 1 - ∏ i ∈ s, b i ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have ih' := ih (fun i hi => hNonneg6 i (Finset.mem_insert_of_mem hi)) (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hab i (Finset.mem_insert_of_mem hi))
    have hP1 : ∏ i ∈ s, b i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => hNonneg6 i (Finset.mem_insert_of_mem hi)) (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
    have hbj := hab j (Finset.mem_insert_self j s)
    have hbj2 := hb1 j (Finset.mem_insert_self j s)
    have hc := mul_le_mul_of_nonneg_left hP1 (sub_nonneg.mpr hbj2)
    nlinarith

theorem measure_mono3 {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B :=
  measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem exists_residue_partition_remainder {K : Type} [Field K] (W : EquivariantModel K) {Pl Γ : Type} [Fintype Pl] [DecidableEq Pl]
    [Fintype Γ] [Nonempty Γ] {q : Pl → ℕ} [∀ π, NeZero (q π)] (m : ℕ) [NeZero m] (X : SampleDomain → ∀ π, ZMod (q π))
    (Y : SampleDomain → Γ) (h : Uniform2 (pair2 X Y)) {τ L : ℝ} (hτ : ∑ π, (m : ℝ) / q π ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hL : Real.log (Fintype.card ((∀ π, ZMod (q π)) × Γ)) ≤ L) :
    ∃ (k : ℕ) (R : SampleDomain → Fin k), Loc R ∧
      dist (partitionValue W (pair2 X Y)) (partitionValue W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ partitionValue W R) ≤ 4 * entropyScale τ L := by
  classical
  let f : (∀ π, ZMod (q π)) × Γ → (∀ π : Pl, ZMod m) := fun a π => (((a.1 π).val : ℕ) : ZMod m)
  have hQPos : ∀ π, (0 : ℝ) < q π := fun π => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q π))
  have hMPos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hMDivQLeHalf : ∀ π, (m : ℝ) / q π ≤ 1 / 2 := fun π =>
    ((Finset.single_le_sum (f := fun π => (m : ℝ) / q π) (fun i _ => by positivity) (Finset.mem_univ π)).trans
      hτ).trans hτ2
  have hTwiceMLeQ : ∀ π, 2 * m ≤ q π := by
    intro π
    have h1 := hMDivQLeHalf π
    rw [div_le_iff₀ (hQPos π)] at h1
    have h2 : (2 * m : ℝ) ≤ q π := by linarith only [h1]
    exact_mod_cast h2
  have hOneLeQDivM : ∀ π, 1 ≤ q π / m := fun π =>
    (Nat.le_div_iff_mul_le hMPos).mpr (by have := hTwiceMLeQ π; omega)
  set k : ℕ := Fintype.card Γ * ∏ π, (q π / m) with hk
  have hOneLeK : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero Fintype.card_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun π _ => by have := hOneLeQDivM π; omega))
  haveI : Nonempty (Fin k) := ⟨⟨0, hOneLeK⟩⟩
  obtain ⟨ψ, hψ, hPsiSpec⟩ := ZetaTheory.IsAdmissibleZeta.BalancedInjectionLifts.exists_injection_into_fibres f k
    (fun γ => by convert card_residue_fibre_lower (Γ := Γ) (q := q) m γ using 1)
  obtain ⟨V, hV, hVSpec⟩ := ZetaTheory.IsAdmissibleZeta.BalancedInjectionLifts.exists_nondegenerate_injection_lift ψ hψ h
  have hpr := ZetaTheory.IsAdmissibleZeta.BalancedInjectionLifts.prob_not_mem_range_eq ψ hψ h
  have hb : ∀ π, 1 - (m : ℝ) / q π ≤ (m : ℝ) * ((q π / m : ℕ) : ℝ) / q π := by
    intro π
    have h1 : (q π : ℝ) < m * (((q π / m : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ (q π) hMPos
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (hQPos π)]
    linarith only [h1]
  have hb1 : ∀ π, (m : ℝ) * ((q π / m : ℕ) : ℝ) / q π ≤ 1 := fun π =>
    (div_le_one (hQPos π)).mpr (by exact_mod_cast Nat.mul_div_le (q π) m)
  have hCardRatioEq : (Fintype.card ((∀ π : Pl, ZMod m) × Fin k) : ℝ) / Fintype.card ((∀ π, ZMod (q π)) × Γ) =
      ∏ π, ((m : ℝ) * ((q π / m : ℕ) : ℝ) / q π) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Fintype.card_fin, hk]
    simp only [ZMod.card]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
    have hQ : (0 : ℝ) < ∏ π, (q π : ℝ) := Finset.prod_pos fun π _ => hQPos π
    field_simp
  have hOutsideRange : prob (fun ω => pair2 X Y ω ∉ Set.range ψ) ≤ τ := by
    rw [hpr, hCardRatioEq]
    exact (one_sub_prod_le_sum Finset.univ _ _ (fun π _ => by positivity) (fun π _ => hb1 π)
      (fun π _ => hb π)).trans hτ
  obtain ⟨hFstNondegenerate, hSndNondegenerate, hI⟩ := AuxiliaryTheory.PrimeCoordinates.DigitPartitions.nondegenerate_and_indep_of_prod hV
  refine ⟨k, Prod.snd ∘ V, hSndNondegenerate.1, ?_⟩
  have hLocX : Loc X := Loc.of_determined h.1 (fst_factors_through_pair X Y)
  have hPairDistBound : dist (partitionValue W (pair2 X Y)) (partitionValue W (ψ ∘ V)) ≤ 2 * entropyScale τ L := by
    refine partition_dist_le_of_disagreement W h.1 (Loc.comp hV.1 ψ) ((measure_mono3 ?_).trans hOutsideRange) hτ2 hL
    intro ω hNonzero hmem
    exact hNonzero (hVSpec ω hmem).symm
  have hcM : Fintype.card (∀ π : Pl, ZMod m) ≤ Fintype.card ((∀ π, ZMod (q π)) × Γ) := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp only [ZMod.card]
    calc ∏ place3 : Pl, m ≤ ∏ π, q π := Finset.prod_le_prod fun π _ => by
            have := hTwiceMLeQ π; omega
      _ ≤ (∏ π, q π) * Fintype.card Γ := Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hLogCardLeL : Real.log (Fintype.card (∀ π : Pl, ZMod m)) ≤ L :=
    (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hcM)).trans hL
  have hFstDistBound : dist (partitionValue W (Prod.fst ∘ V)) (partitionValue W (fun o π => (((X o π).val : ℕ) : ZMod m))) ≤ 2 * entropyScale τ L := by
    refine partition_dist_le_of_disagreement W hFstNondegenerate.1 (Loc.comp hLocX fun x π => (((x π).val : ℕ) : ZMod m))
      ((measure_mono3 ?_).trans hOutsideRange) hτ2 hLogCardLeL
    intro ω hNonzero hmem
    apply hNonzero
    have e1 := hPsiSpec (V ω)
    rw [hVSpec ω hmem] at e1
    exact e1.symm
  have hPsiPartitionEq : partitionValue W (ψ ∘ V) = partitionValue W (Prod.fst ∘ V) ⊞₂ partitionValue W (Prod.snd ∘ V) := by
    rw [partitionElement_eq_of_refines (W := W) (Z := ψ ∘ V) (Z' := V) (determined_comp V ψ) (fun ω ω' e => hψ e)]
    exact (partitionElement_pair_of_indep (W := W) hI).1
  calc dist (partitionValue W (pair2 X Y)) (partitionValue W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ partitionValue W (Prod.snd ∘ V))
      ≤ dist (partitionValue W (pair2 X Y)) (partitionValue W (ψ ∘ V)) +
          dist (partitionValue W (ψ ∘ V)) (partitionValue W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ partitionValue W (Prod.snd ∘ V)) :=
        dist_triangle _ _ _
    _ ≤ 2 * entropyScale τ L + (2 * entropyScale τ L + 0) := by
        refine add_le_add hPairDistBound ?_
        rw [hPsiPartitionEq]
        refine (AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (add_le_add hFstDistBound ?_)
        rw [dist_self]
    _ = 4 * entropyScale τ L := by ring

end ZetaTheory.IsAdmissibleZeta.ResiduePartitionDecomposition
