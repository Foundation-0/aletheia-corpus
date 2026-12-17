/- Reading edition
Builds products of t − c over finite sets, rational roots and degree-adjusted seminorms
with diagonal adapted bases, then assembles these into the transcendence basis base change
step.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace LocalDataApproximation

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}


theorem neglog_le_iff {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : size2 x ≤ size2 y ↔ y ≤ x := by
  unfold size2
  rw [neg_le_neg_iff, Real.log_le_log_iff (by exact_mod_cast hy) (by exact_mod_cast hx)]
  exact_mod_cast Iff.rfl

theorem sum_smul_identity_row {r : ℕ} (v : Fin r → Ω) : ∑ i, v i • (1 : Matrix (Fin r) (Fin r) Ω) i = v := by
  ext j
  simp [Finset.sum_apply, Matrix.one_apply]

theorem exists_rat_interpolant_le (s δ J : ℝ) (hδ : 0 < δ) (hIndexJ : -s < J) :
    ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ s + q * J ∧ s + q * J ≤ max 0 s + δ := by
  by_cases hs : 0 ≤ s
  · exact ⟨0, le_rfl, zero_le_one, by simpa using hs, by simp [hs, hδ.le]⟩
  replace hs := not_le.1 hs
  have hJPos : 0 < J := by linarith
  have ha : -s / J < min 1 ((-s + δ) / J) := by
    refine lt_min ?_ ?_
    · rw [div_lt_one hJPos]; exact hIndexJ
    · exact div_lt_div_of_pos_right (by linarith) hJPos
  obtain ⟨q, hqLe11, hqLt⟩ := exists_rat_btwn ha
  have h1 : -s < q * J := by rwa [div_lt_iff₀ hJPos] at hqLe11
  have h2 : (q : ℝ) * J < -s + δ := by
    have := (lt_min_iff.1 hqLt).2
    rwa [lt_div_iff₀ hJPos] at this
  have h0 : (0 : ℝ) < q := lt_trans (div_pos (by linarith) hJPos) hqLe11
  refine ⟨q, by exact_mod_cast h0.le, by exact_mod_cast (lt_min_iff.1 hqLt).1.le, by linarith, ?_⟩
  rw [max_eq_left hs.le]
  linarith

theorem sub_algebraMap_mem_bot (c : L) : t - algebraMap L Ω c ∈ (FiniteIntermediateField.baseField9 : FiniteIntermediateField L t).1 := by
  have h := (⊥ : IntermediateField L⟮t⟯ Ω).algebraMap_mem
    ((⟨t, IntermediateField.mem_adjoin_simple_self L t⟩ : L⟮t⟯) - ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩)
  simp only [map_sub] at h
  exact h

theorem const_eq_of_close_to_t (b : NormalizedPlace L t) {c c' : L} (h : b.1 (t - algebraMap L Ω c) < 1)
    (h' : b.1 (t - algebraMap L Ω c') < 1) : c = c' := by
  by_contra hNonzero
  have e := b.valuation_algebra_map_eq_one15 (sub_ne_zero.2 (Ne.symm hNonzero))
  have : b.1 (algebraMap L Ω (c' - c)) < 1 := by
    have : algebraMap L Ω (c' - c) = (t - algebraMap L Ω c) - (t - algebraMap L Ω c') := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (b.1.map_sub _ _) (max_lt h h')
  exact absurd e this.ne

theorem exists_finset_card_cofinite (hB : FunctionFieldBase L t) (hMean3 : MeanValueAxioms L t) {p : NormalizedPlace L t → Prop} (hp : AlmostEverywhereOnPlaces p) (J : ℕ) :
    ∃ T : Finset L, T.card = J ∧ ∀ c ∈ T, ∀ b : NormalizedPlace L t, b.1 (t - algebraMap L Ω c) < 1 → p b := by
  obtain ⟨s, hs⟩ := hMean3.finite FiniteIntermediateField.baseField9 p hp
  have hfin : {c : L | ∃ b' ∈ s, b'.1 (t - algebraMap L Ω c) < 1}.Finite := by
    have h1 : (⋃ b' ∈ (s : Set (NormalizedPlace L t)), {c : L | b'.1 (t - algebraMap L Ω c) < 1}).Finite :=
      s.finite_toSet.biUnion fun b' _ => Set.Subsingleton.finite fun c hc c' hc' => const_eq_of_close_to_t b' hc hc'
    refine h1.subset ?_
    rintro c ⟨b', hb', h⟩
    exact Set.mem_biUnion hb' h
  have := hB.char
  have : Infinite L := CharZero.infinite L
  obtain ⟨T, hT, hc⟩ := hfin.infinite_compl.exists_subset_card_eq J
  refine ⟨T, hc, fun c hcMem b hb => (hs b).resolve_right ?_⟩
  rintro ⟨b', hb', e⟩
  exact hT hcMem ⟨b', hb', by rwa [← e _ (sub_algebraMap_mem_bot c)]⟩



def shiftedProduct2 (t : Ω) (T : Finset L) : Ω := ∏ c ∈ T, (t - algebraMap L Ω c)

theorem poleVanishing_ne_zero (hB : FunctionFieldBase L t) (T : Finset L) : shiftedProduct2 t T ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun c _ => sub_ne_zero.2 fun h => hB.trans ?_
  rw [h]
  exact isAlgebraic_algebraMap c

theorem exists_close_of_poleVanishing_lt_one (b : NormalizedPlace L t) (T : Finset L) (h : b.1 (shiftedProduct2 t T) < 1) : ∃ c ∈ T,
    b.1 (t - algebraMap L Ω c) < 1 ∧ b.1 (shiftedProduct2 t T) = b.1 (t - algebraMap L Ω c) ∧ b.1 t ≤ 1 := by
  obtain ⟨c, hc, hlt⟩ : ∃ c ∈ T, b.1 (t - algebraMap L Ω c) < 1 := by
    by_contra hn
    push Not at hn
    refine absurd h (not_lt.2 ?_)
    rw [shiftedProduct2, map_prod]
    exact Finset.one_le_prod hn
  refine ⟨c, hc, hlt, ?_, ?_⟩
  · rw [shiftedProduct2, map_prod, ← Finset.mul_prod_erase T _ hc, Finset.prod_eq_one, mul_one]
    intro c' hc'
    have hNonzero : c ≠ c' := (Finset.ne_of_mem_erase hc').symm
    have e : t - algebraMap L Ω c' = (t - algebraMap L Ω c) + algebraMap L Ω (c - c') := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right, b.valuation_algebra_map_eq_one15 (sub_ne_zero.2 hNonzero)]
    rwa [b.valuation_algebra_map_eq_one15 (sub_ne_zero.2 hNonzero)]
  · have e := b.1.map_add (t - algebraMap L Ω c) (algebraMap L Ω c)
    rw [sub_add_cancel] at e
    exact e.trans (max_le hlt.le (b.valuation_algebra_map_le_one12 c))

theorem neglog_prod_sub_card_mul_eq (b : NormalizedPlace L t) (T : Finset L) :
    size2 (b.1 (shiftedProduct2 t T)) - T.card * size2 (max 1 (b.1 t)) = if b.1 (shiftedProduct2 t T) < 1 then size2 (b.1 (shiftedProduct2 t T)) else 0 := by
  split_ifs with h
  · obtain ⟨c, -, -, -, ht⟩ := exists_close_of_poleVanishing_lt_one b T h
    simp [max_eq_left ht, neg_log_one]
  by_cases ht : b.1 t ≤ 1
  · have hle : b.1 (shiftedProduct2 t T) ≤ 1 := by
      rw [shiftedProduct2, map_prod]
      exact Finset.prod_le_one fun c _ => b.1.map_sub_le ht (b.valuation_algebra_map_le_one12 c)
    have e : b.1 (shiftedProduct2 t T) = 1 := le_antisymm hle (not_lt.1 h)
    simp [e, max_eq_left ht, neg_log_one]
  · push Not at ht
    have e : b.1 (shiftedProduct2 t T) = b.1 t ^ T.card := by
      rw [shiftedProduct2, map_prod, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun c _ => Valuation.map_sub_eq_of_lt_left _ ?_
      exact lt_of_le_of_lt (b.valuation_algebra_map_le_one12 c) ht
    rw [e, neg_log_pow, max_eq_right ht.le]
    ring



variable {r : ℕ}

theorem cofinite_adapted_identity_basis (k : GaloisBasis) (hB : FunctionFieldBase L t) {ν : NormalizedPlace L t → (Fin r → Ω) → ℝ≥0}
    (hν : HasGaloisOrthonormalBasis ν (⊤ : Submodule Ω (Fin r → Ω))) (κ : Fin r → Ω) :
    AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => IsOrthonormal2 b.1 (ν b) (1 : Matrix (Fin r) (Fin r) Ω) ∧ ∀ i, b.1 (κ i) ≤ 1 := by
  have dl := k.degreeSub.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  have hSpanTop : Submodule.span Ω (Set.range (1 : Matrix (Fin r) (Fin r) Ω)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    rw [← sum_smul_identity_row v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent Ω (1 : Matrix (Fin r) (Fin r) Ω) := by
    have e : (1 : Matrix (Fin r) (Fin r) Ω) = ⇑(Pi.basisFun Ω (Fin r)) := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [e]
    exact (Pi.basisFun Ω (Fin r)).linearIndependent
  have h1 := (dl.basis ν r (1 : Matrix (Fin r) (Fin r) Ω) (by rw [hSpanTop]; exact hν) hli).2.2.2
  have h2 := cofinite_units_of_finset (k.hMoment3 hB) (Finset.univ.image κ)
  exact cofinite_mono ((k.hMoment3 hB).both _ _ h1 h2) fun b hb =>
    ⟨hb.1, fun i => (hb.2 (κ i) (Finset.mem_image_of_mem κ (Finset.mem_univ i))).1⟩

theorem exists_pow_eq2 (hB : FunctionFieldBase L t) (π : Ω) (q : ℚ) : ∃ u : Ω, u ^ q.den = π ^ q.num.toNat := by
  have := hB.closed
  exact IsAlgClosed.exists_pow_nat_eq _ q.den_pos

theorem root_ne_zero2 {π u : Ω} {q : ℚ} (hπ : π ≠ 0) (hu : u ^ q.den = π ^ q.num.toNat) : u ≠ 0 := by
  rintro rfl
  rw [zero_pow q.den_pos.ne'] at hu
  exact pow_ne_zero _ hπ hu.symm

theorem dim_root_eq_mul {b : Valuation Ω ℝ≥0} {π u : Ω} {q : ℚ} (hq : 0 ≤ q) (hu : u ^ q.den = π ^ q.num.toNat) :
    size2 (b u) = q * size2 (b π) := by
  have h := congrArg (fun x => size2 (b x)) hu
  simp only [map_pow, neg_log_pow] at h
  have hn : ((q.num.toNat : ℕ) : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
  rw [hn] at h
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hd.ne']
  linarith

theorem valuation_bounds_of_rational_power {b : Valuation Ω ℝ≥0} {π u : Ω} {q : ℚ} (hqNonneg5 : 0 ≤ q) (hqLe11 : q ≤ 1) (hπ : π ≠ 0)
    (hu : u ^ q.den = π ^ q.num.toNat) (h : b π < 1) : b u ≤ 1 ∧ b π ≤ b u := by
  have e := dim_root_eq_mul (b := b) hqNonneg5 hu
  have hbPiPos : 0 < b π := zero_lt_iff.2 ((Valuation.ne_zero_iff b).2 hπ)
  have pu : 0 < b u := zero_lt_iff.2 ((Valuation.ne_zero_iff b).2 (root_ne_zero2 hπ hu))
  have hDimNonneg : 0 ≤ size2 (b π) := by
    rw [← neg_log_one]
    exact (neglog_le_iff one_pos hbPiPos).2 h.le
  have hqLeOne : (q : ℝ) ≤ 1 := by exact_mod_cast hqLe11
  have hqNonneg : (0 : ℝ) ≤ q := by exact_mod_cast hqNonneg5
  constructor
  · refine (neglog_le_iff one_pos pu).1 ?_
    rw [neg_log_one, e]
    exact mul_nonneg hqNonneg hDimNonneg
  · refine (neglog_le_iff pu hbPiPos).1 ?_
    rw [e]
    exact mul_le_of_le_one_left hDimNonneg hqLeOne

def twistedNorm (ν : NormalizedPlace L t → (Fin r → Ω) → ℝ≥0) (π : Ω) (u : Fin r → Ω) : NormalizedPlace L t → (Fin r → Ω) → ℝ≥0 :=
  fun b v => if b.1 π < 1 then Finset.univ.sup fun i => b.1 (u i * v i) else ν b v

theorem degreeAdjusted_of_lt {ν : NormalizedPlace L t → (Fin r → Ω) → ℝ≥0} {π : Ω} {u : Fin r → Ω} {b : NormalizedPlace L t} (h : b.1 π < 1)
    (v : Fin r → Ω) : twistedNorm ν π u b v = Finset.univ.sup fun i => b.1 (u i * v i) := by
  simp [twistedNorm, h]

theorem degreeAdjusted_of_not_lt {ν : NormalizedPlace L t → (Fin r → Ω) → ℝ≥0} {π : Ω} {u : Fin r → Ω} {b : NormalizedPlace L t} (h : ¬b.1 π < 1)
    (v : Fin r → Ω) : twistedNorm ν π u b v = ν b v := by
  simp [twistedNorm, h]

theorem adapted_diagonal_inv (b : Valuation Ω ℝ≥0) {u : Fin r → Ω} (hu : ∀ i, u i ≠ 0) :
    IsOrthonormal2 b (fun v : Fin r → Ω => Finset.univ.sup fun i => b (u i * v i)) (Matrix.diagonal fun i => (u i)⁻¹) := by
  intro a
  have e : ∑ i, a i • (Matrix.diagonal fun i => (u i)⁻¹) i = fun j => a j * (u j)⁻¹ := by
    ext j
    simp [Finset.sum_apply, Matrix.diagonal_apply]
  simp only [e]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [mul_left_comm, mul_inv_cancel₀ (hu i), mul_one]

theorem span_diagonal_inv_eq_top {u : Fin r → Ω} (hu : ∀ i, u i ≠ 0) :
    Submodule.span Ω (Set.range (Matrix.diagonal fun i => (u i)⁻¹)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have e : ∑ i, (v i * u i) • (Matrix.diagonal fun i => (u i)⁻¹) i = v := by
    ext j
    simp [Finset.sum_apply, Matrix.diagonal_apply, hu j]
  rw [← e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end LocalDataApproximation

open LocalDataApproximation

theorem base_change_step_holds : LocalDataApproximationReduction := by
  intro k hIgnore hSpec L Ω _ _ _ t hB r ν hν κ ε hκ hε
  have hMean3 := k.hMoment3 hB
  have hI := hMean3.linear2
  have hA := hMean3.both
  obtain ⟨s, hs⟩ : ∃ s : Fin r → ℝ, ∀ i, s i = flagDegreeIncrement (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i :=
    ⟨_, fun _ => rfl⟩
  have hEpsDivPos : 0 < ε / (r + 1) := by positivity
  obtain ⟨J, hIndexJ⟩ : ∃ J : ℕ, ∀ i, -s i < J := by
    refine ⟨⌈∑ i, |s i|⌉₊ + 1, fun i => ?_⟩
    have h1 : -s i ≤ ∑ j, |s j| := (neg_le_abs (s i)).trans
      (Finset.single_le_sum (f := fun j => |s j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    push_cast
    linarith [Nat.le_ceil (∑ j, |s j|)]
  choose q hqNonneg5 hqLe11 hQLower8 hQUpper using fun i => exists_rat_interpolant_le (s i) (ε / (r + 1)) J hEpsDivPos (hIndexJ i)
  obtain ⟨T, hTProp, hT⟩ := exists_finset_card_cofinite hB hMean3 (cofinite_adapted_identity_basis k hB hν κ) J
  have hPoleNe : shiftedProduct2 t T ≠ 0 := poleVanishing_ne_zero hB T
  choose u hu using fun i => exists_pow_eq2 hB (shiftedProduct2 t T) (q i)
  have hu0 : ∀ i, u i ≠ 0 := fun i => root_ne_zero2 hPoleNe (hu i)
  have hBelowOne : ∀ b : NormalizedPlace L t, b.1 (shiftedProduct2 t T) < 1 →
      (IsOrthonormal2 b.1 (ν b) (1 : Matrix (Fin r) (Fin r) Ω) ∧ ∀ i, b.1 (κ i) ≤ 1) ∧
        ∃ c ∈ T, b.1 (t - algebraMap L Ω c) < 1 ∧ b.1 (shiftedProduct2 t T) = b.1 (t - algebraMap L Ω c) := by
    intro b h
    obtain ⟨c, hc, hlt, he, -⟩ := exists_close_of_poleVanishing_lt_one b T h
    exact ⟨hT c hc b hlt, c, hc, hlt, he⟩
  have hle : twistedNorm ν (shiftedProduct2 t T) u ≤ ν := by
    intro b v
    by_cases h : b.1 (shiftedProduct2 t T) < 1
    · have hMinConj := (hBelowOne b h).1.1 v
      rw [sum_smul_identity_row] at hMinConj
      rw [degreeAdjusted_of_lt h, hMinConj]
      refine Finset.sup_mono_fun fun i _ => ?_
      rw [map_mul]
      exact mul_le_of_le_one_left (by positivity) (valuation_bounds_of_rational_power (hqNonneg5 i) (hqLe11 i) hPoleNe (hu i) h).1
    · rw [degreeAdjusted_of_not_lt h]
  have hAdjustedTop : HasGaloisOrthonormalBasis (twistedNorm ν (shiftedProduct2 t T) u) (⊤ : Submodule Ω (Fin r → Ω)) := by
    obtain ⟨hl, N, r', e, hNLevel, hERel, hae⟩ := hν
    obtain ⟨N', hNN, hA', -⟩ := hMean3.level N
      (insert (shiftedProduct2 t T) ((Finset.univ.image fun p : Fin r' × Fin r => e p.1 p.2) ∪ Finset.univ.image u))
    have fix : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (x : Ω), x ∈ N'.1 → γ x = x := fun γ x hx => γ.commutes ⟨x, hx⟩
    refine ⟨fun b => ?_, N', r', e, hNLevel, ?_, ?_⟩
    · by_cases h : b.1 (shiftedProduct2 t T) < 1
      · exact ⟨r, _, span_diagonal_inv_eq_top hu0, (adapted_diagonal_inv b.1 hu0).congr fun v _ => (degreeAdjusted_of_lt h v).symm⟩
      · exact (hl b).congr fun v _ => (degreeAdjusted_of_not_lt h v).symm
    · intro γ b b' hbEq a
      have hFixed38 : γ (shiftedProduct2 t T) = shiftedProduct2 t T := fix γ _ (hA' _ (Finset.mem_insert_self _ _))
      have hFixU : ∀ i, γ (u i) = u i := fun i => fix γ _ (hA' _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ i)))))
      have hFixE : ∀ i j, γ (e i j) = e i j := fun i j => fix γ _ (hA' _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun p : Fin r' × Fin r => e p.1 p.2)
          (Finset.mem_univ (i, j))))))
      have hb : b'.1 (shiftedProduct2 t T) = b.1 (shiftedProduct2 t T) := by rw [hbEq, hFixed38]
      by_cases h : b.1 (shiftedProduct2 t T) < 1
      · rw [degreeAdjusted_of_lt h, degreeAdjusted_of_lt (hb ▸ h)]
        refine Finset.sup_congr rfl fun i _ => ?_
        have key : γ ((∑ j, a j • e j) i) = (∑ j, γ (a j) • e j) i := by
          simp [Finset.sum_apply, map_sum, map_mul, hFixE]
        rw [hbEq, map_mul, hFixU, key]
      · rw [degreeAdjusted_of_not_lt h, degreeAdjusted_of_not_lt (by rwa [hb])]
        exact hERel (restrictAut hNN γ) b b' hbEq a
    · obtain ⟨a, ha, hp⟩ := hA _ _ hae (⟨shiftedProduct2 t T, hPoleNe, fun b hb => hb⟩ : AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => b.1 (shiftedProduct2 t T) = 1)
      refine ⟨a, ha, fun b hb => (hp b hb).1.congr fun v _ => (degreeAdjusted_of_not_lt ?_ v).symm⟩
      rw [(hp b hb).2]
      exact lt_irrefl 1
  have hAdjustedKappa : boundedByFiniteCentres (twistedNorm ν (shiftedProduct2 t T) u) κ := by
    obtain ⟨Z, hZSpec⟩ := hκ
    refine ⟨Z ∪ T, fun b => ?_⟩
    by_cases h : b.1 (shiftedProduct2 t T) < 1
    · obtain ⟨⟨-, hMinBound⟩, c, hc, -, he⟩ := hBelowOne b h
      refine ⟨c, Finset.mem_union_right _ hc, fun v hWitness => ?_⟩
      rw [degreeAdjusted_of_lt h, Finset.sup_le_iff] at hWitness
      rw [dotProduct, Finset.sum_mul]
      refine Valuation.map_sum_le _ fun i _ => ?_
      have h2 := (valuation_bounds_of_rational_power (hqNonneg5 i) (hqLe11 i) hPoleNe (hu i) h).2
      have hvAtI := hWitness i (Finset.mem_univ i)
      rw [map_mul] at hvAtI
      rw [map_mul, map_mul, ← he]
      calc b.1 (κ i) * b.1 (v i) * b.1 (shiftedProduct2 t T) ≤ 1 * b.1 (v i) * b.1 (u i) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hMinBound i) (by positivity)) h2 (by positivity) (by positivity)
        _ = b.1 (u i) * b.1 (v i) := by ring
        _ ≤ 1 := hvAtI
    · obtain ⟨c, hc, hcBound⟩ := hZSpec b
      exact ⟨c, Finset.mem_union_left _ hc, fun v hWitness => hcBound v (by rwa [degreeAdjusted_of_not_lt h] at hWitness)⟩
  obtain ⟨⟨m, hm⟩, -, hdiag⟩ := hSpec L Ω t hB r ν hν 1 (by simp)
  obtain ⟨-, hsum', hSpecTail⟩ := hSpec L Ω t hB r (twistedNorm ν (shiftedProduct2 t T) u) hAdjustedTop 1 (by simp)
  let m₀ : NormalizedPlace L t → Matrix (Fin r) (Fin r) Ω := fun b => if b.1 (shiftedProduct2 t T) < 1 then 1 else m b
  let m₁ : NormalizedPlace L t → Matrix (Fin r) (Fin r) Ω := fun b =>
    if b.1 (shiftedProduct2 t T) < 1 then Matrix.diagonal (fun i => (u i)⁻¹) else m b
  have hSplitM0 : IsLowerTriangularAdaptation ν 1 m₀ := by
    intro b
    by_cases h : b.1 (shiftedProduct2 t T) < 1
    · simp only [m₀, h, ite_true, Matrix.mul_one]
      exact ⟨fun i j hij => Matrix.one_apply_ne (ne_of_lt hij), (hBelowOne b h).1.1⟩
    · simp only [m₀, h, ite_false]
      exact hm b
  have hSplitM1 : IsLowerTriangularAdaptation (twistedNorm ν (shiftedProduct2 t T) u) 1 m₁ := by
    intro b
    by_cases h : b.1 (shiftedProduct2 t T) < 1
    · simp only [m₁, h, ite_true, Matrix.mul_one]
      exact ⟨fun i j hij => Matrix.diagonal_apply_ne _ (ne_of_lt hij),
        (adapted_diagonal_inv b.1 hu0).congr fun v _ => (degreeAdjusted_of_lt h v).symm⟩
    · simp only [m₁, h, ite_false]
      exact ⟨(hm b).1, (hm b).2.congr fun v _ => (degreeAdjusted_of_not_lt h v).symm⟩
  have hBaseProp := hIgnore.baseData15 L Ω t hB
  have hP := hMean3.product (shiftedProduct2 t T) hPoleNe
  let φ : NormalizedPlace L t → ℝ := fun b => size2 (b.1 (shiftedProduct2 t T)) - T.card * size2 (max 1 (b.1 t))
  have hPhiFinite : IsAdmissiblePlaceFunction φ := IsAdmissiblePlaceFunction.map₂ hA (fun x y => x - T.card * y) (by simp) hP.1 hBaseProp.1
  have hPhiEqJ : mean2 φ = J := by
    have hScaledFinite : IsAdmissiblePlaceFunction ((T.card : ℝ) • fun b : NormalizedPlace L t => size2 (max 1 (b.1 t))) :=
      IsAdmissiblePlaceFunction.map₂ hA (fun x _ => T.card * x) (by simp) hBaseProp.1 hBaseProp.1
    have e1 : φ = (fun b => size2 (b.1 (shiftedProduct2 t T))) - (T.card : ℝ) • (fun b : NormalizedPlace L t => size2 (max 1 (b.1 t))) := by
      funext b
      simp [φ]
    rw [e1, hI.sub2 hA hP.1 hScaledFinite, hI.smul _ _ hBaseProp.1, hP.2, hBaseProp.2.1, hTProp]
    ring
  have hDegreeShift : ∀ i, flagDegreeIncrement (Ω := Ω) (twistedNorm ν (shiftedProduct2 t T) u) (1 : Matrix (Fin r) (Fin r) Ω) i = s i + q i * J := by
    intro i
    obtain ⟨-, hs0, hm0⟩ := hdiag m₀ hSplitM0 i
    obtain ⟨-, -, hm1⟩ := hSpecTail m₁ hSplitM1 i
    have hqs : IsAdmissiblePlaceFunction ((q i : ℝ) • φ) := IsAdmissiblePlaceFunction.map₂ hA (fun x _ => q i * x) (by simp) hPhiFinite hPhiFinite
    have hEntryEq : (fun b : NormalizedPlace L t => -size2 (b.1 (m₁ b i i))) = (fun b => -size2 (b.1 (m₀ b i i))) + (q i : ℝ) • φ := by
      funext b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m₀, m₁, φ]
      rw [neglog_prod_sub_card_mul_eq b T]
      by_cases h : b.1 (shiftedProduct2 t T) < 1
      · simp only [h, ite_true, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, map_one, neg_log_one, map_inv₀, neg_log_inv,
          dim_root_eq_mul (b := b.1) (hqNonneg5 i) (hu i)]
        ring
      · simp only [h, ite_false]
        ring
    rw [← hm1, hEntryEq, hI.add _ _ hs0 hqs, hI.smul _ _ hPhiFinite, hm0, hPhiEqJ, hs]
  refine ⟨twistedNorm ν (shiftedProduct2 t T) u, hAdjustedTop, hle, hAdjustedKappa, fun i => ?_, ?_⟩
  · rw [hDegreeShift i]
    exact hQLower8 i
  · rw [← hsum']
    simp only [hDegreeShift]
    have hr : (r : ℝ) * (ε / (r + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc ∑ i, (s i + q i * J) ≤ ∑ i, (max 0 (s i) + ε / (r + 1)) :=
          Finset.sum_le_sum fun i _ => hQUpper i
      _ = ∑ i, max 0 (s i) + r * (ε / (r + 1)) := by
          rw [Finset.sum_add_distrib]
          simp
      _ ≤ ∑ i, max 0 (flagDegreeIncrement (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i) + ε := by
          simp only [hs]
          linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
