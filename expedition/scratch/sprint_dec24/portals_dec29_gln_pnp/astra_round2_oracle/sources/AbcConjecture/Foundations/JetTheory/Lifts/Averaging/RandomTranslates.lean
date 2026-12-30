module

public import AbcConjecture.Foundations.JetTheory.Lifts.RationalFiltrations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Lift
open HCone Hadamard

def stabOn {Γ : Type} (Z : NameSampleSpace → Γ) (I : Finset Name) : Subgroup Ren where
  carrier := {g | variableMap₂ g Z = Z ∧ Renaming g.1 I}
  mul_mem' hg hh := ⟨varMove_eq_iff_mem_stabilizer.2 (mul_mem (varMove_eq_iff_mem_stabilizer.1 hg.1) (varMove_eq_iff_mem_stabilizer.1 hh.1)), hg.2.mul hh.2⟩
  one_mem' := ⟨rfl, Renaming.one I⟩
  inv_mem' hg := ⟨varMove_eq_iff_mem_stabilizer.2 (inv_mem (varMove_eq_iff_mem_stabilizer.1 hg.1)), hg.2.inv⟩

theorem finite_stabOn {Γ : Type} (Z : NameSampleSpace → Γ) (I : Finset Name) : Finite (stabOn Z I) :=
  haveI := finite_symOn I
  Finite.of_injective (fun g : stabOn Z I => (⟨g.1.1, g.2.2⟩ : symOn I)) fun _ _ h =>
    Subtype.ext (Subtype.ext (Subtype.mk.inj h))

section Cone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] [MulAction Ren X] [IsIsometricSMul Ren X]
  [SMulCommClass Ren ℝ≥0 X]

abbrev prS (S : Subgroup Ren) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u

theorem cconv_fixed (S : Subgroup Ren) : IsClosedConvexNonempty {y : X | ∀ g ∈ S, g • y = y} :=
  (cone_fixed (S : Set Ren)).1.cconv (cone_fixed (S : Set Ren)).2
theorem lipschitz_dist_subgroupProj_le (S : Subgroup Ren) (u u' : X) : dist (prS S u) (prS S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (proj_lip (cconv_fixed S)).dist_le_mul u u'

theorem ev_stabOn {Γ : Type} {Z : NameSampleSpace → Γ} (hZ : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (prS (stabOn Z I) u) (prZ Z u) ≤ ε := by
  obtain ⟨I, -, hI⟩ := exists_finite_stab hZ u hε ∅
  filter_upwards [eventually_ge_atTop I] with I' hI'
  have e : {y : X | ∀ g ∈ stabOn Z I', g • y = y} = {y | ∀ g : Ren, variableMap₂ g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun _ => ⟨fun h g h₁ h₂ => h g ⟨h₁, h₂⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [prS, e]
  exact hI I' hI'

def translates {S : Subgroup Ren} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

theorem expect_mean (S : Subgroup Ren) [Fintype S] {u : X} {R : ℝ} (hu : nrm u ≤ R) {N : ℕ} (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (sN (translates θ u) N) (prS S u) ^ 2) ≤ R ^ 2 / N := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine (mean_group S u hN).trans ?_
  gcongr
  exact nrm_nonneg u
end Cone

variable {A : Arith} {d : Degree A} {C : ℝ} {C₀ : ℕ}

theorem reduction_translates (P) {S : Subgroup Ren} {N : ℕ} (θ : Fin N → S) (v : A.M.F) (i : ℕ) :
    A.reduceFiltration P (translates θ v i) = translates θ (A.reduceFiltration P v) i := by
  unfold translates
  split_ifs
  exacts [reduction_smul P _ v, rfl]

private theorem three_mul_div_le {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have hl0 : 0 < l := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring

theorem op_mean (hA : HeightLaws d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in adm, ∀ (S : Subgroup Ren) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (prS S v) ≤ 2 * s.ti c ∧
      Most (2 * s.ti c) fun p : PrimeWindow₂ C₀ s.J => dist (A.reduceFiltration p.1 w) (prS S (A.reduceFiltration p.1 v)) ≤ 2 * s.ti c := by
  obtain ⟨C', hC'⟩ := exists_isRat_near_boxMean hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', ev_lam_ge 3, eventually_error_pos_antitone] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B hv hR hB
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have hv0 : nrm v ≤ R := (hv.range.nrm_le A.mass).1
  have small := three_mul_div_le hl ((nrm_nonneg v).trans hv0) hR low
  have τ1 : s.ti c ≤ 1 := by simpa [Sc.ti] using anti (Nat.zero_le c)
  have τle : s.ti (5 * c + 2) ≤ s.ti c := anti (by omega)
  obtain ⟨θ, hθ, hθP⟩ := Most.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (sN (translates θ v) N) (prS S v) ^ 2)
    (fun θ p => dist (sN (translates θ (A.reduceFiltration p.1 v)) N) (prS S (A.reduceFiltration p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (expect_mean S hv0 hN) (pos c)
    (Most.of_forall le_rfl fun p => expect_mean S ((mean_reduction_and_norm_reduction p.1 v).2.trans_le hv0) hN)
  have rat : ∀ i < N, IsRat d (translates θ v i) R B := fun i hi => by
    rw [translates, dite_eq_left hi]
    exact hv.g hA _
  obtain ⟨w, hw, near, nearP⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (nearP.and hθP).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (sN (translates θ v) N) (prS S v) ≤ s.ti c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) τ1).trans small))
    linarith [dist_triangle w (sN (translates θ v) N) (prS S v)]
  · simp only [reduction_translates] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.reduceFiltration p.1 w) (sN (translates θ (A.reduceFiltration p.1 v)) N) (prS S (A.reduceFiltration p.1 v))]

end AbcFoundations.JetTheory.Lift
