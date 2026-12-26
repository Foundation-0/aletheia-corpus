/- Reading edition
Rounds a bounded profile up to the next scaled power of p, then shows a vector orthogonal
to second frame coordinates yields class words and forces the associated defect quantity
to vanish.
-/

module

public import P.PrimeCoordinates.P.ProfileMixingAndUniformBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.PrimeWeights
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair
section CharP2
variable {p : ℕ} [Fact p.Prime]
theorem geometricCeil_bounds_strict {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) :
    t ≤ GaloisWeightFamily.geometricCeil p t μ ∧ GaloisWeightFamily.geometricCeil p t μ < p * t := by
  have hq : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have e := Real.rpow_logb (by linarith) hq.ne' (div_pos ht hμ)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hq.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hq (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_intCast, e] at h₁
  rw [Real.rpow_intCast, Real.rpow_add_one (by linarith), e] at h₂
  simp only [GaloisWeightFamily.geometricCeil, ht.ne', ↓reduceIte]
  have h₃ : μ * ((t / μ) * p) = p * t := by field_simp
  exact ⟨(div_le_iff₀' hμ).1 h₁, by nlinarith⟩
theorem roundedProfile_coe (γ : GaloisWeightFamily (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.roundedProfile.1 μ : ℝ) = GaloisWeightFamily.geometricCeil p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  unfold GaloisWeightFamily.geometricCeil; split_ifs
  exacts [le_rfl, mul_nonneg (by linarith [hμ.1]) (zpow_nonneg (Nat.cast_nonneg _) _)]
theorem roundedProfile_isRounded (γ : GaloisWeightFamily (p := p)) : IsRoundedProfile γ.roundedProfile := fun μ hμ => by
  have h := roundedProfile_coe γ hμ
  unfold GaloisWeightFamily.geometricCeil at h; split_ifs at h
  exacts [.inl (by exact_mod_cast h), .inr ⟨_, h⟩]
theorem f_box_h_scale_eq_principal (γ : GaloisWeightFamily (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.roundedProfile.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.roundedProfile.1 μ := by
  rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, smul_apply3, NNReal.coe_mul, NNReal.coe_mul,
    roundedProfile_coe γ hμ, NNReal.coe_natCast]
  rcases (γ.1 μ).coe_nonneg.eq_or_lt with h0 | h0
  · simp [← h0, GaloisWeightFamily.geometricCeil]
  · have h := geometricCeil_bounds_strict (p := p) h0 (one_pos.trans_le hμ.1)
    exact ⟨by linarith, mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg p)⟩
end CharP2
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X : EquivariantFiltrationPair a} {B : ProfileRealization X}
theorem ae_strict_between_const {l : ℝ≥0} (hl : IsRegularRoundingLevel p B.m l) : ∀ᵐ μ ∂B.m,
    (GaloisWeightFamily.const (p := p) l).roundedProfile.1 μ < ((GaloisWeightFamily.const (p := p) l).smul p).1 μ ∧
      ((GaloisWeightFamily.const (p := p) l).smul p).1 μ < p * (GaloisWeightFamily.const (p := p) l).roundedProfile.1 μ := by
  filter_upwards [ae_mem_Ico B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ hNonzero
  have h := geometricCeil_bounds_strict (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have hne' : GaloisWeightFamily.geometricCeil p l μ ≠ l := hNonzero
  rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe, smul_apply3, NNReal.coe_mul, NNReal.coe_mul,
    roundedProfile_coe _ hμ, NNReal.coe_natCast]
  exact ⟨h.2, mul_lt_mul_of_pos_left (h.1.lt_of_ne hne'.symm)
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)⟩
def transportTranslate (a : GroupAction2 (finitaryGL p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.toFiltration3 (transportElement s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem gram_symmetric_translate (W : EquivariantFiltrationPair a) (s) : pairing2 (transportTranslate a z₀ s) (W.F (projectiveVector s)) = pairing2 z₀ (W.f 0) ∧
    pairing2 (transportTranslate a z₀ s) (W.F (exists_rel_prime_companion s)) = pairing2 z₀ (W.f 1) ∧
      pairing2 (transportTranslate a z₀ s) (W.H (projectiveForm2 s)) = pairing2 z₀ (W.h 1) := by
  have hF : ∀ i, W.F ((transportElement s).1 (e p i)) = a.toFiltration3 (transportElement s) (W.f i) := fun i =>
    (W.F_equivariant2 _ _ (e_ne_zero2 i)).symm
  have hH : W.H (projectiveForm2 s) = a.toFiltration3 (transportElement s) (W.h 1) := by
    rw [W.H_equivariant _ _ (admissible_coordForm 1), ← transport_dual s]
  simp only [transportTranslate, ← transport_e0 s, ← transport_e1 s, hF, hH, GroupAction2.toFiltration3, gram_mapFiltration, and_self]
def OffCoordinateLift (B : ProfileRealization X) (z₀ : M.F) : Prop :=
  ∀ δ, pairing2 z₀ ((B.weight3 δ).f 1) = 0 ∧ pairing2 z₀ ((B.weight3 δ).h 1) = 0
theorem OffCoordinateLift.to_classWord (h : OffCoordinateLift B z₀) : AdmissibleFamily B (transportTranslate a z₀) := fun δ s =>
  ⟨(gram_symmetric_translate _ s).2.1.trans (h δ).1, (gram_symmetric_translate _ s).2.2.trans (h δ).2⟩
theorem OffCoordinateLift.defect_init_eq (h : OffCoordinateLift B z₀) (c ψ) : defect2 (transportTranslate a z₀) c (SumProductState.init (oppositePairs_opposite B)) ψ =
    (p + 1) * (pairing2 z₀ ((B.weight3 ψ).f 0) - pairing4 (B.weight3 ψ) (B.weight3 c)) := by
  have hs : ∀ s, pairing2 ((SumProductState.init (oppositePairs_opposite B)).d.toFiltration3 (transportTranslate a z₀ s))
      ((SumProductState.init (oppositePairs_opposite B)).d.toFiltration3 (B.weight3 ψ).V) = pairing2 z₀ ((B.weight3 ψ).f 0) := fun s =>
    (h.to_classWord.vectorJet_gram_V_and_orthogonal _ ψ s).trans (gram_symmetric_translate _ s).1
  rw [defect2, totalVGram, Finset.sum_congr rfl fun s _ => hs s, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_prime_projective_line, mul_sub]
theorem mix_bound_symmetric (c) : profileDefect B (transportTranslate a z₀) c =
    ((p + 1) ^ 2 * norm2 z₀ ^ 2 - projectiveStarNorm (transportTranslate a z₀) ^ 2) / 2 - p * norm2 ((B.weight3 c).f 0) ^ 2 := by
  rw [profileDefect, Finset.sum_congr rfl fun s _ => by rw [transportTranslate, GroupAction2.toFiltration3, norm_mapFiltration], Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_prime_projective_line]
  ring
variable [IsAlgClosed K] (hM : M.mass2 = 1) (h : OffCoordinateLift B z₀)
include hM h
theorem OffCoordinateLift.scaled_defect_le (γ : GaloisWeightFamily (p := p)) : p * ((p + 1) * (pairing2 z₀ ((B.weight3 γ).f 0) -
    pairing4 (B.weight3 γ) (B.weight3 γ.roundedProfile))) ≤ profileDefect B (transportTranslate a z₀) γ.roundedProfile := by
  have hb := uniform_bound_of_between hM h.to_classWord (roundedProfile_isRounded γ) (ψ := γ.smul p) (fun μ hμ => f_box_h_scale_eq_principal γ μ hμ)
    (SumProductState.init (oppositePairs_opposite B))
  rwa [defect_smul, h.defect_init_eq, NNReal.coe_natCast] at hb
variable {l : ℝ≥0} (hl : IsRegularRoundingLevel p B.m l) {E : ℝ}
  (hE : E ≤ pairing2 z₀ ((B.weight3 (.const l)).f 0) - pairing4 (B.weight3 (.const l)) (B.weight3 (GaloisWeightFamily.const l).roundedProfile))
  (hcap : profileDefect B (transportTranslate a z₀) (GaloisWeightFamily.const l).roundedProfile ≤ p * ((p + 1) * E))
include hl hE hcap
omit hE in
private theorem OffCoordinateLift.exists_pos_epsilon_lt_mul {η : ℝ} (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ε < p * l ∧ ∀ ψ : GaloisWeightFamily (p := p),
    (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - p * l| ≤ ε) → UniformCoordinateBounds B (transportTranslate a z₀) (GaloisWeightFamily.const l).roundedProfile ψ
      (p * ((p + 1) * E) + η * ε) := by
  have hSmulAux := uniform_bound_of_strict_between hM h.to_classWord (roundedProfile_isRounded _) (otherProfile := (GaloisWeightFamily.const l).smul p)
    (fun μ hμ => f_box_h_scale_eq_principal _ μ hμ) (ae_strict_between_const hl) hη
  obtain ⟨ε, hε, hε₀⟩ := (hSmulAux.and (Ioo_mem_nhdsGT (show (0 : ℝ) < p * l by
    have := (Fact.out : p.Prime).pos; have := hl.1; positivity))).exists
  exact ⟨ε, hε₀.1, hε₀.2, fun ψ hψ σ => ((hε ψ fun μ hμ => by
    rw [smul_apply3, NNReal.coe_mul, NNReal.coe_natCast]; exact hψ μ hμ) σ).trans (by linarith)⟩
private theorem OffCoordinateLift.error_eq_zero : E = 0 := by
  by_contra hENonneg
  have hLPos : (0 : ℝ) < l := hl.1
  have hA : 0 < (p + 1) * |E| := by have := abs_pos.2 hENonneg; positivity
  obtain ⟨ε, hε, hεp, hb⟩ := h.exists_pos_epsilon_lt_mul hM hl hcap (η := (p + 1) * |E| / (2 * l)) (by positivity)
  set τ : ℝ≥0 := ⟨ε / l, by positivity⟩
  have hτ : (τ : ℝ) * l = ε := div_mul_cancel₀ _ hLPos.ne'
  have hTauLeP : τ ≤ p := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact (div_le_iff₀ hLPos).2 hεp.le
  have key : ∀ s : ℝ≥0, |(s : ℝ) - p| ≤ τ →
      s * ((p + 1) * E) ≤ p * ((p + 1) * E) + (p + 1) * |E| * τ / 2 :=
    fun s hs => by
    have h₁ := hb ((GaloisWeightFamily.const l).smul s) (fun μ _ => by
      simp only [smul_apply3, NNReal.coe_mul]
      change |(s : ℝ) * l - p * l| ≤ ε
      rw [← hτ, show (s : ℝ) * l - p * l = (s - p) * l by ring, abs_mul, abs_of_pos hLPos]
      exact mul_le_mul_of_nonneg_right hs hLPos.le) (SumProductState.init (oppositePairs_opposite B))
    rw [defect_smul, h.defect_init_eq, ← hτ] at h₁
    have e : (p + 1) * |E| / (2 * l) * (τ * l) = (p + 1) * |E| * τ / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ p + 1))
      s.coe_nonneg]
  have h₁ := key (p + τ) (by simp)
  have h₂ := key (p - τ) (by rw [NNReal.coe_sub hTauLeP]; simp)
  rw [NNReal.coe_sub hTauLeP] at h₂
  push_cast at h₁ h₂
  have h₃ := mul_pos hA (show (0 : ℝ) < τ from div_pos hε hLPos)
  rcases abs_cases E with ⟨hAbsE, -⟩ | ⟨hAbsE, -⟩ <;> rw [hAbsE] at h₁ h₂ h₃ <;> nlinarith
theorem OffCoordinateLift.excess_nonpos : E ≤ 0 := (h.error_eq_zero hM hl hE hcap).le
theorem OffCoordinateLift.defect_rounded_nonneg :
    0 ≤ defect2 (transportTranslate a z₀) (GaloisWeightFamily.const l).roundedProfile (SumProductState.init (oppositePairs_opposite B)) (GaloisWeightFamily.const l).roundedProfile := by
  set c := (GaloisWeightFamily.const (p := p) l).roundedProfile
  set N := defect2 (transportTranslate a z₀) c (SumProductState.init (oppositePairs_opposite B)) c
  by_contra! hN
  have hPLPos : (0 : ℝ) < p * l := by have := (Fact.out : p.Prime).pos; have := hl.1; positivity
  obtain ⟨ε, hε, hεp, hb⟩ := h.exists_pos_epsilon_lt_mul hM hl hcap (η := -N / (2 * (p * l)))
    (by have := neg_pos.2 hN; positivity)
  set τ : ℝ≥0 := ⟨ε / (p * l), by positivity⟩
  have hτ : (τ : ℝ) * (p * l) = ε := div_mul_cancel₀ _ hPLPos.ne'
  have hcle : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ : ℝ) ≤ p * l := fun μ hμ => by
    have h₁ := NNReal.coe_le_coe.2 (f_box_h_scale_eq_principal (GaloisWeightFamily.const l) μ hμ).1
    rwa [smul_apply3, NNReal.coe_mul, NNReal.coe_natCast] at h₁
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul τ).1 μ ≤ ((GaloisWeightFamily.const (p := p) l).smul p).1 μ :=
    fun μ hμ => by
    have h₁ : (τ : ℝ) * c.1 μ ≤ p * l := by
      nlinarith [mul_le_mul_of_nonneg_left (hcle μ hμ) τ.coe_nonneg]
    rwa [← NNReal.coe_le_coe, smul_apply3, smul_apply3, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_natCast]
  have hs := sum_certificate_of_pointwise_add B (otherProfile := ((GaloisWeightFamily.const l).smul p).weightTruncatedSub (c.smul τ)) (ψ₁ := c.smul τ)
    (ψ := (GaloisWeightFamily.const l).smul p) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm
  have h₁ := (hb (((GaloisWeightFamily.const l).smul p).weightTruncatedSub (c.smul τ)) fun μ hμ => by
    rw [sub_apply2, NNReal.coe_sub (hle μ hμ), smul_apply3, smul_apply3, NNReal.coe_mul,
      NNReal.coe_mul, NNReal.coe_natCast]
    change |(p : ℝ) * l - τ * c.1 μ - p * l| ≤ ε
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity), ← hτ]
    exact mul_le_mul_of_nonneg_left (hcle μ hμ) τ.coe_nonneg).add_le_two_pow hs
    (SumProductState.init (oppositePairs_opposite B))
  rw [defect_smul, defect_smul, h.defect_init_eq c (GaloisWeightFamily.const l), NNReal.coe_natCast, ← hτ] at h₁
  change _ ≤ _ + _ + τ * N at h₁
  have e : -N / (2 * (p * l)) * (τ * (p * l)) = -N * τ / 2 := by
    rw [div_mul_eq_mul_div, show -N * (τ * (p * l)) = -N * τ * (p * l) by ring,
      mul_div_mul_right _ _ hPLPos.ne']
  nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ p + 1))
    (Nat.cast_nonneg (α := ℝ) p), mul_pos (neg_pos.2 hN) (show (0 : ℝ) < τ from div_pos hε hPLPos)]
theorem OffCoordinateLift.norm_sq_le_and_excess_eq_zero : norm2 ((B.weight3 (GaloisWeightFamily.const l).roundedProfile).f 0) ^ 2 ≤
    pairing2 z₀ ((B.weight3 (GaloisWeightFamily.const l).roundedProfile).f 0) ∧ E = 0 := by
  have hN := h.defect_rounded_nonneg hM hl hE hcap
  rw [h.defect_init_eq, pairing4, inner_self] at hN
  exact ⟨by nlinarith [show (0 : ℝ) < p + 1 by positivity], h.error_eq_zero hM hl hE hcap⟩
end AuxiliaryTheory.PrimeCoordinates.PrimeWeights
