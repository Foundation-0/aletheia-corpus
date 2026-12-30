import Mathlib
import ZilberPink.Modular.ConvergentSeries.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.B.WeightedPowerSeries

open scoped NNReal ENNReal Topology
open Filter ZilberPinkModular.B

noncomputable section

theorem wt_ne_top {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) : wt ρ α ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem wt_ne_zero {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (hρ : PositiveRadii ρ) (α : σ →₀ ℕ) :
    wt ρ α ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hρ i).ne')

theorem wt_zero {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : wt ρ 0 = 1 := by
  simp [wt]

theorem wt_add {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) :
    wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp [wt, pow_add, Finset.prod_mul_distrib]

theorem wt_mono {σ : Type} [Fintype σ] (ρ ρ' : σ → ℝ≥0) (h : ∀ i, ρ i ≤ ρ' i) (α : σ →₀ ℕ) :
    wt ρ α ≤ wt ρ' α :=
  Finset.prod_le_prod' fun i _ => pow_le_pow_left' (ENNReal.coe_le_coe.mpr (h i)) _

theorem nnnorm_tsum_le_tsum_ennreal {ι : Type} (g : ι → ℂ) :
    (‖∑' i, g i‖₊ : ℝ≥0∞) ≤ ∑' i, (‖g i‖₊ : ℝ≥0∞) := by
  by_cases h : Summable (fun i => ‖g i‖₊)
  · rw [← ENNReal.coe_tsum h]
    exact ENNReal.coe_le_coe.mpr (nnnorm_tsum_le h)
  · have h2 : ∑' i, (‖g i‖₊ : ℝ≥0∞) = ⊤ := by
      by_contra h'
      exact h (ENNReal.tsum_coe_ne_top_iff_summable.mp h')
    rw [h2]
    exact le_top

theorem ennreal_cauchy {A : Type} [AddCommMonoid A] [Finset.HasAntidiagonal A] (F G : A → ℝ≥0∞) :
    (∑' a, F a) * (∑' b, G b) = ∑' n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p.1 * G p.2 := by
  calc (∑' a, F a) * (∑' b, G b) = ∑' a, ∑' b, F a * G b := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun a => ENNReal.tsum_mul_left.symm
    _ = ∑' p : A × A, F p.1 * G p.2 := (ENNReal.tsum_prod (f := fun a b => F a * G b)).symm
    _ = ∑' x : (Σ n : A, Finset.HasAntidiagonal.antidiagonal n), F (x.2 : A × A).1 * G (x.2 : A × A).2 :=
        (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
          (fun p : A × A => F p.1 * G p.2)).symm
    _ = ∑' n, ∑' p : Finset.HasAntidiagonal.antidiagonal n, F (p : A × A).1 * G (p : A × A).2 :=
        ENNReal.tsum_sigma'
          (fun x : (Σ n : A, Finset.HasAntidiagonal.antidiagonal n) => F (x.2 : A × A).1 * G (x.2 : A × A).2)
    _ = _ := tsum_congr fun n =>
        Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal n) (fun p : A × A => F p.1 * G p.2)

theorem B1a_holds : ZilberPinkModular.B.B1a := by
  intro σ _ ρ f g c
  refine ⟨?_, ?_, ?_⟩
  · unfold wnorm
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun α => ?_
    rw [← add_mul, map_add]
    gcongr
    rw [← ENNReal.coe_add]
    exact ENNReal.coe_le_coe.mpr (nnnorm_add_le _ _)
  · unfold wnorm
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun α => ?_
    rw [MvPowerSeries.coeff_smul, nnnorm_mul, ENNReal.coe_mul, mul_assoc]
  · classical
    unfold wnorm
    rw [tsum_eq_single 0]
    · simp [MvPowerSeries.coeff_one, wt_zero]
    · intro α hα
      simp [MvPowerSeries.coeff_one, hα]

theorem B1b_holds : ZilberPinkModular.B.B1b := by
  intro σ _ ρ f g
  classical
  unfold wnorm
  rw [ennreal_cauchy]
  refine ENNReal.tsum_le_tsum fun α => ?_
  rw [MvPowerSeries.coeff_mul]
  calc (‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g‖₊ :
          ℝ≥0∞) * wt ρ α
      ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
          (‖MvPowerSeries.coeff p.1 f‖₊ : ℝ≥0∞) * ‖MvPowerSeries.coeff p.2 g‖₊) * wt ρ α := by
        gcongr
        refine le_trans (ENNReal.coe_le_coe.mpr (nnnorm_sum_le _ _)) ?_
        rw [ENNReal.ofNNReal_finsetSum]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [nnnorm_mul, ENNReal.coe_mul]
    _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [← hp, wt_add]
        ring

theorem B1c_holds : ZilberPinkModular.B.B1c := by
  intro σ _ ρ ρ' h f
  refine ENNReal.tsum_le_tsum fun α => ?_
  gcongr
  exact wt_mono ρ ρ' h α

theorem B1d_holds : ZilberPinkModular.B.B1d := by
  intro σ _ ρ hρ F hF
  have hα : ∀ α, Summable (fun k => ‖MvPowerSeries.coeff α (F k)‖₊) := by
    intro α
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    intro htop
    have h1 : ∑' k, (‖MvPowerSeries.coeff α (F k)‖₊ : ℝ≥0∞) * wt ρ α ≤ ∑' k, wnorm ρ (F k) :=
      ENNReal.tsum_le_tsum fun k =>
        ENNReal.le_tsum (f := fun β => (‖MvPowerSeries.coeff β (F k)‖₊ : ℝ≥0∞) * wt ρ β) α
    rw [ENNReal.tsum_mul_right, htop, ENNReal.top_mul (wt_ne_zero ρ hρ α)] at h1
    exact absurd (lt_of_le_of_lt h1 hF) (lt_irrefl _)
  refine ⟨fun α => ∑' k, MvPowerSeries.coeff α (F k), fun α => ?_, ?_⟩
  · exact (Summable.of_nnnorm (hα α)).hasSum
  · unfold wnorm
    calc _ ≤ ∑' α, ∑' k, (‖MvPowerSeries.coeff α (F k)‖₊ : ℝ≥0∞) * wt ρ α := by
          refine ENNReal.tsum_le_tsum fun α => ?_
          rw [ENNReal.tsum_mul_right]
          gcongr
          exact nnnorm_tsum_le_tsum_ennreal (fun k => MvPowerSeries.coeff α (F k))
      _ = _ := ENNReal.tsum_comm

theorem norm_pow_le_of {A : Type} [NormedRing A] (h1 : ‖(1 : A)‖ ≤ 1) (a : A) (n : ℕ) :
    ‖a ^ n‖ ≤ ‖a‖ ^ n := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem norm_prod_le_of {A : Type} [NormedCommRing A] (h1 : ‖(1 : A)‖ ≤ 1) {ι : Type}
    (s : Finset ι) (a : ι → A) : ‖∏ i ∈ s, a i‖ ≤ ∏ i ∈ s, ‖a i‖ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using h1
  · intro i s hi ih
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

theorem monoidMonomial_add {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A) (a b : σ →₀ ℕ) :
    monoidMonomial x (a + b) = monoidMonomial x a * monoidMonomial x b := by
  simp [monoidMonomial, pow_add, Finset.prod_mul_distrib]

theorem norm_monoidMonomial_le_weight {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] (h1 : ‖(1 : A)‖ ≤ 1)
    (ρ : σ → ℝ≥0) (y : σ → A) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (α : σ →₀ ℕ) :
    ‖monoidMonomial y α‖ ≤ (wt ρ α).toReal := by
  unfold monoidMonomial wt
  rw [ENNReal.toReal_prod]
  refine le_trans (norm_prod_le_of h1 _ _)
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_)
  rw [ENNReal.toReal_pow, ENNReal.coe_toReal]
  exact le_trans (norm_pow_le_of h1 _ _) (pow_le_pow_left₀ (norm_nonneg _) (hy i) _)

theorem term_bound {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (ρ : σ → ℝ≥0) (y : σ → A) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ))
    (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    ‖MvPowerSeries.coeff α f • monoidMonomial y α‖ ≤
      ((‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm]
  exact le_trans (norm_smul_le _ _)
    (mul_le_mul_of_nonneg_left (norm_monoidMonomial_le_weight h1 ρ y hy α) (norm_nonneg _))

theorem summable_norm_terms {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A]
    [NormedAlgebra ℂ A] (h1 : ‖(1 : A)‖ ≤ 1) (ρ : σ → ℝ≥0) (y : σ → A)
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (f : MvPowerSeries σ ℂ) (hf : f ∈ Bρ ρ) :
    Summable (fun α => ‖MvPowerSeries.coeff α f • monoidMonomial y α‖) := by
  have hf' : wnorm ρ f < ⊤ := hf
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound h1 ρ y hy f)
    (ENNReal.summable_toReal (ne_of_lt hf'))

theorem B2a_holds : ZilberPinkModular.B.B2a := by
  intro σ _ A _ _ _ h1 ρ y hy f hf g hg
  classical
  have hf' : wnorm ρ f < ⊤ := hf
  have hnf := summable_norm_terms h1 ρ y hy f hf
  have hng := summable_norm_terms h1 ρ y hy g hg
  have hsf := hnf.of_norm
  have hsg := hng.of_norm
  refine ⟨hsf.hasSum, ?_, ?_, ?_, ?_, ?_⟩
  · refine tsum_of_norm_bounded ?_ (term_bound h1 ρ y hy f)
    unfold wnorm
    rw [ENNReal.tsum_toReal_eq (fun α => ENNReal.mul_ne_top ENNReal.coe_ne_top (wt_ne_top ρ α))]
    exact (ENNReal.summable_toReal (ne_of_lt hf')).hasSum
  · unfold evA
    rw [← hsf.tsum_add hsg]
    exact tsum_congr fun α => by rw [map_add, add_smul]
  · have hfg := summable_mul_of_summable_norm hnf hng
    unfold evA
    rw [hsf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsg hfg]
    refine tsum_congr fun α => ?_
    rw [MvPowerSeries.coeff_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [smul_mul_smul_comm, ← monoidMonomial_add, hp]
  · unfold evA
    rw [tsum_eq_single 0]
    · simp [MvPowerSeries.coeff_one, monoidMonomial]
    · intro α hα
      simp [MvPowerSeries.coeff_one, hα]
  · intro c
    unfold evA
    rw [← hsf.tsum_const_smul c]
    exact tsum_congr fun α => by rw [MvPowerSeries.coeff_smul, mul_smul]


def cnt {σ : Type} (z : Σ n : ℕ, (Fin n → σ)) : σ →₀ ℕ := ∑ k, Finsupp.single (z.2 k) 1

theorem monomial_cnt_eq_prod {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A)
    (z : Σ n : ℕ, (Fin n → σ)) : monoidMonomial x (cnt z) = ∏ k, x (z.2 k) := by
  classical
  unfold monoidMonomial cnt
  have h : ∀ i, x i ^ (∑ k, Finsupp.single (z.2 k) 1) i =
      ∏ k, x i ^ (Finsupp.single (z.2 k) 1 i) := by
    intro i
    rw [Finsupp.finsetSum_apply, Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [Finsupp.single_apply, pow_ite]

theorem wt_cnt_const {σ : Type} [Fintype σ] (s : ℝ≥0) (z : Σ n : ℕ, (Fin n → σ)) :
    wt (fun _ => s) (cnt z) = (s : ℝ≥0∞) ^ z.1 := by
  have h : wt (fun _ => s) (cnt z) = monoidMonomial (fun _ : σ => (s : ℝ≥0∞)) (cnt z) := rfl
  rw [h, monomial_cnt_eq_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem cnt_append {σ : Type} {n m : ℕ} (u : Fin n → σ) (v : Fin m → σ) :
    cnt ⟨n + m, Fin.append u v⟩ = cnt ⟨n, u⟩ + cnt ⟨m, v⟩ := by
  simp [cnt, Fin.sum_univ_add]

theorem exists_word {σ : Type} (α : σ →₀ ℕ) : ∃ z : (Σ n : ℕ, (Fin n → σ)), cnt z = α := by
  refine Finsupp.induction α ⟨⟨0, Fin.elim0⟩, by simp [cnt]⟩ ?_
  intro a b f _ _ ih
  obtain ⟨⟨m, v⟩, hv⟩ := ih
  refine ⟨⟨b + m, Fin.append (fun _ : Fin b => a) v⟩, ?_⟩
  rw [cnt_append, hv]
  congr 1
  simp [cnt]

def representingWord {σ : Type} (α : σ →₀ ℕ) : Σ n : ℕ, (Fin n → σ) := Classical.choose (exists_word α)

theorem count_representingWord {σ : Type} (α : σ →₀ ℕ) : cnt (representingWord α) = α :=
  Classical.choose_spec (exists_word α)

open Classical in
def cRep {σ : Type} (f : MvPowerSeries σ ℂ) (z : Σ n : ℕ, (Fin n → σ)) : ℂ :=
  if z = representingWord (cnt z) then MvPowerSeries.coeff (cnt z) f else 0

theorem cRep_ne {σ : Type} (f : MvPowerSeries σ ℂ) (z : Σ n : ℕ, (Fin n → σ))
    (hz : z ≠ representingWord (cnt z)) : cRep f z = 0 := by
  unfold cRep
  exact if_neg hz

theorem cRep_rep {σ : Type} (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    cRep f (representingWord α) = MvPowerSeries.coeff α f := by
  unfold cRep
  rw [count_representingWord, if_pos rfl]

theorem fiber_single {σ : Type} {M : Type} [AddCommMonoid M] [TopologicalSpace M]
    (G : (Σ n : ℕ, (Fin n → σ)) → M) (r : (σ →₀ ℕ) → (Σ n : ℕ, (Fin n → σ)))
    (hr : ∀ α, cnt (r α) = α) (hG : ∀ z, z ≠ r (cnt z) → G z = 0) (α : σ →₀ ℕ) :
    ∑' b : ↥(cnt ⁻¹' ({α} : Set (σ →₀ ℕ))), G b = G (r α) := by
  rw [tsum_eq_single (⟨r α, hr α⟩ : ↥(cnt ⁻¹' ({α} : Set (σ →₀ ℕ))))]
  intro b hb
  apply hG
  intro h
  apply hb
  have hb' : cnt (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
  apply Subtype.ext
  rw [h, hb']

theorem ennreal_fiber {σ : Type} (G : (Σ n : ℕ, (Fin n → σ)) → ℝ≥0∞) :
    ∑' z, G z = ∑' α : σ →₀ ℕ, ∑' b : ↥(cnt ⁻¹' ({α} : Set (σ →₀ ℕ))), G b := by
  calc ∑' z, G z = ∑' y : (Σ α : σ →₀ ℕ, ↥(cnt ⁻¹' ({α} : Set (σ →₀ ℕ)))),
        G (Equiv.sigmaPreimageEquiv cnt y) := ((Equiv.sigmaPreimageEquiv cnt).tsum_eq G).symm
    _ = _ := ENNReal.tsum_sigma' _

theorem ennreal_ne_top_iff {ι : Type} (g : ι → ℂ) (s : ℝ≥0) (d : ι → ℕ) :
    ∑' i, (‖g i‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ d i ≠ ⊤ ↔ Summable (fun i => ‖g i‖ * (s : ℝ) ^ d i) := by
  have h1 : (fun i => (‖g i‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ d i) =
      fun i => ((‖g i‖₊ * s ^ d i : ℝ≥0) : ℝ≥0∞) := by
    funext i
    simp
  have h2 : (fun i => ‖g i‖ * (s : ℝ) ^ d i) = fun i => ((‖g i‖₊ * s ^ d i : ℝ≥0) : ℝ) := by
    funext i
    simp
  rw [h1, h2, ENNReal.tsum_coe_ne_top_iff_summable, NNReal.summable_coe]

theorem chain {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (s : ℝ≥0)
    (hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1))
    (x : σ → ℂ) (hx : ∀ i, ‖x i‖ ≤ (s : ℝ)) :
    ∑' α : σ →₀ ℕ, (∑' b : ↥(cnt ⁻¹' ({α} : Set (σ →₀ ℕ))), c b) • monoidMonomial x α
      = ∑' n : ℕ, ∑ w : Fin n → σ, c ⟨n, w⟩ * ∏ k, x (w k) := by
  have hF : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => c z * ∏ k, x (z.2 k)) := by
    refine Summable.of_norm_bounded hc fun z => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∏ k, ‖x (z.2 k)‖ ≤ ∏ _k : Fin z.1, (s : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hx _
      _ = (s : ℝ) ^ z.1 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ∑' α : σ →₀ ℕ, (∑' b : ↥(cnt ⁻¹' ({α} : Set (σ →₀ ℕ))), c b) • monoidMonomial x α
      = ∑' α : σ →₀ ℕ, ∑' b : ↥(cnt ⁻¹' ({α} : Set (σ →₀ ℕ))),
          c b * ∏ k, x ((b : Σ n : ℕ, (Fin n → σ)).2 k) := by
    refine tsum_congr fun α => ?_
    rw [smul_eq_mul, ← tsum_mul_right]
    refine tsum_congr fun b => ?_
    have hb : cnt (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
    rw [← monomial_cnt_eq_prod x (b : Σ n : ℕ, (Fin n → σ)), hb]
  rw [h1]
  calc _ = ∑' z : (Σ n : ℕ, (Fin n → σ)), c z * ∏ k, x (z.2 k) :=
        (hF.hasSum.tsum_fiberwise cnt).tsum_eq
    _ = _ := by
        rw [hF.tsum_sigma]
        exact tsum_congr fun n => tsum_fintype _

theorem expand {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ) (x : σ → ℂ) :
    q (fun _ => x) = ∑ w : Fin n → σ, q (fun k => Pi.single (w k) 1) * ∏ k, x (w k) := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : σ → ℂ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

def Mw {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun k => ContinuousLinearMap.proj (w k))

theorem wordMultilinear_apply {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) (m : Fin n → σ → ℂ) :
    Mw w m = ∏ k, m k (w k) := by
  simp [Mw, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

theorem norm_wordMultilinear_le_one {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) : ‖Mw w‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_
  rw [wordMultilinear_apply, norm_prod, one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => norm_le_pi_norm (m k) (w k)

def wordMultilinearSeries {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) :
    FormalMultilinearSeries ℂ (σ → ℂ) ℂ :=
  fun n => ∑ w : Fin n → σ, c ⟨n, w⟩ • Mw w

theorem pser_apply_diagonal_eq_sum {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (n : ℕ)
    (x : σ → ℂ) : wordMultilinearSeries c n (fun _ => x) = ∑ w : Fin n → σ, c ⟨n, w⟩ * ∏ k, x (w k) := by
  simp [wordMultilinearSeries, wordMultilinear_apply]

theorem norm_pser_le_sum_norm {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (n : ℕ) :
    ‖wordMultilinearSeries c n‖ ≤ ∑ w : Fin n → σ, ‖c ⟨n, w⟩‖ := by
  unfold wordMultilinearSeries
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun w _ => ?_)
  refine le_trans (norm_smul_le _ _) ?_
  simpa using mul_le_mul_of_nonneg_left (norm_wordMultilinear_le_one w) (norm_nonneg (c ⟨n, w⟩))

theorem le_radius_pser_of_summable {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (s : ℝ≥0)
    (hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1)) :
    (s : ℝ≥0∞) ≤ (wordMultilinearSeries c).radius := by
  refine (wordMultilinearSeries c).le_radius_of_summable ?_
  have h2 : Summable (fun n : ℕ => ∑ w : Fin n → σ, ‖c ⟨n, w⟩‖ * (s : ℝ) ^ n) :=
    hc.sigma.congr fun n => tsum_fintype _
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _)) (fun n => ?_) h2
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (norm_pser_le_sum_norm c n) (pow_nonneg (NNReal.coe_nonneg s) _)

theorem norm_coef_le {σ : Type} [Fintype σ] [DecidableEq σ]
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (z : Σ n : ℕ, (Fin n → σ)) :
    ‖p z.1 (fun k => Pi.single (z.2 k) 1)‖ ≤ ‖p z.1‖ := by
  refine le_trans ((p z.1).le_opNorm _) ?_
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => ?_) (norm_nonneg _)) (mul_one _)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases h : j = z.2 k <;> simp [h]

theorem exists_small {r : ℝ≥0∞} (hr : 0 < r) (N : ℕ) :
    ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) < r ∧ (((N : ℝ≥0) * s : ℝ≥0) : ℝ≥0∞) < r := by
  have hpos : 0 < r / ((N : ℝ≥0∞) + 1) := ENNReal.div_pos_iff.mpr ⟨hr.ne', by simp⟩
  obtain ⟨s, hs0, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hs' : (s : ℝ≥0∞) * ((N : ℝ≥0∞) + 1) < r := by
    rwa [ENNReal.lt_div_iff_mul_lt (by simp) (by simp)] at hs
  refine ⟨s, by exact_mod_cast hs0, lt_of_le_of_lt ?_ hs', lt_of_le_of_lt ?_ hs'⟩
  · exact le_mul_of_one_le_right zero_le le_add_self
  · push_cast
    rw [mul_comm]
    gcongr
    exact le_self_add

theorem B2'_holds : ZilberPinkModular.B.B2' := by
  intro σ _ Φ
  classical
  constructor
  · rintro ⟨p, r, hp⟩
    obtain ⟨s, hs0, hsr, hNs⟩ := exists_small hp.r_pos (Fintype.card σ)
    let c : (Σ n : ℕ, (Fin n → σ)) → ℂ := fun z => p z.1 (fun k => Pi.single (z.2 k) 1)
    have hsumP := p.summable_norm_mul_pow (lt_of_lt_of_le hNs hp.r_le)
    have hP : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖p z.1‖ * (s : ℝ) ^ z.1) := by
      refine (summable_sigma_of_nonneg
        (fun z => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _))).2
        ⟨fun n => Summable.of_finite, ?_⟩
      refine hsumP.congr fun n => ?_
      rw [tsum_fintype]
      show ‖p n‖ * (((Fintype.card σ : ℝ≥0) * s : ℝ≥0) : ℝ) ^ n =
        ∑ _w : Fin n → σ, ‖p n‖ * (s : ℝ) ^ n
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1) :=
      Summable.of_nonneg_of_le
        (fun z => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _))
        (fun z => mul_le_mul_of_nonneg_right (norm_coef_le p z)
          (pow_nonneg (NNReal.coe_nonneg s) _)) hP
    refine ⟨fun α => ∑' b : ↥(cnt ⁻¹' ({α} : Set (σ →₀ ℕ))), c b,
      ⟨fun _ => s, fun _ => hs0, ?_⟩, ?_⟩
    · refine lt_of_le_of_lt ?_
        (lt_top_iff_ne_top.2 ((ennreal_ne_top_iff c s (fun z => z.1)).2 hc))
      rw [ennreal_fiber]
      unfold wnorm
      refine ENNReal.tsum_le_tsum fun α => ?_
      calc (‖MvPowerSeries.coeff α
              (fun α => ∑' b : ↥(cnt ⁻¹' ({α} : Set (σ →₀ ℕ))), c b : MvPowerSeries σ ℂ)‖₊ :
              ℝ≥0∞) * wt (fun _ => s) α
          ≤ (∑' b : ↥(cnt ⁻¹' ({α} : Set (σ →₀ ℕ))), (‖c b‖₊ : ℝ≥0∞)) * wt (fun _ => s) α := by
            gcongr
            exact nnnorm_tsum_le_tsum_ennreal (fun b : ↥(cnt ⁻¹' ({α} : Set (σ →₀ ℕ))) => c b)
        _ = _ := by
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun b => ?_
            have hb : cnt (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
            have h2 := wt_cnt_const (σ := σ) s (b : Σ n : ℕ, (Fin n → σ))
            rw [hb] at h2
            rw [h2]
    · filter_upwards [Metric.ball_mem_nhds (0 : σ → ℂ) (NNReal.coe_pos.2 hs0)] with x hx
      have hx' : ‖x‖ < (s : ℝ) := mem_ball_zero_iff.mp hx
      have hxi : ∀ i, ‖x i‖ ≤ (s : ℝ) := fun i => le_trans (norm_le_pi_norm x i) hx'.le
      have hxn : (‖x‖₊ : ℝ≥0∞) < r := by
        refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) hsr
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact hx'.le
      have hxr := (mem_eball_zero_iff (a := x) (r := r)).2 hxn
      have h := (hp.hasSum hxr).tsum_eq
      rw [zero_add] at h
      rw [← h]
      symm
      refine (chain c s hc x hxi).trans ?_
      exact tsum_congr fun n => (expand (p n) x).symm
  · rintro ⟨f, ⟨ρ, hρ, hfin⟩, hΦ⟩
    obtain ⟨s, hs0, hsρ⟩ : ∃ s : ℝ≥0, 0 < s ∧ ∀ i, s ≤ ρ i := by
      rcases isEmpty_or_nonempty σ with hσ | hσ
      · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
      · exact ⟨Finset.univ.inf' Finset.univ_nonempty ρ,
          (Finset.lt_inf'_iff _).2 fun i _ => hρ i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    have hE : ∑' z, (‖cRep f z‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ z.1 ≤ wnorm ρ f := by
      rw [ennreal_fiber]
      unfold wnorm
      refine ENNReal.tsum_le_tsum fun α => ?_
      calc ∑' b : ↥(cnt ⁻¹' ({α} : Set (σ →₀ ℕ))),
            (‖cRep f b‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ (b : Σ n : ℕ, (Fin n → σ)).1
          = ∑' b : ↥(cnt ⁻¹' ({α} : Set (σ →₀ ℕ))),
              (‖cRep f b‖₊ : ℝ≥0∞) * wt (fun _ => s) α := by
            refine tsum_congr fun b => ?_
            have hb : cnt (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
            have h2 := wt_cnt_const (σ := σ) s (b : Σ n : ℕ, (Fin n → σ))
            rw [hb] at h2
            rw [h2]
        _ = (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt (fun _ => s) α := by
            rw [ENNReal.tsum_mul_right,
              fiber_single (fun z => (‖cRep f z‖₊ : ℝ≥0∞)) representingWord count_representingWord
                (fun z hz => by simp [cRep_ne f z hz]) α]
            simp only [cRep_rep]
        _ ≤ _ := by
            gcongr
            exact wt_mono _ _ hsρ α
    have hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖cRep f z‖ * (s : ℝ) ^ z.1) :=
      (ennreal_ne_top_iff (cRep f) s (fun z => z.1)).1 (ne_top_of_le_ne_top hfin.ne hE)
    have hpos : 0 < (wordMultilinearSeries (cRep f)).radius :=
      lt_of_lt_of_le (ENNReal.coe_pos.2 hs0) (le_radius_pser_of_summable (cRep f) s hc)
    have han := ((wordMultilinearSeries (cRep f)).hasFPowerSeriesOnBall hpos).analyticAt
    refine han.congr ?_
    refine EventuallyEq.trans ?_ hΦ.symm
    filter_upwards [Metric.ball_mem_nhds (0 : σ → ℂ) (NNReal.coe_pos.2 hs0)] with x hx
    have hxi : ∀ i, ‖x i‖ ≤ (s : ℝ) := fun i =>
      le_trans (norm_le_pi_norm x i) (mem_ball_zero_iff.mp hx).le
    symm
    have hcoef : ∀ α, MvPowerSeries.coeff α f =
        ∑' b : ↥(cnt ⁻¹' ({α} : Set (σ →₀ ℕ))), cRep f b := fun α => by
      rw [fiber_single (cRep f) representingWord count_representingWord (cRep_ne f) α, cRep_rep]
    calc ev f x = ∑' α : σ →₀ ℕ,
          (∑' b : ↥(cnt ⁻¹' ({α} : Set (σ →₀ ℕ))), cRep f b) • monoidMonomial x α := by
          unfold ev evA
          exact tsum_congr fun α => by rw [hcoef α]
      _ = _ := chain (cRep f) s hc x hxi
      _ = (wordMultilinearSeries (cRep f)).sum x := tsum_congr fun n => (pser_apply_diagonal_eq_sum (cRep f) n x).symm

def eU : ℕ ≃ (Unit →₀ ℕ) where
  toFun n := Finsupp.single () n
  invFun α := α ()
  left_inv n := by simp
  right_inv α := Finsupp.ext fun u => by
    cases u
    simp

theorem ev_line (f : MvPowerSeries Unit ℂ) (t : ℂ) :
    ev f (fun _ => t) = ∑' n : ℕ, MvPowerSeries.coeff (Finsupp.single () n) f * t ^ n := by
  unfold ev evA
  rw [← eU.tsum_eq]
  refine tsum_congr fun n => ?_
  show MvPowerSeries.coeff (Finsupp.single () n) f • monoidMonomial (fun _ => t) (Finsupp.single () n) = _
  simp [monoidMonomial]

theorem hasFPowerSeriesAt_ev_line (f : MvPowerSeries Unit ℂ) (hf : f ∈ ConvergentSeries Unit) :
    HasFPowerSeriesAt (fun t : ℂ => ev f (fun _ => t))
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)) 0 := by
  obtain ⟨ρ, hρ, hfin⟩ := hf
  have hsum : Summable (fun n : ℕ =>
      ‖MvPowerSeries.coeff (Finsupp.single () n) f‖ * ((ρ ()) : ℝ) ^ n) := by
    refine (ennreal_ne_top_iff (fun n : ℕ => MvPowerSeries.coeff (Finsupp.single () n) f) (ρ ())
      (fun n => n)).mp ?_
    refine ne_of_eq_of_ne ?_ hfin.ne
    unfold wnorm
    rw [← eU.tsum_eq]
    refine tsum_congr fun n => ?_
    show _ = (‖MvPowerSeries.coeff (Finsupp.single () n) f‖₊ : ℝ≥0∞) * wt ρ (Finsupp.single () n)
    simp [wt]
  have hrad : ((ρ ()) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ
      (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).radius := by
    refine FormalMultilinearSeries.le_radius_of_summable _ ?_
    simpa [FormalMultilinearSeries.ofScalars_norm] using hsum
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ
      (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.2 (hρ ())) hrad
  have h := ((FormalMultilinearSeries.ofScalars ℂ
    (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).hasFPowerSeriesOnBall
      hpos).hasFPowerSeriesAt
  refine h.congr (Eventually.of_forall fun t => ?_)
  show (FormalMultilinearSeries.ofScalars ℂ
    (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).sum t = ev f (fun _ => t)
  rw [ev_line]
  unfold FormalMultilinearSeries.sum
  refine tsum_congr fun n => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

theorem convergentSeriesIdentity_holds : ZilberPinkModular.B.ConvergentSeriesIdentity := by
  intro f hf g hg hfg
  have hL : Tendsto (fun t : ℂ => (fun _ : Unit => t)) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℂ => (fun _ : Unit => t)) :=
      continuous_pi fun _ => continuous_id
    exact hcont.tendsto 0
  have h1 := hasFPowerSeriesAt_ev_line f hf
  have h2 := hasFPowerSeriesAt_ev_line g hg
  have h1' := h1.congr (hfg.comp_tendsto hL)
  have heq := h1'.eq_formalMultilinearSeries h2
  refine MvPowerSeries.ext fun α => ?_
  have hα : α = Finsupp.single () (α ()) := Finsupp.ext fun u => by
    cases u
    simp
  have h3 := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p (α ()) (fun _ => 1)) heq
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at h3
  rw [hα]
  exact h3

end

end ZilberPinkModular.B.WeightedPowerSeries
