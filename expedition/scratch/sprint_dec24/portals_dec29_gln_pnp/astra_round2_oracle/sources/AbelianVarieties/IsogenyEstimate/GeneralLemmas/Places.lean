import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Core
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.AssemblyStatements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.RadicalNormSums
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightsAndPlaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace IsogenyEstimate.G.PlacesAbsoluteValues

open NumberField IsDedekindDomain WithZeroMulInt

noncomputable section

theorem toNNReal_congr_base {b b' : NNReal} (h : b = b') (hb : b ≠ 0) (hb' : b' ≠ 0)
    (m : WithZero (Multiplicative ℤ)) : toNNReal hb m = toNNReal hb' m := by
  subst h; rfl

theorem toNNReal_pow_base {b : NNReal} (hb : b ≠ 0) {f : ℕ} (hf : f ≠ 0) (hbf : b ^ f ≠ 0)
    (m : WithZero (Multiplicative ℤ)) : toNNReal hbf m = toNNReal hb m ^ f := by
  by_cases hm : m = 0
  · rw [toNNReal_pos_apply hbf hm, toNNReal_pos_apply hb hm, zero_pow hf]
  · rw [toNNReal_neg_apply hbf hm, toNNReal_neg_apply hb hm, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, mul_comm]

section AlgebraCase

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

theorem finitePlaceAbs_pow_of_liesOver (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver v.asIdeal] :
    0 < v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal ∧
    (Ideal.absNorm w.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ v.asIdeal.inertiaDeg' w.asIdeal ∧
    ∀ x : E, Core.finitePlaceAbs w (algebraMap E F x) =
      Core.finitePlaceAbs v x ^ (v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal) := by
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  have hN : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ v.asIdeal.inertiaDeg' w.asIdeal :=
    Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal v.asIdeal v.isPrime v.ne_bot
  have hf : v.asIdeal.inertiaDeg' w.asIdeal ≠ 0 := by
    intro h0
    have h1 := HeightOneSpectrum.one_lt_absNorm w
    rw [hN, h0, pow_zero] at h1
    exact lt_irrefl _ h1
  refine ⟨Nat.pos_of_ne_zero (mul_ne_zero he hf), by exact_mod_cast hN, fun x => ?_⟩
  have hNn : (Ideal.absNorm w.asIdeal : NNReal) =
      (Ideal.absNorm v.asIdeal : NNReal) ^ v.asIdeal.inertiaDeg' w.asIdeal := by
    exact_mod_cast hN
  show (NumberField.HeightOneSpectrum.adicAbv F w (algebraMap E F x)) =
    (NumberField.HeightOneSpectrum.adicAbv E v x) ^ _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, NumberField.HeightOneSpectrum.adicAbv_def,
    ← HeightOneSpectrum.valuation_liesOver F v w x, map_pow]
  have key : ∀ m : WithZero (Multiplicative ℤ), toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w) m =
      toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v) m ^ v.asIdeal.inertiaDeg' w.asIdeal := by
    intro m
    have hbf : (Ideal.absNorm v.asIdeal : NNReal) ^ v.asIdeal.inertiaDeg' w.asIdeal ≠ 0 :=
      hNn ▸ NumberField.HeightOneSpectrum.absNorm_ne_zero w
    rw [toNNReal_congr_base hNn _ hbf]
    exact toNNReal_pow_base (NumberField.HeightOneSpectrum.absNorm_ne_zero v) hf hbf m
  rw [key]
  push_cast
  rw [← pow_mul, mul_comm]

end AlgebraCase


theorem toNNReal_eq_zpow_log {b : NNReal} (hb : b ≠ 0) {x : WithZero (Multiplicative ℤ)}
    (hx : x ≠ 0) : toNNReal hb x = b ^ WithZero.log x := by
  rw [toNNReal_neg_apply hb hx]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rfl

open Classical in
def ordFun {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    WithTop ℤ :=
  if x = 0 then ⊤ else ((-WithZero.log (v x) : ℤ) : WithTop ℤ)

theorem ordFun_of_ne {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K}
    (hx : x ≠ 0) : ordFun v x = ((-WithZero.log (v x) : ℤ) : WithTop ℤ) := by
  simp [ordFun, hx]

theorem ordFun_eq_top {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K}
    (hx : x = 0) : ordFun v x = ⊤ := by
  simp [ordFun, hx]

def ordAdd {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) :
    AddValuation K (WithTop ℤ) :=
  AddValuation.of (ordFun v) (ordFun_eq_top v rfl) (by simp [ordFun])
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp [ordFun_eq_top]
      by_cases hy : y = 0
      · subst hy; simp [ordFun_eq_top]
      by_cases hxy : x + y = 0
      · rw [ordFun_eq_top v hxy]; exact le_top
      have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
      have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
      have hvxy : v (x + y) ≠ 0 := (Valuation.ne_zero_iff v).mpr hxy
      rw [ordFun_of_ne v hx, ordFun_of_ne v hy, ordFun_of_ne v hxy]
      have hm := v.map_add x y
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h] at hm
        have h1 : WithZero.log (v (x + y)) ≤ WithZero.log (v y) := (WithZero.log_le_log hvxy hvy).mpr hm
        exact min_le_of_right_le (WithTop.coe_le_coe.mpr (neg_le_neg h1))
      · rw [max_eq_left h] at hm
        have h1 : WithZero.log (v (x + y)) ≤ WithZero.log (v x) := (WithZero.log_le_log hvxy hvx).mpr hm
        exact min_le_of_left_le (WithTop.coe_le_coe.mpr (neg_le_neg h1)))
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp [ordFun_eq_top]
      by_cases hy : y = 0
      · subst hy; simp [ordFun_eq_top]
      have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      rw [ordFun_of_ne v hx, ordFun_of_ne v hy, ordFun_of_ne v hxy, v.map_mul,
        WithZero.log_mul ((Valuation.ne_zero_iff v).mpr hx) ((Valuation.ne_zero_iff v).mpr hy),
        neg_add, WithTop.coe_add])

theorem ordAdd_apply {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    ordAdd v x = ordFun v x := rfl

section AlgebraCase2

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

theorem finitePlaceAbs_lt_one_iff_mem (v : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) :
    Core.finitePlaceAbs v (algebraMap (𝓞 E) E r) < 1 ↔ r ∈ v.asIdeal := by
  show (NumberField.HeightOneSpectrum.adicAbv E v) _ < 1 ↔ _
  unfold NumberField.HeightOneSpectrum.adicAbv
  exact HeightOneSpectrum.adicAbv_coe_lt_one_iff (K := E) v
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) r

theorem liesOver_of_finitePlaceAbs (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F)) (c : ℕ)
    (hc : 0 < c) (h : ∀ x : E, Core.finitePlaceAbs w (algebraMap E F x) = Core.finitePlaceAbs v x ^ c) :
    w.asIdeal.LiesOver v.asIdeal := by
  constructor
  ext r
  show r ∈ v.asIdeal ↔ algebraMap (𝓞 E) (𝓞 F) r ∈ w.asIdeal
  rw [← finitePlaceAbs_lt_one_iff_mem v r, ← finitePlaceAbs_lt_one_iff_mem w, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 E) E F, h]
  exact (pow_lt_one_iff_of_nonneg (by positivity) hc.ne').symm

theorem finitePlaceAbs_eq_zpow_ord (v : HeightOneSpectrum (𝓞 E)) (x : E) (k : ℤ)
    (hk : ordAdd (v.valuation E) x = (k : WithTop ℤ)) :
    Core.finitePlaceAbs v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := by
  by_cases hx : x = 0
  · rw [ordAdd_apply, show ordFun (v.valuation E) x = ⊤ from if_pos hx] at hk
    exact absurd hk.symm WithTop.coe_ne_top
  rw [ordAdd_apply, ordFun_of_ne _ hx, WithTop.coe_inj] at hk
  have hvx : v.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  show (NumberField.HeightOneSpectrum.adicAbv E v x) = _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, toNNReal_eq_zpow_log _ hvx, ← hk, neg_neg,
    NNReal.coe_zpow]
  rfl

end AlgebraCase2

end

end IsogenyEstimate.G.PlacesAbsoluteValues

namespace IsogenyEstimate.G

open NumberField IsDedekindDomain

theorem PlaceDown_holds : PlaceDown := by
  intro E F _ _ _ _ φ w
  letI : Algebra E F := φ.toAlgebra
  haveI := w.isPrime
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  let w0 : HeightOneSpectrum (𝓞 E) :=
    { asIdeal := w.asIdeal.under (𝓞 E)
      isPrime := Ideal.comap_isPrime _ _
      ne_bot := Ideal.comap_ne_bot_of_integral_mem hy0 hy (Algebra.IsIntegral.isIntegral y) }
  haveI : w.asIdeal.LiesOver w0.asIdeal := Ideal.over_under w.asIdeal
  obtain ⟨hc, -, hx⟩ := PlacesAbsoluteValues.finitePlaceAbs_pow_of_liesOver w0 w
  exact ⟨w0, _, hc, hx⟩

theorem PlaceUp_holds : PlaceUp := by
  intro E F _ _ _ _ φ v
  letI : Algebra E F := φ.toAlgebra
  haveI := v.isMaximal
  obtain ⟨Q, hQ, hlies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
  let w : HeightOneSpectrum (𝓞 F) := ⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  haveI : w.asIdeal.LiesOver v.asIdeal := hlies
  obtain ⟨hc, -, hx⟩ := PlacesAbsoluteValues.finitePlaceAbs_pow_of_liesOver v w
  exact ⟨w, _, hc, hx⟩

theorem PlaceOrd_holds : PlaceOrd := by
  intro E F _ _ _ _ φ v w c hc h
  letI : Algebra E F := φ.toAlgebra
  haveI : w.asIdeal.LiesOver v.asIdeal := PlacesAbsoluteValues.liesOver_of_finitePlaceAbs v w c hc h
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  refine ⟨PlacesAbsoluteValues.ordAdd (v.valuation E), PlacesAbsoluteValues.ordAdd (w.valuation F),
    v.asIdeal.ramificationIdx' w.asIdeal, Nat.pos_of_ne_zero he, fun x => ?_,
    PlacesAbsoluteValues.finitePlaceAbs_eq_zpow_ord v, PlacesAbsoluteValues.finitePlaceAbs_eq_zpow_ord w⟩
  rw [PlacesAbsoluteValues.ordAdd_apply, PlacesAbsoluteValues.ordAdd_apply]
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, PlacesAbsoluteValues.ordFun_eq_top _ rfl, PlacesAbsoluteValues.ordFun_eq_top _ rfl]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero he
    rw [hn, succ_nsmul, WithTop.add_top]
  have hφx : φ x ≠ 0 := (map_ne_zero φ).mpr hx
  rw [PlacesAbsoluteValues.ordFun_of_ne _ hx, PlacesAbsoluteValues.ordFun_of_ne _ hφx]
  change _ = _ • (((-WithZero.log (v.valuation E x) : ℤ)) : WithTop ℤ)
  rw [show φ x = algebraMap E F x from rfl, ← HeightOneSpectrum.valuation_liesOver F v w x,
    WithZero.log_pow, ← WithTop.coe_nsmul, smul_neg]

end IsogenyEstimate.G

namespace IsogenyEstimate.G

open NumberField IsDedekindDomain

theorem radicalFieldExtensionLe_holds : RadicalFieldExtensionLe := by
  classical
  intro E F _ _ _ _ φ t ht0 ht1
  have hφt0 : φ t ≠ 0 := (map_ne_zero φ).mpr ht0
  have hφt1 : φ t ≠ 1 := fun h => ht1 (φ.injective (h.trans (map_one φ).symm))
  obtain ⟨-, SE, hSE, hE⟩ := RadSum_holds E t ht0 ht1
  obtain ⟨-, SF, hSF, hF⟩ := RadSum_holds F (φ t) hφt0 hφt1
  have hdE : (Module.finrank ℚ E : ℝ) ≠ 0 := by
    have := (Module.finrank_pos : 0 < Module.finrank ℚ E); positivity
  have hdF : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    have := (Module.finrank_pos : 0 < Module.finrank ℚ F); positivity
  rw [hE, hF, mul_div_cancel₀ _ hdE, mul_div_cancel₀ _ hdF]
  letI : Algebra E F := φ.toAlgebra
  have hup : ∀ v : HeightOneSpectrum (𝓞 E), ∃ w : HeightOneSpectrum (𝓞 F),
      w.asIdeal.LiesOver v.asIdeal := by
    intro v
    haveI := v.isMaximal
    obtain ⟨Q, hQ, hlies⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
    exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, hlies⟩
  choose up hup using hup
  have inj : Function.Injective up := by
    intro v v' hvv
    have h1 := (hup v).over
    have h2 := (hup v').over
    rw [hvv] at h1
    exact HeightOneSpectrum.ext (h1.trans h2.symm)
  have hN1 : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)),
      (1 : ℝ) ≤ (Ideal.absNorm u.asIdeal : ℝ) := fun u => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm u).le
  have habs1 : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)) (x : K),
      u.valuation K x = 1 ↔ Core.finitePlaceAbs u x = 1 := fun u x => ((finitePlaceAbsFacts_holds _ u).1 x).symm
  calc ∑ v ∈ SE, Real.log (Ideal.absNorm v.asIdeal : ℝ)
      ≤ ∑ v ∈ SE, Real.log (Ideal.absNorm (up v).asIdeal : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        haveI := hup v
        obtain ⟨hc, hNN, -⟩ := PlacesAbsoluteValues.finitePlaceAbs_pow_of_liesOver v (up v)
        have hf : v.asIdeal.inertiaDeg' (up v).asIdeal ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hc; exact lt_irrefl _ hc
        rw [hNN]
        exact Real.log_le_log (by linarith [hN1 v]) (le_self_pow₀ (hN1 v) hf)
    _ = ∑ w ∈ SE.image up, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ h => inj h)]
    _ ≤ ∑ w ∈ SF, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro w hw
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
          haveI := hup v
          obtain ⟨hc, -, hx⟩ := PlacesAbsoluteValues.finitePlaceAbs_pow_of_liesOver v (up v)
          have hbad := (hSE v).mp hv
          refine (hSF (up v)).mpr ?_
          have key : ∀ x : E, (up v).valuation F (φ x) ≠ 1 ↔ v.valuation E x ≠ 1 := by
            intro x
            rw [Ne, Ne, habs1, habs1, show φ x = algebraMap E F x from rfl, hx,
              pow_eq_one_iff_of_nonneg (by positivity) hc.ne']
          rw [show (1 : F) - φ t = φ (1 - t) by rw [map_sub, map_one], key, key]
          exact hbad
        · intro w _ _
          exact Real.log_nonneg (hN1 w)

end IsogenyEstimate.G
