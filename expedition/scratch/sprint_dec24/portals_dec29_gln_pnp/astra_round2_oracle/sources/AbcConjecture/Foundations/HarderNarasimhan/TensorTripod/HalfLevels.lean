module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Flat
public import AbcConjecture.Foundations.Preliminaries.Filtrations.StepwiseInequalities

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.JetTheory.TensorTripod
open HCone Fil
variable {L : Type*} [RkLat L]

def coin (c : ℝ) : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))

theorem coin_apply (c : ℝ) (s : Set ℝ) : coin c s = (s.indicator 1 c + s.indicator 1 (-c)) / 2 := by
  simp [coin, ENNReal.div_eq_inv_mul, mul_add]

instance (c : ℝ) : IsProbabilityMeasure (coin c) :=
  ⟨by rw [coin_apply, indicator_univ, Pi.one_apply, Pi.one_apply, one_add_one_eq_two,
    ENNReal.div_self (by simp) (by simp)]⟩

theorem coin_Ici (c a : ℝ) :
    (coin c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  rw [Measure.real, coin_apply]
  by_cases h : a ≤ c <;> by_cases h' : a ≤ -c <;> simp [h, h', one_add_one_eq_two, ENNReal.div_self]

def half (S : L) : Fil L := (ind S).addConst (-(1 / 2))

theorem half_step (S : L) (a : ℝ) : (half S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [half, addConst_step, ind_step]
  congr 1
  · exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  · congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩

theorem within_half (S : L) : Within (half S) (1 / 2) where
  low a ha := by rw [half_step, ite_eq_left ha]
  high a ha := by rw [half_step, ite_eq_right (by linarith), ite_eq_right ha.not_ge]

theorem inner_half (z : Fil L) (S : L) : ip z (half S) = ip z (ind S) - z.mean / 2 := by
  rw [half, inner_addConst_right]; ring

theorem keepsSub_half {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    KeepsSub (half S) (half T) U := by
  rw [KeepsSub, inner_half, inner_half, inner_indicator_indicator₂, inner_indicator_indicator₂, mean_ind, hS, hT]; ring

variable (hm : mass L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem mean_half : (half S).mean = 0 := by rw [half, mean_addConst, mean_ind, hm, hS]; ring

theorem inner_half_half (hT : val T = 1 / 2) : ip (half S) (half T) = val (S ⊓ T) - 1 / 4 := by
  rw [inner_half, mean_half hm hS, coneInner_comm, inner_half, inner_indicator_indicator₂, mean_ind, hT, inf_comm]; ring

theorem nrm_half : nrm (half S) = 1 / 2 := by
  refine (sq_eq_sq₀ (nrm_nonneg _) (by norm_num)).1 ?_
  rw [← coneInner_self, inner_half_half hm hS hS, inf_idem, hS]; norm_num

theorem opp_half (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : Opp (half S) (half T) :=
  box_eq_zero_of_ip_le (by rw [nrm_half hm hS, nrm_half hm hT])
    (by rw [inner_half_half hm hS hT, h, RkLat.val_bot, nrm_half hm hS]; norm_num)

theorem law_half : (half S).law = coin (1 / 2) :=
  law_unique _ fun a => by
    rw [coin_Ici, half_step]
    by_cases h : a ≤ -(1 / 2)
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by linarith), ← mass, hm]; norm_num
    · by_cases h' : a ≤ 1 / 2 <;> simp only [h, h', ite_true, ite_false, hS, RkLat.val_bot] <;> norm_num

omit hm hS

theorem law_smul_coin {x : Fil L} {r : ℝ} (hx : x.law = coin r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).law = coin (c * r) :=
  law_unique _ fun a => by
    have pos : (0 : ℝ) < c := by positivity
    simp only [smul_step hc, ← law_Ici, hx, coin_Ici, div_le_iff₀' pos, mul_neg]

theorem Within.box {x y : Fil L} {R R' : ℝ} (hx : Within x R) (hy : Within y R') : Within (x ⊞₂ y) (R + R') where
  low a ha := top_unique <| by
    refine le_trans ?_ ((x ⊞₂ y).anti (ha.trans_eq (neg_add R R')))
    simpa [hx.low _ le_rfl, hy.low _ le_rfl] using inf_le_box_step x y (-R) (-R')
  high a ha := bot_unique <| by
    refine (box_step_le (z := const (R + R')) (fun b c => ?_) a).trans (const_step_of_lt ha).le
    by_cases hb : R < b
    · simp [hx.high b hb]
    by_cases hc : R' < c
    · simp [hy.high c hc]
    rw [const_step_of_le (by linarith)]
    exact le_top

theorem Within.mapVal {L' : Type*} [RkLat L'] (f : L →o L') (hv) (ht) {x : Fil L} {R : ℝ} (hx : Within x R) :
    Within (mapVal f hv ht x) R where
  low a ha := by rw [mapVal_step, hx.low a ha, ht]
  high a ha := by rw [mapVal_step, hx.high a ha, map_bot_of_val f hv]

theorem law_Ico (x : Fil L) {a b : ℝ} (h : a ≤ b) : x.law.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, law_Ici, law_Ici]
end AbcFoundations.JetTheory.TensorTripod
