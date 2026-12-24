/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

import OAI.NumberTheory.BSD.RADCOM.ST.ScoutDensity
import OAI.NumberTheory.BSD.RADCOM.ST.PNT
public import OAI.NumberTheory.RankCircuits.LT.Outer.Reply
public import OAI.NumberTheory.RankCircuits.XL.Seed.Palette
import OAI.NumberTheory.BSD.RADCOM.ST.Rankin.Euler

@[expose] public noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter Set Topology
open OAI.NumberTheory.BSD.RADCOM
open scoped Classical

private lemma forbidden {w : Primes → ℝ} {d : ℝ}
    (hd : 1 < d) (hw : LogDensity (fun p => w p * pWeight p) d)
    {t : Primes → ℂ} {S : Set Primes} (cof : S ∈ cofinite)
    (band : ST.Rankin.Band (fun p => ‖t p‖ ^ 2 / p.val) S)
    (ev : ∀ᶠ q in cofinite, w q ≤ ‖t q‖ ^ 2) : False := by
  obtain ⟨c,hc,hd'⟩ := exists_between hd
  have ht := (hw.tendsto_Ioo zero_le_one).comp tendsto_natCast_atTop_atTop
  rw [sub_zero, one_mul] at ht
  apply ST.Rankin.no_excess (fun p => by dsimp; positivity) band c hc
  filter_upwards [ht.eventually (lt_mem_nhds hd'),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_logWindow (s := Ioo 0 1) bddBelow_Ioo (ev.and (eventually_mem_set.mpr cof)))]
    with n le good
  refine ⟨logWindow n (Ioo 0 1),fun p hp => (good p hp).2,?_,le.le.trans ?_⟩
  · intro p hp
    obtain ⟨hl,hu⟩ := (mem_logWindow bddAbove_Ioo).mp hp
    exact ⟨sub_pos.mp hl, (sub_lt_iff_lt_add'.mp hu)⟩
  refine Finset.sum_le_sum fun p hp => ?_
  refine (mul_le_mul_of_nonneg_right (good p hp).1 (pWeight_pos p).le).trans_eq ?_
  rw [pWeight,← mul_div_assoc, mul_comm _ (logPrime p),mul_div_assoc]

private lemma splits [Scout] {G : Type} [Group G] [Fintype G] (r : GQ →* G)
    (lc : IsLocallyConstant r) (surj : Function.Surjective r) (ne : r conjInf ≠ 1) :
    LogDensity (fun p => (if r (fr p) = 1 then 1 else 0) * pWeight p) (Fintype.card G : ℝ)⁻¹ := by
  have score := Scout.score r lc surj 1 (fun x => by
    rintro ⟨k,h⟩
    dsimp only at h
    rw [one_zpow, eq_comm, mul_assoc, inv_mul_eq_one, eq_comm (a := x), mul_eq_right] at h
    exact ne h)
  have h := (Chebot.of_score (r ∘ fr) 1 score).const_mul (Fintype.card G : ℝ)⁻¹
  rw [mul_one] at h
  refine h.congr (Eventually.of_forall fun p => ?_)
  have e (x : G) : x⁻¹ * r (fr p) * x = 1 ↔ r (fr p) = 1 := by
    rw [mul_assoc, inv_mul_eq_one, eq_comm (a := x), mul_eq_right]
  simp only [Chebot.hits, Function.comp_apply, e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (show (Fintype.card G : ℝ) ≠ 0 by positivity)]
  split <;> simp

private lemma outside [Scout] :
    LogDensity (fun p => (if fr p ∈ inside then 0 else 2) * pWeight p) 1 := by
  have surj : Function.Surjective (cycl₁ trio) := by
    intro a
    obtain ⟨g,_,e⟩ := cycl₁_onto_inertia trio a
    exact ⟨_,e⟩
  have d := splits (cycl₁ trio)
    ((IsLocallyConstant.iff_continuous _).mpr (continuous_cycl₁ trio)) surj conj_out
  have h := (logDensity_pWeight.const_mul 2).add (d.const_mul (-2))
  rw [ZMod.card_units_eq_totient,Nat.totient_prime trio.prop, show trio.val - 1 = 2 by decide] at h
  norm_num at h
  refine h.congr (Eventually.of_forall fun p => ?_)
  by_cases m : fr p ∈ inside
  · simp [m, show cycl₁ trio (fr p) = 1 from m]
  · simp [m, show cycl₁ trio (fr p) ≠ 1 from m]

namespace Oct

variable (o : Oct) [Scout]

private lemma split_density : ∃ d : ℝ, 0 < d ∧
    LogDensity (fun p => (if o.ρ (fr p) = 1 then 1 else 0) * pWeight p) d := by
  let := Fintype.ofFinite o.ρ.range
  let r := o.ρ.rangeRestrict
  have lc : IsLocallyConstant r :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun g =>
      ((IsLocallyConstant.iff_eventually_eq _).mp o.local_rho g).mono fun _ e => Subtype.ext e
  have id := splits r lc o.ρ.rangeRestrict_surjective
    (fun e => conj_out (o.quats_inside (o.scalar_mem (Or.inl (congrArg Subtype.val e)))))
  refine ⟨_, by positivity, id.congr (Eventually.of_forall fun p => ?_)⟩
  have e : r (fr p) = 1 ↔ o.ρ (fr p) = 1 := Subtype.ext_iff
  simp only [e]


/-- A trivial central character forces a second moment larger than one.
The primes outside the index-two subgroup already contribute one, and
the completely split primes make a positive additional contribution. -/
theorem center {t : Primes → ℂ} {S : Set Primes}
    (cof : S ∈ cofinite) (band : Band t S)
    (ev : ∀ᶠ q in cofinite, o.Reply (fr q) 1 (t q)) : False := by
  obtain ⟨d,hd,id⟩ := o.split_density
  have h := outside.add id
  simp_rw [← add_mul] at h
  refine forbidden (t := t) (by linarith) h cof band ?_
  filter_upwards [ev] with q hq
  by_cases e : o.ρ (fr q) = 1
  · have m := o.scalar_mem (Or.inl e)
    rw [ite_eq_left (o.quats_inside m), ite_eq_left e, hq.raw m, o.tr_scalar_one e]
    norm_num
  rw [ite_eq_right e, add_zero]
  split
  · exact sq_nonneg _
  · next h => exact hq.large h

end Oct
end OAI.NumberTheory.RankCircuits.LT.Outer
