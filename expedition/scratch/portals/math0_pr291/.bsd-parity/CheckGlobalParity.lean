/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import CheckBSDEndpoint
import OAI.NumberTheory.BSD.RADCOM.HasOrder
import OAI.NumberTheory.RankCircuits.XL.Modularity
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Analytic
import OAI.NumberTheory.RankCircuits.Arithmetic
import OAI.NumberTheory.RankCircuits.XL.Classic.Cadence
import CheckHWParity
import CheckHWRealAxis

/-! # Global parity and central vanishing over ℚ

We use the same continuation, level and Fricke sign throughout. The weak BSD
witness can have different point values at isolated singularities, so we
compare punctured germs. For finiteness of rational points we also use the
cardinal rank bound underlying weak BSD, before taking its natural part.
-/

namespace Math0.GlobalParity

open Filter Topology WeierstrassCurve
open OAI.NumberTheory
open Math0.HasseWeilParity Math0.HasseWeilRealAxis

export Math0.HasseWeilZeros (L level sign)

variable [hm : Fact RankCircuits.XL.Modularity] [har : Fact RankCircuits.Arithmetic]
  [hlo : Fact BSD.RADCOM.LowerShort]
variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- The order furnished by weak BSD belongs to our chosen entire continuation. -/
theorem meromorphicOrderAt_L_one :
    meromorphicOrderAt (L E) 1 = Module.finrank ℤ E.toAffine.Point := by
  obtain ⟨F, ⟨hF, hseries⟩, horder⟩ := Affine.Rat.weakBSD_of_inputs E.toAffine hm.out har.out hlo.out
  obtain ⟨_, _, _, ha, _, he, _⟩ := HasseWeilZeros.continuation E
  have hm : MeromorphicOn (L E - F) Set.univ :=
    fun z _ => (ha z).meromorphicAt.sub (hF z)
  have hz : meromorphicOrderAt (L E - F) 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt
      (continuous_const (y := (3 : ℝ) / 2)) Complex.continuous_re).mem_nhds
        (x := (2 : ℂ)) (by norm_num))] with z h
    exact sub_eq_zero.mpr ((he z h).trans (hseries z h).symm)
  have h1 := hm.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 2) (Set.mem_univ 1) hz
  have hg : L E =ᶠ[𝓝[≠] 1] F :=
    (meromorphicOrderAt_eq_top_iff.mp h1).mono fun _ h => sub_eq_zero.mp h
  exact (meromorphicOrderAt_congr hg).trans horder

/-- The equality in ℕ∞ also rules out infinite order at the center. -/
theorem analyticOrderAt_L_one :
    analyticOrderAt (L E) 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞) := by
  have h := meromorphicOrderAt_L_one E
  have ha := (HasseWeilZeros.continuation E).2.2.2.1 1
  rw [ha.meromorphicOrderAt_eq] at h
  exact (ENat.strictMono_map_iff.mpr (Nat.strictMono_cast (α := ℤ))).injective h

theorem rank_eq_analyticOrderNatAt_L_one :
    Module.finrank ℤ E.toAffine.Point = analyticOrderNatAt (L E) 1 := by
  rw [analyticOrderNatAt, analyticOrderAt_L_one, ENat.toNat_natCast]

theorem global_parity_conjecture :
    (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point = sign E := by
  obtain ⟨hN, _, _, ha, _, _, hfe⟩ := HasseWeilZeros.continuation E
  rw [rank_eq_analyticOrderNatAt_L_one]
  exact analyticOrder_parity (Nat.zero_lt_one.trans hN) (ha 1)
    (by rw [analyticOrderAt_L_one]; exact ENat.natCast_ne_top _) hfe

theorem even_rank_iff_sign_eq_one :
    Even (Module.finrank ℤ E.toAffine.Point) ↔ sign E = 1 := by
  rw [← global_parity_conjecture]
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).symm

theorem odd_rank_iff_sign_eq_neg_one :
    Odd (Module.finrank ℤ E.toAffine.Point) ↔ sign E = -1 := by
  rw [← global_parity_conjecture]
  exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num)).symm

theorem rank_pos_of_sign_eq_neg_one :
    sign E = -1 → 1 ≤ Module.finrank ℤ E.toAffine.Point := by
  intro h
  obtain ⟨k, hk⟩ := (odd_rank_iff_sign_eq_neg_one E).mpr h
  omega

theorem central_nonvanishing_iff_rank_zero :
    L E 1 ≠ 0 ↔ Module.finrank ℤ E.toAffine.Point = 0 := by
  have ha := (HasseWeilZeros.continuation E).2.2.2.1 1
  rw [← ha.analyticOrderAt_eq_zero, analyticOrderAt_L_one, Nat.cast_eq_zero]

omit hlo in
/-- Taking the natural part of the rank loses no information here. -/
private theorem cast_finrank_eq_rank :
    (Module.finrank ℤ E.toAffine.Point : Cardinal) = Module.rank ℤ E.toAffine.Point := by
  obtain ⟨_, hA, hp⟩ := hm.out E inferInstance
  obtain ⟨F, hF, _⟩ := BSD.RADCOM.C09.Energy.Elliptic.continuation hA hp
  obtain ⟨_, _, hr⟩ := (har.out E inferInstance F hF).2
  exact Cardinal.cast_toNat_of_lt_aleph0 (hr.trans_lt Cardinal.natCast_lt_aleph0)

/-- At rank zero the entire group is torsion. Northcott's theorem makes it finite. -/
theorem central_nonvanishing_iff_finite_points :
    L E 1 ≠ 0 ↔ Finite E.toAffine.Point := by
  rw [central_nonvanishing_iff_rank_zero]
  constructor
  · intro h
    have hz : Module.rank ℤ E.toAffine.Point = 0 := by rw [← cast_finrank_eq_rank, h, Nat.cast_zero]
    have ht := isAddTorsion_iff_isTorsion_int.mpr (Module.rank_eq_zero_iff_isTorsion.mp hz)
    let := Affine.finite_torsion (W := E.toAffine)
    exact Finite.of_injective
      (fun P : E.toAffine.Point => (⟨P, ht P⟩ : AddCommGroup.torsion E.toAffine.Point))
      (fun _ _ hPQ => congrArg Subtype.val hPQ)
  · intro h
    exact (isAddTorsion_iff_isTorsion_int.mp
      (fun P : E.toAffine.Point => isOfFinAddOrder_of_finite P)).finrank_eq_zero

theorem infinite_points_of_sign_eq_neg_one :
    sign E = -1 → Infinite E.toAffine.Point := by
  intro h
  refine ⟨fun hf => ?_⟩
  have hz := (central_nonvanishing_iff_rank_zero E).mp
    ((central_nonvanishing_iff_finite_points E).mpr hf)
  exact (Nat.ne_of_gt (rank_pos_of_sign_eq_neg_one E h)) hz

theorem two_le_rank_of_central_zero_and_sign_one :
    L E 1 = 0 → sign E = 1 → 2 ≤ Module.finrank ℤ E.toAffine.Point := by
  intro hz hw
  have hn := mt (central_nonvanishing_iff_rank_zero E).mpr (not_not.mpr hz)
  obtain ⟨k, hk⟩ := (even_rank_iff_sign_eq_one E).mpr hw
  omega

theorem rank_one_of_simple_central_zero :
    L E 1 = 0 → deriv (L E) 1 ≠ 0 →
      Module.finrank ℤ E.toAffine.Point = 1 ∧ sign E = -1 := by
  intro hz hd
  have ha := (HasseWeilZeros.continuation E).2.2.2.1 1
  have hr : Module.finrank ℤ E.toAffine.Point = 1 := by
    apply ENat.natCast_inj.mp
    rw [← analyticOrderAt_L_one, analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha]
    exact ⟨fun k hk => by rw [Nat.lt_one_iff.mp hk, iteratedDeriv_zero]; exact hz,
      by rwa [iteratedDeriv_one]⟩
  exact ⟨hr, by rw [← global_parity_conjecture, hr, pow_one]⟩

omit har hlo in
/-- In the derivative formula the factor multiplying the sign has positive real part. -/
private theorem derivative_factor_pos :
    0 < (((level E : ℂ) / (4 * Real.pi ^ 2)) * E.LSeries 2).re := by
  obtain ⟨hN, _, _, _, _, he, _⟩ := HasseWeilZeros.continuation E
  have hp : 0 < (L E 2).re := by
    simpa using L_pos_of_three_halves_lt E (t := 2) (by norm_num)
  rw [he 2 (by norm_num)] at hp
  have hpos : 0 < level E := Nat.zero_lt_one.trans hN
  rw [show (level E : ℂ) / (4 * Real.pi ^ 2) =
    (((level E : ℝ) / (4 * Real.pi ^ 2) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  exact mul_pos (by positivity) hp

theorem deriv_L_zero_determines_rank_parity :
    (Even (Module.finrank ℤ E.toAffine.Point) ↔ 0 < (deriv (L E) 0).re) ∧
    (Odd (Module.finrank ℤ E.toAffine.Point) ↔ (deriv (L E) 0).re < 0) ∧
    ((deriv (L E) 0).re < 0 → Infinite E.toAffine.Point) := by
  rw [even_rank_iff_sign_eq_one, odd_rank_iff_sign_eq_neg_one]
  suffices h : (sign E = 1 ↔ 0 < (deriv (L E) 0).re) ∧
      (sign E = -1 ↔ (deriv (L E) 0).re < 0) from
    ⟨h.1, h.2, fun hn => infinite_points_of_sign_eq_neg_one E (h.2.mpr hn)⟩
  rw [deriv_L_zero_eq_LSeries_two, mul_assoc]
  have hp := derivative_factor_pos E
  rcases (HasseWeilZeros.continuation E).2.1 with hw | hw <;>
    norm_num [hw] at hp ⊢ <;> constructor <;> linarith

end Math0.GlobalParity
