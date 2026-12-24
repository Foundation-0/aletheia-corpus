/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Reduction
public import OAI.NumberTheory.RankCircuits.Arithmetic
public import Mathlib.NumberTheory.Padics.RingHoms
public import OAI.NumberTheory.RankCircuits.Cash
public import OAI.NumberTheory.RankCircuits.EC.Atlas
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import OAI.NumberTheory.Transcendence.Modularity.GalEC.Model

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open WeierstrassCurve Filter

abbrev pFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

attribute [local instance] pFact

open Polynomial in
def lp (E : WeierstrassCurve ℚ) (p : Nat.Primes) : ℤ[X] :=
  (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)

lemma res_card (p : Nat.Primes) : Nat.card (IsLocalRing.ResidueField (PadicInt p.val)) = p.val :=
  (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)

private lemma clear_denom (x y : ℚ) :
    ∃ (u : ℚˣ) (a b : ℤ), u^4 * x = a ∧ u^6 * y = b := by
  refine ⟨Units.mk0 (x.den * (y.den : ℚ)) (by positivity),
    x.den^3 * y.den^4 * x.num, x.den^6 * y.den^5 * y.num, ?_, ?_⟩
  all_goals
    rw [Units.val_mk0]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring


theorem exists_short (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (W : WeierstrassCurve ℤ), EC.Admissible W ∧
      ∃ c : VariableChange ℚ, c • E = W.map (Int.castRingHom ℚ) := by
  let : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)
  let : Invertible (3:ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨c, hc⟩ := E.exists_variableChange_isShortNF
  obtain ⟨u, a, b, ha, hb⟩ := clear_denom (c • E).a₄ (c • E).a₆
  let s : VariableChange ℚ := ⟨u⁻¹,0,0,0⟩
  let W := EC.shortCurve a b
  have e : (s * c) • E = W.map (Int.castRingHom ℚ) := by
    rw [mul_smul]
    generalize h : c • E = F at *
    ext <;> simp [variableChange_def, W, EC.shortCurve, s,
      a₂_of_isShortNF, ha, hb]
  refine ⟨W, ⟨rfl, rfl, rfl, fun h => ?_⟩, _, e⟩
  exact ((s*c) • E).isUnit_Δ.ne_zero (by rw [e, map_Δ, h, map_zero])


lemma eventually_large (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val :=
  (Set.finite_Iic n).preimage Subtype.val_injective.injOn |>.subset
    (fun p hp => show p.val ≤ n from not_lt.mp hp)

private lemma eventually_unit (n : ℤ) (hn : n ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, IsUnit (n : PadicInt p.val) := by
  filter_upwards [eventually_large n.natAbs] with p hp
  rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
  intro he
  have h := congrArg PadicInt.residueField he
  rw [map_intCast, map_intCast, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (by simpa using Int.natAbs_dvd_natAbs.mpr h))


open OAI.NumberTheory.Transcendence.Modularity.EC (IsModel economical_good localPolynomial_eq redPair) in
open Polynomial in
theorem eventually_lp {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ} (hW : W.Δ ≠ 0)
    (c : VariableChange ℚ) (e : c • E = W.map (Int.castRingHom ℚ)) :
    ∀ᶠ p in cofinite, lp E p =
      1 - C (EC.curveTrace W p) * X + C (p.val : ℤ) * X^2 := by
  filter_upwards [eventually_unit _ hW] with p h
  let V := W.map (Int.castRingHom (PadicInt p.val))
  have : V.IsElliptic := by simpa [V, isElliptic_iff] using h
  let v := c.map (algebraMap ℚ (Padic p.val))
  have hv : v • E.baseChange (Padic p.val) = V.map (algebraMap _ (Padic p.val)) := by
    unfold v
    rw [baseChange, map_variableChange, e, WeierstrassCurve.map_map]
    unfold V
    rw [WeierstrassCurve.map_map, Subsingleton.elim (RingHom.comp _ _) (RingHom.comp _ _)]
  have : (E.baseChange (Padic p.val)).IsElliptic := by
    rw [← inv_smul_smul v (E.baseChange (Padic p.val)), hv]
    infer_instance
  have hm : IsModel (E.baseChange (Padic p.val)) V := ⟨⟨v,hv⟩, economical_good _ _ V⟩
  have hd := (V.map (IsLocalRing.residue (PadicInt p.val))).isUnit_Δ.ne_zero
  rw [lp, localPolynomial_eq, hm.localPair_eq, redPair, ite_eq_left hd]
  simp only [res_card, VC.point_card_congr PadicInt.residueField]
  unfold V EC.curveTrace
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map,
    Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom _)]

end OAI.NumberTheory.RankCircuits.HW
