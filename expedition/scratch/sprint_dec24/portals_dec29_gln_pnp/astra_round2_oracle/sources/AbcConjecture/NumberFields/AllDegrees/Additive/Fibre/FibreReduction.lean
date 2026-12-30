import AbcConjecture.NumberFields.RootDiscriminantBound.TwistedFibreInequality
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Main

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan AbcNumberFields.DegreeFree.Laws

namespace FibreReduction
variable {A : Host}

private theorem rel_ev_le {k : ℕ} (E : A.B.IntegerNodeData₂ k) {π : A.FieldPair} {E' : HarderNarasimhan.Data (A.res π).M k} (h : E.IsRed π E')
    (s q : A.O) (e : ℕ) :
    ValLat.rel ((E'.Gam e).map (evRow (π.res s, π.res q) e) : (A.res π).M.Sub Unit)
      (A.red π ((E.Gam e).map (evRow ((s : A.F), (q : A.F)) e))) ≤ FiniteLengthSystem.lg (E'.Gam e) - FiniteLengthSystem.lg (E.Gam e) := by
  have low := A.B.red_op π (evRow (s, q) e) (E.Gam e)
  rw [HarderNarasimhan.evRow_map, toField, HarderNarasimhan.evRow_map] at low
  refine (ValLat.rel_anti_right _ low).trans ?_
  rw [← FiniteLengthSystem.toReal_rel, ← A.B.reduction_length π (E.Gam e),
    ← FiniteLengthSystem.toReal_rel_of_le (CurveA.RedFiberDist.red_Gam_le E h e)]
  exact ENNReal.toReal_mono (FiniteLengthSystem.rel_ne_top _ _) (PreLen.rel_map_le _ _ _ _)


private theorem off_of_red {k : ℕ} (E : A.B.IntegerNodeData₂ k) {π : A.FieldPair} {E' : HarderNarasimhan.Data (A.res π).M k} (h : E.IsRed π E')
    {s q : A.O} (hs : E'.Off (π.res s, π.res q)) : E.Off ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.gz v 0 0 : A.O) * s + (E.gz v 0 1 : A.O) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [HarderNarasimhan.Data.lin, E.cast v, intCastMatrix₂] using h₀
  simpa [HarderNarasimhan.Data.lin, h.1 v, intCastMatrix₂] using congrArg π.res int

private theorem redFiberDist {k : ℕ} (E : A.B.IntegerNodeData₂ k) (π : A.FieldPair) (E' : HarderNarasimhan.Data (A.res π).M k) (s q : A.O)
    (h : E.IsRed π E') (hs' : E'.Off (π.res s, π.res q)) :
    dist (A.reduceFiltration₂ π (E.fib ((s : A.F), (q : A.F)))) (E'.fib (π.res s, π.res q)) ^ 2 ≤
      4 * E.RR * ∑ j ∈ Finset.range (2 * E.RR), (FiniteLengthSystem.lg (E'.Gam (j + 1)) - FiniteLengthSystem.lg (E.Gam (j + 1))) := by
  have hp := off_of_red E h hs'
  have hRR : E'.RR = E.RR := by rw [HarderNarasimhan.Data.RR, h.2.2, HarderNarasimhan.Data.RR]
  have hx : Mesh (E'.fib (π.res s, π.res q)) 1 E.RR :=
    mesh_iff_intLab.2 (hRR ▸ E'.hnCurve_fiber_of_off hs' ▸ E'.intLab_fib hs'.1)
  have hy : Mesh (A.reduceFiltration₂ π (E.fib ((s : A.F), (q : A.F)))) 1 E.RR :=
    mesh_iff_intLab.2 (Host.isIntegerLabel_reduceFiltration π (E.hnCurve_fiber_of_off hp ▸ E.intLab_fib hp.1))
  have mean : (E'.fib (π.res s, π.res q)).mean = (A.reduceFiltration₂ π (E.fib ((s : A.F), (q : A.F)))).mean := by
    rw [Host.reduceFiltration_mean, ← E.hnCurve_fiber_of_off hp, ← E'.hnCurve_fiber_of_off hs', E.mean_fib hp.1, E'.mean_fib hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact Host.reduceFiltration_mean π (E.z v)
  have l1 : ∫ a, ValLat.rel ((E'.fib (π.res s, π.res q)).step a)
      ((A.reduceFiltration₂ π (E.fib ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.RR), (FiniteLengthSystem.lg (E'.Gam (j + 1)) - FiniteLengthSystem.lg (E.Gam (j + 1))) := by
    rw [integral_of_mesh one_pos (r := E.RR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => ValLat.rel_of_le (by rw [hy.within.low a (mul_one (E.RR : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => ValLat.rel_of_le (by rw [hx.2.2 a (mul_one (E.RR : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [SectionHeight.sum_levels _ fun a => ValLat.rel ((E'.fib (π.res s, π.res q)).step a)
      ((A.reduceFiltration₂ π (E.fib ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Host.reduceFiltration_step, SectionHeight.fib_step_sub E.toData hp, ← hRR, SectionHeight.fib_step_sub E' hs']
    exact rel_ev_le E h s q _
  have law := (Fil.dist_sq_le_of_within hx.within hy.within).1
  rw [Fil.integral_abs_sub_of_mean_eq mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.RR.cast_nonneg (α := ℝ))]

private theorem fib_smul {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {k : ℕ} (D : HarderNarasimhan.Data M k) (p : K × K) {c : K}
    (hc : c ≠ 0) (hp : D.Off p) : D.Off (c • p) ∧ D.fib (c • p) = D.fib p := by
  have off : D.Off (c • p) := by
    refine ⟨smul_ne_zero hc hp.1, fun v h' => hp.2 v ?_⟩
    simp only [HarderNarasimhan.Data.lin, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
    have : c * (D.g v 0 0 * p.1 + D.g v 0 1 * p.2) = 0 := by rw [← h']; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  refine ⟨off, ?_⟩
  rw [← D.hnCurve_fiber_of_off off, ← D.hnCurve_fiber_of_off hp]
  exact Fil.ext (funext fun a => (D.labelWordSubbundle (D.idx a)).fib_smul p hc)

end FibreReduction
open FibreReduction

theorem fibreReduction : FibreReduction := by
  intro A k R H N z C
  have rr : (C.E.RR : ℝ) = k * R := by exact_mod_cast CurveReduction.curve_totalRange_eq_mul C
  refine ⟨CurveReduction.excess C.E, CurveReduction.torsionSum C.E,
    ⟨CurveReduction.excess_nonneg CurveA.redGamLength C.E, CurveReduction.sum_excess_le CurveA.redGamLength C.E⟩,
    ⟨CurveReduction.torsionSum_nonneg C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (CurveReduction.logSum_torsion CurveA.gamLowerLaw C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.lab
    simp only [hz, C.H_eq, rr, curveMargin]
    have kr : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  obtain ⟨hex, inj⟩ := CurveA.redDataExists A C P hP
  have hE := hex.choose_spec
  have resQ : P.res (Q : A.O) = (Q : Kbar P.1) := by simp [Pair.res]
  have hc : (Q : Kbar P.1) ≠ 0 := by
    have := (hQ.map (WittVector.constantCoeff (p := P.1))).ne_zero
    simpa using this
  have resS : P.res s = (Q : Kbar P.1) * σ.coeff 0 := by
    show WittVector.constantCoeff (P.2 s) = _
    rw [← hσ, map_mul, map_natCast]
    rfl
  have fermat : (Q : Kbar P.1) ^ ((P.1 : ℕ) - 2) * (Q : Kbar P.1) = 1 := by
    have := Fact.mk P.1.2
    have hz : (Q : ZMod P.1) ≠ 0 := by
      intro h
      apply hc
      rw [← map_natCast (algebraMap (ZMod P.1) (Kbar P.1)), h, map_zero]
    have two := P.1.2.two_le
    rw [← pow_succ, show (P.1 : ℕ) - 2 + 1 = (P.1 : ℕ) - 1 by omega,
      ← map_natCast (algebraMap (ZMod P.1) (Kbar P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz, map_one]
  set s' : A.O := ((Q ^ ((P.1 : ℕ) - 2) : ℕ) : A.O) * s with hs'def
  have resS' : P.res s' = σ.coeff 0 := by
    rw [hs'def, map_mul, map_natCast, resS, Nat.cast_pow, ← mul_assoc, fermat, one_mul]
  have off₁ : hex.choose.Off (P.res s', 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
    have hu := ((unit v).map (WittVector.constantCoeff (p := P.1))).ne_zero
    rw [map_sub, map_intCast] at hu
    change σ.coeff 0 - _ ≠ 0 at hu
    simpa [HarderNarasimhan.Data.lin, hE.1 v, C.gz v, FiberClasses.node, resS', sub_eq_add_neg] using hu
  have hpt : (P.res s, P.res (Q : A.O)) = (Q : Kbar P.1) • (P.res s', (1 : Kbar P.1)) := by
    rw [resS', resS, resQ]
    simp [Prod.smul_mk]
  obtain ⟨off₂, feq⟩ := fib_smul hex.choose (P.res s', 1) hc off₁
  rw [← hpt] at off₂ feq
  have d := redFiberDist C.E P hex.choose s (Q : A.O) hE off₂
  have hres : residuePoint σ = residuePoint (P.2 s') := by
    simp only [residuePoint]
    rw [← resS']
    rfl
  have strong := CurveA.strongFiberEq A C P hex.choose s' hE inj off₁
  rw [hres, strong, ← feq, CurveReduction.excess_eq C.E hex, ← rr]
  simpa [fibAt] using d

end AbcNumberFields.DegreeFree.Layer.Bounded
