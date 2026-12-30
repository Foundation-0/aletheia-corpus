module

public import AbcConjecture.Foundations.WittJets.LevelOperators.IdealPower
public import AbcConjecture.Foundations.WittJets.LevelOperators.UnipotentOperators

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {ι : Type}

private theorem exists_half (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ : Odd ((p : ℤ) ^ n) := ((Fact.out : p.Prime).odd_of_ne_two hp).natCast.pow
  refine ⟨k + 1, (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)⟩
  rw [hk]; ring

omit [Fact p.Prime] in
private theorem half_cast {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e : ((2 * h : ℤ) : ZMod (p ^ n)) = ((1 : ℤ) : ZMod (p ^ n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by exact_mod_cast hh)
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ (by exact_mod_cast e)

private theorem perfectRing_pi (ι : Type) : PerfectRing (ι → Kb p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := Kb p) (p := p)).comp_left⟩

private theorem coeff_intCast_congr {n : ℕ} {z r : ℤ} (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (Kb p)).coeff j = (r : WittVector p (Kb p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  have e : (z : WittVector p (Kb p)) - r = (k : WittVector p (Kb p)) * (p : WittVector p (Kb p)) ^ n := by
    rw [← Int.cast_sub, hk]; push_cast; ring
  rw [WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero, e]
  exact fun j hj => WittVector.mul_pow_charP_coeff_zero _ hj

omit [Fact p.Prime] in
private theorem map_basisShear_hyperplane (a : ℕ) (u : AA p m) : mv (basisShear a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : FinitaryGLZModPow p m) a, (basisShear a u).1 v = v := fun v hv => by
    rw [basisShear_apply, mem_hyp.1 hv, zero_smul, add_zero]
  refine le_antisymm ?_ fun v hv => ⟨v, hv, fix v hv⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (fix v hv).symm ▸ hv

private abbrev evW (ξ : WittVector p (ι → Kb p)) (i : ι) : WittVector p (Kb p) :=
  WittVector.map (Pi.evalRingHom (fun _ => Kb p) i) ξ

private def unipotentLetters (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → Kb p) : WittWord p m ι := [(c • eA 1, τ), (-(c • eA 1), -τ)]

private def uWord (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → Kb p)) : WittWord p m ι :=
  (List.ofFn fun j : Fin (m + 1) => unipotentLetters p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem fs_unipotentLetters (c : ℤ) (τ : ι → Kb p) : fs (unipotentLetters p m c τ) = sm (c • (br τ - br (-τ))) (eA 1) := by
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, formalSmul_add, sm_zsmul_br_eq_single, sm_zsmul_br_eq_single, neg_smul]
  simp [fs, unipotentLetters]

private theorem fs_flatten (l : List (WittWord p m ι)) : fs l.flatten = (l.map fs).sum := by
  induction l with
  | nil => simp [fs]
  | cons 𝔴 l ih => rw [List.flatten_cons, fs_append, ih, List.map_cons, List.sum_cons]

private theorem formalSmul_sum {J : Type} (s : Finset J) (χ : J → IntMonoidRing (ι → Kb p)) (w : AA p m) :
    sm (∑ j ∈ s, χ j) w = ∑ j ∈ s, sm (χ j) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using formalSmul_zero w
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, formalSmul_add, ih]

private theorem fs_uWord [CharP (ι → Kb p) p] [PerfectRing (ι → Kb p) p] (h : ℤ) (ξ : WittVector p (ι → Kb p)) :
    fs (uWord m h ξ) = sm (unipotentFormalSum (m + 1) h ξ) (eA 1) := by
  rw [uWord, fs_flatten, List.map_ofFn, List.sum_ofFn, unipotentFormalSum, formalSmul_sum]
  exact Finset.sum_congr rfl fun j _ => fs_unipotentLetters _ _

namespace ExactModuleSystem
private theorem plane_zero : X.plane 0 = X.nl 0 := by rw [plane, zero_smul, level_zero_eq_nameLevel]

private theorem basisShear_mul_torus_mul_basisShear (u : AA p m) (D : ℕ) (t : (Kb p)ˣ) :
    X.a (basisShear 0 u) * ofUnit ((X.nl 0).tor p D t) * X.a (basisShear 0 (-u)) = ofUnit ((X.lv u).tor p D t) := by
  have lv : X.mvL (basisShear 0 u) (X.lv 0) = X.lv u := by
    rw [X.moveLevel_level (map_basisShear_hyperplane 0 u) (u := u) (by rw [basisShear_apply]; simp)]
    simp
  rw [a_mul_tor, ← level_zero_eq_nameLevel, lv, mul_assoc, ← map_mul, ← basisShear_add, add_neg_cancel, basisShear_zero, map_one, mul_one]

theorem ofUnit_torusConjUnipotent (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : Kb p) : ofUnit (torusConjUnipotent X.plane D w τ) =
    X.gam 0 ((w * 2⁻¹) • eA 1) D τ * X.gam 0 (-((w * 2⁻¹) • eA 1)) D (-τ) := by
  by_cases h : τ = 0
  · simp [torusConjUnipotent, h, gam_zero]
  have h' : -τ ≠ 0 := neg_ne_zero.2 h
  have neg : Units.mk0 (-τ) h' = -1 * Units.mk0 τ h := by ext; simp
  have quot : ofUnit ((X.nl 0).tor p D (Units.mk0 τ h)) * ofUnit ((X.nl 0).tor p D (Units.mk0 (-τ) h'))⁻¹ =
      ofUnit ((X.nl 0).tor p D (-1)) := by
    rw [← map_mul, ← map_inv, ← map_mul]
    congr 2
    ext; simp [h]
  have prod : ofUnit ((X.nl 0).tor p D (Units.mk0 (-τ) h')) =
      ofUnit ((X.nl 0).tor p D (-1)) * ofUnit ((X.nl 0).tor p D (Units.mk0 τ h)) := by
    rw [neg, map_mul, map_mul]
  rw [torusConjUnipotent, dite_eq_right h, uw, plane_zero, plane, gam, gam, dite_eq_right h, dite_eq_right h', prod, map_mul,
    map_mul, map_mul, ← basisShear_mul_torus_mul_basisShear]
  simp only [mul_assoc]
  rw [← mul_assoc (ofUnit ((X.nl 0).tor p D (Units.mk0 τ h))), quot]

private theorem gf_unipotentLetters_eq_ofUnit {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c) (τ : ι → Kb p) (D : ℕ) (i : ι) :
    X.gf (unipotentLetters p m c τ) D i = ofUnit (torusConjUnipotent X.plane D w (τ i)) := by
  rw [ofUnit_torusConjUnipotent, hc, Int.cast_smul_eq_zsmul]
  simp [gf, gw, WittWord.at, unipotentLetters]

private theorem gf_flatten_eq_prod_map (l : List (WittWord p m ι)) (D : ℕ) (i : ι) :
    X.gf l.flatten D i = (l.map fun 𝔴 => X.gf 𝔴 D i).prod := by
  induction l with
  | nil => simp [gf, gw, WittWord.at]
  | cons 𝔴 l ih => rw [List.flatten_cons, gf_append_eq_mul, ih, List.map_cons, List.prod_cons]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem gf_uWord_eq_ofUnit_mkU (ξ : WittVector p (ι → Kb p)) (D : ℕ) (i : ι) :
    X.gf (uWord m h ξ) D i = ofUnit (mkU X.plane D (evW ξ i)) := by
  rw [uWord, gf_flatten_eq_prod_map, mkU, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  exact X.gf_unipotentLetters_eq_ofUnit (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [half_cast hh]; push_cast; rfl) _ D i

section Families
variable [CharP (ι → Kb p) p] [PerfectRing (ι → Kb p) p]
include hh

private theorem wittUnit_smul_formalPoint (ξ : WittVector p (ι → Kb p)) (χ : IntMonoidRing (ι → Kb p)) :
    Sim p (fun D i => ofUnit (mkU X.plane D (evW ξ i)) • X.px (sm χ (eA 1)) D i)
      (X.px (sm (unipotentFormalSum (m + 1) h ξ + χ) (eA 1))) := by
  simpa only [X.gf_uWord_eq_ofUnit_mkU hh, fs_uWord, formalSmul_add] using X.gf_smul_px_sim_px_formalSum_add (uWord m h ξ) (sm χ (eA 1))

private theorem wittUnit_smul_up (ξ : WittVector p (ι → Kb p)) :
    Sim p (fun D i => ofUnit (mkU X.plane D (evW ξ i)) • (X.plane 0).up) (X.px (sm (unipotentFormalSum (m + 1) h ξ) (eA 1))) := by
  simpa only [formalSmul_zero, formalPoint_zero, add_zero, plane_zero, nl_up_eq_zeta_span_eA] using X.wittUnit_smul_formalPoint hh ξ 0

private theorem wittUnit_add (hp : p ≠ 2) (ξ ε : WittVector p (ι → Kb p)) :
    Sim p (fun D i => ofUnit (mkU X.plane D (evW (ξ + ε) i)) • (X.plane 0).up)
      fun D i => ofUnit (mkU X.plane D (evW ξ i)) • ofUnit (mkU X.plane D (evW ε i)) • (X.plane 0).up :=
  ((X.wittUnit_smul_up hh (ξ + ε)).trans (X.px_sm_sim_of_sub_mem_ideal_pow (unipotentFormalSum_add_sub_mem_pow hp hh ξ ε))).trans
    ((((X.wittUnit_smul_up hh ε).smul _).trans (X.wittUnit_smul_formalPoint hh ξ _)).symm)
end Families

variable (hp : p ≠ 2)
include hp
theorem unipotent_cocycle_smul_zeta_sim : Sim p (ι := WittVector p (Kb p) × WittVector p (Kb p))
    (fun D q => ofUnit ((mkU X.plane D q.2)⁻¹ * (mkU X.plane D q.1)⁻¹ * mkU X.plane D (q.1 + q.2)) • (X.plane 0).up)
    fun _ _ => (X.plane 0).up := by
  obtain ⟨h, hh⟩ := exists_half hp (m + 1)
  have := perfectRing_pi (p := p) (WittVector p (Kb p) × WittVector p (Kb p))
  let ξ : WittVector p (WittVector p (Kb p) × WittVector p (Kb p) → Kb p) := WittVector.mk p fun j q => q.1.coeff j
  let ε : WittVector p (WittVector p (Kb p) × WittVector p (Kb p) → Kb p) := WittVector.mk p fun j q => q.2.coeff j
  have hξ : ∀ q, evW ξ q = q.1 := fun q => WittVector.ext fun _ => rfl
  have hε : ∀ q, evW ε q = q.2 := fun q => WittVector.ext fun _ => rfl
  have hadd : ∀ q, evW (ξ + ε) q = q.1 + q.2 := fun q => by rw [← hξ, ← hε]; exact map_add _ _ _
  have key := (X.wittUnit_add hh hp ξ ε).smul fun D q => ofUnit ((mkU X.plane D q.2)⁻¹ * (mkU X.plane D q.1)⁻¹)
  simp only [hξ, hε, hadd, ← mul_smul, ← map_mul] at key
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, map_one, one_smul] using key

private theorem pt_one (r : ℤ) :
    Sim p (ι := Unit) (fun D _ => ofUnit (mkU X.plane D r) • (X.plane 0).up) fun _ _ => (X.plane r).up := by
  obtain ⟨h, hh⟩ := exists_half hp (m + 1)
  have := perfectRing_pi (p := p) Unit
  have key := (X.wittUnit_smul_up hh (r : WittVector p (Unit → Kb p))).trans (X.px_sm_sim_of_sub_mem_ideal_pow (unipotentFormalSum_intCast_sub_mem_pow hp hh r))
  rw [sm_zsmul_br_eq_single] at key
  simpa only [map_intCast, plane, Int.cast_smul_eq_zsmul] using key.trans (X.formalPoint_single_one _)

theorem pt_sim : Sim p (ι := ℤ) (fun D z => ofUnit (mkU X.plane D z) • (X.plane 0).up) fun _ z => (X.plane z).up := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine Sim.of_cases (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have res : ∀ z : {z : ℤ // (z : ZMod (p ^ (m + 1))) = j},
      ((z : ℤ) : ZMod (p ^ (m + 1))) = ((j.val : ℤ) : ZMod (p ^ (m + 1))) := fun z => by simp [z.2]
  refine (Sim.of_eq fun D z => ?_).trans (((X.pt_one hp j.val).comp fun _ _ => ()).trans (Sim.of_eq fun D z => ?_))
  · rw [wittUnipotent_congr X.plane D (coeff_intCast_congr (res z))]
  · rw [res z]
end ExactModuleSystem

end AbcFoundations.WittJets
