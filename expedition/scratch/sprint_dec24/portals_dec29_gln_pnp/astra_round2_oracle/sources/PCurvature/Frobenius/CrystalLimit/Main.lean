import PCurvature.Frobenius.CrystalLimit.Compactness
import PCurvature.Frobenius.CrystalLimit.BoundedDegreeRelation
import PCurvature.Frobenius.CrystalLimit.Wronskian
import PCurvature.Frobenius.Overconvergent.Main

namespace PCurvatureTheory.Frob
open Polynomial Matrix PadicInt
open scoped PowerSeries

namespace Limit
variable {p m b : ℕ} [hp : Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {g : Matrix ι ι ℤ_[p]⟦X⟧}

def Horizontal (T : Sys ℤ_[p] ι) (g : Matrix ι ι ℤ_[p]⟦X⟧) : Prop :=
  letI f := algebraMap ℤ_[p] ℚ_[p]
  g.map (PowerSeries.map f) * (T.map f).fund.map (PowerSeries.expand p (NeZero.ne p)) = (T.map f).fund * g.map fun a => .C (f a.constantCoeff)

theorem injective : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) := Subtype.val_injective

theorem horizontal_iff {T : Sys ℤ_[p] ι} {Y : Matrix ι ι ℤ_[p]⟦X⟧}
    (e : Y.map (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])) = (T.map (algebraMap ℤ_[p] ℚ_[p])).fund) :
    Horizontal T g ↔ g * Y.map (PowerSeries.expand p (NeZero.ne p)) = Y * g.map fun f => PowerSeries.C f.constantCoeff := by
  simp only [Horizontal, ← e, ← Matrix.ext_iff, ← (PowerSeries.map_injective _ injective).eq_iff]
  simp only [mul_apply, map_apply, map_sum, map_mul, PowerSeries.map_expand, PowerSeries.map_C]

theorem Horizontal.exists_fund {T : Sys ℤ_[p] ι} (h : Horizontal T g) {w} (e : g * w = 1) :
    ∃ Y : Matrix ι ι ℤ_[p]⟦X⟧, Y.map (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])) = (T.map (algebraMap ℤ_[p] ℚ_[p])).fund := by
  unfold Horizontal at h
  generalize algebraMap ℤ_[p] ℚ_[p] = f at h ⊢
  suffices ∀ n i j, ((T.map f).fund i j).coeff n ∈ f.range by
    choose y hy using this
    exact ⟨of fun i j => .mk (y · i j), by ext; simp [hy]⟩
  have e : (g.map fun a => PowerSeries.C (f a.constantCoeff)) * (w.map fun a => PowerSeries.C (f a.constantCoeff)) = 1 :=
    map_mul_eq_one (PowerSeries.C.comp (f.comp PowerSeries.constantCoeff)).mapMatrix e
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro i j
  obtain rfl | n0 := n.eq_zero_or_pos
  · exact ⟨(1 : Matrix ι ι _) i j, by simp [Sys.constantCoeff_fund_apply, one_apply]⟩
  rw [← mul_one (T.map f).fund, ← e, ← mul_assoc, ← h]
  simp only [mul_apply, map_apply, map_sum, PowerSeries.coeff_mul_C]
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_map, PowerSeries.coeff_expand]
  refine sum_mem fun _ _ => mul_mem (sum_mem fun _ _ => sum_mem fun a ha => mul_mem ⟨_, rfl⟩ ?_) ⟨_, rfl⟩
  split_ifs
  · exact ih _ ((Nat.div_le_div_right (by simp at ha; omega)).trans_lt (Nat.div_lt_self n0 hp.out.one_lt)) _ _
  · exact zero_mem _

theorem Horizontal.exists_inverse {T : Framed ℤ_[p] ι κ m b} (h : Horizontal T.toSys g) (o : ∀ i j, Overconvergent T.q (g i j))
    (n0 : ¬(p : ℤ_[p]⟦X⟧) ∣ g.det) : ∃ w, g * w = 1 ∧ ∀ i j, Overconvergent T.q (w i j) := by
  obtain ⟨u, v, n, d, e⟩ := det_pow _ injective h
  have inv {u} (d : u ∣ T.q ^ n) : ∃ w, (u : ℤ_[p]⟦X⟧) * w = 1 ∧ Overconvergent T.q w :=
    (isUnit_of_dvd_unit (by simpa using map_dvd coeToPowerSeries.ringHom d) (T.isUnit_coe_q.pow n)).exists_right_inv.imp
      fun w e => ⟨e, .of_mul d (e ▸ .one)⟩
  obtain ⟨u', hu, ou⟩ := inv (dvd_of_mul_right_dvd d)
  obtain ⟨v', hv, ov⟩ := inv (dvd_of_mul_left_dvd d)
  obtain ⟨z, unit, oz, e⟩ : ∃ z, IsUnit z ∧ Overconvergent T.q z ∧ g.det ^ m * z = .C g.det.constantCoeff ^ m := by
    let σ := PowerSeries.expand (R := ℤ_[p]) p (NeZero.ne p)
    refine ⟨v * σ u * (u' * σ v'), ((IsUnit.of_mul_eq_one _ hv).mul (.map σ (.of_mul_eq_one _ hu))).mul
      ((IsUnit.of_mul_eq_one_right _ hu).mul (.map σ (.of_mul_eq_one_right _ hv))), .mul (.mul (.coe v) (.expand (.coe u))) (ou.mul ov.expand), ?_⟩
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, coe_C, Fund.coe_expand p (NeZero.ne p)] at e
    rw [← mul_assoc, e, mul_assoc, mul_mul_mul_comm, hu, map_mul_eq_one σ hv, mul_one, mul_one]
  obtain ⟨c, hc⟩ := IsUnit.exists_right_inv (a := g.det.constantCoeff) <| adic.isUnit_iff.2 fun d =>
    n0 (adic.prime_series.dvd_of_dvd_pow (unit.dvd_mul_right.1 (e ▸ dvd_pow (by simpa using map_dvd PowerSeries.C d) T.m_pos.ne')))
  refine ⟨(g.det ^ (m - 1) * z * .C c ^ m) • g.adjugate, ?_,
    fun i j => .mul (.mul (.mul (.pow (.det o) _) oz) (.pow (.C c) _)) (.adjugate o i j)⟩
  rw [Matrix.mul_smul, mul_adjugate, smul_smul, mul_comm, ← mul_assoc, ← mul_assoc, mul_pow_sub_one T.m_pos.ne', e, ← mul_pow, ← map_mul, hc]
  simp

end Limit
open Limit
variable (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (m b : ℕ)

theorem exists_crystal : ∃ D, ∀ (p : ℕ) [Fact p.Prime] (T : Framed ℤ_[p] ι κ m b) W, IrredBelow (T.map toZMod).toSys D W →
    (∀ G, Cartier p (T.map toZMod) (T.map toZMod) G → G.det ≠ 0) → Tower p toZMod T T →
    ∃ (Φ : Crystal T.toSys) (G : _), Cartier p (T.map toZMod) (T.map toZMod) G ∧ Reduces p toZMod T Φ.g G := by
  refine ⟨2 * ((b + 1) * (2 * b + 1)) + 4, fun p _ T W irred inv tower => ?_⟩
  obtain ⟨g, G, hG, red, zero, og⟩ := exists_limit tower
  have h : Horizontal T.toSys g := horizontal _ _ zero
  let π := PowerSeries.map (toZMod (p := p))
  obtain ⟨Q, hQ⟩ : ∃ Q : (ZMod p)⟦X⟧, G.map coeToPowerSeries.ringHom = Q • g.map π := ⟨_, Matrix.ext fun i j => (red i j).symm⟩
  obtain ⟨w, hw, ow⟩ := h.exists_inverse og fun d => inv G hG <| coe_eq_zero_iff.1 <| by
    have : (g.map π).det = 0 := (π.map_det g).symm.trans ((adic.series_map_eq_zero _).2 d)
    rw [← coeToPowerSeries.ringHom_apply, RingHom.map_det, RingHom.mapMatrix_apply, hQ, det_smul, this, mul_zero]
  obtain ⟨Y, e⟩ := h.exists_fund hw
  rw [horizontal_iff e] at h
  have solves : T.Solves Y := Sys.solves_iff.2 fun i j => PowerSeries.map_injective _ injective <| by
    have := Sys.solves_iff.1 (T.toSys.map (algebraMap ℤ_[p] ℚ_[p])).solves_fund i j
    rw [← e] at this
    simpa [Sys.map, Fund.derivative_map] using this
  have initial : Y.map PowerSeries.constantCoeff = 1 := Matrix.map_injective injective <| by
    simp only [Matrix.map_one _ (map_zero (algebraMap ℤ_[p] ℚ_[p])) (map_one _)]
    rw [← (T.toSys.map (algebraMap ℤ_[p] ℚ_[p])).constantCoeff_fund, ← e]; rfl
  refine ⟨⟨Y, solves, initial, g, w, hw, og, ow, h, fun r d i j => ?_⟩, G, hG, red⟩
  let at0 := (toZMod (p := p)).comp PowerSeries.constantCoeff
  refine (adic.poly_map_eq_zero toZMod).1 (congrFun₂ (descent (Y := Y.map π) (c := w.map at0) (Q := Q) (inv G hG)
    ((IsUnit.of_mul_eq_one_right _ hw).map at0.mapMatrix) hG.degree ?_ (fun r l rel => ?_) (rᵀ.map (map toZMod)) ?_) j i)
  · have : (g.map fun a => PowerSeries.C a.constantCoeff) * (w.map fun a => PowerSeries.C a.constantCoeff) = 1 :=
      map_mul_eq_one (PowerSeries.C.comp PowerSeries.constantCoeff).mapMatrix hw
    conv_rhs => rw [← mul_one Y, ← this, ← mul_assoc, ← h, Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul, ← Matrix.smul_mul, ← hQ]
    congr 1
    · congr 1; ext1; simp [π, PowerSeries.map_expand]
    · ext1; simp [π, at0]
  · have : (Y.map π).map (fun y => C y.constantCoeff) = 1 := (congrArg (C.comp (toZMod (p := p))).mapMatrix initial).trans (map_one _)
    rw [← one_mul r, ← this]
    exact irred r _ l (fun i j => ⟨0, (sub_eq_zero.2 (congrFun₂ (solves.map toZMod) i j)).trans (mul_zero _).symm⟩) ⟨0, rel.trans (mul_zero _).symm⟩
  · rw [← adic.series_map_eq_zero (toZMod (p := p)), Finset.sum_comm] at d
    simpa [trace, mul_apply] using d

variable {ι κ m b} in
theorem det_frob_pow {p : ℕ} [Fact p.Prime] {T : Framed ℤ_[p] ι κ m b} (Φ : Crystal T.toSys) {n : ℕ} (hn : 0 < n) {α : ℂ_[p]} (hα : α ∈ T.points n) :
    (Φ.frob n α).det ^ m = (Φ.frob n 0).det ^ m := by
  obtain ⟨u, v, k, d, e⟩ := det_pow _ injective ((horizontal_iff ((Φ.solves.map _).eq_fund
    ((congrArg (algebraMap ℤ_[p] ℚ_[p]).mapMatrix Φ.initial).trans (map_one _)))).2 Φ.horizontal)
  generalize Φ.g.det.constantCoeff = c at e
  suffices ∀ α ∈ T.points n, (Φ.frob n α).det ^ m = (algebraMap _ _ c ^ m) ^ n by rw [this α hα, this 0 (T.zero_mem_points n)]
  intro α hα
  have inside := Sys.inside hn hα
  have ne (i : ℕ) : aeval (α ^ p ^ i) u * aeval (α ^ p ^ i) v ≠ 0 :=
    ne_zero_of_dvd_ne_zero (pow_ne_zero k (norm_ne_zero_iff.1 ((inside.pow i).norm.trans_ne one_ne_zero)))
      (by simpa only [map_mul, map_pow] using map_dvd (aeval (α ^ p ^ i)) d)
  have key (i : ℕ) : (Φ.frob i α).det ^ m * (aeval α v * aeval (α ^ p ^ i) u) = (algebraMap _ _ c ^ m) ^ i * (aeval α u * aeval (α ^ p ^ i) v) := by
    induction i with
    | zero => simp [Crystal.frob, mul_comm]
    | succ i ih =>
    have h := inside.pow i
    have o := Overconvergent.det Φ.overconvergent
    have e := congrArg (value T.q (α ^ p ^ i)) e
    rw [h.value_mul (o.pow m) (.coe _), h.value_pow o, h.value_det Φ.overconvergent, h.value_coe, h.value_coe] at e
    simp only [map_mul, map_pow, aeval_C, expand_aeval] at e
    rw [Crystal.frob, List.prod_range_succ, ← Crystal.frob, det_mul, pow_succ p, pow_mul α]
    exact mul_left_cancel₀ (ne i) (by linear_combination congr($ih * $e))
  have := key n
  have ne := ne n
  rw [hα.1] at this ne
  exact mul_left_cancel₀ ne (by linear_combination this)

end PCurvatureTheory.Frob
