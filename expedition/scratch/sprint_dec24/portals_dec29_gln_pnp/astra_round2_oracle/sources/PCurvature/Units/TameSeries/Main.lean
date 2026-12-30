import PCurvature.TraceFormula.PadicCrystal
import PCurvature.Units.GeometricArrays.Main
import PCurvature.Units.TameSeries.Defs
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.WellKnown

namespace PCurvatureTheory.Diag
open MvPowerSeries
variable {p : ℕ} [Fact p.Prime] [Fact (p ≠ 2)] {A B ι κ : Type} {J : Type*} [Index A] [Index B] [Fintype ι] [Fintype κ]
  {F G : A → MvPowerSeries ι ℂ_[p]} {f g : MvPowerSeries ι ℂ_[p]} {a : ι → MvPowerSeries κ ℂ_[p]}

protected theorem GeoFam.coeff (hF : GeoFam F) {m : A → ι →₀ ℕ} (hm : Lin m) : Geo fun x => coeff (m x) (F x) :=
  Geo.comp hF (Lin.id.prodMk hm)

theorem GeoFam.comp (hF : GeoFam F) {φ : B → A} (hφ : Lin φ) : GeoFam fun x => F (φ x) :=
  Geo.comp hF ((hφ.comp Lin.id.fst).prodMk Lin.id.snd)

theorem GeoFam.congr (hF : GeoFam F) (h : ∀ x, F x = G x) : GeoFam G := funext h ▸ hF

theorem GeoMv.fam (hf : GeoMv f) : GeoFam fun _ : A => f := Geo.comp hf Lin.id.snd

theorem GeoFam.at (hF : GeoFam F) (x : A) : GeoMv (F x) := (hF.comp (.const x)).coeff .id

theorem GeoFam.add (hF : GeoFam F) (hG : GeoFam G) : GeoFam fun x => F x + G x := Geo.add hF hG

theorem GeoFam.smul {c : A → ℂ_[p]} (hc : Geo c) (hF : GeoFam F) : GeoFam fun x => c x • F x := (hc.comp Lin.id.fst).mul hF

theorem GeoFam.mul (hF : GeoFam F) (hG : GeoFam G) : GeoFam fun x => F x * G x := by
  classical
  simp only [GeoFam, coeff_mul]
  exact .sum_antidiagonal Lin.id.snd
    (((hF.comp Lin.id.fst.fst).coeff Lin.id.snd.fst).mul ((hG.comp Lin.id.fst.fst).coeff Lin.id.snd.snd))

protected theorem GeoFam.monomial {m : A → ι →₀ ℕ} {c : A → ℂ_[p]} (hm : Lin m) (hc : Geo c) :
    GeoFam fun x => monomial (m x) (c x) := by
  classical
  simp only [GeoFam, coeff_monomial]
  exact .ite (.eq Lin.id.snd (hm.comp Lin.id.fst)) (hc.comp Lin.id.fst) (.const 0)

theorem GeoFam.sum (s : Finset J) {F : J → A → MvPowerSeries ι ℂ_[p]} (h : ∀ j, GeoFam (F j)) :
    GeoFam fun x => ∑ j ∈ s, F j x := by
  rw [← Finset.sum_fn]
  exact s.sum_induction F GeoFam (fun _ _ => .add) (Geo.const 0) fun j _ => h j

theorem GeoFam.prod (s : Finset J) {F : J → A → MvPowerSeries ι ℂ_[p]} (h : ∀ j, GeoFam (F j)) :
    GeoFam fun x => ∏ j ∈ s, F j x := by
  rw [← Finset.prod_fn]
  exact s.prod_induction F GeoFam (fun _ _ => .mul) (GeoFam.monomial (.const 0) (.const 1)) fun j _ => h j

protected theorem GeoFam.pderiv (hF : GeoFam F) (i : ι) : GeoFam fun x => pderiv i (F x) := by
  simp only [GeoFam, coeff_pderiv]
  exact ((hF.comp Lin.id.fst).coeff (Lin.id.snd.add (.const _))).mul ((Geo.natCast (Lin.id.snd.finsupp_apply i)).add (.const 1))

theorem Tame.fam (hf : Tame f) {n : A → ℕ} (hn : Lin n) : GeoFam fun x => f ^ n x := GeoFam.comp (F := (f ^ ·)) hf hn

theorem GeoFam.tame {F : ℕ → MvPowerSeries ι ℂ_[p]} (hF : GeoFam F) (h : ∀ n, F n = f ^ n) : Tame f := hF.congr h

protected theorem GeoFam.subst (hF : GeoFam F) (ha : ∀ i, Tame (a i)) (h0 : ∀ i, constantCoeff (a i) = 0) :
    GeoFam fun x => subst a (F x) := by
  have h := hasSubst_of_constantCoeff_zero h0
  have k : GeoFam fun d : ι →₀ ℕ => d.prod fun i e => a i ^ e :=
    (GeoFam.prod .univ fun i => (ha i).fam (Lin.id.finsupp_apply i)).congr fun d => (Finsupp.prod_pow ..).symm
  simp only [GeoFam, coeff_subst h]
  exact .finsum (((hF.comp Lin.id.fst.fst).coeff Lin.id.snd).mul ((k.comp Lin.id.snd).coeff Lin.id.fst.snd))
    fun z => coeff_subst_finite h _ _

theorem Tame.geo (hf : Tame f) : GeoMv f := by simpa using (hf.fam .id).at 1

protected theorem Tame.X (i : ι) : Tame (X i : MvPowerSeries ι ℂ_[p]) :=
  (GeoFam.monomial (Lin.id.single i) (.const 1)).tame fun n => (X_pow_eq i n).symm

protected theorem Tame.C (c : ℤ_[p]) : Tame (C (algebraMap ℤ_[p] ℂ_[p] c) : MvPowerSeries ι ℂ_[p]) :=
  (GeoFam.monomial (.const 0) (.padic_pow c .id)).tame fun n => map_pow C _ n

theorem Tame.zero : Tame (0 : MvPowerSeries ι ℂ_[p]) := by simpa using Tame.C (ι := ι) (0 : ℤ_[p])

theorem Tame.one : Tame (1 : MvPowerSeries ι ℂ_[p]) := by simpa using Tame.C (ι := ι) (1 : ℤ_[p])

theorem Tame.add (hf : Tame f) (hg : Tame g) : Tame (f + g) := by
  simp only [Tame, (Commute.all f g).add_pow', map_sum, map_nsmul]
  simp only [nsmul_eq_mul]
  exact .sum_antidiagonal Lin.id.fst ((Geo.choose Lin.id.fst.fst Lin.id.snd.fst).mul
    (((hf.fam Lin.id.snd.fst).mul (hg.fam Lin.id.snd.snd)).coeff Lin.id.fst.snd))

theorem Tame.mul (hf : Tame f) (hg : Tame g) : Tame (f * g) := ((hf.fam .id).mul (hg.fam .id)).tame fun _ => (mul_pow ..).symm

theorem Tame.neg (hf : Tame f) : Tame (-f) := by simpa using (Tame.C (-1)).mul hf

theorem Tame.sub (hf : Tame f) (hg : Tame g) : Tame (f - g) := sub_eq_add_neg f g ▸ hf.add hg.neg

theorem Tame.pow (hf : Tame f) (n : ℕ) : Tame (f ^ n) := (hf.fam (Lin.id.const_mul n)).tame fun _ => pow_mul ..

theorem Tame.sum (s : Finset J) {f : J → MvPowerSeries ι ℂ_[p]} (h : ∀ j, Tame (f j)) : Tame (∑ j ∈ s, f j) :=
  s.sum_induction f Tame (fun _ _ => .add) .zero fun j _ => h j

theorem Tame.prod (s : Finset J) {f : J → MvPowerSeries ι ℂ_[p]} (h : ∀ j, Tame (f j)) : Tame (∏ j ∈ s, f j) :=
  s.prod_induction f Tame (fun _ _ => .mul) .one fun j _ => h j

theorem Tame.aeval (hf : Tame f) (P : Polynomial ℤ_[p]) : Tame (Polynomial.aeval f P) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  refine .sum _ fun n => .mul ?_ (hf.pow n)
  rw [MvPowerSeries.algebraMap_apply]
  exact .C (P.coeff n)

protected theorem Tame.subst (hf : Tame f) (ha : ∀ i, Tame (a i)) (h0 : ∀ i, constantCoeff (a i) = 0) : Tame (subst a f) :=
  ((hf.fam .id).subst ha h0).tame (subst_pow (hasSubst_of_constantCoeff_zero h0) f)

theorem tame_geometric : Tame (ι := Unit) (PowerSeries.mk 1 : PowerSeries ℂ_[p]) := by
  have h : GeoFam (ι := Unit) fun n : ℕ => (PowerSeries.mk 1 : PowerSeries ℂ_[p]) ^ (n + 1) := by
    have := Geo.choose (p := p) (X := ℕ × (Unit →₀ ℕ)) (Lin.id.fst.add (Lin.id.snd.finsupp_apply ())) Lin.id.fst
    refine this.congr fun z => ?_
    dsimp only
    rw [PowerSeries.mk_one_pow_eq_mk_choose_add, ← PowerSeries.coeff_def rfl, PowerSeries.coeff_mk]
  have k : Tame (ι := Unit) (1 - PowerSeries.X : PowerSeries ℂ_[p]) := Tame.one.sub (.X ())
  refine (h.mul k.geo.fam).tame fun n => ?_
  rw [pow_succ, mul_assoc, PowerSeries.mk_one_mul_one_sub_eq_one, mul_one]

theorem Tame.inverse (hf : Tame f) (h : f * g = 1) {u : ℤ_[p]} (hu : IsUnit u) (h0 : constantCoeff f = algebraMap ℤ_[p] ℂ_[p] u) :
    Tame g := by
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have k : constantCoeff (1 - C (algebraMap ℤ_[p] ℂ_[p] v) * f) = 0 := by
    rw [map_sub, map_mul, h0, constantCoeff_C, ← map_mul, hv, map_one, map_one, sub_self]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero k
  have e := congrArg (PowerSeries.substAlgHom hs) (PowerSeries.mk_one_mul_one_sub_eq_one ℂ_[p])
  rw [map_mul, map_sub, map_one, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom, PowerSeries.subst_def] at e
  convert (tame_geometric.subst (fun _ => Tame.one.sub ((Tame.C v).mul hf)) fun _ => k).mul (.C v) using 1
  exact (left_inv_eq_right_inv (by linear_combination e) h).symm

variable {y z : PowerSeries ℂ_[p]} {q : Polynomial ℤ_[p]}

theorem geoSeries_iff : GeoSeries y ↔ GeoMv (ι := Unit) y :=
  ⟨fun h => (h.coeff (Lin.id.finsupp_apply ())).congr fun m => by rw [PowerSeries.coeff_def rfl],
    fun h => Geo.comp h (Lin.id.single ())⟩

theorem GeoSeries.subst (hy : GeoSeries y) (hf : Tame f) (h0 : constantCoeff f = 0) : GeoMv (y.subst f) :=
  ((geoSeries_iff.1 hy).fam.subst (fun _ => hf) fun _ => h0).at (0 : ℕ)

theorem Tame.exp (hf : Tame f) (h0 : constantCoeff f = 0) :
    GeoMv ((PowerSeries.rescale (dworkPi p) (PowerSeries.exp ℂ_[p])).subst f) :=
  GeoSeries.subst ((Geo.pow_div_factorial .id).congr fun n => by simp [div_eq_mul_inv]) hf h0

theorem tame_polynomial (P : Polynomial ℤ_[p]) : Tame (ι := Unit) (P.map (algebraMap ℤ_[p] ℂ_[p])).toPowerSeries := by
  rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
  exact .sum _ fun n => (Tame.C _).mul ((Tame.X ()).pow n)

theorem mul_inv_polynomial (hq : IsUnit (q.coeff 0)) :
    (q.map (algebraMap ℤ_[p] ℂ_[p])).toPowerSeries * (q.map (algebraMap ℤ_[p] ℂ_[p])).toPowerSeries⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [Polynomial.constantCoeff_coe, Polynomial.coeff_map]; exact (hq.map _).ne_zero)

theorem tame_inv (hq : IsUnit (q.coeff 0)) : Tame (ι := Unit) (q.map (algebraMap ℤ_[p] ℂ_[p])).toPowerSeries⁻¹ :=
  (tame_polynomial q).inverse (mul_inv_polynomial hq) hq ((Polynomial.constantCoeff_coe _).trans (Polynomial.coeff_map ..))

theorem tame_rational (hq : IsUnit (q.coeff 0)) {P : Polynomial ℤ_[p]}
    (h : (q.map (algebraMap ℤ_[p] ℂ_[p]) : Polynomial ℂ_[p]) * y = (P.map (algebraMap ℤ_[p] ℂ_[p]) : Polynomial ℂ_[p])) :
    Tame (ι := Unit) y := by
  have := (tame_polynomial P).mul (tame_inv hq)
  rwa [← h, mul_right_comm, mul_inv_polynomial hq, one_mul] at this

theorem geoSeries_polynomial (P : Polynomial ℂ_[p]) : GeoSeries (P : PowerSeries ℂ_[p]) := .coe P

theorem GeoSeries.of_mul (hq : IsUnit (q.coeff 0)) (h : GeoSeries ((q.map (algebraMap ℤ_[p] ℂ_[p])).toPowerSeries * y)) :
    GeoSeries y := by
  have := h.mul (geoSeries_iff.2 (tame_inv hq).geo)
  rwa [mul_right_comm, mul_inv_polynomial hq, one_mul] at this

open Trace Finset in
theorem geoSeries_overconvergent (hq : IsUnit (q.coeff 0)) {f : PowerSeries ℤ_[p]} (h : Overconvergent q f) :
    GeoSeries (f.map (algebraMap ℤ_[p] ℂ_[p])) := by
  have hu := (Trace.Padic.stable hq).toUnital
  obtain ⟨ε, hε, b, hb⟩ := Trace.Padic.isOver h
  rw [hu.within_iff_coord hε.le] at hb
  set Q := q.map (algebraMap ℤ_[p] ℂ_[p])
  set y := f.map (algebraMap ℤ_[p] ℂ_[p])
  have hd (j : ℕ) (i : Fin (Q.natDegree + 1)) : ((Q.natDegree + 1) * j + i) / (Q.natDegree + 1) = j := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.2, add_zero]
  have hs (d n : ℕ) (u : ℕ → ℂ_[p]) : ∑ k ∈ range (d * n), u k = ∑ i : Fin d, ∑ j ∈ range n, u (d * j + i) := by
    induction n with
    | zero => simp
    | succ n ih => simp only [mul_add_one, sum_range_succ, sum_add_distrib]; rw [sum_range_add, ih, sum_range]
  refine Geo.congr ?_ fun m => hu.coeff_proj (Nat.lt_add_one m) y
  simp only [hu.proj_eq_sum, map_sum, hs, basis, hd, map_smul, smul_eq_mul]
  refine .finset_sum _ fun i => .sum_range (by fun_prop) (.mul ?_ ?_)
  · have := geo_decay (f := fun j => coord Q ((Q.natDegree + 1) * j + i) y) (C := b) (Real.exp_pos (-ε)) (by simpa)
      fun j => (hb _).trans (by rw [hd, ← Real.exp_nat_mul, mul_comm (-ε)])
    exact (this.comp (Lin.id (X := ℕ × ℕ)).snd :)
  · exact (((tame_inv hq).fam (by fun_prop)).mul ((Tame.X ()).fam (by fun_prop))).coeff (Lin.id.fst.single ())

end PCurvatureTheory.Diag
