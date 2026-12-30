import PCurvature.Frobenius.Defs
import PCurvature.ConjugateConnections.Defs
import PCurvature.Frobenius.Divisibility
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Field.ZMod

noncomputable section
namespace PCurvatureTheory.Frob.Lengths
open Polynomial Matrix Conjugate Filter
open scoped PowerSeries
variable {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι] {p N : ℕ}

def ser : R[X] →+* R⟦X⟧ := coeToPowerSeries.ringHom

theorem ser_apply (a : R[X]) : ser a = a := rfl

@[simp] theorem map_ser (f : R →+* R') (a : R[X]) : (ser a).map f = ser (a.map f) := by ext; simp [ser_apply]

theorem pair_eq (h : Matrix ι ι R[X]) (Y) : pair h Y = ∑ i, ∑ j, ser (h i j) * Y j i := rfl

theorem pair_change {u : R[X]} {Y Y' : Matrix ι ι R⟦X⟧} {G : Matrix ι ι R[X]} {P : Matrix ι ι R}
    (e : ser u • Y' = G.map ser * Y * P.map PowerSeries.C) (h) : ser u * pair h Y' = pair (P.map C * h * G) Y := by
  have : (P.map C).map ser = P.map PowerSeries.C := by ext1; simp [ser_apply]
  change ser u • (h.map ser * Y').trace = ((P.map C * h * G).map ser * Y).trace
  rw [← trace_smul, ← Matrix.mul_smul, e, ← mul_assoc, trace_mul_comm]
  simp only [Matrix.map_mul, this, mul_assoc]

theorem coeff_mul_expand (hp : p ≠ 0) (a : R[X]) (y : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k ((contract p a : R⟦X⟧) * y) = PowerSeries.coeff (p * k) ((a : R⟦X⟧) * PowerSeries.expand p hp y) := by
  rw [PowerSeries.eq_X_pow_mul_shift_add_trunc (k + 1) y]
  simp only [map_add, map_mul, mul_add, map_pow, PowerSeries.expand_X, ← pow_mul, mul_left_comm _ (_ ^ _), PowerSeries.coeff_X_pow_mul', ← Fund.coe_expand,
    ← Polynomial.coe_mul, ← contract_mul_expand hp, coeff_coe, coeff_contract hp]
  simp [hp, mul_comm]

theorem exists_order [Finite R] (hp : 2 ≤ p) {u : R[X]} {Y : Matrix ι ι R⟦X⟧} {G : Matrix ι ι R[X]} {P : Matrix ι ι R}
    (e : ser u • Y = G.map ser * Y.map (PowerSeries.expand p (by omega)) * P.map PowerSeries.C) (unit : IsUnit (ser u • Y))
    (ind : ∀ h, pair h Y = 0 → h = 0) :
    ∃ w, ∀ (N : ℕ) (h : Matrix ι ι R[X]), (∀ i j, (h i j).degree < N) → .X ^ (w * N) ∣ pair h Y → h = 0 := by
  have p0 : p ≠ 0 := by omega
  obtain ⟨D, hD⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => eventually_gt_atTop (G i j).natDegree).exists
  have fin : {h : Matrix ι ι R[X] | ∀ i j, (h i j).natDegree ≤ 1 + D}.Finite :=
    .of_finite_image (f := fun h i j (k : Fin (1 + D + 1)) => (h i j).coeff k) (Set.toFinite _) fun h a h' b e => Matrix.ext fun i j =>
      (ext_iff_natDegree_le (a i j) (b i j)).2 fun k l => congr($e i j ⟨k, Nat.lt_succ_of_le l⟩)
  have (h : Matrix ι ι R[X]) : ∀ᶠ W in atTop, .X ^ W ∣ pair h Y → h = 0 := by
    by_contra! c
    refine c.exists.choose_spec.2 (ind h (PowerSeries.ext fun k => ?_))
    obtain ⟨W, d, l⟩ := (c.and_eventually (eventually_gt_atTop k)).exists
    exact PowerSeries.X_pow_dvd_iff.1 d.1 k l
  obtain ⟨W, hW⟩ := (fin.eventually_all.2 fun h _ => this h).exists
  have step (t : ℕ) (h : Matrix ι ι R[X]) (deg : ∀ i j, (h i j).natDegree ≤ p ^ t + D) (d : .X ^ (W * p ^ t) ∣ pair h Y) : h = 0 := by
    induction t generalizing h with
    | zero => exact hW h deg (by simpa using d)
    | succ t ih =>
      set H := P.map C * h * G with hH
      have low (i j) : (H i j).natDegree < (p ^ t + D) * p := by
        have := hD i j
        refine lt_of_le_of_lt (b := p ^ (t + 1) + D + (D - 1)) (natDegree_sum_le_of_forall_le _ _ fun b _ => natDegree_mul_le_of_le
          (natDegree_sum_le_of_forall_le _ _ fun a _ => (natDegree_C_mul_le _ _).trans (deg a b)) (Nat.le_sub_one_of_lt (hD b j))) ?_
        have := Nat.mul_le_mul_left D hp
        rw [add_mul, pow_succ]; omega
      have part (r) (hr : r ≤ p) : H.map (fun a => contract p (X ^ r * a)) = 0 := by
        refine ih _ (fun i j => natDegree_le_iff_coeff_eq_zero.2 fun k l => ?_) (PowerSeries.X_pow_dvd_iff.2 fun k l => ?_)
        · have := Nat.mul_le_mul_right p l
          have := low i j
          rw [Matrix.map_apply, coeff_contract p0, coeff_X_pow_mul', coeff_eq_zero_of_natDegree_lt (by rw [Nat.succ_mul] at *; omega), ite_self]
        · rw [← PowerSeries.X_pow_dvd_iff.1 ((d.mul_left (ser u)).mul_left (.X ^ r)) (p * k) (by rw [pow_succ]; nlinarith), pair_change e]
          simp [pair_eq, ser_apply, coeff_mul_expand p0, Finset.mul_sum, mul_assoc, hH]
      have : H = 0 := by
        ext i j k
        have := Nat.mod_lt k p0.bot_lt
        have e : (k / p + 1) * p = k + (p - k % p) := by have := Nat.div_add_mod' k p; rw [add_mul]; omega
        simpa [coeff_contract p0, e] using congr(($(part (p - k % p) (Nat.sub_le _ _)) i j).coeff (k / p + 1))
      have c : (P.map C).map ser = P.map PowerSeries.C := by ext1; simp [ser_apply]
      simp only [e, IsUnit.mul_iff] at unit
      replace := congr(Matrix.map $this ser)
      rw [Matrix.map_zero _ (map_zero _), hH, Matrix.map_mul, Matrix.map_mul, c, unit.1.1.mul_left_eq_zero, unit.2.mul_right_eq_zero] at this
      ext1 i j
      simpa [ser_apply] using congr($this i j)
  refine ⟨W * p, fun N h deg d => ?_⟩
  obtain rfl | N0 := eq_or_ne N 0
  · ext1 i j; simpa using deg i j
  refine step (Nat.log p N + 1) h (fun i j => ?_) ((pow_dvd_pow _ ?_).trans d)
  · exact (natDegree_le_of_degree_le (deg i j).le).trans (le_add_right (Nat.lt_pow_succ_log_self hp N).le)
  · rw [pow_succ', mul_assoc]; gcongr; exact Nat.pow_log_le_self p N0

theorem coeff_pair {h : Matrix ι ι R[X]} (deg : ∀ i j, (h i j).degree < N) (Y : Matrix ι ι R⟦X⟧) (l : ℕ) :
    (pair h Y).coeff l = ∑ x : ι × ι × Fin N, PowerSeries.coeff l (.X ^ x.2.2.1 * Y x.2.1 x.1) * (h x.1 x.2.1).coeff x.2.2 := by
  simp only [pair_eq, map_sum, Fintype.sum_prod_type]
  congr! 2 with i _ j _
  have := (sum_fin (fun n a => C a * X ^ n) (by simp) (deg i j)).trans (sum_C_mul_X_pow_eq _)
  conv_lhs => rw [← this, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ser_apply, Polynomial.coe_mul, coe_C, Polynomial.coe_pow, coe_X, mul_assoc, PowerSeries.coeff_C_mul]
  exact mul_comm _ _

theorem isUnit_of_initial {Y : Matrix ι ι R⟦X⟧} (h : Y.map PowerSeries.constantCoeff = 1) : IsUnit Y := by
  simp [isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, h]

theorem isUnit_ser {u : R[X]} (h : IsUnit (u.coeff 0)) : IsUnit (ser u) := by simpa [PowerSeries.isUnit_iff_constantCoeff, ser_apply]

variable [Fact p.Prime] {T : Sys ℤ_[p] ι} (Φ : Crystal T)

theorem order_mod : ∃ w, ∀ (N : ℕ) (h : Matrix ι ι (ZMod p)[X]), (∀ i j, (h i j).degree < N) →
    .X ^ (w * N) ∣ pair h (Φ.Y.map (PowerSeries.map PadicInt.toZMod)) → h = 0 := by
  set π := PadicInt.toZMod (p := p)
  have ker (y : ℤ_[p]⟦X⟧) : y.map π = 0 ↔ (p : ℤ_[p]⟦X⟧) ∣ y := by
    have (x : ℤ_[p]) : π x = 0 ↔ (p : ℤ_[p]) ∣ x := by rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    simp only [PowerSeries.ext_iff, PowerSeries.coeff_map, map_zero, this, natCast_dvd_series]
  have (i j : ι) : ∀ᶠ k in atTop, ∃ G, ser G = ser (T.q.map π ^ k) * (Φ.g i j).map π := by
    obtain ⟨k, G, -, -, h⟩ := (Φ.overconvergent i j).choose_spec 1
    rw [pow_one, ← ker] at h
    simp only [← ser_apply, map_sub, map_mul, map_pow, map_ser, sub_eq_zero] at h
    filter_upwards [eventually_ge_atTop k] with l hl
    exact ⟨T.q.map π ^ (l - k) * G.map π, by simp [← h, ← mul_assoc, ← pow_add, hl]⟩
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => eventually_all.2 (this i)).exists
  choose G hG using hk
  refine exists_order (u := T.q.map π ^ k) (G := of G) (P := Φ.ginv.map fun y => π y.constantCoeff) (Fact.out : p.Prime).two_le ?_ ?_ fun h e => ?_
  · let c : ℤ_[p]⟦X⟧ →+* ℤ_[p]⟦X⟧ := PowerSeries.C.comp PowerSeries.constantCoeff
    have e : Φ.Y * Φ.g.map c * Φ.ginv.map c = _ := congr($Φ.horizontal.symm * Φ.ginv.map c)
    rw [mul_assoc, ← Matrix.map_mul, Φ.mul_inverse₂, Matrix.map_one _ c.map_zero c.map_one, mul_one] at e
    rw [show (of G).map ser = ser (T.q.map π ^ k) • Φ.g.map (PowerSeries.map π) from Matrix.ext hG, Matrix.smul_mul, Matrix.smul_mul]
    conv_lhs => rw [e, Matrix.map_mul, Matrix.map_mul]
    congr 2
    · congr 1; ext1; simp [PowerSeries.map_expand]
    · ext1; simp [c]
  · rw [Algebra.smul_def, map_pow]
    exact (((isUnit_ser (T.map π).unit).pow k).map _).mul ((isUnit_of_initial Φ.initial).map (PowerSeries.map π).mapMatrix)
  · choose H hH using fun i j => Polynomial.map_surjective π (ZMod.ringHom_surjective π) (h j i)
    rw [pair_eq, Finset.sum_comm] at e
    ext1 i j
    simpa [hH] using Polynomial.map_dvd π (Φ.independent (of H) ((ker _).1 (by simpa [← ser_apply, hH] using e)) j i)

theorem order : ∃ w, ∀ (R : Type) [CommRing R] (f : ℤ_[p] →+* R) (N : ℕ) (h : Matrix ι ι R[X]), (∀ i j, (h i j).degree < N) →
    ∀ i j k, ∃ c : Fin (w * N) → ℤ_[p], (h i j).coeff k = ∑ l, f (c l) * (pair h (Φ.Y.map (PowerSeries.map f))).coeff l := by
  refine (order_mod Φ).imp fun w hw R _ f N h deg i j k => ?_
  obtain l | l := le_or_gt N k
  · exact ⟨0, by simpa using (degree_lt_iff_coeff_zero _ _).1 (deg i j) k l⟩
  set π := PadicInt.toZMod (p := p)
  let M : Matrix (Fin (w * N)) (ι × ι × Fin N) ℤ_[p] := of fun l x => PowerSeries.coeff l (.X ^ x.2.2.1 * Φ.Y x.2.1 x.1)
  have hM {R : Type} [CommRing R] (f : ℤ_[p] →+* R) {h : Matrix ι ι R[X]} (deg : ∀ i j, (h i j).degree < N) :
      M.map f *ᵥ (fun x => (h x.1 x.2.1).coeff x.2.2) = fun l => (pair h (Φ.Y.map (PowerSeries.map f))).coeff l.1 := by
    ext l
    simp only [coeff_pair deg, mulVec, dotProduct, M, Matrix.map_apply, of_apply, ← PowerSeries.coeff_map, map_mul, map_pow, PowerSeries.map_X]
  obtain ⟨B, hB⟩ := (toLin' (M.map π)).exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 fun x e => by
    let h : Matrix ι ι (ZMod p)[X] := of fun i j => (degreeLTEquiv _ N).symm fun k => x (i, j, k)
    have deg (i j) : (h i j).degree < N := mem_degreeLT.1 (Subtype.prop _)
    have hx : (fun x : ι × ι × Fin N => (h x.1 x.2.1).coeff x.2.2) = x := funext fun y => 
      congrFun ((degreeLTEquiv _ N).apply_symm_apply fun k => x (y.1, y.2.1, k)) y.2.2
    rw [toLin'_apply, ← hx, hM π deg] at e
    rw [← hx, hw N h deg (PowerSeries.X_pow_dvd_iff.2 fun l hl => congr($e ⟨l, hl⟩))]
    rfl
  let A : Matrix _ _ ℤ_[p] := B.toMatrix'.map fun x => x.val
  have hA : (A * M).map π = 1 := by
    rw [Matrix.map_mul, show A.map π = B.toMatrix' by ext; simp [A, -ZMod.natCast_val, ZMod.natCast_zmod_val]]
    simpa [LinearMap.toMatrix'_comp] using congr(LinearMap.toMatrix' $hB)
  have := IsLocalHom.of_surjective π (ZMod.ringHom_surjective π)
  have inv := nonsing_inv_mul (A * M) (.of_map π _ (by rw [RingHom.map_det, RingHom.mapMatrix_apply, hA]; simp))
  have := congr((((A * M)⁻¹ * A).map f *ᵥ $(hM f deg)) (i, j, ⟨k, l⟩))
  rw [mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_assoc, inv, Matrix.map_one _ f.map_zero f.map_one, one_mulVec] at this
  exact ⟨_, this⟩

end PCurvatureTheory.Frob.Lengths
