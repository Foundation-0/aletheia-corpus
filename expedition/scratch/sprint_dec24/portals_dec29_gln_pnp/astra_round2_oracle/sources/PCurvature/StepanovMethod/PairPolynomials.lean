import Mathlib

noncomputable section
namespace PCurvatureTheory.Stepanov
open PowerSeries
open scoped TensorProduct Polynomial

inductive Var (ι : Type) | x | w | z (i j : ι)

abbrev Poly (O ι : Type) [CommRing O] := MvPolynomial (Var ι) O

variable {O ι R R' B B' k : Type} [CommRing O] [CommRing R] [CommRing R'] [CommRing B] [CommRing B'] [Field k]

instance : Algebra O[X] (Poly O ι) := (Polynomial.aeval (MvPolynomial.X .x : Poly O ι)).toRingHom.toAlgebra

theorem algebraMap_poly (c : O[X]) : algebraMap O[X] (Poly O ι) c = Polynomial.aeval (MvPolynomial.X .x) c := rfl

def ev (g : O →+* B) (x w : B) (Z : Matrix ι ι B) : Poly O ι →+* B :=
  MvPolynomial.eval₂Hom g fun | .x => x | .w => w | .z i j => Z i j

section
variable (g : O →+* B) (x w : B) (Z : Matrix ι ι B)
@[simp] theorem ev_C (c) : ev g x w Z (.C c) = g c := by simp [ev]
@[simp] theorem ev_x : ev g x w Z (.X .x) = x := by simp [ev]
@[simp] theorem ev_w : ev g x w Z (.X .w) = w := by simp [ev]
@[simp] theorem ev_z (i j) : ev g x w Z (.X (.z i j)) = Z i j := by simp [ev]

theorem ev_algebraMap (c : O[X]) : ev g x w Z (algebraMap _ _ c) = c.eval₂ g x := by
  rw [algebraMap_poly, Polynomial.aeval_def, Polynomial.hom_eval₂, ev_x]
  congr 1
  ext; simp
end

theorem ev_coe (g : O →+* R) (w Z) (c : O[X]) : ev (ι := ι) (C.comp g) X w Z (algebraMap _ _ c) = (c.map g : R[X]) := by
  rw [ev_algebraMap, ← Polynomial.eval₂_map, Polynomial.eval₂_C_X_eq_coe]

def join : k⟦X⟧ ⊗[k] k⟦X⟧ →+* k⟦X⟧⟦X⟧ :=
  (Algebra.TensorProduct.productMap (R := k) (A := k⟦X⟧) (B := k⟦X⟧) (S := k⟦X⟧⟦X⟧) 
    ⟨C, by simp [PowerSeries.algebraMap_apply]⟩ ⟨map C, by simp [PowerSeries.algebraMap_apply]⟩).toRingHom

@[simp] theorem join_tmul (a b : k⟦X⟧) : join (a ⊗ₜ b) = C a * map C b := rfl

theorem eq_zero_of_join {t : k⟦X⟧ ⊗[k] k⟦X⟧} (h : join t = 0) : t = 0 := by
  let e := Module.Free.chooseBasis k k⟦X⟧
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left e t
  refine Finset.sum_eq_zero fun i hi => ?_
  have : c i = 0 := ext fun n => linearIndependent_iff'.1 e.linearIndependent c.support (fun i => coeff n (c i))
    (by simpa [Finsupp.sum, smul_eq_C_mul, mul_comm (e _)] using congrArg (coeff n) h) i hi
  simp [this]

theorem eventually_ne_zero {t : k⟦X⟧ ⊗[k] k⟦X⟧} (h : join t ≠ 0) :
    ∀ᶠ Q in .atTop, ∀ hQ, Algebra.TensorProduct.productMap (.id k _) (expand Q hQ) t ≠ 0 := by
  let n := (join t).order.toNat
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero_iff_ne_zero.2 (coeff_order h)
  filter_upwards [Filter.eventually_gt_atTop m] with Q hmQ hQ h0
  have key (N) (t : k⟦X⟧ ⊗[k] k⟦X⟧) : (X ^ Q) ^ N ∣ Algebra.TensorProduct.productMap (.id k _) (expand Q hQ) t -
      ∑ i ∈ Finset.range N, (X ^ Q) ^ i * coeff i (join t) := by
    induction t with
    | add a b ha hb => simpa only [map_add, mul_add, Finset.sum_add_distrib, add_sub_add_comm] using ha.add hb
    | tmul a b =>
      have := congrArg (expand Q hQ) (eq_X_pow_mul_shift_add_trunc N b)
      rw [← Polynomial.eval₂_C_X_eq_coe, eval₂_trunc_eq_sum_range] at this
      simp only [map_add, map_mul, map_pow, map_sum, expand_X, expand_C] at this
      refine ⟨a * expand Q hQ (mk fun i => coeff (i + N) b), ?_⟩
      simp only [Algebra.TensorProduct.productMap_apply_tmul, join_tmul, coeff_C_mul, coeff_map, AlgHom.id_apply,
        mul_comm ((X ^ Q) ^ _), mul_assoc, ← Finset.mul_sum]
      linear_combination a * this
  have := key (n + 1) t
  rw [h0, zero_sub, dvd_neg, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
    rw [coeff_of_lt_order_toNat i (Finset.mem_range.1 hi), mul_zero], zero_add, pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero _ (pow_ne_zero _ X_ne_zero))] at this
  exact hm (X_pow_dvd_iff.1 this m hmQ)

variable [Fintype ι] [DecidableEq ι]

def der (q : O[X]) (A : Matrix ι ι O[X]) : Derivation O (Poly O ι) (Poly O ι) :=
  MvPolynomial.mkDerivation O fun | .x => algebraMap _ _ q | .w => -algebraMap _ _ q | .z i j => ∑ l, A i l • .X (.z l j)

omit [DecidableEq ι] in
theorem ev_der {g : O →+* R} {q : O[X]} {A : Matrix ι ι O[X]} {z : R⟦X⟧} {Z : Matrix ι ι R⟦X⟧} (hz : derivative z = 0)
    (hZ : ∀ i j, (q.map g : R[X]) * derivative (Z i j) = ∑ l, ((A i l).map g : R[X]) * Z l j) (f) :
    ev (C.comp g) X (z - X) Z (der q A f) = (q.map g : R[X]) * derivative (ev (C.comp g) X (z - X) Z f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f f' h h' => simp only [map_add, h, h', mul_add]
  | mul_X f v h =>
    have : ev (C.comp g) X (z - X) Z (der q A (.X v)) = (q.map g : R[X]) * derivative (ev (C.comp g) X (z - X) Z (.X v)) := by
      cases v <;> simp only [der, MvPolynomial.mkDerivation_X, map_neg, map_sum, Algebra.smul_def, map_mul, ev_coe, ev_x, ev_w, ev_z,
        hZ, map_sub, hz, derivative_X] <;> ring
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, h, this]
    ring

def pair (g : O →+* R) (Y : Matrix ι ι R⟦X⟧) (a b : R⟦X⟧ →+* B) : Poly O ι →+* B :=
  ev (a.comp (C.comp g)) (a X) (b X - a X) (Y.map a * Y⁻¹.map b)

def generic (g : O →+* R) (Y : Matrix ι ι R⟦X⟧) : Poly O ι →+* R⟦X⟧⟦X⟧ := pair g Y C (map C)

theorem map_pair {g : O →+* R} {Y : Matrix ι ι R⟦X⟧} {a b : R⟦X⟧ →+* B} {a' b' : R⟦X⟧ →+* B'} (h : B →+* B')
    (ha : ∀ y, h (a y) = a' y) (hb : ∀ y, h (b y) = b' y) (f) : h (pair g Y a b f) = pair g Y a' b' f := by
  refine RingHom.congr_fun (f := h.comp _) (MvPolynomial.ringHom_ext (by simp [pair, ha]) fun v => ?_) f
  cases v <;> simp [pair, Matrix.mul_apply, ha, hb]

theorem generic_map {g : O →+* R} {Y : Matrix ι ι R⟦X⟧} (hY : IsUnit Y.det) (h : R →+* R') (f) :
    generic (h.comp g) (Y.map (map h)) f = map (map h) (generic g Y f) := by
  have inv : (Y.map (map h))⁻¹ = Y⁻¹.map (map h) :=
    Matrix.inv_eq_right_inv (by rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hY]; simp)
  have e (y : R⟦X⟧) : map (map h) (map C y) = map C (map h y) := by ext1; simp
  refine RingHom.congr_fun (g := (map (map h)).comp _) (MvPolynomial.ringHom_ext (by simp [generic, pair]) fun v => ?_) f
  cases v <;> simp [generic, pair, Matrix.mul_apply, inv, e]

open Algebra.TensorProduct in
theorem join_pair (g : O →+* k) (Y : Matrix ι ι k⟦X⟧) (f) :
    join (k := k) (pair g Y includeLeftRingHom includeRight.toRingHom f) = generic g Y f := map_pair _ (by simp) (by simp) f

theorem pair_eq_zero [Algebra k B] {g : O →+* k} {Y : Matrix ι ι k⟦X⟧} {f} (h : generic g Y f = 0) (a b : k⟦X⟧ →ₐ[k] B) :
    pair g Y a.toRingHom b.toRingHom f = 0 := by
  rw [← map_zero (Algebra.TensorProduct.productMap a b).toRingHom, ← eq_zero_of_join ((join_pair g Y f).trans h)]
  exact (map_pair _ (by simp) (by simp) f).symm

theorem pair_ne_zero {g : O →+* k} {Y : Matrix ι ι k⟦X⟧} {f} (h : generic g Y f ≠ 0) :
    ∀ᶠ Q in .atTop, ∀ hQ, pair g Y (.id _) (expand Q hQ).toRingHom f ≠ 0 := by
  filter_upwards [eventually_ne_zero ((join_pair g Y f).trans_ne h)] with Q H hQ h0
  exact H hQ ((map_pair (Algebra.TensorProduct.productMap (.id k _) (expand Q hQ)).toRingHom (by simp) (by simp) f).trans h0)

end PCurvatureTheory.Stepanov
