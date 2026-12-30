import PCurvature.Basic.ZeroCurvature
import PCurvature.Frobenius.IrreducibleReduction
import Mathlib.Data.Nat.Prime.Factorial

noncomputable section
namespace PCurvatureTheory.Frob
open Polynomial Matrix Filter Below
open scoped PowerSeries
variable {O k F ι κ : Type} [CommRing O] [Field k] [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ] {p m b W : ℕ}

namespace Antecedent

def part (p r : ℕ) : O⟦X⟧ →+ O⟦X⟧ := .mk' (fun f => .mk fun n => f.coeff (p * n + r)) fun _ _ => by ext; simp

theorem coeff_part (r n : ℕ) (f : O⟦X⟧) : (part p r f).coeff n = f.coeff (p * n + r) := by simp [part]

theorem part_mul {r : ℕ} (l : r < p) (f y : O⟦X⟧) : part p r (f * y.expand p l.ne_bot) = part p r f * y := by
  have hp : p ≠ 0 := l.ne_bot
  ext n
  rw [coeff_part, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine (Finset.sum_of_injOn (fun x => (p * x.1 + r, p * x.2)) (fun x _ y _ e => by simpa [Prod.ext_iff, hp] using e)
    (fun x h => by simp at h ⊢; rw [← h]; ring) (fun ⟨a, b⟩ h no => ?_) (by simp [coeff_part])).symm
  rw [PowerSeries.coeff_expand_of_not_dvd, mul_zero]
  rintro ⟨c, rfl⟩
  simp at h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show c ≤ n by by_contra! l; nlinarith)
  exact no ⟨(d, c), by simp [add_comm], by simp; linarith⟩

theorem exists_solution [IsDomain O] [CharZero O] (T : Sys O ι) {L : ℕ} (h : ∀ n ≤ L, ∀ i j, (n.factorial : O) ∣ (higher T.q T.A n i j).coeff 0) :
    ∃ Y : Matrix ι ι O⟦X⟧, Y.map PowerSeries.constantCoeff = 1 ∧ ∀ i j, .X ^ L ∣ error T Y i j := by
  let f := algebraMap O (FractionRing O)
  have inj : Function.Injective f := IsFractionRing.injective _ _
  obtain ⟨Y, e, hY⟩ := exists_cut inj (T.map f).solves_fund (L := L) fun i j n l => by
    obtain ⟨c, e⟩ := h n l i j
    refine ⟨T.unit.unit⁻¹.1 ^ n * c, ?_⟩
    simp [Sys.fund, Sys.map, higher_map, e, Rat.smul_def]; field_simp [n.factorial_ne_zero]
  refine ⟨Y, Matrix.ext fun i j => inj ?_, hY⟩
  have := congr($((T.map f).constantCoeff_fund) i j)
  simpa [one_apply, apply_ite f] using (e i j 0 L.zero_le).trans (by simpa [one_apply] using this)

theorem derivative_mul (A B : Matrix ι ι O⟦X⟧) : (A * B).map (PowerSeries.derivative (R := O)) =
    A.map (PowerSeries.derivative (R := O)) * B + A * B.map (PowerSeries.derivative (R := O)) := by
  ext1 i j; simp [mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]

theorem derivative_mem {T T' : Sys O ι} {Y Z g : Matrix ι ι O⟦X⟧} {I : Ideal O⟦X⟧} (hp : p ≠ 0) (hZ : ∀ i j, error T.dual Z i j ∈ I)
    (hY : ∀ i j, (error T' Y i j).expand p hp ∈ I) (hg : ∀ i j, defect p T T' g i j ∈ I) (i j) :
    PowerSeries.derivative ((Zᵀ * g * Y.map (PowerSeries.expand p hp)) i j) ∈ I := by
  have coe (a : O[X]) : (a : O⟦X⟧).expand p hp = (expand O p a : O[X]) := by
    ext n; simp [PowerSeries.coeff_expand, coeff_expand hp.bot_lt]
  have cast : ((p : O[X]) : O⟦X⟧) = p := map_natCast coeToPowerSeries.ringHom p
  have der (y : O⟦X⟧) : PowerSeries.derivative (y.expand p hp) = (PowerSeries.derivative y).expand p hp * (p * .X ^ (p - 1)) := by
    simp [PowerSeries.expand_apply, PowerSeries.derivative_subst (PowerSeries.HasSubst.X_pow hp)]
  have hY (i j) : error (T'.expand p hp) (Y.map (PowerSeries.expand p hp)) i j ∈ I := by
    convert I.mul_mem_left (p * .X ^ (p - 1)) (hY i j) using 1
    simp [error_apply, Sys.expand, coe, cast, der, mul_assoc, ← Finset.mul_sum]; ring
  generalize Y.map (PowerSeries.expand p hp) = Y at hY
  have u (S : Sys O ι) : IsUnit (S.q : O⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.2 (by simpa using S.unit)
  have : ((T.q : O⟦X⟧) * (T'.expand p hp).q) • (Zᵀ * g * Y).map (PowerSeries.derivative (R := O)) =
      ((T'.expand p hp).q : O⟦X⟧) • ((error T.dual Z)ᵀ * (g * Y)) + Zᵀ * defect p T T' g * Y + (T.q : O⟦X⟧) • (Zᵀ * g * error (T'.expand p hp) Y) := by
    have a : (T.dual.A.map fun a : O[X] => (a : O⟦X⟧))ᵀ = -T.A.map fun a : O[X] => (a : O⟦X⟧) := by ext1; simp [Sys.dual]
    have b : ((T'.expand p hp).A.map fun a : O[X] => (a : O⟦X⟧)) =
      ((p : O⟦X⟧) * .X ^ (p - 1)) • T'.A.map fun a => ((expand O p a : O[X]) : O⟦X⟧) := by ext1; simp [Sys.expand, cast]
    simp only [derivative_mul, error, defect, transpose_sub, transpose_smul, transpose_mul, a, b, transpose_map]
    simp only [Sys.dual, Sys.expand, add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, neg_mul, mul_neg]
    ext1 i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have := congr($this i j)
  rw [Matrix.smul_apply, smul_eq_mul, map_apply] at this
  rw [← I.unit_mul_mem_iff_mem ((u T).mul (u (T'.expand p hp))), this]
  exact add_mem (add_mem (I.mul_mem_left _ (sum_mem fun a _ => I.mul_mem_right _ (hZ a i)))
    (sum_mem fun a _ => I.mul_mem_right _ (sum_mem fun c _ => I.mul_mem_left _ (hg c a)))) (I.mul_mem_left _ (sum_mem fun a _ => I.mul_mem_left _ (hY a j)))

theorem dvd_of_sq (hO : Adic O p) {n : ℕ} (ne : n ≠ 0) (l : n < p * p) {c : O} (d : (p : O) ^ 2 ∣ c * n) : (p : O) ∣ c := by
  have := hO.domain; have := Fact.mk hO.prime
  by_contra no
  rw [(hO.isUnit_iff.2 no).dvd_mul_left, ← (hO.associated ne).dvd_iff_dvd_right, pow_dvd_pow_iff hO.irreducible.ne_zero hO.irreducible.not_isUnit,
    ← padicValNat_dvd_iff_le ne, sq] at d
  exact l.not_ge (Nat.le_of_dvd ne.bot_lt d)

theorem eq_zero {T : Sys k ι} {D : ℕ} (irr : IrredBelow T D W) (hp : p ≠ 0) {Y : Matrix ι ι k⟦X⟧} (y : Y.map PowerSeries.constantCoeff = 1)
    (hY : ∀ i j, .X ^ W ∣ error T Y i j) {G : ι → k[X]} (deg : ∀ a, (G a).natDegree ≤ D * p) {v : ι → k} (hv : v ≠ 0)
    (d : .X ^ (p * W) ∣ ∑ a, (G a : k⟦X⟧) * (∑ j, Y a j * .C (v j)).expand p hp) (a) : G a = 0 := by
  ext n
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.1 hv
  have l := Nat.mod_lt n hp.bot_lt
  let h (a) := (part p (n % p) (G a : k⟦X⟧)).trunc (D + 1)
  have e (a) : h a = part p (n % p) (G a : k⟦X⟧) := by
    ext i
    simp only [h, coeff_coe, PowerSeries.coeff_trunc, coeff_part, ite_eq_left_iff]
    exact fun l => (coeff_eq_zero_of_natDegree_lt (by nlinarith [deg a, (n % p).zero_le, not_lt.1 l])).symm
  have := irr (.of fun j a => C (v j) * h a) Y (fun j a => (natDegree_C_mul_le _ _).trans (Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _))) hY (by
    have : .X ^ W ∣ part p (n % p) (∑ a, (G a : k⟦X⟧) * (∑ j, Y a j * .C (v j)).expand p hp) := PowerSeries.X_pow_dvd_iff.2 fun i hi => by
      rw [coeff_part]; exact PowerSeries.X_pow_dvd_iff.1 d _ (by nlinarith)
    rw [map_sum] at this
    simp only [part_mul l, Finset.mul_sum] at this
    rw [Finset.sum_comm] at this
    simpa [Matrix.trace, mul_apply, e, mul_comm, mul_left_comm, mul_assoc] using this)
  rw [show Y.map (fun y => C y.constantCoeff) = (Y.map PowerSeries.constantCoeff).map C from rfl, y] at this
  have : h a = 0 := by simpa [hj] using congr($this j a)
  simpa [this, coeff_part, Nat.div_add_mod] using congr(PowerSeries.coeff (n / p) $((e a).symm))

theorem det_ne_zero (hO : Adic O p) [CharP k p] {π : O →+* k} {T T' : Framed O ι κ m b} (l : W < p)
    (irr : IrredBelow (T'.toSys.map π) ((b + 1) * (2 * b + 1)) W)
    (flat : ∀ n ≤ p * W, ∀ i j, (n.factorial : O) ∣ (higher T.q (-T.Aᵀ) n i j).coeff 0) (h : Tower p π T T') :
    ∃ G, Cartier p (T.map π) (T'.map π) G ∧ G.det ≠ 0 := by
  have := hO.domain; have := hO.charZero; have hp := hO.prime.ne_zero
  obtain ⟨_, h⟩ := h
  obtain ⟨g, G, hG, red, hg⟩ := h 2
  obtain ⟨Z, z, hZ⟩ := exists_solution T.dual flat
  obtain ⟨Y, y, hY⟩ := exists_solution T'.toSys (L := W) fun n h _ _ => (hO.isUnit_natCast (by rw [hO.prime.dvd_factorial]; omega)).dvd
  have mem := derivative_mem (Y := Y) (Z := Z) (g := g) (I := .span {(p : O⟦X⟧) ^ 2, .X ^ (p * W)}) hp
    (fun i j => Ideal.mem_of_dvd _ (hZ i j) (Ideal.subset_span (by simp)))
    (fun i j => Ideal.mem_of_dvd _ (_root_.map_dvd _ (hY i j)) (Ideal.subset_span (by simp [pow_mul])))
    fun i j => Ideal.mem_of_dvd _ (hg i j).1 (Ideal.subset_span (by simp))
  let r := (PowerSeries.map π).mapMatrix (m := ι)
  obtain ⟨U, hU⟩ : ∃ U, U * r (Zᵀ * g * Y.map (PowerSeries.expand p hp)) =
      G.map (fun a : k[X] => (a : k⟦X⟧)) * (r Y).map (PowerSeries.expand p hp) := by
    have : IsUnit Zᵀ.det := PowerSeries.isUnit_iff_constantCoeff.2 (by simp [RingHom.map_det, z])
    refine ⟨((T.q.map π : k[X]) : k⟦X⟧) ^ ((2 * b + 1) * p) • r Zᵀ⁻¹, ?_⟩
    rw [Matrix.smul_mul, ← map_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ this, map_mul, ← Matrix.smul_mul]
    congr 1 <;> ext1 i j
    · exact red i j
    · simp [r, PowerSeries.map_expand]
  refine ⟨G, hG, fun zero => hG.ne_zero ?_⟩
  have det : (r (Zᵀ * g * Y.map (PowerSeries.expand p hp))).det = 0 := by
    have : ((T.q.map π : k[X]) : k⟦X⟧) ^ ((2 * b + 1) * p) • r g = coeToPowerSeries.ringHom.mapMatrix G := Matrix.ext red
    have := congr(Matrix.det $this)
    rw [← RingHom.map_det _ G, zero, det_smul, map_zero] at this
    have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ (coe_eq_zero_iff.not.2 (T.toSys.map π).q_ne_zero)))
    simp only [map_mul, det_mul, this, mul_zero, zero_mul]
  generalize Zᵀ * g * Y.map (PowerSeries.expand p hp) = c at mem hU det
  obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.2 (show (PowerSeries.constantCoeff.mapMatrix (r c)).det = 0 by rw [← RingHom.map_det, det, map_zero])
  have d (i) : .X ^ (p * W) ∣ (r c *ᵥ fun j => .C (v j)) i := PowerSeries.X_pow_dvd_iff.2 fun n hn => by
    simp only [mulVec, dotProduct, map_sum, PowerSeries.coeff_mul_C]
    obtain _ | n := n
    · simpa [mulVec, dotProduct] using congr($e i)
    refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left ((hO.map_eq_zero π).2 (dvd_of_sq hO n.succ_ne_zero (by nlinarith) ?_)) _
    obtain ⟨s, t, e⟩ := Ideal.mem_span_pair.1 (mem i j)
    have := congr(PowerSeries.coeff n $e)
    rw [map_add, PowerSeries.X_pow_dvd_iff.1 (dvd_mul_left _ t) n (by omega), add_zero, PowerSeries.coeff_derivative] at this
    exact (pow_dvd_series.1 (dvd_mul_left _ s) n).trans (by rw [this, Nat.cast_succ]; rfl)
  ext1 i a
  refine eq_zero irr hp (Y := r Y) ?_ (fun i j => by simpa [r, error_map] using _root_.map_dvd (PowerSeries.map π) (hY i j)) (hG.degree i) hv ?_ a
  · exact congr(π.mapMatrix $y).trans (map_one _)
  have : .X ^ (p * W) ∣ (U *ᵥ r c *ᵥ fun j => .C (v j)) i := Finset.dvd_sum fun a _ => (d a).mul_left _
  rw [mulVec_mulVec, hU, ← mulVec_mulVec] at this
  simpa [mulVec, dotProduct, PowerSeries.expand_C] using this

end Antecedent

theorem eventually_invertible [NumberField F] {M : ℕ} {T T' : Framed (away F M) ι κ m b} (flat : (T.toSys.map (away F M).subtype).Flat)
    (irr : (T'.toSys.map (away F M).subtype).Irred) :
    ∀ᶠ p in atTop, ∀ (O k : Type) [CommRing O] [Field k] [CharP k p], Adic O p → ∀ (f f' : away F M →+* O) (π : O →+* k),
      Tower p π (T.map f) (T'.map f') → ∃ G, Cartier p ((T.map f).map π) ((T'.map f').map π) G ∧ G.det ≠ 0 := by
  obtain ⟨W, h⟩ := eventually_irredBelow irr ((b + 1) * (2 * b + 1))
  obtain ⟨N, pos, int⟩ := flat.dual.exists_higher
  filter_upwards [h, eventually_gt_atTop (W + N + 1)] with p h l O k _ _ _ hO f f' π
  refine Antecedent.det_ne_zero hO (W := W) (by omega) ?_ fun n hn i j => ?_
  · simpa [Framed.map, Sys.map, Polynomial.map_map, Function.comp_def] using h k (π.comp f')
  have map {R : Type} [CommRing R] (f : away F M →+* R) :
      (higher (T.toSys.map f).q (-(T.toSys.map f).Aᵀ) n i j).coeff 0 = f ((higher T.q (-T.Aᵀ) n i j).coeff 0) := by
    rw [← coeff_map, ← map_apply (f := Polynomial.map f), ← higher_map]; simp [Sys.map, Matrix.map_neg, transpose_map]
  have d : (n.factorial : away F M) ∣ (N ^ n * thin n : ℕ) * (higher T.q (-T.Aᵀ) n i j).coeff 0 :=
    ⟨⟨_, 0, by rw [pow_zero, one_mul]; exact int n i j 0⟩, Subtype.ext (by simp [Sys.dual, map]; field_simp [n.factorial_ne_zero])⟩
  have := _root_.map_dvd f d
  rw [map_mul, map_natCast, map_natCast, (hO.isUnit_natCast _).dvd_mul_left, ← map] at this
  · exact this
  refine hO.prime.not_dvd_mul (fun d => by have := Nat.le_of_dvd pos (hO.prime.dvd_of_dvd_pow d); omega) fun d => ?_
  have := hO.prime.factorization_pos_of_dvd (thin_pos n).ne' d
  rw [factorization_thin hO.prime, Nat.div_eq_of_lt (hn.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hO.prime.pos))] at this
  omega

end PCurvatureTheory.Frob
