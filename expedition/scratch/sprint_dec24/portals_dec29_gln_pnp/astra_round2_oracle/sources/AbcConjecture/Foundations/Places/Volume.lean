module

public import AbcConjecture.Foundations.Places.Heights
public import AbcConjecture.Foundations.Places.Torsion
import AbcConjecture.Foundations.Places.Volume.Bounds
import AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.LinearFormLeftInverse

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

theorem margin_nonneg₂ (m : ℕ) : 0 ≤ mg m :=
  mul_nonneg m.cast_nonneg (by exact_mod_cast Real.log_natCast_nonneg (2 * m))
theorem margin_mono₂ : Monotone mg := fun m n h => by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa [mg] using margin_nonneg₂ n
  · have h' : (m : ℝ) ≤ n := Nat.cast_le.2 h
    exact mul_le_mul h' (Real.log_le_log (by positivity) (by linarith))
      (by exact_mod_cast Real.log_natCast_nonneg (2 * m)) n.cast_nonneg
theorem matrixDenom_pos {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : 0 < matrixDenom t := IntegerMatrixVolume.zero_lt_matrixDenom t
theorem castMatrix_matrixNumer {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    intCastMatrix₂ ℚ (matrixNumer t) = (matrixDenom t : ℚ) • t := IntegerMatrixVolume.castMatrix_matrixNumer_eq_smul t

namespace Degree
open Arith IntegerMatrixVolume
variable {A : Arith} (d : Degree A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}

theorem deg_bot : d.deg (⊥ : A.M.Sub ι) = 0 := IntegerMatrixVolume.deg_bot d
theorem deg_top : d.deg (⊤ : A.M.Sub ι) = 0 := IntegerMatrixVolume.deg_top d
theorem deg_tensorDirectSum {U : ι → A.M.Sub Unit} (h : ∀ j, A.Word (U j)) : d.deg (HarderNarasimhan.directSumSub U) = ∑ j, d.deg (U j) :=
  IntegerMatrixVolume.deg_tensorDirectSum_eq_sum d h
theorem deg_pi {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.Word (S j)) :
    d.deg (PP.Sub.pi S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := IntegerMatrixVolume.deg_pi d J S h

theorem ratVolume_eq (hS : A.Word S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : intCastMatrix₂ ℚ t' = (q : ℚ) • t) :
    d.ratVolume S t = d.vol S t' - FiniteLengthSystem.lg (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have hd : (matrixDenom t : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (matrixDenom_pos t).ne'
  have common : (matrixDenom t : ℤ) • t' = q • matrixNumer t := cast_injective <| by
    rw [cast_smul, cast_smul, h, castMatrix_matrixNumer, smul_smul, smul_smul, Int.cast_natCast, mul_comm]
  have h₁ := vol_smul d hS hd t'
  rw [common, vol_smul d hS hq, img_eq (Int.cast_ne_zero.2 hq) h,
    img_eq (Nat.cast_ne_zero.2 (matrixDenom_pos t).ne') (castMatrix_matrixNumer t), Int.cast_natCast, Nat.abs_cast] at h₁
  rw [ratVolume]
  linarith
theorem ratVolume_cast (hS : A.Word S) (t : Matrix κ ι ℤ) : d.ratVolume S (intCastMatrix₂ ℚ t) = d.vol S t := by
  simpa using d.ratVolume_eq hS (t := intCastMatrix₂ ℚ t) (t' := t) one_ne_zero (by simp)
theorem ratVolume_smul (hS : A.Word S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.ratVolume S (q • t) = d.ratVolume S t + FiniteLengthSystem.lg (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨a, u, ha, hu⟩ := exists_den t
  have hd : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have hu' : intCastMatrix₂ ℚ (q.num • u) = ((a * q.den : ℤ) : ℚ) • q • t := by
    rw [cast_smul, hu, smul_smul, smul_smul, ← q.mul_den_eq_num]
    push_cast
    ring_nf
  have hlog : Real.log |(q : ℝ)| = Real.log |(q.num : ℝ)| - Real.log |((q.den : ℤ) : ℝ)| := by
    rw [Rat.cast_def, abs_div, Real.log_div (by simpa using hn) (by simp), Int.cast_natCast]
  rw [d.ratVolume_eq hS (mul_ne_zero ha hd) hu', d.ratVolume_eq hS ha hu, vol_smul d hS hn,
    PP.Sub.map_smul_of_isUnit hq.isUnit, img_eq (Int.cast_ne_zero.2 ha) hu, hlog, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using ha) (by simp)]
  ring
theorem ratVolume_one [DecidableEq ι] (hS : A.Word S) : d.ratVolume S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← cast_one, d.ratVolume_cast hS, vol_split d (one_mul 1), Arith.img, cast_one, PP.Sub.map_one, sub_self]
theorem ratVolume_eq_zero (hS : A.Word S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) = ⊥) : d.ratVolume S t = 0 := by
  obtain ⟨q, u, hq, hu⟩ := exists_den t
  rw [d.ratVolume_eq hS hq hu, vol_eq_zero d ((img_eq (Int.cast_ne_zero.2 hq) hu S).trans h), h, FiniteLengthSystem.length_bot₂, zero_mul,
    sub_zero]
theorem ratVolume_congr (hS : A.Word S) {t t' : Matrix κ ι ℚ} (h : S ≤ PP.Sub.comap (t - t') ⊥) :
    d.ratVolume S t = d.ratVolume S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := exists_den₂ t t'
  have h' : S ≤ PP.Sub.comap (intCastMatrix₂ ℚ u - intCastMatrix₂ ℚ u') ⊥ := by
    rwa [hu, hu', ← smul_sub, PP.Sub.comap_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit]
  rw [d.ratVolume_eq hS hq hu, d.ratVolume_eq hS hq hu', vol_congr d h', map_congr h]
theorem volQ_osum_fromBlocks {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS : A.Word S) (hS' : A.Word S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.ratVolume (subDirectSum S S') (Matrix.fromBlocks t 0 0 t') = d.ratVolume S t + d.ratVolume S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := exists_den₂ t t'
  have h : intCastMatrix₂ ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [cast_fromBlocks, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.ratVolume_eq (word_osum_of_word hS hS') hq h, d.ratVolume_eq hS hq hu, d.ratVolume_eq hS' hq hu', vol_osum_fromBlocks d hS hS',
    PP.Sub.map_fromBlocks, FiniteLengthSystem.length_oplus]
  ring
theorem ratVolume_perm {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.Word S)
    (t : Matrix κ ι ℚ) : d.ratVolume (perm e S) (t.submatrix f.symm e.symm) = d.ratVolume S t := by
  obtain ⟨q, u, hq, hu⟩ := exists_den t
  have h : intCastMatrix₂ ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm :=
    congrArg (Matrix.submatrix · f.symm e.symm) hu
  rw [d.ratVolume_eq (word_map _ hS) hq h, d.ratVolume_eq hS hq hu, vol_perm d e f hS, img_perm, length_perm₃]
theorem ratVolume_act (g : GG Name) (hS : A.Word S) (t : Matrix κ ι ℚ) :
    d.ratVolume ((A.act.hom g).app ι S) t = d.ratVolume S t := by
  rw [ratVolume, ratVolume, vol_act d g hS, ← (A.act.hom g).app_map, A.act_length]
theorem ratVolume_mul_det [DecidableEq κ] (hS : A.Word S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.ratVolume S (p * t) = d.ratVolume S t + Real.log |(p.det : ℝ)| := by
  obtain ⟨q, u, v, hq, hu, hv⟩ := exists_den₂ t p
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : intCastMatrix₂ ℚ (v * u) = ((q * q : ℤ) : ℚ) • (p * t) := by
    rw [cast_mul, hu, hv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hdet : (v.det : ℚ) = q ^ Fintype.card κ * p.det := by rw [Int.cast_det, ← intCastMatrix₂, hv, Matrix.det_smul]
  have hv₀ : v.det ≠ 0 := Int.cast_ne_zero.1 (hdet ▸ mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hq)) hp)
  have hdet' : (v.det : ℝ) = q ^ Fintype.card κ * p.det := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow] using congrArg (Rat.cast : ℚ → ℝ) hdet
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← PP.Sub.map_map, ht]
    exact PP.Sub.map_top (Matrix.mul_nonsing_inv _ hp.isUnit)
  rw [d.ratVolume_eq hS (mul_ne_zero hq hq) h, d.ratVolume_eq hS hq hu,
    vol_det d hS ((img_eq (Int.cast_ne_zero.2 hq) hu S).trans ht) hv₀, htop, ht, FiniteLengthSystem.length_top_eq, A.mass, hdet',
    Int.cast_mul]
  simp only [Real.log_abs]
  rw [Real.log_mul hq' hq', Real.log_mul (pow_ne_zero _ hq') (Rat.cast_ne_zero.2 hp), Real.log_pow]
  ring
theorem ratVolume_mul (hS : A.Word S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.ratVolume S (s * t) + d.ratVolume (S ⊓ PP.Sub.comap (s * t) ⊥) t = d.ratVolume S t + d.ratVolume (S.map t : A.M.Sub κ) s := by
  obtain ⟨q, u, v, hq, hu, hv⟩ := exists_den₂ t s
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : intCastMatrix₂ ℚ (v * u) = ((q * q : ℤ) : ℚ) • (s * t) := by
    rw [cast_mul, hu, hv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hmul := vol_mul d hS v u
  rw [ker_eq (Int.cast_ne_zero.2 (mul_ne_zero hq hq)) h, img_eq hq' hu] at hmul
  have hlg := FiniteLengthSystem.length_eq_map_add_ker s (S.map t : A.M.Sub κ)
  rw [← PP.Sub.map_inf_comap, PP.Sub.comap_comap, PP.Sub.map_map] at hlg
  rw [d.ratVolume_eq hS (mul_ne_zero hq hq) h, d.ratVolume_eq hS hq hu, d.ratVolume_eq (word_map t hS) hq hv,
    d.ratVolume_eq (word_inf hS (word_comap _ word_bot)) hq hu, PP.Sub.map_map, hlg, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using hq) (by simpa using hq)]
  linarith
theorem ratVolume_fromCols_eq_sub_snd [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.Word S) (hS' : A.Word S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.ratVolume (subDirectSum S S') (Matrix.fromCols t t') = d.ratVolume S t -
      d.ratVolume (subDirectSum S S' ⊓ PP.Sub.comap (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := exists_den₂ t t'
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hX := word_osum_of_word hS hS'
  have hcols : intCastMatrix₂ ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [cast_fromCols, hu, hu']
    ext k (i | i) <;> rfl
  rw [d.ratVolume_eq hX hq hcols, d.ratVolume_eq hS hq hu, vol_plus d hS hS' (by rwa [img_eq hq' hu, img_eq hq' hu']),
    ker_eq hq' hcols, PP.Sub.map_fromCols, sup_eq_left.2 h, ← cast_zero, ← cast_one, ← cast_fromCols,
    d.ratVolume_cast (word_inf hX (word_comap _ word_bot))]
  ring

theorem ratVolume_le (hS : A.Word S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : NormLe t N) :
    d.ratVolume S t ≤ FiniteLengthSystem.lg (M := A.M) (S.map t) * Real.log N + 2 * mg (Fintype.card ι + Fintype.card κ) := by
  obtain ⟨q, u, hq, hu⟩ := exists_den t
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have entry : ∀ k i, (u k i).natAbs ≤ supNorm u := fun k i =>
    Finset.le_sup (f := fun p : κ × ι => (u p.1 p.2).natAbs) (Finset.mem_univ (k, i))
  by_cases h₀ : supNorm u = 0
  · have hu₀ : u = 0 := by
      ext k i
      exact Int.natAbs_eq_zero.1 (Nat.le_zero.1 (h₀ ▸ entry k i))
    have hbot : (S.map t : A.M.Sub κ) = ⊥ := by
      rw [← img_eq hq' hu, hu₀, Arith.img, cast_zero, PP.Sub.map_zero_matrix]
    rw [d.ratVolume_eq_zero hS hbot, hbot, FiniteLengthSystem.length_bot₂, zero_mul, zero_add]
    exact mul_nonneg two_pos.le (margin_nonneg₂ _)
  have hqpos : 0 < |(q : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hq)
  have norm : (supNorm u : ℝ) ≤ |(q : ℝ)| * N := by
    rw [← Nat.le_floor_iff (by positivity)]
    refine Finset.sup_le fun p _ => Nat.le_floor ?_
    have e : (u p.1 p.2 : ℝ) = q * t p.1 p.2 := by exact_mod_cast congrFun (congrFun hu p.1) p.2
    rw [Nat.cast_natAbs, Int.cast_abs, e, abs_mul]
    exact mul_le_mul_of_nonneg_left (ht _ _) hqpos.le
  have hlog := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero h₀)) norm
  rw [Real.log_mul hqpos.ne' hN.ne'] at hlog
  have hK := vol_le d hS h₀ entry
  rw [img_eq hq' hu] at hK
  have := mul_le_mul_of_nonneg_left hlog (FiniteLengthSystem.length_nonneg₃ (M := A.M) (S.map t))
  rw [d.ratVolume_eq hS hq hu]
  linarith
theorem sup_le (hS : A.Word S) (hS' : A.Word S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.supDef ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  simp only [supDef_eq]
  exact IntegerMatrixVolume.sup_le d hS hS'
private theorem div_of_left [DecidableEq ι] (hS : A.Word S) {l : Matrix κ ι ℚ} {t : Matrix ι κ ℚ} {c : ℚ}
    (hc : c ≠ 0) {e : ℕ} (h : t * l = c ^ (e + 1) • 1) (ht : NormLe t (|(c : ℝ)| ^ e)) :
    FiniteLengthSystem.lg S * Real.log |(c : ℝ)| - 2 * mg (Fintype.card κ + Fintype.card ι) ≤ d.ratVolume S l := by
  have hu : IsUnit (c ^ (e + 1)) := (pow_ne_zero _ hc).isUnit
  have hmul := d.ratVolume_mul hS t l
  rw [h, PP.Sub.comap_smul_of_isUnit hu, PP.Sub.comap_one, inf_bot_eq, d.ratVolume_eq_zero word_bot (PP.Sub.map_bot l),
    d.ratVolume_smul hS _ (pow_ne_zero _ hc), d.ratVolume_one hS, PP.Sub.map_one, Rat.cast_pow, abs_pow, Real.log_pow] at hmul
  have hK := d.ratVolume_le (word_map l hS) (pow_pos (abs_pos.2 (Rat.cast_ne_zero.2 hc)) e) ht
  rw [PP.Sub.map_map, h, PP.Sub.map_smul_of_isUnit hu, PP.Sub.map_one, Real.log_pow] at hK
  push_cast at hmul
  linarith
private theorem abs_entry_le {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b = e) :
    |(((-β) ^ a * α ^ b : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  gcongr
theorem div_le {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.Word S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    FiniteLengthSystem.lg S * ht p - 2 * mg (2 * e + 1) ≤ d.ratVolume S (HarderNarasimhan.mulLin (p.2 : ℚ) (-p.1) e) := by
  rcases e with _ | e
  · rw [PP.Sub.eq_of_isEmpty S ⊥, d.ratVolume_eq_zero word_bot (PP.Sub.map_bot _), FiniteLengthSystem.length_bot₂, zero_mul, zero_sub]
    exact neg_nonpos.2 (mul_nonneg two_pos.le (margin_nonneg₂ _))
  have card : Fintype.card (Fin (e + 1 + 1)) + Fintype.card (Fin (e + 1)) = 2 * (e + 1) + 1 := by
    simp only [Fintype.card_fin]
    omega
  have abs : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) = |((n : ℚ) : ℝ)| := fun n => by simp
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have h₂ : p.2 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ (by omega)) fun h₁ => h₁ h₀
    have hle : |(-p.1 : ℚ)| ≤ |(p.2 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_right h, abs, ← card]
    refine div_of_left d hS (Int.cast_ne_zero.2 h₂) (HarderNarasimhan.divUp_mul _ _ _) fun j m => ?_
    rw [HarderNarasimhan.divUp]
    split_ifs with hjm
    · exact abs_entry_le hle (by omega)
    · simp
  · have h₁ : p.1 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ h₀) fun h₂ => h₂ (by omega)
    have hle : |(p.2 : ℚ)| ≤ |(-p.1 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_left h, abs, ← card, ← abs_neg, ← Rat.cast_neg]
    refine div_of_left d hS (neg_ne_zero.2 (Int.cast_ne_zero.2 h₁)) (HarderNarasimhan.divDown_mul _ _ _) fun j m => ?_
    rw [HarderNarasimhan.divDown]
    split_ifs with hjm
    · exact abs_entry_le hle (by omega)
    · simp

end Degree
end AbcFoundations
