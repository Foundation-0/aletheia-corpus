import PCurvature.Basic.Operations
import PCurvature.Frobenius.Divisibility
import PCurvature.Frobenius.NearlyHorizontalMaps.GaussNorm
import Mathlib.RingTheory.Valuation.Integers
namespace PCurvatureTheory.Frob.Near
open Polynomial Matrix Finset
open scoped PowerSeries NNReal
variable {O K ι : Type} [CommRing O] [Field K] [Algebra O K] [Fintype ι] [DecidableEq ι] {v : Valuation K ℝ≥0} {p W : ℕ} {ε : ℝ≥0}

variable (K) in
noncomputable def ser : O[X] →+* K⟦X⟧ := coeToPowerSeries.ringHom.comp (mapRingHom (algebraMap O K))

@[simp] theorem coeff_ser (f : O[X]) (k : ℕ) : (ser K f).coeff k = algebraMap O K (f.coeff k) := by simp [ser]

theorem derivative_ser (f : O[X]) : (ser K f).derivative = ser K f.derivative := by ext; simp [PowerSeries.coeff_derivative, coeff_derivative]

theorem InitialCoeffsLe.ser {y : K⟦X⟧} (h : InitialCoeffsLe v W ε y) (hv : v.Integers O) (f : O[X]) : InitialCoeffsLe v W ε (ser K f * y) :=
  InitialCoeffsLe.mul (fun k _ => by simpa using hv.map_le_one _) h

theorem exists_primitive (hO : Adic O p) (hv : v.Integers O) {α : Type} [Finite α] [Nonempty α] {N : ℕ} (H : α → K[X]) (deg : ∀ x, (H x).natDegree ≤ N) :
    ∃ (t : K) (G : α → O[X]), (∃ x, ¬(p : O[X]) ∣ G x) ∧ (∀ x, (G x).natDegree ≤ N) ∧ ∀ x, (H x : K⟦X⟧) = .C t * ser K (G x) := by
  obtain ⟨⟨a, l⟩, ht⟩ := Finite.exists_max fun t : α × Fin (N + 1) => v ((H t.1).coeff t.2)
  set t := (H a).coeff l
  have max (x k) : v ((H x).coeff k) ≤ v t :=
    if h : k < N + 1 then ht (x, ⟨k, h⟩) else by simp [natDegree_le_iff_coeff_eq_zero.1 (deg x) k (by omega)]
  by_cases ne : t = 0
  · exact ⟨0, 1, ⟨a, hO.prime_poly.not_dvd_one⟩, by simp, fun x => by ext k; simpa [ne] using max x k⟩
  choose G hG using fun x => (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap O K) (C t⁻¹ * H x)).2 fun k =>
    hv.exists_of_le_one (by simpa [inv_mul_le_iff₀ (v.pos_iff.2 ne)] using max x k))
  have e (x k) : algebraMap O K ((G x).coeff k) = t⁻¹ * (H x).coeff k := by simpa using congr($(hG x).coeff k)
  refine ⟨t, G, ⟨a, fun h => hO.prime_cast.not_dvd_one ?_⟩, fun x => ?_, fun x => by ext; simp [e, ne]⟩
  · exact (natCast_dvd_poly.1 h l).trans (hv.hom_inj (by rw [e, map_one, inv_mul_cancel₀ ne])).dvd
  · grw [← natDegree_map_eq_of_injective hv.hom_inj, hG, natDegree_C_mul_le, deg]

noncomputable def err (T Z : Sys O ι) (P : O[X]) (G : ι → ι → O[X]) (i a : ι) : O[X] :=
  Z.q * (T.q * (P * (G i a).derivative - P.derivative * G i a) - P * ∑ k, T.A i k * G k a) + P * T.q * ∑ k, G i k * Z.A k a

variable {T Z : Sys O ι}

theorem natDegree_err {N : ℕ} {P : O[X]} {G : ι → ι → O[X]} (hP : P.natDegree ≤ N) (hG : ∀ i a, (G i a).natDegree ≤ N) (i a : ι) :
    (err T Z P G i a).natDegree ≤ 2 * N + T.deg + Z.deg := by
  have d {f : O[X]} (h : f.natDegree ≤ N) : f.derivative.natDegree ≤ N := (natDegree_derivative_le f).trans (by omega)
  have m {f g : O[X]} {a b} := natDegree_mul_le_of_le (p := f) (q := g) (m := a) (n := b)
  have q := T.natDegree_q_lt.le
  exact (natDegree_add_le_of_le (m Z.natDegree_q_lt.le (natDegree_sub_le_of_le (m q (natDegree_sub_le_of_le (m hP (d (hG i a))) (m (d hP) (hG i a))))
    (m hP (natDegree_sum_le_of_forall_le _ _ fun k _ => m (T.natDegree_A_lt i k).le (hG k a)))))
    (m (m hP q) (natDegree_sum_le_of_forall_le _ _ fun k _ => m (hG i k) (Z.natDegree_A_lt k a).le))).trans (by omega)

noncomputable def op (T : Sys O ι) (P : O[X]) (i : ι) : (ι → K⟦X⟧) →+ K⟦X⟧ :=
  .mk' (fun y => ser K T.q * (ser K P * (y i).derivative - ser K P.derivative * y i) - ser K P * ∑ k, ser K (T.A i k) * y k) fun _ _ => by
    simp only [Pi.add_apply, map_add, mul_add, sum_add_distrib]
    ring

theorem op_mul {Y : Matrix ι ι K⟦X⟧} (h : (T.map (algebraMap O K)).Solves Y) (P : O[X]) (t : K) (i j : ι) :
    op T P i (fun i => .C t * ser K P * Y i j) = 0 := by
  have : ser K T.q * _ = ∑ k, ser K (T.A i k) * _ := Sys.solves_iff.1 h i j
  simp only [op, AddMonoidHom.mk'_apply, mul_left_comm (ser K (T.A _ _)), ← mul_sum, ← this, Derivation.leibniz, derivative_ser,
    PowerSeries.derivative_C, smul_eq_mul]
  ring

theorem op_sum {Y : Matrix ι ι K⟦X⟧} (h : (Z.map (algebraMap O K)).Solves Y) (P : O[X]) (G : ι → ι → O[X]) (t : K) (i b : ι) :
    ser K Z.q * op T P i (fun i => ∑ a, .C t * ser K (G i a) * Y a b) = ∑ a, .C t * ser K (err T Z P G i a) * Y a b := by
  have e (k : ι) : ser K Z.q * _ = ∑ a, ser K (Z.A k a) * _ := Sys.solves_iff.1 h k b
  have e₁ : ∑ a, ser K (∑ k, G i k * Z.A k a) * Y a b = ∑ a, ser K (G i a) * (ser K Z.q * (Y a b).derivative) := by
    simpa only [e, map_sum, map_mul, sum_mul, mul_sum, mul_assoc] using sum_comm
  have e₂ : ∑ k, ser K (T.A i k) * ∑ a, .C t * ser K (G k a) * Y a b = ∑ a, ser K (∑ k, T.A i k * G k a) * .C t * Y a b := by
    simpa only [map_sum, map_mul, sum_mul, mul_sum, mul_assoc, mul_left_comm (PowerSeries.C t)] using sum_comm
  simp only [op, AddMonoidHom.mk'_apply, e₂, map_sum (PowerSeries.derivative (R := K))]
  linear_combination (norm := skip) -(.C t * ser K P * ser K T.q * e₁)
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_eq_zero fun a _ => ?_
  simp only [err, map_add, map_sub, map_mul, Derivation.leibniz, derivative_ser, PowerSeries.derivative_C, smul_eq_mul]
  ring

theorem exists_small (hO : Adic O p) (hv : v.Integers O) {Y Y' : Matrix ι ι K⟦X⟧} (hY : (T.map (algebraMap O K)).Solves Y)
    (hZ : (Z.map (algebraMap O K)).Solves Y') {N N' W' : ℕ} {B B' : ℝ≥0} (firm : CoeffsBoundGaussNorm v N' W B fun i : ι × ι => Y' i.1 i.2)
    (bd : ∀ a b, InitialCoeffsLe v W' B' (Y' a b)) (hW : W < W') (hN : 2 * N + T.deg + Z.deg ≤ N') (hε : ε < 1)
    (P : K[X]) (H : ι → ι → ι → ι → K[X]) (dP : P.natDegree ≤ N) (dH : ∀ i j a b, (H i j a b).natDegree ≤ N)
    (big : ∃ i j, ∃ k < W', 1 ≤ v ((P * Y i j).coeff k)) (close : ∀ i j, InitialCoeffsLe v W' ε (P * Y i j - ∑ b, ∑ a, H i j b a * Y' a b)) :
    ∃ (P : O[X]) (G : Matrix ι ι O[X]), ¬(p : O[X]) ∣ P ∧ (∃ i j, ¬(p : O[X]) ∣ G i j) ∧ P.natDegree ≤ N ∧ (∀ i j, (G i j).natDegree ≤ N) ∧
      ∀ i a k, v (algebraMap O K ((err T Z P G i a).coeff k)) ≤ B' * (B * ε) := by
  obtain ⟨i, j, k, hk, big⟩ := big
  have : Nonempty ι := ⟨i⟩
  obtain ⟨s, Q, ⟨u, hQ⟩, dQ, eQ⟩ := exists_primitive hO hv (fun _ : Unit => P) fun _ => dP
  obtain ⟨t, G, ⟨⟨i₀, j₀, b₀, a₀⟩, hG⟩, dG, eG⟩ := exists_primitive hO hv (fun x : ι × ι × ι × ι => H x.1 x.2.1 x.2.2.1 x.2.2.2) fun _ => dH ..
  simp only [Prod.forall] at eG
  have ht : 1 ≤ B' * v t := by
    have : InitialCoeffsLe v W' (v t * B') (∑ b, ∑ a, H i j b a * Y' a b) := .sum fun b => .sum fun a => by
      rw [eG, mul_assoc]
      exact ((bd a b).ser hv _).C_mul t
    by_contra! lt
    exact big.not_gt (by simpa only [map_sub, sub_add_cancel] using v.map_add_lt ((close i j k hk).trans_lt hε) ((this k hk).trans_lt (mul_comm B' _ ▸ lt)))
  let y : ι → K⟦X⟧ := (fun i => .C s * ser K (Q u) * Y i j₀) - ∑ b, fun i => ∑ a, .C t * ser K (G (i, j₀, b, a)) * Y' a b
  have hy (i : ι) : InitialCoeffsLe v (W + 1) ε (y i) := by simpa [y, eQ u, eG] using (close i j₀).mono hW le_rfl
  have hy' (i : ι) := (hy i).mono W.le_succ le_rfl
  refine ⟨Q u, fun i a => G (i, j₀, b₀, a), hQ, ⟨_, _, hG⟩, dQ u, fun _ _ => dG _, fun i a k => ?_⟩
  have : InitialCoeffsLe v W ε (ser K Z.q * op T (Q u) i y) :=
    (((((hy i).derivative.ser hv _).sub ((hy' i).ser hv _)).ser hv _).sub ((InitialCoeffsLe.sum fun k => (hy' k).ser hv _).ser hv _)).ser hv _
  rw [map_sub, op_mul hY, map_sum, zero_sub, mul_neg, mul_sum] at this
  simp only [op_sum hZ] at this
  have := firm (fun x => .C t * ser K (err T Z (Q u) (fun i a => G (i, j₀, x.2, a)) i x.1)) ε
    (fun x k l => by
      rw [PowerSeries.coeff_C_mul, coeff_ser, natDegree_le_iff_coeff_eq_zero.1 (natDegree_err (dQ u) (fun _ _ => dG _) _ _) k (by omega)]
      simp)
    (fun k l => by simpa only [Fintype.sum_prod_type_right, map_neg, v.map_neg] using this k l) (a, b₀) k
  rw [PowerSeries.coeff_C_mul, coeff_ser, map_mul] at this
  exact (le_mul_of_one_le_left' ht).trans ((mul_assoc ..).trans_le (mul_le_mul' le_rfl this))

theorem coe_err (hp : p ≠ 0) (P : O[X]) (G : Matrix ι ι O[X]) (i j : ι) : (err T (Z.expand p hp) P G i j : O⟦X⟧) =
    P * defect p T Z (G.map fun a : O[X] => (a : O⟦X⟧)) i j - (P.derivative * T.q * expand O p Z.q * G i j : O[X]) := by
  have c (f : ι → O[X]) : ((∑ k, f k : O[X]) : O⟦X⟧) = ∑ k, (f k : O⟦X⟧) := map_sum coeToPowerSeries.ringHom _ _
  have n : ((p : O[X]) : O⟦X⟧) = p := map_natCast coeToPowerSeries.ringHom _
  simp only [err, Sys.expand, Matrix.smul_apply, smul_eq_mul, mul_left_comm (G _ _), ← mul_sum]
  simp [defect, Matrix.mul_apply, c, n, PowerSeries.derivative_coe]
  ring

end PCurvatureTheory.Frob.Near
